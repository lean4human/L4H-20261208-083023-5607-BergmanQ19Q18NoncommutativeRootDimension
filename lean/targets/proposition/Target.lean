import Mathlib

/-- `powSucc x k` is the product of `k + 1` copies of `x`. -/
def BergmanQ19Q18.powSucc {R : Type*} [Mul R] (x : R) : ℕ → R
  | 0 => x
  | k + 1 => BergmanQ19Q18.powSucc x k * x

/-- The subspace spanned by all ordered products of `k + 1` elements of `R`. -/
def BergmanQ19Q18.algebraPower {F R : Type*} [Field F] [NonUnitalRing R]
    [Module F R] [SMulCommClass F R R] [IsScalarTower F R R] : ℕ → Submodule F R
  | 0 => ⊤
  | k + 1 => Submodule.map₂ (LinearMap.mul F R) (BergmanQ19Q18.algebraPower k) ⊤

/-- Bergman's Question 19 for Question 18 with commutativity dropped. -/
def wishpool_target_prop : Prop :=
  ∀ (F R : Type*) [Field F] [IsAlgClosed F]
    [NonUnitalRing R] [Module F R] [SMulCommClass F R R] [IsScalarTower F R R]
    [FiniteDimensional F R],
    (∃ k : ℕ, BergmanQ19Q18.algebraPower (F := F) (R := R) k = ⊥) →
    ∀ (U : Submodule F R) (m n : ℕ), 1 ≤ m → m ≤ n →
      (∀ u ∈ U, u ≠ 0 → ∃ r : R,
        BergmanQ19Q18.powSucc r (m - 1) = u ∧
        BergmanQ19Q18.powSucc r (n - 1) ≠ 0) →
      n * Module.finrank F U ≤ Module.finrank F R
