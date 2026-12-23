import Canon.Algebra.Homology.MatrixFactorization.Duplex

/-!
# Duplexes with zero differential

Two modules with both differentials zero form a duplex of potential `0`; with the second module
trivial it is a single module concentrated in degree `0`. These duplexes serve as examples.
-/

universe v u

namespace Duplex

variable {R : Type u} [CommRing R]

/-- The 2-periodic complex with modules `P` in degree `0` and `Q` in degree `1` and zero
differential. -/
def withZeroDifferential (P Q : ModuleCat.{v} R) : Duplex.{v} R 0 :=
  ⟨P, Q, 0, 0, by rw [LinearMap.comp_zero, zero_smul], by rw [LinearMap.comp_zero, zero_smul]⟩

end Duplex
