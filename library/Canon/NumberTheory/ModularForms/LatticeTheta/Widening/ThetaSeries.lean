import Canon.NumberTheory.ModularForms.LatticeTheta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

open Complex
open scoped Real

noncomputable section

namespace LatticeThetaWidening.ThetaSeries

/-- Non-degenerate: the theta series of `ℤ` with the odd form `⟨x, y⟩ = xy` is
Jacobi's `θ(τ) = Σ_{n ∈ ℤ} e^{πin²τ}`, for every `τ`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3 (p. 296), pdf p. 14.
Catalogue: ht-def-theta-series-of-a-lattice. -/
theorem thetaSeries_mul (τ : ℂ) :
    LinearMap.BilinForm.thetaSeries (LinearMap.mul ℤ ℤ) τ = jacobiTheta τ := by
  simp only [LinearMap.BilinForm.thetaSeries, jacobiTheta, LinearMap.mul_apply']
  exact tsum_congr fun n => by push_cast; ring_nf

/-- At the same instance as `thetaSeries_mul`: `ℤ` with `⟨x, y⟩ = xy` is not a positive definite,
even unimodular lattice, since `⟨1, 1⟩ = 1` is odd: the source's standing hypothesis, that the
lattice is positive definite, even and unimodular, fails.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3 (p. 296).
Catalogue: ht-def-theta-series-of-a-lattice. -/
theorem not_isPosDefEvenUnimodular_mul :
    ¬ LinearMap.BilinForm.IsPosDefEvenUnimodular (LinearMap.mul ℤ ℤ) := fun h =>
  absurd (h.even 1) (by simp)

/-- See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3 (p. 296), pdf p. 14.
Catalogue: ht-def-theta-series-of-a-lattice. -/
theorem thetaSeries_zero_int (τ : ℂ) :
    (0 : LinearMap.BilinForm ℤ ℤ).thetaSeries τ = 0 := by
  simp [LinearMap.BilinForm.thetaSeries, tsum_const, Nat.card_eq_zero_of_infinite]

/-- See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3 (p. 296), pdf p. 14.
Catalogue: ht-def-theta-series-of-a-lattice. -/
theorem not_isPosDefEvenUnimodular_zero_int :
    ¬ (0 : LinearMap.BilinForm ℤ ℤ).IsPosDefEvenUnimodular := fun h =>
  absurd (h.posDef 1 one_ne_zero) (by simp)

/-- The printed case given back (degenerate): the zero lattice is positive definite, even and
unimodular, and its theta series is `1`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.3 (p. 296), pdf p. 14.
Catalogue: ht-def-theta-series-of-a-lattice. -/
theorem zeroLattice_printed_case :
    (0 : LinearMap.BilinForm ℤ PUnit).IsPosDefEvenUnimodular ∧
      ∀ τ : ℂ, (0 : LinearMap.BilinForm ℤ PUnit).thetaSeries τ = 1 :=
  ⟨{ finite := inferInstance
     free := inferInstance
     isSymm := ⟨fun _ _ => rfl⟩
     posDef := fun _ hl => (hl (Subsingleton.elim _ _)).elim
     even := fun _ => by simp
     bijective := ⟨fun _ _ _ => Subsingleton.elim _ _, fun f =>
       ⟨0, by ext x; rw [Subsingleton.elim x 0]; exact (map_zero f).symm⟩⟩ },
   fun _ => by simp [LinearMap.BilinForm.thetaSeries, tsum_fintype]⟩

end LatticeThetaWidening.ThetaSeries
