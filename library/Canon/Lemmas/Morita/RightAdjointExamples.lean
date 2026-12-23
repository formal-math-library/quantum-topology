/-
Bimodules with and without a left adjoint to their tensor functors.
-/
import Canon.Lemmas.Morita.RightAdjointTensor
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Examples for the criterion of right adjoints among tensor functors

An algebra as a bimodule over itself has the dual basis `1`; the rational polynomials, as a
bimodule over the rationals, have none, as they are not finitely generated.

* `Morita.BimoduleCat.isRightAdjoint_tensorLeft_regular`.
* `Morita.BimoduleCat.not_isRightAdjoint_tensorLeft_polynomial`.
-/

noncomputable section

universe u

open CategoryTheory MulOpposite Polynomial

namespace Morita.BimoduleCat

open Bimodule

/-- Tensoring with an algebra as a bimodule over itself is a right adjoint: `1` is a dual basis. -/
theorem isRightAdjoint_tensorLeft_regular {k A : Type u} [CommRing k] [Ring A] [Algebra k A] :
    (tensorLeft (of (regular k A))).IsRightAdjoint :=
  (isRightAdjoint_tensorLeft_iff _).2
    ⟨⟨1, fun _ => (1 : A), fun _ => ⟨LinearMap.id, fun _ _ => rfl⟩, fun m => by
      simp⟩⟩

/-- The rational polynomials as a bimodule over the rationals. -/
abbrev polynomialLine : BimoduleCat ℚ ℚ ℚ :=
  of (X := ℚ[X])
    { lsmul := Algebra.lsmul ℚ ℚ ℚ[X]
      rsmul := (Algebra.lsmul ℚ ℚ ℚ[X]).comp (AlgEquiv.toOpposite ℚ ℚ).symm.toAlgHom
      lsmul_rsmul := fun a _ x => smul_comm a _ x }

/-- Tensoring with the rational polynomials over the rationals is no right adjoint: they are
projective but not finitely generated. -/
theorem not_isRightAdjoint_tensorLeft_polynomial :
    ¬ (tensorLeft polynomialLine).IsRightAdjoint := by
  intro h
  obtain ⟨b⟩ := (isRightAdjoint_tensorLeft_iff _).1 h
  refine Polynomial.not_finite (R := ℚ) ⟨⟨(Finset.univ.image b.x), ?_⟩⟩
  rw [eq_top_iff]
  intro m _
  rw [← b.sum_eq m]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end Morita.BimoduleCat

end
