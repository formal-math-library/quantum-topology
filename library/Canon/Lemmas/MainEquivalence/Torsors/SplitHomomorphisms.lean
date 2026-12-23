import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Homomorphisms with a section

A homomorphism of affine groups with a section is a covering: it is surjective, and it is flat as a
retract of a projection.

## Main results

* `MainEquivalence.flat_of_section`
* `MainEquivalence.locallyOfFinitePresentation_left`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

/-- A retract of a flat algebra is flat. -/
theorem RingHom.Flat.of_retract {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : A →+* C} (hg : g.Flat) {u : B →+* C} {v : C →+* B} (hu : u.comp f = g)
    (hv : v.comp u = .id B) : f.Flat := by
  algebraize [f, g]
  have hv' (x : B) : v (u x) = x := DFunLike.congr_fun hv x
  have hu' (a : A) : u (f a) = g a := DFunLike.congr_fun hu a
  let U : B →ₐ[A] C := ⟨u, hu'⟩
  let V : C →ₐ[A] B := ⟨v, fun a => (congrArg v (hu' a)).symm.trans (hv' _)⟩
  exact Module.Flat.of_retract U.toLinearMap V.toLinearMap (LinearMap.ext hv')

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P M : Over (Spec (CommRingCat.of k))} [IsAffineHom P.hom]
  [IsAffineHom M.hom]

/-- **A homomorphism of affine groups with a section** is flat. -/
theorem flat_of_section [GrpObj P] [GrpObj M] [Flat P.hom] {π : P ⟶ M} [IsMonHom π] {σ : M ⟶ P}
    (hσ : σ ≫ π = 𝟙 M) : Flat π.left := by
  let r : P ⊗ M ⟶ P := fst P M * (fst P M ≫ π ≫ σ)⁻¹ * (snd P M ≫ σ)
  have hr : r ≫ π = snd P M := by simp [r, MonObj.mul_comp, GrpObj.inv_comp, hσ]
  have hi : lift (𝟙 P) π ≫ r = 𝟙 P := by simp [r, MonObj.comp_mul, GrpObj.comp_inv]
  have : IsAffine P.left := isAffine_of_isAffineHom P.hom
  have : IsAffine M.left := isAffine_of_isAffineHom M.hom
  have : IsAffine (P ⊗ M).left := inferInstanceAs (IsAffine (Limits.pullback P.hom M.hom))
  have hf : Flat (snd P M).left := inferInstanceAs (Flat (Limits.pullback.snd P.hom M.hom))
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)] at hf ⊢
  refine hf.of_retract (u := r.left.appTop.hom) (v := (lift (𝟙 P) π).left.appTop.hom) ?_ ?_
  · rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hr]
  · rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hi]
    simp

/-- A map of affine schemes of finite presentation is of finite presentation. -/
theorem locallyOfFinitePresentation_left [LocallyOfFinitePresentation P.hom]
    [LocallyOfFiniteType M.hom] (π : P ⟶ M) : LocallyOfFinitePresentation π.left := by
  have : IsAffine P.left := isAffine_of_isAffineHom P.hom
  have : IsAffine M.left := isAffine_of_isAffineHom M.hom
  have h : LocallyOfFinitePresentation (π.left ≫ M.hom) := by rwa [Over.w]
  have h' : LocallyOfFiniteType M.hom := inferInstance
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)] at h ⊢
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)] at h'
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at h
  exact h.of_comp_finiteType _ h'

end MainEquivalence
