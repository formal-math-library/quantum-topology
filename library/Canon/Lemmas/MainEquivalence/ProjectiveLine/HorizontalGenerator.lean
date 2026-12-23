import Canon.Lemmas.MainEquivalence.ProjectiveLine.DerivationTriangle
import Canon.Lemmas.MainEquivalence.ProjectiveLine.LocalizedSections

/-!
# Horizontal generators

The inverse image of the free crystal along the projection of the product with a line is generated
by a section whose relations are the multiples of the derivation along the line. It is the cone of
this derivation on the free crystal.

## Main definition

* `CategoryTheory.IsFreeGenerator.IsHorizontal`: sections of this kind.

## Main results

* `CategoryTheory.IsFreeGenerator.exists_isDerivationTriangle`: the cone.
* `CategoryTheory.LocalizedSections.isHorizontal`: restrictions.
-/

noncomputable section

namespace CategoryTheory

open Limits Pretriangulated

universe w w'

variable {k C D E : Type*} [Field k] [Category* C] [Ring D] [Algebra k D] [Ring E] [Algebra k E]
  [HasShift C ℤ] [Preadditive C] [Linear k C] {H : C ⥤ ModuleCat.{w} E} {φ : D →ₐ[k] E} {Z : C}
  {τ : D →ₐ[k] (End Z)ᵐᵒᵖ} {d : E} {z : H.obj Z}

namespace IsFreeGenerator

/-- **Horizontal generators** of the sections of an object: their relations are the multiples of one
scalar. -/
structure IsHorizontal (φ : D →ₐ[k] E) (τ : D →ₐ[k] (End Z)ᵐᵒᵖ) (d : E) (z : H.obj Z) : Prop where
  exists_smul (y : H.obj Z) : ∃ P : E, P • z = y
  smul_eq_zero_iff (P : E) : P • z = 0 ↔ ∃ Q, P = Q * d
  map_smul (Q : D) : (H.map (τ Q).unop).hom z = φ Q • z
  subsingleton (n : ℤ) (hn : n ≠ 0) : Subsingleton (H.obj (Z⟦n⟧))

namespace IsHorizontal

/-- The relation can be replaced by an invertible multiple. -/
theorem unit_mul (hz : IsHorizontal φ τ d z) (a : Eˣ) : IsHorizontal φ τ (a * d) z where
  exists_smul := hz.exists_smul
  smul_eq_zero_iff P := by
    rw [hz.smul_eq_zero_iff]
    refine ⟨fun ⟨Q, hQ⟩ => ⟨Q * ↑a⁻¹, ?_⟩, fun ⟨Q, hQ⟩ => ⟨Q * a, by rw [hQ, mul_assoc]⟩⟩
    rw [hQ, mul_assoc, a.inv_mul_cancel_left]
  map_smul := hz.map_smul
  subsingleton := hz.subsingleton

/-- Isomorphisms keep horizontal generators. -/
theorem map_iso (hz : IsHorizontal φ τ d z) {Z' : C} {τ' : D →ₐ[k] (End Z')ᵐᵒᵖ} (i : Z ≅ Z')
    (hi : ∀ Q, (τ Q).unop ≫ i.hom = i.hom ≫ (τ' Q).unop) :
    IsHorizontal φ τ' d ((H.map i.hom).hom z) := by
  let e : H.obj Z ≃ₗ[E] H.obj Z' := (H.mapIso i).toLinearEquiv
  have he (P : E) : P • (H.map i.hom).hom z = e (P • z) := (e.map_smul P z).symm
  refine ⟨fun y => ?_, fun P => ?_, fun Q => ?_, fun n hn => ?_⟩
  · obtain ⟨P, hP⟩ := hz.exists_smul (e.symm y)
    exact ⟨P, by rw [he, hP, e.apply_symm_apply]⟩
  · rw [he, e.map_eq_zero_iff, hz.smul_eq_zero_iff]
  · rw [he, ← hz.map_smul, ← ConcreteCategory.comp_apply, ← H.map_comp, ← hi, H.map_comp]
    rfl
  · have := hz.subsingleton n hn
    exact (H.mapIso ((shiftFunctor C n).mapIso i.symm)).toLinearEquiv.toEquiv.subsingleton

end IsHorizontal

/-- **Horizontal generators are cones** of their relation on a free generator. -/
theorem exists_isDerivationTriangle [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [H.Additive] [H.Linear k] [H.IsHomological] {V : C} {e : H.obj V}
    (h : IsFreeGenerator H e) (hz : IsHorizontal φ τ d z) (hφ : ∀ Q, φ Q * d = d * φ Q)
    (hd : ∀ Q : E, Q * d = 0 → Q = 0) :
    ∃ δ, IsDerivationTriangle φ (h.action (k := k)) τ d (h.lift z) δ := by
  obtain ⟨δ, hδ⟩ := h.exists_triangle hz.exists_smul hz.smul_eq_zero_iff hd hz.subsingleton
  refine ⟨δ, hδ, hφ, fun Q => h.hom_ext ?_, h.eq_zero_of_subsingleton (hz.subsingleton _ (by simp))⟩
  rw [H.map_comp, H.map_comp]
  change (H.map (h.lift z)).hom ((H.map _).hom e) = (H.map _).hom ((H.map (h.lift z)).hom e)
  rw [h.map_action, _root_.map_smul, h.map_lift, hz.map_smul]

end IsFreeGenerator

namespace LocalizedSections

variable {C' E' : Type*} [Category* C'] [Ring E'] [Algebra k E'] {S : C ⥤ C'}
  {H' : C' ⥤ ModuleCat.{w'} E'} {ψ : E →ₐ[k] E'} {t : E} (r : LocalizedSections S H H' ψ t)

omit [HasShift C ℤ] [Preadditive C] [Linear k C] in
/-- Restriction multiplied by a central unit. -/
@[simps] def scale (a : E'ˣ) (ha : ∀ Q : E', a * Q = Q * a) : LocalizedSections S H H' ψ t where
  res Y := (DistribSMul.toAddMonoidHom _ (a : E')).comp (r.res Y)
  map_res f y := ((H'.map (S.map f)).hom.map_smul _ _).trans (congrArg _ (r.map_res f y))
  res_smul Q y := by
    change (a : E') • r.res _ (Q • y) = ψ Q • (a : E') • r.res _ y
    rw [r.res_smul, ← mul_smul, ha, mul_smul]
  exists_res y := by
    obtain ⟨N, x, hx⟩ := r.exists_res ((↑a⁻¹ : E') • y)
    refine ⟨N, x, ?_⟩
    change (a : E') • r.res _ x = _
    rw [hx, ← mul_smul, ha, mul_smul, ← mul_smul (a : E'), a.mul_inv, one_smul]
  exists_pow_smul y hy := r.exists_pow_smul y (a.isUnit.smul_eq_zero.1 hy)

variable [HasShift C' ℤ] [Preadditive C'] [Linear k C'] [S.Additive] [S.Linear k] [S.CommShift ℤ]

/-- **Restrictions of horizontal generators** are horizontal generators. -/
theorem isHorizontal (hz : IsFreeGenerator.IsHorizontal φ τ d z) (ht : IsUnit (ψ t))
    (hE : ∀ Q : E', ∃ (N : ℕ) (P : E), ψ P = ψ t ^ N * Q) :
    IsFreeGenerator.IsHorizontal (ψ.comp φ) (S.mapRight τ) (ψ d) (r.res Z z) where
  exists_smul y := by
    obtain ⟨N, x, hx⟩ := r.exists_res y
    obtain ⟨P, rfl⟩ := hz.exists_smul x
    obtain ⟨s, hs⟩ := (ht.pow N).exists_left_inv
    exact ⟨s * ψ P, by rw [mul_smul, ← r.res_smul, hx, ← mul_smul, hs, one_smul]⟩
  smul_eq_zero_iff P := by
    refine ⟨fun hP => ?_, fun ⟨Q, hQ⟩ => ?_⟩
    · obtain ⟨N, Q, hQ⟩ := hE P
      obtain ⟨M, hM⟩ := r.exists_pow_smul (Q • z) (by
        rw [r.res_smul, hQ, mul_smul, hP, smul_zero])
      rw [← mul_smul, hz.smul_eq_zero_iff] at hM
      obtain ⟨Q', hQ'⟩ := hM
      obtain ⟨s, hs⟩ := (ht.pow (M + N)).exists_left_inv
      refine ⟨s * ψ Q', ?_⟩
      rw [mul_assoc, ← map_mul, ← hQ', map_mul, map_pow, hQ, ← mul_assoc (ψ t ^ M), ← pow_add,
        ← mul_assoc, hs, one_mul]
    · have hd : d • z = 0 := (hz.smul_eq_zero_iff d).2 ⟨1, (one_mul d).symm⟩
      rw [hQ, mul_smul, ← r.res_smul, hd, map_zero, smul_zero]
  map_smul Q := by
    refine (r.map_res (τ Q).unop z).trans ?_
    rw [hz.map_smul, r.res_smul]
    rfl
  subsingleton n hn := by
    have : Subsingleton (H'.obj ((shiftFunctor C n ⋙ S).obj Z)) :=
      r.subsingleton ht (hz.subsingleton n hn)
    exact (H'.mapIso ((S.commShiftIso n).app Z)).toLinearEquiv.symm.toEquiv.subsingleton

end LocalizedSections

end CategoryTheory

end
