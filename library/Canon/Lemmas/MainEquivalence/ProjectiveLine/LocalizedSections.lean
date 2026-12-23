import Canon.Lemmas.CategoryTheory.LocalizesAt
import Canon.Lemmas.MainEquivalence.ProjectiveLine.FreeGenerator
import Mathlib.Algebra.Group.Units.Opposite

/-!
# Functors that localise sections

Let a functor between two triangulated categories be such that the values of its images under a
functor to modules are the localisations of the values of the objects at a scalar. An example is the
restriction of crystals to the locus where a function is invertible, with their modules of sections.
Then free generators are sent to free generators, and the maps from them are localised.

## Main definition

* `CategoryTheory.LocalizedSections`: the restriction of sections.

## Main results

* `CategoryTheory.LocalizedSections.iso`: the images of free generators.
* `CategoryTheory.LocalizedSections.localizesAt`: the maps from free generators.
-/

noncomputable section

namespace CategoryTheory

open Limits

universe w w'

variable {k C C' E E' : Type*} [Field k] [Category* C] [Category* C'] [Ring E] [Algebra k E]
  [Ring E'] [Algebra k E']

/-- **Restriction of sections** along a functor that localises them at a scalar. -/
structure LocalizedSections (S : C ⥤ C') (H : C ⥤ ModuleCat.{w} E) (H' : C' ⥤ ModuleCat.{w'} E')
    (ψ : E →ₐ[k] E') (t : E) where
  /-- The restriction of sections. -/
  res (Y : C) : H.obj Y →+ H'.obj (S.obj Y)
  map_res {Y Z : C} (f : Y ⟶ Z) (y : H.obj Y) :
    (H'.map (S.map f)).hom (res Y y) = res Z ((H.map f).hom y)
  res_smul {Y : C} (Q : E) (y : H.obj Y) : res Y (Q • y) = ψ Q • res Y y
  exists_res {Y : C} (y : H'.obj (S.obj Y)) : ∃ (N : ℕ) (x : H.obj Y), res Y x = ψ t ^ N • y
  exists_pow_smul {Y : C} (y : H.obj Y) (hy : res Y y = 0) : ∃ N : ℕ, t ^ N • y = 0

namespace LocalizedSections

variable {S : C ⥤ C'} {H : C ⥤ ModuleCat.{w} E} {H' : C' ⥤ ModuleCat.{w'} E'} {ψ : E →ₐ[k] E'}
  {t : E} (r : LocalizedSections S H H' ψ t)

include r in
/-- Localisations of zero are zero. -/
theorem subsingleton (ht : IsUnit (ψ t)) {Y : C} (hY : Subsingleton (H.obj Y)) :
    Subsingleton (H'.obj (S.obj Y)) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨N, x, hx⟩ := r.exists_res y
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact ((ht.pow N).smul_eq_zero).1 hx.symm

variable [HasShift C' ℤ] {V : C} {e : H.obj V} {V' : C'} {e' : H'.obj V'}
  (h' : IsFreeGenerator H' e')

variable (e) in
/-- The map between the generators. -/
def hom : V' ⟶ S.obj V :=
  h'.lift (r.res V e)

theorem map_hom : (H'.map (r.hom e h')).hom e' = r.res V e :=
  h'.map_lift _

variable [HasShift C ℤ] (h : IsFreeGenerator H e) (ht : IsUnit (ψ t))
  (hE : ∀ Q : E', ∃ (N : ℕ) (P : E), ψ P = ψ t ^ N * Q)

omit [HasShift C' ℤ] in
include h ht hE in
/-- The restriction of a basis is a basis. -/
theorem bijective_smul_res : Function.Bijective fun Q : E' => Q • r.res V e := by
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.mk' (fun Q : E' => Q • r.res V e)
    fun P Q => add_smul P Q _)).2 fun Q (hQ : Q • r.res V e = 0) => ?_, fun y => ?_⟩
  · obtain ⟨N, P, hP⟩ := hE Q
    have h1 : r.res V (P • e) = 0 := by rw [r.res_smul, hP, mul_smul, hQ, smul_zero]
    obtain ⟨M, hM⟩ := r.exists_pow_smul _ h1
    have h2 : t ^ M * P = 0 := h.bijective.1 (by
      change (t ^ M * P) • e = (0 : E) • e
      rw [mul_smul, hM, zero_smul])
    have h3 := congrArg ψ h2
    rw [map_mul, map_pow, map_zero, hP, ← mul_assoc, ← pow_add] at h3
    exact ((ht.pow _).mul_right_eq_zero).1 h3
  · obtain ⟨N, x, hx⟩ := r.exists_res y
    obtain ⟨P, rfl⟩ := h.bijective.2 x
    obtain ⟨s, hs⟩ := (ht.pow N).exists_left_inv
    refine ⟨s * ψ P, ?_⟩
    change (s * ψ P) • r.res V e = y
    rw [mul_smul, ← r.res_smul, hx, ← mul_smul, hs, one_smul]

variable [Preadditive C'] [HasZeroObject C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C'] [H'.IsHomological] [S.CommShift ℤ]

include h ht hE in
theorem isIso_hom : IsIso (r.hom e h') := by
  refine h'.isIso_of_subsingleton _ h'.subsingleton (fun n hn => ?_) ?_
  · have : Subsingleton (H'.obj ((shiftFunctor C n ⋙ S).obj V)) :=
      r.subsingleton ht (h.subsingleton n hn)
    exact (H'.mapIso ((S.commShiftIso n).app V)).toLinearEquiv.symm.toEquiv.subsingleton
  · have h1 := r.bijective_smul_res h ht hE
    have h2 : (fun Q : E' => Q • r.res V e) =
        (H'.map (r.hom e h')).hom ∘ fun Q : E' => Q • e' := by
      funext Q
      rw [Function.comp_apply, map_smul, r.map_hom]
    rw [h2] at h1
    exact (Function.Bijective.of_comp_iff _ h'.bijective).1 h1

/-- **The restriction of a free generator** is the free generator. -/
def iso : V' ≅ S.obj V :=
  have := r.isIso_hom h' h ht hE
  asIso (r.hom e h')

variable [Preadditive C] [Linear k C] [Linear k C'] [H.Additive] [H'.Additive] [H.Linear k]
  [H'.Linear k]

theorem action_comp_iso (Q : E) : (h'.action (k := k) (ψ Q)).unop ≫ (r.iso h' h ht hE).hom =
    (r.iso h' h ht hE).hom ≫ S.map (h.action (k := k) Q).unop := by
  refine h'.hom_ext ?_
  have h1 : (H'.map (r.iso h' h ht hE).hom).hom e' = r.res V e := r.map_hom h'
  rw [H'.map_comp, H'.map_comp]
  change (H'.map (r.iso h' h ht hE).hom).hom ((H'.map _).hom e') =
    (H'.map (S.map _)).hom ((H'.map (r.iso h' h ht hE).hom).hom e')
  rw [h'.map_action, map_smul, h1, r.map_res, h.map_action, r.res_smul]

include r h' ht hE in
/-- **Maps from a free generator** are localised at the scalar. -/
theorem localizesAt : S.LocalizesAt (X := V) (h.action (k := k) t).unop := by
  have hN (N : ℕ) :
      ((h.action (k := k) t).unop ^ N : End V) = (h.action (k := k) (t ^ N)).unop := by
    rw [map_pow, MulOpposite.unop_pow]
  let i := r.iso h' h ht hE
  have hi : (H'.map i.hom).hom e' = r.res V e := r.map_hom h'
  refine ⟨?_, fun {Y} g => ?_, fun {Y} f hf => ?_⟩
  · have h1 : IsIso (h'.action (k := k) (ψ t)).unop :=
      (isUnit_iff_isIso _).1 (IsUnit.unop (ht.map (h'.action (k := k))))
    have h2 := r.action_comp_iso h' h ht hE t
    rw [← Iso.inv_comp_eq] at h2
    rw [← h2]
    infer_instance
  · obtain ⟨N, x, hx⟩ := r.exists_res ((H'.map g).hom (r.res V e))
    refine ⟨N, h.lift x, (cancel_epi i.hom).1 (h'.hom_ext ?_)⟩
    rw [hN, H'.map_comp, H'.map_comp, H'.map_comp]
    change (H'.map g).hom ((H'.map (S.map _)).hom ((H'.map i.hom).hom e')) =
      (H'.map (S.map _)).hom ((H'.map i.hom).hom e')
    rw [hi, r.map_res, r.map_res, h.map_action, r.res_smul, map_smul, h.map_lift, map_pow, hx]
  · have h1 : r.res Y ((H.map f).hom e) = 0 := by
      rw [← r.map_res, hf, Functor.map_zero]
      rfl
    obtain ⟨N, hN'⟩ := r.exists_pow_smul _ h1
    refine ⟨N, h.hom_ext ?_⟩
    rw [hN, H.map_comp, Functor.map_zero]
    change (H.map f).hom ((H.map _).hom e) = 0
    rw [h.map_action, map_smul, hN']

end LocalizedSections

end CategoryTheory

end
