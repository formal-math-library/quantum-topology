import Canon.Lemmas.SatakeTheory.DisjointAction.RestrictedPoints

/-!
# Restricted points after a change of base

Points over operations lie over a base `B`, and a map `t : D ⟶ B` changes it.  A condition on the
points over the operations of a first category can be asked of them or of their changes.  Both give
the same spaces, hence families on correspondences that are coCartesian together.

## Main results

* `SatakeTheory.DisjointAction.isCoCartesianFibration_proj_of_iso`: families over isomorphic spaces.
* `SatakeTheory.DisjointAction.exists_isPullback_restrictedPoints`: restriction and change of base.
* `SatakeTheory.DisjointAction.isCoCartesianFibration_proj_restrictedPoints`
-/

universe w u

open CategoryTheory Limits Simplicial MonoidalCategory SSet InfinityCat

noncomputable section

namespace SatakeTheory.DisjointAction

section Family

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w})

/-- Pulling a family back along a map of spaces and then along a section of it changes nothing. -/
theorem pullback_pullback {g : W' ⟶ W} {g' : W ⟶ W'} (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
    (hω' : g' ≫ ω' = ω) (hβ' : g' ≫ β' = β) (h : g' ≫ g = 𝟙 W) :
    correspondenceFamily.pullback p g hω hβ ≫ correspondenceFamily.pullback p g' hω' hβ' =
      𝟙 (correspondenceFamily ω β p) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.ext ω β p rfl ?_
  have hx : partPoints.map g' hω' x.1 ≫ partPoints.map g hω x.1 = 𝟙 (partPoints ω x.1) :=
    pullback.hom_ext
      (by simp only [partPoints.map, Category.assoc, pullback.lift_fst, Category.id_comp])
      (by simp only [partPoints.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, h,
        Category.comp_id, Category.id_comp])
  refine Eq.trans ?_ (Category.id_comp _).symm
  change partPoints.map g' hω' x.1 ≫ partPoints.map g hω x.1 ≫ x.2.1 = x.2.1
  rw [← Category.assoc, hx, Category.id_comp]

/-- **Families on correspondences over isomorphic spaces are coCartesian together.** -/
theorem isCoCartesianFibration_proj_of_iso (e : W' ≅ W) (hω : e.hom ≫ ω = ω')
    (hβ : e.hom ≫ β = β') (h : IsCoCartesianFibration (correspondenceFamily.proj ω β p)) :
    IsCoCartesianFibration (correspondenceFamily.proj ω' β' p) := by
  have hω' : e.inv ≫ ω' = ω := by rw [← hω, e.inv_hom_id_assoc]
  have hβ' : e.inv ≫ β' = β := by rw [← hβ, e.inv_hom_id_assoc]
  have : IsIso (correspondenceFamily.pullback p e.inv hω' hβ') :=
    ⟨correspondenceFamily.pullback p e.hom hω hβ, pullback_pullback p _ _ _ _ e.hom_inv_id,
      pullback_pullback p _ _ _ _ e.inv_hom_id⟩
  exact h.of_isPullback (IsPullback.of_horiz_isIso ⟨(correspondenceFamily.pullback_proj p e.inv
    hω' hβ').trans (Category.comp_id _).symm⟩)

end Family

variable {O K : Type (u + 1)} [Category.{0} O] [Category.{0} K] {π : O ⥤ FinPtd.{u + 1}}
  {π' : K ⥤ FinPtd.{u + 1}} (F : Operation π' ⥤ Operation π) {B D E W : SSet.{u + 1}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (t : D ⟶ B)

/-- The points over the operations of the first category, after and before the change of base. -/
def beforeChange : pullback (nerveMap F) (pullback.fst β t ≫ ω) ⟶ pullback (nerveMap F) ω :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst β t)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

variable {P : Set ((pullback (nerveMap F) ω : SSet.{u + 1}) _⦋0⦌)}
  {P' : Set ((pullback (nerveMap F) (pullback.fst β t ≫ ω) : SSet.{u + 1}) _⦋0⦌)}
  (hP : ∀ v, v ∈ P' ↔ (beforeChange F ω β t).app _ v ∈ P)

include hP in
/-- **Restriction commutes with a change of base**: when a condition is that on the point before
the change, the restricted points after the change are a base change of those before it. -/
theorem exists_isPullback_restrictedPoints :
    ∃ r : restrictedPoints F (pullback.fst β t ≫ ω) P' ⟶ restrictedPoints F ω P,
      r ≫ restrictedPoints.toOperation F ω P = restrictedPoints.toOperation F _ P' ∧
        IsPullback r (restrictedPoints.toWhole F _ P' ≫ pullback.snd β t)
          (restrictedPoints.toWhole F ω P ≫ β) t := by
  have hr : Subcomplex.range ((InfinityCat.fullSubcomplex _ P').ι ≫ beforeChange F ω β t) ≤
      InfinityCat.fullSubcomplex _ P :=
    range_le_fullSubcomplex _ fun v => (hP _).1 ((vertex_mem_fullSubcomplex_iff _).1 v.2)
  have h₁ : IsPullback (Subcomplex.lift _ hr) (InfinityCat.fullSubcomplex _ P').ι
      (InfinityCat.fullSubcomplex _ P).ι (beforeChange F ω β t) := by
    refine IsPullback.mk' (Subcomplex.lift_ι _ _)
      (fun T a b _ h => (cancel_mono (InfinityCat.fullSubcomplex _ P').ι).1 h) fun T a b w => ?_
    have hb : Subcomplex.range b ≤ InfinityCat.fullSubcomplex _ P' :=
      range_le_fullSubcomplex _ fun v => (hP _).2 (by
        rw [← NatTrans.comp_app_apply, ← w]
        exact (vertex_mem_fullSubcomplex_iff _).1 (a.app _ v).2)
    refine ⟨Subcomplex.lift b hb, (cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 ?_,
      Subcomplex.lift_ι _ _⟩
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, w]
  have h₂ : IsPullback (beforeChange F ω β t) (pullback.snd _ _) (pullback.snd _ _)
      (pullback.fst β t) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback (nerveMap F) ω)
    rw [beforeChange, pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  refine ⟨Subcomplex.lift _ hr, ?_, (h₁.paste_vert h₂).paste_vert (IsPullback.of_hasPullback β t)⟩
  rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc]
  exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)

include hP in
/-- **Families on restricted points after a change of base** are coCartesian when those on the
change of base of the restricted points are. -/
theorem isCoCartesianFibration_proj_restrictedPoints (p : E ⟶ D ⊗ NFin.{u + 1})
    (h : IsCoCartesianFibration (correspondenceFamily.proj
      (pullback.fst (restrictedPoints.toWhole F ω P ≫ β) t ≫ restrictedPoints.toOperation F ω P)
      (pullback.snd (restrictedPoints.toWhole F ω P ≫ β) t) p)) :
    IsCoCartesianFibration (correspondenceFamily.proj
      (restrictedPoints.toOperation F (pullback.fst β t ≫ ω) P')
      (restrictedPoints.toWhole F _ P' ≫ pullback.snd β t) p) := by
  obtain ⟨r, hr, sq⟩ := exists_isPullback_restrictedPoints F ω β t hP
  exact isCoCartesianFibration_proj_of_iso p sq.isoPullback
    (by rw [sq.isoPullback_hom_fst_assoc, hr]) sq.isoPullback_hom_snd h

end SatakeTheory.DisjointAction

end
