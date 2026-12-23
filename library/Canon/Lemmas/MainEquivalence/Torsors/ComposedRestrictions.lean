import Canon.Lemmas.MainEquivalence.Torsors.InducedRestriction

/-!
# Composites of maps of induced bundles

Maps out of the restrictions of bundles compose, and so do the maps of the bundles that are induced
along a homomorphism of groups.

## Main result

* `MainEquivalence.lift_inducedRestriction`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {B : Scheme.{u}} {P G : Over B} [GrpObj P] [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y Y₀ Y₁ V V₀ : Over B}
  {E : SchemeTorsor P Y} {v : V ⟶ Y} {q : V ⟶ Y₀} {F : SchemeTorsor P Y₀} {v₀ : V₀ ⟶ Y₀}
  {q₀ : V₀ ⟶ Y₁} {F₁ : SchemeTorsor P Y₁}

/-- **Maps of induced bundles compose** as the maps of bundles do. -/
theorem lift_inducedRestriction (m : MapOver q (E.pullback v) F)
    (m₀ : MapOver q₀ (F.pullback v₀) F₁) {g : V ⟶ V₀} (w : g ≫ v₀ = q) {q₁ : V ⟶ Y₁}
    (hq : g ≫ q₀ = q₁) {m₁ : MapOver q₁ (E.pullback v) F₁}
    (h : ((MapOver.ofPullback F v₀).lift m g w).hom ≫ m₀.hom = m₁.hom) :
    ((MapOver.ofPullback (inducedAlong j F) v₀).lift (inducedRestriction j m) g w).hom ≫
        (inducedRestriction j m₀).hom = (inducedRestriction j m₁).hom := by
  let A := inducedMapOver j (.ofPullback E v)
  let A₀ := inducedMapOver j (.ofPullback F v₀)
  let l := A.lift (.ofPullback _ v) (𝟙 _) (Category.id_comp _)
  let l₀ := A₀.lift (.ofPullback _ v₀) (𝟙 _) (Category.id_comp _)
  have hl₀ : l₀.hom ≫ A₀.hom = (inducedAlong j F).pullbackFst v₀ := MapOver.lift_hom_fst ..
  let M := (MapOver.ofPullback F v₀).lift m g w
  let N := (MapOver.ofPullback (inducedAlong j F) v₀).lift (inducedRestriction j m) g w
  have hN : N.hom ≫ (inducedAlong j F).pullbackFst v₀ = l.hom ≫ (inducedMapOver j m).hom :=
    MapOver.lift_hom_fst ..
  have hM : (inducedMapOver j M).hom ≫ A₀.hom = (inducedMapOver j m).hom := by
    have h₁ := inducedMapOver_compOver (π := j) M (.ofPullback F v₀) w
    have h₃ : M.compOver (.ofPullback F v₀) w = m := MapOver.ext (MapOver.lift_hom_fst ..)
    exact congrArg MapOver.hom (h₁.symm.trans (congrArg _ h₃))
  have hm : (inducedMapOver j M).hom ≫ (inducedMapOver j m₀).hom = (inducedMapOver j m₁).hom := by
    have h₁ := inducedMapOver_compOver (π := j) M m₀ hq
    have h₃ : M.compOver m₀ hq = m₁ := MapOver.ext h
    exact congrArg MapOver.hom (h₁.symm.trans (congrArg _ h₃))
  have key : N.hom ≫ l₀.hom = l.hom ≫ (inducedMapOver j M).hom := by
    refine congrArg MapOver.hom (MapOver.hom_ext_of_comp A₀
      (m := N.compOver l₀ (Category.comp_id g))
      (m' := l.compOver (inducedMapOver j M) (Category.id_comp g)) ?_)
    show (_ ≫ l₀.hom) ≫ A₀.hom = (l.hom ≫ _) ≫ A₀.hom
    rw [Category.assoc, hl₀, hN, Category.assoc, hM]
  show _ ≫ l₀.hom ≫ _ = l.hom ≫ _
  rw [reassoc_of% key, hm]

end MainEquivalence

end
