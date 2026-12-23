import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack

/-!
# Restrictions of induced bundles

A map out of the restriction of a bundle gives a map out of the restriction of the bundle that is
induced along a homomorphism of groups.

## Main definition and results

* `MainEquivalence.inducedRestriction`: the map of induced bundles.
* `MainEquivalence.restrict_inducedRestriction`: it is natural.
* `MainEquivalence.restrict_compOver_lift`: an isomorphism of a restriction with an inverse
  image is natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {B : Scheme.{u}} {P G : Over B} [GrpObj P] [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y Y' Y₀ V V' : Over B}
  {E : SchemeTorsor P Y} {v : V ⟶ Y} {q : V ⟶ Y₀} {F : SchemeTorsor P Y₀}

/-- A map of bundles out of the restriction of a bundle gives one of the induced bundles. -/
def inducedRestriction (m : MapOver q (E.pullback v) F) :
    MapOver q ((inducedAlong j E).pullback v) (inducedAlong j F) :=
  ((inducedMapOver j (.ofPullback E v)).lift (.ofPullback _ v) (𝟙 _) (Category.id_comp _)).compOver
    (inducedMapOver j m) (Category.id_comp _)

/-- **The map of induced bundles is natural.** -/
theorem restrict_inducedRestriction (m : MapOver q (E.pullback v) F) {E' : SchemeTorsor P Y'}
    {f : Y' ⟶ Y} (e : MapOver f E' E) {v' : V' ⟶ Y'} (g : V' ⟶ V) (w : g ≫ v = v' ≫ f)
    {q' : V' ⟶ Y₀} (hq : g ≫ q = q') {m' : MapOver q' (E'.pullback v') F}
    (h : (e.restrict g w).hom ≫ m.hom = m'.hom) :
    ((inducedMapOver j e).restrict g w).hom ≫ (inducedRestriction j m).hom =
      (inducedRestriction j m').hom := by
  let A := inducedMapOver j (.ofPullback E v)
  let A' := inducedMapOver j (.ofPullback E' v')
  let l := A.lift (.ofPullback _ v) (𝟙 _) (Category.id_comp _)
  let l' := A'.lift (.ofPullback _ v') (𝟙 _) (Category.id_comp _)
  have hl : l.hom ≫ A.hom = (inducedAlong j E).pullbackFst v := MapOver.lift_hom_fst ..
  have hl' : l'.hom ≫ A'.hom = (inducedAlong j E').pullbackFst v' := MapOver.lift_hom_fst ..
  have hR : (inducedMapOver j (e.restrict g w)).hom ≫ A.hom =
      A'.hom ≫ (inducedMapOver j e).hom := by
    have h₁ := inducedMapOver_compOver (π := j) (e.restrict g w) (.ofPullback E v) w
    have h₂ := inducedMapOver_compOver (π := j) (.ofPullback E' v') e (rfl : v' ≫ f = _)
    have h₃ : (e.restrict g w).compOver (.ofPullback E v) w =
        (MapOver.ofPullback E' v').compOver e rfl := MapOver.ext (MapOver.restrict_hom_fst _ _ w)
    exact congrArg MapOver.hom (h₁.symm.trans ((congrArg _ h₃).trans h₂))
  have hm : (inducedMapOver j (e.restrict g w)).hom ≫ (inducedMapOver j m).hom =
      (inducedMapOver j m').hom := by
    have h₁ := inducedMapOver_compOver (π := j) (e.restrict g w) m hq
    have h₃ : (e.restrict g w).compOver m hq = m' := MapOver.ext h
    exact congrArg MapOver.hom (h₁.symm.trans (congrArg _ h₃))
  have key : ((inducedMapOver j e).restrict g w).hom ≫ l.hom =
      l'.hom ≫ (inducedMapOver j (e.restrict g w)).hom := by
    refine congrArg MapOver.hom (MapOver.hom_ext_of_comp A
      (m := ((inducedMapOver j e).restrict g w).compOver l (Category.comp_id g))
      (m' := l'.compOver (inducedMapOver j (e.restrict g w)) (Category.id_comp g)) ?_)
    show (_ ≫ l.hom) ≫ A.hom = (l'.hom ≫ _) ≫ A.hom
    rw [Category.assoc, hl, MapOver.restrict_hom_fst, Category.assoc, hR, reassoc_of% hl']
  show _ ≫ l.hom ≫ _ = l'.hom ≫ _
  rw [reassoc_of% key, hm]

/-- The map of induced bundles is natural, as an equation of maps of bundles. -/
theorem restrict_compOver_inducedRestriction {m : MapOver q (E.pullback v) F}
    {E' : SchemeTorsor P Y'} {f : Y' ⟶ Y} {e : MapOver f E' E} {v' : V' ⟶ Y'} {g : V' ⟶ V}
    {w : g ≫ v = v' ≫ f} {q' : V' ⟶ Y₀} {hq : g ≫ q = q'} {m' : MapOver q' (E'.pullback v') F}
    (h : (e.restrict g w).compOver m hq = m') :
    ((inducedMapOver j e).restrict g w).compOver (inducedRestriction j m) hq =
      inducedRestriction j m' :=
  MapOver.ext (restrict_inducedRestriction j m e g w hq (congrArg MapOver.hom h))

/-- **An isomorphism between the restriction of one bundle and an inverse image of another** is
natural as a map from the restriction to the other bundle. -/
theorem restrict_compOver_lift {a : MapOver v (F.pullback q) E} {E' : SchemeTorsor P Y'}
    {f : Y' ⟶ Y} {e : MapOver f E' E} {v' : V' ⟶ Y'} {g : V' ⟶ V} (w : g ≫ v = v' ≫ f)
    {q' : V' ⟶ Y₀} (hq : g ≫ q = q') {a' : MapOver v' (F.pullback q') E'}
    {o : MapOver g (F.pullback q') (F.pullback q)} (ho : o.hom ≫ F.pullbackFst q = F.pullbackFst q')
    (h : a'.hom ≫ e.hom = o.hom ≫ a.hom) :
    (e.restrict g w).compOver ((a.lift (.ofPullback E v) (𝟙 V) (Category.id_comp v)).compOver
        (.ofPullback F q) (Category.id_comp q)) hq =
      (a'.lift (.ofPullback E' v') (𝟙 V') (Category.id_comp v')).compOver
        (.ofPullback F q') (Category.id_comp q') := by
  let b := a.lift (.ofPullback E v) (𝟙 V) (Category.id_comp v)
  let b' := a'.lift (.ofPullback E' v') (𝟙 V') (Category.id_comp v')
  have hb : b.hom ≫ a.hom = E.pullbackFst v := MapOver.lift_hom_fst ..
  have hb' : b'.hom ≫ a'.hom = E'.pullbackFst v' := MapOver.lift_hom_fst ..
  have key : (e.restrict g w).hom ≫ b.hom = b'.hom ≫ o.hom := by
    refine congrArg MapOver.hom (MapOver.hom_ext_of_comp a
      (m := (e.restrict g w).compOver b (Category.comp_id g))
      (m' := b'.compOver o (Category.id_comp g)) ?_)
    show (_ ≫ b.hom) ≫ a.hom = (b'.hom ≫ _) ≫ a.hom
    rw [Category.assoc, hb, MapOver.restrict_hom_fst, Category.assoc, ← h, reassoc_of% hb']
  refine MapOver.ext ?_
  show _ ≫ b.hom ≫ F.pullbackFst q = b'.hom ≫ F.pullbackFst q'
  rw [reassoc_of% key, ho]

end MainEquivalence

end
