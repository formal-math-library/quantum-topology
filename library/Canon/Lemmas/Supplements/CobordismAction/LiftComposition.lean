import Canon.Lemmas.Supplements.CobordismAction.LiftSpace

/-!
# Spaces of lifts depend functorially on the map lifted along

A commutative square from `p : E ⟶ D` to `p' : E' ⟶ D'` takes the lifts along `p` to lifts along
`p'`.  This is natural in the shapes of the lifts.

## Main definitions

* `Supplements.liftSpace.postcomp`: lifts composed with a commutative square.
* `Supplements.lifts.postcomp`: the same, as a natural transformation.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

variable {K : Type} [SmallCategory K] {E D E' D' : K ⥤ SSet.{u}} {p : E ⟶ D} {p' : E' ⟶ D'}
  (e : E ⟶ E') (d : D ⟶ D') (h : p ≫ d = e ≫ p')

section Space

variable {S A B S' A' B' : K ⥤ SSet.{u}}

/-- The data of a transformation, composed with a commutative square. -/
def liftData.postcomp (i : S ⟶ A) :
    hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D) ⟶
      hoPullback (coherentNat.postcomp S p') (coherentNat.precomp i D') :=
  hoPullback.map (coherentNat.postcomp S e) (coherentNat.postcomp A d) (coherentNat.postcomp S d)
    (by rw [← coherentNat.postcomp_comp, h, coherentNat.postcomp_comp])
    (coherentNat.precomp_postcomp i d).symm

/-- Taking the data commutes with composition. -/
@[reassoc]
theorem liftData_postcomp (i : S ⟶ A) : liftData p i ≫ liftData.postcomp e d h i =
    coherentNat.postcomp A e ≫ liftData p' i := by
  unfold liftData liftData.postcomp
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ (coherentNat.precomp_postcomp i e).symm ?_
  rw [← coherentNat.postcomp_comp, ← coherentNat.postcomp_comp, h]

section Lifts

variable (i : S ⟶ A) (r : A ⟶ B) {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
  (hz : (coherentNat.postcomp B e).app _ z = z')
include hz

/-- The data of a transformation that comes from `z`, composed with a commutative square, are those
of its composite. -/
theorem const_liftData_postcomp :
    SSet.const ((coherentNat.precomp r E ≫ liftData p i).app _ z) ≫ liftData.postcomp e d h i =
      𝟙 Δ[0] ≫ SSet.const ((coherentNat.precomp r E' ≫ liftData p' i).app _ z') := by
  rw [SSet.const_comp, Category.id_comp, ← hz, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply, Category.assoc, liftData_postcomp, ← Category.assoc,
    ← Category.assoc, coherentNat.precomp_postcomp]

/-- Lifts along `p`, composed with a commutative square to `p'`. -/
def liftSpace.postcomp : liftSpace p i r z ⟶ liftSpace p' i r z' :=
  hoPullback.map (coherentNat.postcomp A e) (𝟙 _) (liftData.postcomp e d h i)
    (liftData_postcomp e d h i) (const_liftData_postcomp e d h i r hz)

end Lifts

section Composite

variable {E'' D'' : K ⥤ SSet.{u}} {p'' : E'' ⟶ D''} (e' : E' ⟶ E'') (d' : D' ⟶ D'')
  (h' : p' ≫ d' = e' ≫ p'') (h'' : p ≫ d ≫ d' = (e ≫ e') ≫ p'') (i : S ⟶ A)

/-- Data compose with two commutative squares in two steps. -/
theorem liftData.postcomp_comp : liftData.postcomp (e ≫ e') (d ≫ d') h'' i =
    liftData.postcomp e d h i ≫ liftData.postcomp e' d' h' i := by
  unfold liftData.postcomp
  rw [hoPullback.map_comp]
  simp only [coherentNat.postcomp_comp]

/-- Lifts compose with two commutative squares in two steps. -/
theorem liftSpace.postcomp_comp (r : A ⟶ B) {z : (coherentNat B E) _⦋0⦌}
    {z' : (coherentNat B E') _⦋0⦌} {z'' : (coherentNat B E'') _⦋0⦌}
    (hz : (coherentNat.postcomp B e).app _ z = z')
    (hz' : (coherentNat.postcomp B e').app _ z' = z'')
    (hz'' : (coherentNat.postcomp B (e ≫ e')).app _ z = z'') :
    liftSpace.postcomp (e ≫ e') (d ≫ d') h'' i r hz'' =
      liftSpace.postcomp e d h i r hz ≫ liftSpace.postcomp e' d' h' i r hz' := by
  refine Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm
  unfold liftSpace.postcomp
  simp only [coherentNat.postcomp_comp, liftData.postcomp_comp e d h e' d' h', Category.comp_id]
  rfl

end Composite

variable {i : S ⟶ A} {i' : S' ⟶ A'} {r : A ⟶ B} {r' : A' ⟶ B'} (s : S' ⟶ S) (a : A' ⟶ A)
  (b : B' ⟶ B)

/-- Data restrict and compose in either order. -/
theorem liftData.restrict_postcomp (k : i' ≫ a = s ≫ i) :
    liftData.restrict p s a k ≫ liftData.postcomp e d h i' =
      liftData.postcomp e d h i ≫ liftData.restrict p' s a k := by
  unfold liftData.restrict liftData.postcomp
  rw [hoPullback.map_comp, hoPullback.map_comp]
  simp only [coherentNat.precomp_postcomp]

/-- Lifts restrict and compose in either order. -/
theorem liftSpace.restrict_postcomp (k : i' ≫ a = s ≫ i) (k' : r' ≫ b = a ≫ r)
    {z : (coherentNat B E) _⦋0⦌} {z₁ : (coherentNat B' E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
    {z₁' : (coherentNat B' E') _⦋0⦌} (hz : (coherentNat.precomp b E).app _ z = z₁)
    (hz' : (coherentNat.precomp b E').app _ z' = z₁')
    (he : (coherentNat.postcomp B e).app _ z = z')
    (he' : (coherentNat.postcomp B' e).app _ z₁ = z₁') :
    liftSpace.restrict p s a b k k' hz ≫ liftSpace.postcomp e d h i' r' he' =
      liftSpace.postcomp e d h i r he ≫ liftSpace.restrict p' s a b k k' hz' := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  congr 1
  exact liftData.restrict_postcomp e d h s a k

end Space

variable {J : Type v} [Category.{w} J] {S A B : J ⥤ K ⥤ SSet.{u}}

variable (B) in
/-- Composition of coherent transformations with a map of targets. -/
def transformationVertices.postcomp :
    transformationVertices E B ⟶ transformationVertices E' B where
  app j := (coherentNat.postcomp (B.obj j.unop) e).app _
  naturality j j' f := by
    change (coherentNat.precomp (B.map f.unop) E).app _ ≫ (coherentNat.postcomp _ e).app _ =
      (coherentNat.postcomp _ e).app _ ≫ (coherentNat.precomp (B.map f.unop) E').app _
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, coherentNat.precomp_postcomp]

/-- Lifts along `p`, composed with a commutative square to `p'`, naturally in the shapes. -/
def lifts.postcomp (i : S ⟶ A) (r : A ⟶ B) : lifts p i r ⟶
    CategoryOfElements.map (transformationVertices.postcomp e B) ⋙ lifts p' i r where
  app x := liftSpace.postcomp e d h (i.app x.1.unop) (r.app x.1.unop) rfl
  naturality _ _ f := liftSpace.restrict_postcomp e d h _ _ _ (i.naturality _).symm
    (r.naturality _).symm f.2
    ((CategoryOfElements.map (transformationVertices.postcomp e B)).map f).2 rfl rfl

end Supplements

end
