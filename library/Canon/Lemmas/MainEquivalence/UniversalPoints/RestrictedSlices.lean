import Canon.Lemmas.MainEquivalence.Truncation.RestrictedChart
import Canon.MainEquivalence.SliceChart

/-!
# Slices over a part of the base

Let `p : P → B` and `q : P → M` be morphisms of prestacks in groupoids. A class of points of `M`
that morphisms keep, and one of `B` that contains their images, give morphisms of the parts. Slices
whose base is in the part are slices of the parts.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.overPart`: the points of `P` over the part.
* `DerivedGeometry.ClassicalPrestack.overPartToBase`, `overPartToWhole`: the two morphisms.
* `DerivedGeometry.ClassicalPrestack.overPartSection`: a section over the part.
* `DerivedGeometry.ClassicalPrestack.restrictPointsIso`: isomorphisms of morphisms to a part.
* `DerivedGeometry.ClassicalPrestack.SliceChart.restrict`: slices of the parts.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {B P M : ClassicalPrestack k}
  (p : P.toBasedCategory ⥤ᵇ B.toBasedCategory) (q : P.toBasedCategory ⥤ᵇ M.toBasedCategory)
  {V : ObjectProperty M.obj} (hV : ∀ {a b : M.obj}, (a ⟶ b) → V a → V b)
  {W : ObjectProperty B.obj} (hW : ∀ {a b : B.obj}, (a ⟶ b) → W a → W b)

/-- The points over a part of the base. -/
def overPart : ClassicalPrestack k :=
  restrictPoints P (fun y => V (q.obj y)) fun f => hV (q.map f)

/-- The morphism to the part of the base. -/
def overPartToBase :
    (overPart q hV).toBasedCategory ⥤ᵇ (restrictPoints M V hV).toBasedCategory :=
  restrictPointsLift ((restrictPointsι P (fun y => V (q.obj y)) fun f => hV (q.map f)).comp q)
    fun y => y.property

variable {p q} in
/-- The morphism to a part that contains the images. -/
def overPartToWhole (h : ∀ y, V (q.obj y) → W (p.obj y)) :
    (overPart q hV).toBasedCategory ⥤ᵇ (restrictPoints B W hW).toBasedCategory :=
  restrictPointsLift ((restrictPointsι P (fun y => V (q.obj y)) fun f => hV (q.map f)).comp p)
    fun y => h y.obj y.property

/-- Isomorphisms of morphisms to a part of the points. -/
def restrictPointsIso {A : ClassicalPrestack k}
    {F G : A.toBasedCategory ⥤ᵇ (restrictPoints M V hV).toBasedCategory}
    (α : F.comp (restrictPointsι M V hV) ≅ G.comp (restrictPointsι M V hV)) : F ≅ G :=
  let e := (BasedNatTrans.forgetful _ _).mapIso α
  BasedNatIso.mkNatIso (NatIso.ofComponents (fun a => V.isoMk (e.app a)) fun f =>
    V.hom_ext (e.hom.naturality f)) fun a =>
      have := α.hom.isHomLift' a
      IsHomLift.of_fac' (V.ι ⋙ M.p) _ _ (F.w_obj a) (G.w_obj a)
        (IsHomLift.fac' M.p (𝟙 (A.p.obj a)) (α.hom.toNatTrans.app a))

variable {q} in
/-- A section over a part of the base. -/
def overPartSection {z : M.toBasedCategory ⥤ᵇ P.toBasedCategory}
    (β : z.comp q ≅ BasedFunctor.id M.toBasedCategory) :
    (restrictPoints M V hV).toBasedCategory ⥤ᵇ (overPart q hV).toBasedCategory :=
  restrictPointsLift (hP := fun f => hV (q.map f)) ((restrictPointsι M V hV).comp z) fun x =>
    hV (β.inv.toNatTrans.app x.obj) x.property

variable {q} in
/-- It is a section. -/
def overPartSectionIso {z : M.toBasedCategory ⥤ᵇ P.toBasedCategory}
    (β : z.comp q ≅ BasedFunctor.id M.toBasedCategory) :
    (overPartSection hV β).comp (overPartToBase q hV) ≅
      BasedFunctor.id (restrictPoints M V hV).toBasedCategory :=
  restrictPointsIso hV (BasedNatIso.mkNatIso (NatIso.ofComponents
    (fun a => ((BasedNatTrans.forgetful _ _).mapIso β).app a.obj)
      fun f => β.hom.toNatTrans.naturality f.hom) fun a => β.hom.isHomLift' a.obj)

variable {p q} {U : ObjectProperty B.obj}

/-- Universal points over the points of a part. -/
def isInitialOverPart {a : (restrictPoints M V hV).obj} {y : (overPart q hV).obj}
    (f : a ⟶ (overPartToBase q hV).obj y)
    (hf : Limits.IsInitial (StructuredArrow.mk f.hom : StructuredArrow a.obj q.toFunctor)) :
    Limits.IsInitial
      (StructuredArrow.mk f : StructuredArrow a (overPartToBase q hV).toFunctor) := by
  let i (b : StructuredArrow a (overPartToBase q hV).toFunctor) :
    StructuredArrow a.obj q.toFunctor := .mk b.hom.hom
  refine .ofUniqueHom (fun b => StructuredArrow.homMk (ObjectProperty.homMk (hf.to (i b)).right)
    (V.hom_ext (StructuredArrow.w (hf.to (i b))))) fun b g =>
      StructuredArrow.ext _ _ (ObjectProperty.hom_ext _ ?_)
  let g' : StructuredArrow.mk f.hom ⟶ i b :=
    StructuredArrow.homMk g.right.hom (congrArg (·.hom) (StructuredArrow.w g))
  exact congrArg (fun m => m.right) (hf.hom_ext g' (hf.to (i b)))

/-- A slice whose base is in the part. -/
def SliceChart.restrict (S : SliceChart p q U) (h : ∀ y, V (q.obj y) → W (p.obj y))
    (hS : V S.base) :
    SliceChart (overPartToWhole hV hW h) (overPartToBase q hV) fun b => U b.obj where
  base := ⟨S.base, hS⟩
  chart := S.chart.restrict (hV := fun f => hV (q.map f)) (hV S.hom hS)
  hom := V.homMk S.hom
  isInitial := isInitialOverPart hV _ S.isInitial
  equiv := S.equiv
  coordinates_hom := S.coordinates_hom
  isDomain := S.isDomain
  system := S.system
  hasInfinitesimalLifting _ _ π hπ hπ' f := by
    obtain ⟨g, hg⟩ := S.hasInfinitesimalLifting π.hom hπ hπ' f.hom
    exact ⟨W.homMk g, W.hom_ext hg⟩
  iff_map_eq_top f := S.iff_map_eq_top f.hom

end DerivedGeometry.ClassicalPrestack

end
