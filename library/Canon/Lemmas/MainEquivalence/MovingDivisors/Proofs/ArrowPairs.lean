import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.AtlasCrystals

/-!
# Families of pairs from natural arrows

Let `b₀` be a point of a prestack in groupoids `B` over an affine scheme `S`, and `Y` a prestack
over `B`. A family of points of `Y` with natural arrows from `b₀` to their images in `B` is a family
of pairs of a point of `Y` and a point of `S` whose images agree.

## Main definitions

* `MainEquivalence.toFiberProduct`: families of pairs.
* `MainEquivalence.pairsOfArrows`: families of pairs from natural arrows.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

section Pairs

variable {k : Type u} [CommRing k] {Q Y V B : ClassicalPrestack k}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {b : V.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- A vertical map of points of a prestack in groupoids is an isomorphism. -/
theorem isIso_of_isHomLift_id {R : CommAlgCat.{u} k} {x y : B.obj} {m : x ⟶ y}
    (h : B.p.IsHomLift (𝟙 R) m) : IsIso m :=
  have := B.isStronglyCocartesian_of_isHomLift (𝟙 R) m
  Functor.IsStronglyCocartesian.isIso_of_base_isIso B.p (𝟙 R) m

/-- The inverse of a vertical map of points is vertical. -/
theorem isHomLift_inv {R R' : CommAlgCat.{u} k} (e : R' = R) {x y : B.obj} {m : x ⟶ y} [IsIso m]
    (h : B.p.IsHomLift (𝟙 R) m) : B.p.IsHomLift (𝟙 R') (inv m) := by
  subst e
  have : B.p.IsHomLift (𝟙 R') (asIso m).hom := h
  exact IsHomLift.lift_id_inv B.p R' (asIso m)

/-- The inverses of a natural family of isomorphisms are natural. -/
theorem comp_inv_of_comp_eq {C : Type*} [Category* C] {x y z w : C} {f : x ⟶ y} {g : z ⟶ w}
    {p : x ⟶ z} {q : y ⟶ w} (hp : IsIso p) (hq : IsIso q) (h : f ≫ q = p ≫ g) :
    g ≫ (asIso q).symm.hom = (asIso p).symm.hom ≫ f := by
  rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.comp_inv_eq, Category.assoc, h,
    IsIso.inv_hom_id_assoc]

/-- Two families of points with maps between their images are a family of pairs. -/
def toFiberProduct (F : Q.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (G : Q.toBasedCategory ⥤ᵇ V.toBasedCategory) (α : G.comp b ⟶ F.comp τ) :
    Q.toBasedCategory ⥤ᵇ (fiberProduct τ b).toBasedCategory :=
  have hα (q : Q.obj) : IsIso (α.app q) := isIso_of_isHomLift_id (α.isHomLift' q)
  { obj q :=
      { fst := F.obj q
        snd := G.obj q
        iso := (@asIso _ _ _ _ (α.app q) (hα q)).symm
        isHomLift := @isHomLift_inv _ _ _ _ _ (F.w_obj q) _ _ _ (hα q) (α.isHomLift' q) }
    map {q q'} m := ⟨F.map m, G.map m, comp_inv_of_comp_eq (hα q) (hα q') (α.naturality m)⟩
    map_id _ := FiberProductPoint.Hom.ext (F.map_id _) (G.map_id _)
    map_comp _ _ := FiberProductPoint.Hom.ext (F.map_comp _ _) (G.map_comp _ _)
    w := F.w }

end Pairs

section Arrows

variable {k : Type u} [Field k] {Q Y B : ClassicalPrestack k}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {b₀ : B.obj}
  (Θ : Q.toBasedCategory ⥤ᵇ Y.toBasedCategory) {β : ∀ q : Q.obj, b₀ ⟶ τ.obj (Θ.obj q)}
  (hβ : ∀ {q q' : Q.obj} (m : q ⟶ q'), β q ≫ τ.map (Θ.map m) = β q')

/-- Points with arrows from `b₀` to their images, as points under `b₀`. -/
def toSliceOfArrows : Q.toBasedCategory ⥤ᵇ (sliceBase b₀).toBasedCategory where
  obj q := ⟨τ.obj (Θ.obj q), β q⟩
  map m := ⟨τ.map (Θ.map m), hβ m⟩
  map_id q := CategoryOfElements.ext _ _ _ ((congrArg τ.map (Θ.map_id q)).trans (τ.map_id _))
  map_comp m n := CategoryOfElements.ext _ _ _
    ((congrArg τ.map (Θ.map_comp m n)).trans (τ.map_comp _ _))
  w := (Θ.comp τ).w

/-- **Points with natural arrows** from a point `b₀` to their images are pairs of points whose
images agree. -/
def pairsOfArrows : Q.toBasedCategory ⥤ᵇ (fiberProduct τ (pointsTo b₀)).toBasedCategory :=
  toFiberProduct Θ ((toSliceOfArrows Θ hβ).comp (sliceToPoints b₀))
    { app q := (sliceToPointsProj b₀).app ((toSliceOfArrows Θ hβ).obj q)
      naturality _ _ m := (sliceToPointsProj b₀).naturality ((toSliceOfArrows Θ hβ).map m)
      isHomLift' q := by
        have h := (sliceToPointsProj b₀).isHomLift' ((toSliceOfArrows Θ hβ).obj q)
        have e : (sliceBase b₀).p.obj ((toSliceOfArrows Θ hβ).obj q) = Q.p.obj q :=
          (toSliceOfArrows Θ hβ).w_obj q
        exact e ▸ h }

end Arrows

end MainEquivalence

end
