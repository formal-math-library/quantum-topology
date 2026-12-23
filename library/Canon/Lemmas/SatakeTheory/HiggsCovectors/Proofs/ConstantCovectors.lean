import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeParameters
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# Covectors of framed half-twisted crystals

A functor takes half-twisted crystals on a stack to crystals with a further point of a smooth
scheme.  If its value at a crystal has frames over this crystal, near all points of the scheme, then
the covectors of the value do not involve the point of the scheme.

## Main definitions and results

* `SatakeTheory.MainEquivalence.evalLabel`, `SatakeTheory.MainEquivalence.constLabel`: points with one
  label are points of the scheme.
* `SatakeTheory.MainEquivalence.hasConstantCovectors_of_frames`
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.Transforms
open AlgebraicGeometry (Spec Scheme IsSeparated algSpec)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

section Labels

variable (C : Over (Spec (.of k))) (ι : Type u)

/-- The point with a given label, as a map of functors of points. -/
def labelMap (i : ι) : (algSpec (.of k)).rightOp ⋙ markedPoints C ι ⟶
    (Scheme.schemePoints (.of k)).obj C where
  app _ := ↾fun x => x i

/-- Tuples of equal points, as a map of functors of points. -/
def constMap : (Scheme.schemePoints (.of k)).obj C ⟶
    (algSpec (.of k)).rightOp ⋙ markedPoints C ι where
  app _ := ↾fun x _ => x

/-- The point with a given label. -/
def evalLabel (i : ι) :
    (pointsStack C ι).toBasedCategory ⥤ᵇ (schemePoints C).toBasedCategory :=
  ofFunctorMap (labelMap C ι i)

/-- Tuples of equal points. -/
def constLabel : (schemePoints C).toBasedCategory ⥤ᵇ (pointsStack C ι).toBasedCategory :=
  ofFunctorMap (constMap C ι)

variable {C ι}

/-- **Points with one label** are points of the scheme. -/
theorem isProduct_comp_evalLabel [Subsingleton ι] (i : ι) {E X : ClassicalPrestack k}
    {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (pointsStack C ι).toBasedCategory} (h : IsProduct s t) :
    IsProduct s (t.comp (evalLabel C ι i)) := by
  have h₁ : labelMap C ι i ≫ constMap C ι = 𝟙 _ := by
    ext R x
    funext j
    exact congrArg x (Subsingleton.elim i j)
  let e : (pointsStack C ι).points ≅ (schemePoints C).points :=
    { hom := pointsMap (evalLabel C ι i)
      inv := pointsMap (constLabel C ι)
      hom_inv_id := congrArg (fun α => pointsMap (ofFunctorMap α)) h₁
      inv_hom_id := rfl }
  exact IsPullback.of_iso h (Iso.refl _) (Iso.refl _) e (Iso.refl _) (Category.id_comp _).symm
    (Category.id_comp _).symm (Category.comp_id _) (Category.comp_id _)

end Labels

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

open CoarseFunctor.Joint in
/-- Characteristic covectors in the monoidal category of crystals. -/
theorem isCharacteristic_ofStable_iff {Y : ClassicalPrestack k}
    {F : StableHomotopy (Prestack.isStableCategory_qcoh Y.deRham)} {K : Type u} [CommRing K]
    [IsNoetherianRing K] [Algebra k K] (α : K →ₐ[k] End F) {x : Y.obj} [IsDomain (Y.p.obj x)]
    (χ : K →ₐ[k] Y.p.obj x) (ξ : Covector x) :
    Crystals.IsCharacteristic (mapAction (Crystals.ofStable Y) α) χ ξ ↔
      Joint.IsCharacteristic α χ ξ :=
  (Joint.isCharacteristic_congr (α := α)
    (β := mapAction (Crystals.toStable Y) (mapAction (Crystals.ofStable Y) α))
    ((Crystals.ofStable Y).asEquivalence.unitIso.app F) fun a =>
      (Crystals.ofStable Y).asEquivalence.unitIso.hom.naturality (α a)).symm

variable {W : ClassicalPrestack k} {L : StackLine W} {C : Over (Spec (.of k))}
  [AlgebraicGeometry.Smooth C.hom] [IsSeparated C.hom] {ι : Type u} [Subsingleton ι] (i : ι)
  {N : HoHalfTwisted L} {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]
  {α : K →ₐ[k] End ((onGerbe L).obj N)}
  {V : HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack C ι)}

/-- **(EIG)**: a functor whose value at a crystal has frames over this crystal has constant
covectors. -/
theorem hasConstantCovectors_of_frames (hG : (squareRootGerbe L).HasFibreProducts)
    (hc : ∀ ⦃y : (squareRootGerbe L).obj⦄ (hy : IsField ((squareRootGerbe L).p.obj y)),
      (letI := hy.toField; IsAlgClosed ((squareRootGerbe L).p.obj y)) → Crystals.HasChartAt y)
    (h : ∀ β : K →ₐ[k] End ((onGerbeProd L (pointsStack C ι)).obj (V.obj N)),
      (∀ a, ∃ f : N ⟶ N, (onGerbe L).map f = α a ∧
        (onGerbeProd L (pointsStack C ι)).map (V.map f) = β a) →
        HasOpenFrames (fiberProductFst (squareRootGerbe L).toFinal (pointsStack C ι).toFinal)
          ((fiberProductSnd (squareRootGerbe L).toFinal (pointsStack C ι).toFinal).comp
            (evalLabel C ι i)) (mapAction (Crystals.ofStable _) α)
              (mapAction (Crystals.ofStable _) β)) :
    HasConstantCovectors α V := by
  intro β hβ x ζ ⟨hx, hcl, χ, hζ⟩
  let G := squareRootGerbe L
  let T := pointsStack C ι
  let q := fiberProductFst G.toFinal T.toFinal
  have hx' : IsField (G.p.obj x.fst) := hx
  have : IsDomain ((G.prod T).p.obj x) := hx.isDomain
  have : IsDomain (G.p.obj (q.obj x)) := hx.isDomain
  obtain ⟨ξ, h₁, h₂⟩ := (h β hβ).exists_pullback (isProduct_comp_evalLabel i (isProduct_prod G T))
    (hc (y := x.fst) hx' hcl) hG hx ((isCharacteristic_ofStable_iff β χ ζ).2 hζ)
  refine ⟨ξ, ⟨hx', hcl, _, (isCharacteristic_ofStable_iff α _ ξ).1 h₂⟩, fun w g D => ?_⟩
  rw [← h₁]
  exact congrArg (ξ.toFun g.fst) (Subtype.ext (LinearMap.ext fun a => rfl))

end SatakeTheory.MainEquivalence

end
