import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineProducts

/-!
# Characteristic covectors of products with invertible crystals

On charts the cohomology of an invertible crystal is finite over the functions.  So the covectors of
the product of an invertible crystal and a second one are those of the second one.

## Main results

* `SatakeTheory.Transforms.Crystals.isCharacteristic_tensorAction_iff`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms.Crystals

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra k A] {X : ClassicalPrestack k}
  {C C' : Crystals X} (i : C ⊗ C' ≅ 𝟙_ _) {M : Crystals X} {α : A →ₐ[k] End M} {x : X.obj}
  [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}

include i in
/-- Covectors of products with invertible crystals. -/
theorem IsCharacteristic.of_tensorAction (h : IsCharacteristic (tensorAction C α) χ ξ) :
    IsCharacteristic α χ ξ := by
  obtain ⟨w, hw, n, c, g, _, j, h⟩ := h
  let f := pointPrestack w
  obtain ⟨e⟩ := nonempty_affineComplex_pointPrestack w
  let t (l : ℤ) : Crystals.toStable X ⋙ chartCohomology w l ≅
      pull f ⋙ affineCohomology (X.p.obj w) l :=
    Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor _ l)
  have i' : (pull f).obj C ⊗ (pull f).obj C' ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso (pull f) C C' ≪≫ (pull f).mapIso i ≪≫ (Functor.Monoidal.εIso _).symm
  obtain ⟨h₁, N, h₂⟩ := finite_affineCohomology c i'
  obtain ⟨s, hs⟩ := actionIso_pull_tensor f C α
  let H := affineCohomology (X.p.obj w) j
  have h' : IsAffineCharacteristic c (tensorAction ((pull f).obj C) (mapAction (pull f) α))
      (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom (ξ.coordinates c g) := by
    refine ⟨j, (c.isCharacteristic_congr ((t j).app (C ⊗ M) ≪≫ H.mapIso s) fun a => ?_).1 h⟩
    have h₂ := (H.map_comp _ _).symm.trans ((congrArg H.map (hs a)).trans (H.map_comp _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H.map s.hom)
      ((t j).hom.naturality (C ◁ α a))).trans ((Category.assoc _ _ _).trans
        ((congrArg ((t j).hom.app (C ⊗ M) ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))
  obtain ⟨l, hl⟩ := h'.of_tensor (a := -N) (b := N) (fun i hi => h₂ i (lt_abs.2 (by lia)))
    (fun i hi => h₂ i (lt_abs.2 (by lia))) h₁
  refine ⟨w, hw, n, c, g, ‹_›, l, (c.isCharacteristic_congr ((t l).app M) fun a => ?_).2 hl⟩
  exact (t l).hom.naturality (α a)

include i in
/-- **Products with invertible crystals** have the same covectors. -/
theorem isCharacteristic_tensorAction_iff :
    IsCharacteristic (tensorAction C α) χ ξ ↔ IsCharacteristic α χ ξ := by
  refine ⟨fun h => h.of_tensorAction i, fun h => ?_⟩
  have i' : C' ⊗ C ≅ 𝟙_ _ := β_ C' C ≪≫ i
  have e : ActionIso α (tensorAction C' (tensorAction C α)) :=
    ((ActionIso.trans ⟨(λ_ M).symm, fun a => leftUnitor_inv_naturality (α a)⟩
      ((ActionIso.refl α).tensor i'.symm)).trans (actionIso_tensor_tensor C' C α).symm)
  exact (e.isCharacteristic_iff.1 h).of_tensorAction i'

end SatakeTheory.Transforms.Crystals

end
