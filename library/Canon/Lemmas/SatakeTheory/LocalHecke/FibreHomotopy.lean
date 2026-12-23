import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.SatakeTheory.LocalHecke.FibreMap

/-!
# Maps from the dg points over operations and transport

Let morphisms from the fibres over two operations to a prestack commute with transport along a map
of the operations, up to a transformation.  Then the maps from the dg points over the operations to
those of the de Rham prestack commute with pushing points forward, up to homotopy over the algebras.

## Main results

* `SatakeTheory.LocalHecke.exists_homotopy_fibreMap`: the homotopy.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke

namespace SatakeTheory.LocalHecke

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {ρ σ : Operation π} (o : ρ ⟶ σ) {Z : ClassicalPrestack k}
  {Ψ : (operationFibre p hlift hfac ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {Φ : (operationFibre p hlift hfac σ).toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- **A transformation along transport gives a homotopy** of the maps of dg points, for any map of
dg points that transports. -/
theorem exists_homotopy_fibreMap (α : Ψ ⟶ (operationTransport p hlift hfac o).comp Φ)
    {t : operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ ⟶
      operationPoints (pullback.fst a (toAnimated k) ≫ ω) σ}
    (ht : (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ t = Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (operationTransport p hlift hfac o)) ≫
        (fibreSpaceIso hlift hfac hc hW σ).hom) :
    ∃ h : operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ ⊗ Δ[1] ⟶
        (Prestack.dgPoints Z.deRham : SSet.{u + 1}),
      h ≫ Prestack.dgPoints.algebra Z.deRham = fst _ _ ≫
        operationPoints.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) ρ ∧
      ι₀ ≫ h = fibreMap hc hW Ψ ∧ ι₁ ≫ h = t ≫ fibreMap hc hW Φ := by
  let h := Prestack.dgPointsHomotopy (ClassicalPrestack.deRhamHomotopy α)
    (ClassicalPrestack.deRhamHomotopy_proj α)
  refine ⟨(fibreSpaceIso hlift hfac hc hW ρ).inv ▷ _ ≫ h, ?_, ?_, ?_⟩
  · rw [Category.assoc, Prestack.dgPointsHomotopy_algebra, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) ((Iso.inv_comp_eq _).2 (fibreSpaceIso_hom_base _ hfac _ _ _).symm)
  · have h₀ : ι₀ ≫ h = Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Ψ) :=
      Prestack.lift_id_const_dgPointsHomotopy _ _ _ _ (ClassicalPrestack.ι₀_deRhamHomotopy α)
    rw [fibreMap, ← h₀]
    rfl
  · have h₁ : ι₁ ≫ h = Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        ((operationTransport p hlift hfac o).comp Φ)) :=
      Prestack.lift_id_const_dgPointsHomotopy _ _ _ _ (ClassicalPrestack.ι₁_deRhamHomotopy α)
    refine (show ι₁ ≫ (fibreSpaceIso hlift hfac hc hW ρ).inv ▷ _ ≫ h =
      (fibreSpaceIso hlift hfac hc hW ρ).inv ≫ ι₁ ≫ h from rfl).trans ?_
    rw [h₁, Iso.inv_comp_eq, reassoc_of% ht, fibreSpaceIso_hom_fibreMap,
      ← Prestack.dgPointsMap_comp]
    rfl

/-- The map of dg points of a composite. -/
theorem fibreMap_comp {Z' : ClassicalPrestack k} (F : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory) :
    fibreMap hc hW (Ψ.comp F) =
      fibreMap hc hW Ψ ≫ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F) := by
  rw [fibreMap, fibreMap, Category.assoc, ← Prestack.dgPointsMap_comp]
  rfl

end SatakeTheory.LocalHecke

end
