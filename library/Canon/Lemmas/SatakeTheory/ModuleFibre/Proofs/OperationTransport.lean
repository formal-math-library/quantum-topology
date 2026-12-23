import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationSpace

/-!
# Maps of dg points and transport of chains

Transport of chains of all outputs along a map of operations with the module as output is that of
chains on the curve.  So a transformation between morphisms from the chains on the curve to a
prestack, over a map of operations, gives a homotopy of the maps of dg points over the operations.

## Main results

* `SatakeTheory.ModuleFibre.projectionTransport`: the comparison of transports.
* `SatakeTheory.ModuleFibre.exists_homotopy_operationMap`: the homotopy.
* `SatakeTheory.ModuleFibre.exists_homotopy_cutTuple`: the case of the bundle with root at a cut.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke

namespace SatakeTheory.ModuleFibre

/-- Based functors are determined by their functors. -/
theorem eq_of_toFunctor_eq {C : Type*} [Category* C] {A B : BasedCategory C} {F G : A ⥤ᵇ B}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  obtain ⟨F, hF⟩ := F
  obtain ⟨G, hG⟩ := G
  subst h
  rfl

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- Transport of chains of all outputs along a map of operations with the module as output. -/
abbrev chainTransport : (chainFibre hG ρ).toBasedCategory ⥤ᵇ (chainFibre hG σ).toBasedCategory :=
  operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (ModuleOperation.toOperation.map o)

/-- The chains on the curve among those of all outputs. -/
abbrev chainInclusion (ρ : ModuleOperation.{u + 1}) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ (chainFibre hG ρ).toBasedCategory :=
  curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) ρ

/-- The inclusion is compatible with transport. -/
def inclusionTransport : (rootedCurveTransport L o).comp (chainInclusion hG σ) ⟶
    (chainInclusion hG ρ).comp (chainTransport hG o) where
  toNatTrans := (fibreTransportIso Collage.inclLeft ModuleOperation.toOperation
    (inclLeft_comp_toBase χ hχ) (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) o).hom
  isHomLift' a := IsHomLift.of_fac' _ _ _
    (BasedFunctor.w_obj ((rootedCurveTransport L o).comp (chainInclusion hG σ)) a)
    (BasedFunctor.w_obj ((chainInclusion hG ρ).comp (chainTransport hG o)) a)
    ((map_fibreTransportIso_hom Collage.inclLeft ModuleOperation.toOperation
      (inclLeft_comp_toBase χ hχ) (rootedCurveBase_exists_lift L)
      (rootedCurveBase_existsUnique_factor L) (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) o a).trans (by
        rw [Category.id_comp]
        exact (eqToHom_trans _ _).symm))

/-- Back among the chains of all outputs nothing changes. -/
theorem projection_comp_inclusion (ρ : ModuleOperation.{u + 1}) :
    (chainProjection hG ρ).comp (chainInclusion hG ρ) = BasedFunctor.id _ := by
  have h := curveProjection_comp_curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) ρ
  exact eq_of_toFunctor_eq h

/-- **Transport of chains of all outputs is that of chains on the curve.** -/
def projectionTransport : (chainProjection hG ρ).comp (rootedCurveTransport L o) ⟶
    (chainTransport hG o).comp (chainProjection hG σ) :=
  BasedCategory.whiskerLeft (chainProjection hG ρ)
      (BasedCategory.whiskerRight (inclusionTransport hG o) (chainProjection hG σ)) ≫
    eqToHom (congrArg (fun F : (chainFibre hG ρ).toBasedCategory ⥤ᵇ
        (chainFibre hG ρ).toBasedCategory =>
      F.comp ((chainTransport hG o).comp (chainProjection hG σ))) (projection_comp_inclusion hG ρ))

variable {Z : ClassicalPrestack k} {Φ : (rootedCurveFibre L σ).toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {Ψ : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- **A transformation of morphisms from the chains on the curve gives a homotopy** of the maps of
dg points, for any map of dg points that transports chains. -/
theorem exists_homotopy_operationMap (α : Ψ ⟶ (rootedCurveTransport L o).comp Φ)
    {t : operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ) ⟶
      operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj σ)}
    (ht : (chainSpaceIso hG ρ).hom ≫ t = Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (chainTransport hG o)) ≫ (chainSpaceIso hG σ).hom) :
    ∃ h : operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ) ⊗ Δ[1] ⟶
        (Prestack.dgPoints Z.deRham : SSet.{u + 1}),
      h ≫ Prestack.dgPoints.algebra Z.deRham = fst _ _ ≫ operationPoints.base
        (globalOperations χ hχ) (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
          (toAnimated k)) _ ∧
      ι₀ ≫ h = operationMap hG Ψ ∧ ι₁ ≫ h = t ≫ operationMap hG Φ := by
  let γ : (chainProjection hG ρ).comp Ψ ⟶
      (chainTransport hG o).comp ((chainProjection hG σ).comp Φ) :=
    BasedCategory.whiskerLeft (chainProjection hG ρ) α ≫
      BasedCategory.whiskerRight (projectionTransport hG o) Φ
  let h := Prestack.dgPointsHomotopy (ClassicalPrestack.deRhamHomotopy γ)
    (ClassicalPrestack.deRhamHomotopy_proj γ)
  refine ⟨(chainSpaceIso hG ρ).inv ▷ _ ≫ h, ?_, ?_, ?_⟩
  · rw [Category.assoc, Prestack.dgPointsHomotopy_algebra, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) ((Iso.inv_comp_eq _).2
      (fibreSpaceIso_hom_base _ (existsUnique_factor_of_leftFibrations hG) _ _ _).symm)
  · have h₀ : ι₀ ≫ h = Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        ((chainProjection hG ρ).comp Ψ)) :=
      Prestack.lift_id_const_dgPointsHomotopy _ _ _ _ (ClassicalPrestack.ι₀_deRhamHomotopy γ)
    rw [operationMap, ← h₀]
    rfl
  · have h₁ : ι₁ ≫ h = Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        ((chainTransport hG o).comp ((chainProjection hG σ).comp Φ))) :=
      Prestack.lift_id_const_dgPointsHomotopy _ _ _ _ (ClassicalPrestack.ι₁_deRhamHomotopy γ)
    refine (show ι₁ ≫ (chainSpaceIso hG ρ).inv ▷ _ ≫ h = (chainSpaceIso hG ρ).inv ≫ ι₁ ≫ h from
      rfl).trans ?_
    rw [h₁, Iso.inv_comp_eq, reassoc_of% ht, chainSpaceIso_hom_operationMap,
      Hecke.deRhamMap_comp (chainTransport hG o), Prestack.dgPointsMap_comp]

/-- The map of dg points of a composite. -/
theorem operationMap_comp {Z' : ClassicalPrestack k} (F : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory) :
    operationMap hG (Ψ.comp F) =
      operationMap hG Ψ ≫ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F) := by
  rw [operationMap, operationMap, Category.assoc, ← Prestack.dgPointsMap_comp,
    ← Hecke.deRhamMap_comp]
  rfl

/-- **The bundle at the lift of a cut and the points at the labels of the part** are, up to
homotopy, those of the transport. -/
theorem exists_homotopy_cutTuple (c : GlobalCut σ)
    {t : operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ) ⟶
      operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj σ)}
    (ht : (chainSpaceIso hG ρ).hom ≫ t = Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (chainTransport hG o)) ≫ (chainSpaceIso hG σ).hom) :
    ∃ h : operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ) ⊗ Δ[1] ⟶
        (Prestack.dgPoints ((squareRootGerbe L).prod
          (pointsStack X (ULift.{u} (Fin σ.tgt.size)))).deRham : SSet.{u + 1}),
      h ≫ Prestack.dgPoints.algebra _ = fst _ _ ≫ operationPoints.base
        (globalOperations χ hχ) (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
          (toAnimated k)) _ ∧
      ι₀ ≫ h = operationMap hG (cutTuple L (c.lift o)) ≫
        Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (relabel L (labels o))) ∧
      ι₁ ≫ h = t ≫ operationMap hG (cutTuple L c) := by
  rw [← operationMap_comp]
  exact exists_homotopy_operationMap hG o (cutTupleTransport L o c) ht

end SatakeTheory.ModuleFibre
end
