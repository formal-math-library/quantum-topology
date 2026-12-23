import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ConeClosed
import Canon.Lemmas.MainEquivalence.NilpotentCone.SectionsOverFields

/-!
# Functions on the singularities of local systems are horizontal coadjoint sections

The local systems over all algebras have points in the stack of local systems at which the values
of functions on the singularities of smooth charts are read by horizontal sections of the coadjoint
bundle, and the points of the global nilpotent cone are those with a nilpotent section.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 11.1.

## Main results

* `LanglandsSpectral.exists_isSectionReading`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement TensorProduct
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (adjointComodule coadjointComodule)
open SSet (hoObj edgeClass)
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

section

variable {k : Type u} [Field k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The edge of a composite of morphisms of bundles is the composite. -/
theorem bundleMorphismClass_comp {BG : Prestack k}
    {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}
    {A B C : BundlePoint H X} (m : A ⟶ B) (n : B ⟶ C) :
    bundleMorphismClass g (m ≫ n) = bundleMorphismClass g m ≫ bundleMorphismClass g n :=
  ((nerve.nonempty_compStruct_iff (ObjectProperty.homMk m : allBundlesObj A ⟶ allBundlesObj B)
    (ObjectProperty.homMk n : allBundlesObj B ⟶ allBundlesObj C) (ObjectProperty.homMk (m ≫ n))).2
    rfl).elim fun t => (SSet.Truncated.HomotopyCategory.homMk_comp_homMk (t.map g)).symm

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {BG : Prestack k} {C : ClassicalLanglands.Picard.TwoChartCover X.hom}

-- Unifying the maps into split extensions over a field of a bundle is slow.
set_option maxHeartbeats 1600000 in
/-- Classes of deformations at the points of bundles that read a support condition by nilpotency
of sections give a reading of all functions on singularities. -/
theorem isSectionReading_of_classes (hY : IsQuasiSmoothStack (localSystems X BG))
    {N : SupportCondition (localSystems X BG)}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    {f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}
    (hg : IsComparedBundlePoints ψ ρ hρ f g)
    (cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
      ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (bundlePoint g A) →
        (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
          ⊗[A.toBunPoint.algebra] (Fin n → A.toBunPoint.algebra))
    (hcls : ∀ A hA, IsShiftClass (cls A hA))
    (hforms : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
        (x : overlapForms C (adjointComodule k H) A),
      ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (bundlePoint g A),
        ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
          (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra)
            (bundlePoint g A')),
          d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ bundleMorphismClass g m)
            (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
              (coordinatewiseMap m.toBunHom.map.hom)
              (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
          ∀ x', IsInverseImageForm C (adjointComodule k H) m x x' →
            classCoordinate 0 (cls A' hA' 1 d') = Submodule.Quotient.mk x')
    (hiff : ∀ (A : BundlePoint H X) (hA : IsField A.toBunPoint.algebra)
      {w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
      (_ : Nonempty (SmoothChartAt (localSystems X BG) w))
      {a : hoObj w.1.1 ⟶ hoObj (bundlePoint g A)}
      {η : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →ₐ[k]
        A.toBunPoint.algebra}
      (_ : dgPoints.IsEvaluationAlong a η) (_ : Function.Bijective η)
      (s : A.horizontalSections (coadjointComodule k H))
      (T : chartFunctionals (localSystems X BG) w
        (η : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →+*
          A.toBunPoint.algebra)),
      FibreReads (deformationPairing (coadjointDuality C A hA) (cls A hA)) a η T s →
      haveI : IsDomain A.toBunPoint.algebra := IsField.isDomain hA
      (LiesInOnCharts (localSystems X BG) w
        (η : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →+*
          A.toBunPoint.algebra) N T ↔ A.IsNilpotentSection s)) :
    IsSectionReading N (bundlePoint g) (fun m => bundleMorphismClass g m)
      fun A y h φ s => ReadsOverFields (bundlePoint g) (fun m => bundleMorphismClass g m)
        (fun A hA => deformationPairing (coadjointDuality C A hA) (cls A hA)) A y h φ s :=
  isSectionReading_readsOverFields bundleMorphismClass_id bundleMorphismClass_comp
    (fun m => hg.isEvaluationAlong_comp m)
    (fun A hA => haveI := finite_horizontalSections A hA (coadjointComodule k H)
      (hcls A hA).isDeformationPairing hA (coadjointDuality C A hA))
    (fun m hA hA' s s' hs d d' hd => deformationPairing_natural (bundlePoint g)
      (fun m => bundleMorphismClass g m) cls (coadjointDuality C) hforms bundleMorphismClass_id hcls
      coadjointDuality_map m hA hA' s s' hs d d' hd)
    (isEquivalence_toAnimated k) (finiteType_zeroHomology_smoothPoints hY.2.1)
    hY.isQuasiSmoothAlgebra (coadjointDuality C)
    (fun A _ l => exists_localSystemDuality_lift C _ _ _ A l)
    (fun A _ x => exists_deformation_pairing_eq (bundlePoint g) (fun m => bundleMorphismClass g m)
      cls (coadjointDuality C) hforms (fun m => hg.isEvaluationAlong_comp m) A x)
    (fun y _ π => hg.exists_bundle_of_eval y.1 π) hiff

variable (X) in
-- Unifying the maps into split extensions over a field of a bundle is slow.
set_option maxHeartbeats 1600000 in
/-- **Functions on the singularities of local systems are horizontal coadjoint sections**, and the
global nilpotent cone consists of the nilpotent ones. -/
theorem exists_isSectionReading [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ (σ : BundlePoint H X → (localSystems X BG).points _⦋0⦌)
      (μ : ∀ {A B : BundlePoint H X}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B)))
      (R : ∀ (A : BundlePoint H X)
        (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌),
        (hoObj y.1.1.1 ⟶ hoObj (σ A)) → (chartSingularities y →+* A.toBunPoint.algebra) →
          A.horizontalSections (coadjointComodule k H) → Prop),
      IsSectionReading (nilpotentSupport X H η) σ μ R ∧
        ∀ A, (localSystems X BG).proj.app _ (σ A) = constantVertex A.toBunPoint.algebra := by
  have hT := isEquivalence_toAnimated k
  have hY := (isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη).1
  obtain ⟨C, h₀, h₁, h₀₁⟩ := exists_coordinateChartCover (X := X)
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη
    (ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack hT hG
      exists_generalLinear_loops hη)
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨f, g, hg⟩ := exists_comparedBundlePoints (X := X) ψ hψ ρ hρ hρc
  obtain ⟨G, L, hG₀, hG₁, hGi, hL, hL₀, hL₁⟩ := hg.comparison
  obtain ⟨cls, hcls, hforms, hread⟩ := exists_bundleClasses_readings h₀ h₁ h₀₁ hG hη hψη hψ hρc hg
    hG₀ hG₁ hGi hL hL₀ hL₁
  exact ⟨bundlePoint g, fun m => bundleMorphismClass g m, _,
    isSectionReading_of_classes hY hg cls hcls hforms fun A hA _ hw _ _ ha _ s T hTs =>
      liesInCondition_nilpotentSupport_iff_of_bundleReadings hG hη hg cls hcls hforms
        (exists_reductionPairings_of_classes hG₀ hG₁ hGi hψ hρc hg cls hread) A hA hw ha s T hTs,
    hg.proj_bundlePoint⟩

end LanglandsSpectral

end
