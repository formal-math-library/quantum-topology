import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.BundleNilpotency
import Canon.Lemmas.MainEquivalence.NilpotentCone.CompatibleReductions
import Canon.Lemmas.MainEquivalence.Nilpotency.CoadjointAction
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.InitialBundles
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.NilpotentSystems
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.PositiveSections
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.SectionVectors
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.SheafColumns
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.TensorPointValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles

/-!
# Nilpotent sections come from attractors

Let a family of local systems of a reductive group `G` over an affine prestack lie over a point of
the ground field, and let a section of the coadjoint sheaf be nilpotent at one point.  Then the
local system comes from the attractor `P` of a one-parameter group, and the section dies in the
sheaves of weight at most zero on the local systems of `P`.

## Main results

* `SatakeTheory.MainEquivalence.exists_attractorSystem`
* `SatakeTheory.MainEquivalence.exists_parabolic_traces`: traces with coefficients of the section
  vanish on the deformations of the local system of `P`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
open SatakeTheory.CoarseFunctor HopfAlgebra MainEquivalence SatakeTheory.Parabolic
open SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.MainEquivalence

section Torsors

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}

/-- The classifying stack has a family of all bundles with connection. -/
theorem exists_comparedTorsors (hη : IsClassifyingStack k H η)
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      Limits.pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    ∃ ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj,
      AreNaturallyEquivalentOver BG.obj.hom
        (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
      ∃ f g, IsComparedBundlePoints (X := X) ψ ρ hρ f g := by
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη)
  exact ⟨ψ, hψη, exists_comparedBundlePoints ψ hψ ρ hρ hρc⟩

end Torsors

section Chart

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The curve has a chart with a rational point. -/
theorem exists_isChartPoint_algHom :
    ∃ q : ReductionPoint X, IsChartPoint q ∧ Nonempty (q.1.obj →ₐ[k] k) := by
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  obtain ⟨q, hq, x, -⟩ := exists_isChartPoint (X := X) (Classical.arbitrary X.left)
  have : Nontrivial q.1.obj := (PrimeSpectrum.nonempty_iff_nontrivial).1 ⟨x⟩
  have : Algebra.FiniteType k q.1.obj := q.1.property
  have := hq.1
  refine ⟨q, hq, ?_⟩
  by_contra he
  exact one_ne_zero (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) (S := q.1.obj) k
    (c := 1) fun φ => (he ⟨φ⟩).elim).eq_zero

end Chart

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}

attribute [local instance] preadditiveColours

omit [IsAlgClosed k] in
/-- The vector of the section of a vector. -/
theorem sectionVector_vectorSection {T B : Prestack k}
    {K : StableHomotopy (isStableCategory_qcoh B)} {C : ColoursQCoh hm B}
    (i : (toColours hm B).obj K ≅ C) (m : T ⟶ B)
    (s : 𝟙_ _ ⟶ (pullbackColourMap hm m).obj C) :
    sectionVector hm i m (vectorSection hm m (unitColour hm T) i s) = s := by
  rw [sectionVector_apply, vectorSection, Functor.map_preimage]
  simp [← Functor.map_comp]

/-- **A nilpotent section comes from an attractor.** -/
theorem exists_attractorSystem (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    (hG : IsRealisation η G) {S : Prestack k} {w : S.points _⦋0⦌} (hw : IsStronglyInitial w)
    {T : CommAlgCat.{u} k} (hT : Function.Bijective (algebraMap k T))
    (hwT : S.proj.app (op ⦋0⦌) w = constantVertex T)
    {σ : S ⟶ localSystems X BG} (hσ : leftFibrations (Hom.points σ))
    (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map σ (𝟙 _) ≫ universalMap X BG)).obj
      (hG.sheaves.obj (coadjointComodule k H)))
    {x : point k ⟶ prod S (schemeDeRham X)}
    (hs : ∀ {V : FDComod.{u, u} k H} (t : coadjointComodule k H ⊗ V ⟶ V),
      IsNilpotent (End.of ((pullbackColourMap hm x).map (sectionMap (W := hG.sheaves ⋙
        pullbackColourMap hm (prod.map σ (𝟙 _) ≫ universalMap X BG)) s t)))) :
    ∃ (X₀ : Type u) (_ : AddCommGroup X₀) (_ : Module.Free ℤ X₀)
      (φ : H →ₐc[k] AddMonoidAlgebra k X₀) (l : X₀ →+ ℤ)
      (_ : IsParabolic (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)))
      (Z : Prestack k) (η' : classifyingPoints k (ParabolicFunctions φ l) ⟶ Z.obj)
      (_ : IsClassifyingStack k (ParabolicFunctions φ l) η') (f : Z ⟶ BG)
      (_ : IsInducedClassifyingMap
        (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)) η' η f)
      (G' : (TrivialTorsors.sections k (ParabolicFunctions φ l) : SSet.{u + 1}) ⟶
        (QCohTensor Z : SSet.{u + 1})) (hG' : IsRealisation η' G')
      (τ : (localSystems X Z).points _⦋0⦌)
      (_ : (localSystems X Z).proj.app (op ⦋0⦌) τ = constantVertex T)
      (v : pointSlice (localSystems X Z) τ ⟶ S)
      (hv : v ≫ σ = pointSlice.toBase _ τ ≫ localSystemsMap X f),
      ∀ {M : FDComod.{u, u} k (ParabolicFunctions φ l)}
        (_ : weightsGE (parabolicCocharacter φ l) M 1 = ⊥)
        (χ : (pullbackColourMap hm f).obj (hG.sheaves.obj (coadjointComodule k H)) ⟶
          hG'.sheaves.obj M),
        (restrictVector (colourPullbacks hm) (prodMap_comp_eq hv) s ≫
          ((colourPullbacks hm).comp rfl).inv.app _) ≫
            (pullbackColourMap hm (prod.map (pointSlice.toBase _ τ) (𝟙 _) ≫
              universalMap X Z)).map χ = 0 := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ρ, hρ, hρc⟩ := mappingFibration.exists_transport (schemeDeRham X).property
  obtain ⟨ψ, hψ, f₀, g₀, hg⟩ := exists_comparedTorsors (hρ := hρ) hη hρc
  obtain ⟨A, rfl, w₁, hw₁, hσw⟩ := exists_bundle_of_isStronglyInitial hg hw hσ hwT
  have hpw : S.proj.app (op ⦋0⦌) w₁ = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm A.toBunPoint.algebra) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj σ) (op ⦋0⦌))
      w₁).symm.trans ?_
    refine (congrArg ((localSystems X BG).proj.app (op ⦋0⦌)) hσw).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f₀) (op ⦋0⦌)) _
  obtain ⟨P, hP, hval⟩ := exists_tensorPoints_values (X := X) hw₁ hpw
  obtain ⟨s₁, hs₁⟩ := exists_isResolvedLift (Over.w ψ)
  have := quasicategory_dgPoints BG
  obtain ⟨θ, hθ⟩ := exists_isRealized (leftFibrations_dgPointsAlgebra BG)
    (hval hs₁ hρc hg.classifying A.toBunPoint.torsor A.connection trivial hσw)
  obtain ⟨K, hK, -, hKc⟩ := hG.exists_hasTorsorColumns (hm := hm) (coadjointComodule k H)
  let b := Module.finBasis k (coadjointComodule k H)
  obtain ⟨τ⟩ := hKc hψ hs₁ b
  let u := vectorSection hm (prod.map σ (𝟙 _) ≫ universalMap X BG) (unitColour hm _) (eqToIso hK) s
  have hus : sectionVector hm _ _ u = s := sectionVector_vectorSection hm _ _ s
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨t, ht⟩ := exists_coadjointAction hH hM
  obtain ⟨h, hn, hh⟩ := hG.exists_isNilpotentSection hψ hs₁ hT hP θ ht (hs t) (unitColour hm _) b
    (eqToIso hK) τ
  obtain ⟨X₀, i₁, i₂, φ, l, hl, Q, C, y, hy, hkill⟩ := exists_compatible_reduction hH hT hn
  let a : Reduction (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)) X :=
    ⟨A, Q, C, y, hy⟩
  obtain ⟨Z, η', f, hη', hf⟩ := exists_inducedClassifyingMap hη (ParabolicFunctions φ l)
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l))
  obtain ⟨ψ', hψ', f₁, g₁, hg'⟩ := exists_comparedTorsors (hρ := hρ) hη' hρc
  obtain ⟨e, r, he, hr, hre⟩ := exists_pointSlice_map hg' a.small hw₁ hpw
  obtain ⟨s', hs'⟩ := exists_isResolvedLift (Over.w ψ')
  have := quasicategory_dgPoints Z
  obtain ⟨θ', hθ'⟩ := exists_isRealized (leftFibrations_dgPointsAlgebra Z)
    (systemPoints_comp (P := P) r (pointSlice.toBase _ (bundlePoint g₁ a.small)) ▸
      hval hs' hρc hg'.classifying a.small.toBunPoint.torsor a.small.connection trivial hre)
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨β, hβ⟩ := exists_inducedIso hμ hη hf hψ hψ' hs₁ hs'
  obtain ⟨q, hq, ⟨ε⟩⟩ := exists_isChartPoint_algHom (X := X)
  have hu := sum_along_mem_weightsGE a hkill b (hh q hq)
  obtain ⟨v, hv, hvan⟩ := exists_map_vanishing hμ hs₁ a hw₁ he hP hσ hr hθ hθ' hβ
    (parabolicCocharacter φ l) b τ u ε hu
  obtain ⟨G', hG'⟩ := exists_isRealisation hη'
  refine ⟨X₀, i₁, i₂, φ, l, hl, Z, η', hη', f, hf, G', hG', bundlePoint g₁ a.small,
    hg'.proj_bundlePoint a.small, v, hv, fun {M} hM χ => ?_⟩
  obtain ⟨K', hK', hc, hKc'⟩ := hG'.exists_hasTorsorColumns (hm := hm) M
  obtain ⟨τ'⟩ := hKc' hψ' hs' (Module.finBasis k M)
  have hb : sheafClass K'.as.as ∈ bundleClasses Z :=
    hc ▸ mem_bundleClasses_of_isRepresentationClass hη' (hG'.isRepresentationClass_sheaves M)
  refine Eq.trans ?_ (restrictVector_comp_map_eq_zero (eqToIso hK) (eqToIso hK')
    (prodMap_comp_eq hv) u (fun φ' x hx => hvan (Module.finBasis k M) hM τ' hb φ' x hx) χ)
  rw [hus]

/-- **Traces with coefficients vanish** on the deformations of the local system of a parabolic
subgroup. -/
theorem exists_parabolic_traces (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    (hG : IsRealisation η G) {S : Prestack k} {w : S.points _⦋0⦌} (hw : IsStronglyInitial w)
    {T : CommAlgCat.{u} k} (hT : Function.Bijective (algebraMap k T))
    (hwT : S.proj.app (op ⦋0⦌) w = constantVertex T)
    {σ : S ⟶ localSystems X BG} (hσ : leftFibrations (Hom.points σ))
    (s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map σ (𝟙 _) ≫ universalMap X BG)).obj
      (hG.sheaves.obj (coadjointComodule k H)))
    {x : point k ⟶ prod S (schemeDeRham X)}
    (hs : ∀ {V : FDComod.{u, u} k H} (t : coadjointComodule k H ⊗ V ⟶ V),
      IsNilpotent (End.of ((pullbackColourMap hm x).map (sectionMap (W := hG.sheaves ⋙
        pullbackColourMap hm (prod.map σ (𝟙 _) ≫ universalMap X BG)) s t)))) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H') (_ : IsParabolic π)
      (BP : Prestack k) (η' : classifyingPoints k H' ⟶ BP.obj) (_ : IsClassifyingStack k H' η')
      (f : BP ⟶ BG) (_ : IsInducedClassifyingMap π η' η f) (τ : (localSystems X BP).points _⦋0⦌)
      (_ : (localSystems X BP).proj.app (op ⦋0⦌) τ = constantVertex T)
      (v : pointSlice (localSystems X BP) τ ⟶ S)
      (hv : v ≫ σ = pointSlice.toBase _ τ ≫ localSystemsMap X f),
      ∀ {O O₀ : Prestack k} {ι : O₀ ⟶ O} {D : O ⟶ localSystems X BP}
        {u : O₀ ⟶ pointSlice (localSystems X BP) τ} (hu : u ≫ pointSlice.toBase _ τ = ι ≫ D)
        {L : ColoursQCoh hm (prod O₀ (schemeDeRham X))}
        (κ : pullbackColourMap hm (prod.map ι (𝟙 (schemeDeRham X))) ⟶
          pullbackColourMap hm (prod.map ι (𝟙 _)) ⋙ tensorRight L)
        {V : FDComod.{u, u} k H} (t : coadjointComodule k H ⊗ V ⟶ V)
        (Y : ColoursQCoh hm (prod O₀ (schemeDeRham X)))
        [ExactPairing ((hG.sheaves ⋙ pullbackColourMap hm (prod.map (D ≫ localSystemsMap X f)
          (𝟙 _) ≫ universalMap X BG) ⋙ pullbackColourMap hm (prod.map ι (𝟙 _))).obj V) Y],
        coefficientTrace Y (sectionMap (W := hG.sheaves ⋙ pullbackColourMap hm (prod.map
          (D ≫ localSystemsMap X f) (𝟙 _) ≫ universalMap X BG) ⋙ pullbackColourMap hm
            (prod.map ι (𝟙 (schemeDeRham X))))
          (restrictVector (colourPullbacks hm) (prodMap_deformation hv hu) s ≫
            ((colourPullbacks hm).comp rfl).inv.app _) t ≫ κ.app _) = 0 := by
  obtain ⟨X₀, _, _, φ, l, hP, Z, η', hη', f, hf, G', hG', τ, hτ, v, hv, h⟩ :=
    exists_attractorSystem hm hH hη hG hw hT hwT hσ s hs
  exact ⟨_, _, _, _, hP, Z, η', hη', f, hf, τ, hτ, v, hv, fun hu _ κ _ t Y _ =>
    coefficientTrace_restrictVector_eq_zero hm hG' hG hf hv s h hu κ t Y⟩

end SatakeTheory.MainEquivalence
