import Canon.ClassicalLanglands.Representation.HighestWeight.Proofs
import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledLanglands
import Canon.Lemmas.MainEquivalence.Action.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.CurveClasses.LineDegree
import Canon.Lemmas.MainEquivalence.CurveClasses.ReductionDegree
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ConstantPoints
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.Representations
import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenousFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.MissedCrystals
import Canon.Lemmas.MainEquivalence.Isogeny.RunDeterminants
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.StartCoefficients
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsValues
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.MainEquivalence.RepresentationRestriction

/-!
# Representations that do not come from the source of an isogeny

Let `G₁ → G₂` be an isogeny of reductive groups.  The sheaves on the local systems of the dual of
`G₂` that come from those of the dual of `G₁` belong to crystals on the bundles of `G₂` that are
induced from `G₁`.  An irreducible representation `V` of the dual of `G₂` that does not come from
the dual of `G₁` takes the vacuum object to a crystal whose maps are seen at bundles that are not
induced.  So the products of `V` with inverse images have no values.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_eq_zero_of_weightSpace_eq_bot`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits MonoidalCategory
  DerivedGeometry.Prestack HopfAlgebra _root_.MainEquivalence LanglandsTheory.BunPicard
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.Joint (chartComplex)
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.Tori (entryPoint entryValue nonempty_curvePoint)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **A weight of an irreducible representation** of the dual group whose negative is dominant, with
its loop in the double coset of that of the highest weight. -/
theorem exists_isDominant_weightSpace_neg {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hHd : IsReductive k Hd) {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (V : FDComod.{u, u} k Hd) [Simple V] :
    ∃ μ κ : Module.Dual ℤ Λ, Pd.IsHighestWeight V μ ∧ P.IsDominant κ.toAddMonoidHom ∧
      FDComod.weightSpace Pd.torus V (-κ) ≠ ⊥ ∧ ∃ a : ArcGroup k H k,
        P.toBorelTorus.loopPoint (-κ.toAddMonoidHom) = ArcGroup.toLoopGroup k H k a *
          P.toBorelTorus.loopPoint μ.toAddMonoidHom * (ArcGroup.toLoopGroup k H k a)⁻¹ := by
  have hr (Z : FDComod.{u, u} k Hd) : ∃ Z', Nonempty (ExactPairing Z Z') :=
    let ⟨h⟩ := FDComod.nonempty_hasRightDual Z
    ⟨h.rightDual, ⟨h.exact⟩⟩
  obtain ⟨V', ⟨_⟩⟩ := hr V
  have : ExactPairing V' V := BraidedCategory.exactPairing_swap V V'
  have : Simple V' := TensorCat.simple_of_exactPairing V V' hr fun Z =>
    let ⟨Z', ⟨_⟩⟩ := hr Z
    ⟨Z', ⟨BraidedCategory.exactPairing_swap Z Z'⟩⟩
  have hw (W : FDComod.{u, u} k Hd) [Simple W] : ∃ μ, Pd.IsHighestWeight W μ :=
    ((representationsOfReductiveGroups_proved k Hd _ hHd Pd.toBorelTorus).2.1 W
      inferInstance).2.1.exists
  obtain ⟨μ, hμ⟩ := hw V
  obtain ⟨κ, hκ⟩ := hw V'
  obtain ⟨_, _, R, b, -, -, hR⟩ := id hdual
  exact ⟨μ, κ, hμ, isDominant_of_isHighestWeight hH hHd hdual hκ, FDComod.weightSpace_neg_ne_bot
    Pd.torus (SatakeCategory.weightSpace_of_isHighestWeight hHd hR hκ).1,
    hdual.exists_loopPoint_neg_eq hH hHd hκ hμ⟩

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}

/-- **Products with representations that do not come from the source of an isogeny** have no values
at inverse images. -/
theorem exists_forall_eq_zero_of_weightSpace_eq_bot (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f)
    {φd : Hd₁ →ₐc[k] Hd₂} (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (hθ : D₁.θ = D₂.θ)
    {r : D₂.BG ⟶ D₁.BG} (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
      (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (h.detTransfer h₁ h₂) X)) :
    ∃ x : point k ⟶ schemeDeRham X, ∀ (V : FDComod.{u, u} k Hd₂) [Simple V],
      (∀ μ : Module.Dual ℤ Λ₁, FDComod.weightSpace Pd₂.torus V
        (f.toIntLinearMap.dualMap μ) = ⊥) → ∀ {v : SheafClasses D₂.BG},
      IsRepresentationClass D₂.η (degreeZero V) v → ∀ (E : D₁.Sheaves) (i : ℤ)
        (c : D₂.Value ((productWith (pullbackClass (evaluationAt x D₂.BG) v)).obj
          ((hoPull (localSystemsMap X r)).obj E)) i), c = 0 := by
  have (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H₂›
  have : Algebra.Smooth k Hd₂ := hd₂.1
  have hη := D₂.isClassifyingStack
  obtain ⟨J, _, C, b, R, hCt, hCr, -, hC, hCl, hCp, -, -, hCb, hC'⟩ :=
    P₂.toBorelTorus.exists_cellDatum h₂
  obtain ⟨g, hg⟩ := exists_hasLineDegree X.hom D₂.isLocallyFreeOfRank
  obtain ⟨e₀, v₀, hv₀⟩ :=
    exists_isUniversalArrowTo_isogeny h₁ h₂ hd₁ hd₂ hdual₂ h hd D₁ D₂ hθ hr hS
  -- functors with labels at a point of the curve
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} h₂ D₂.isDetLine
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) h₂
  obtain ⟨a, ha⟩ := exists_isColourValue D₂.isSatakeMap.1 (hglobal D₂.L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₂ χ hχ) 0
  obtain ⟨c₁, hc₁⟩ := exists_labelledFunctor h₂ D₂.isSatakeMap
    (isPerfectArtinStack_localSystems (X := X) hd₂ hη) D₂.hasLanglandsLaws
    (hχ := hχ) (hglobal D₂.L χ hχ) 0
  obtain ⟨y⟩ := nonempty_curvePoint (X := X)
  let x (_ : Labels.{u} 0) : testScheme (CommAlgCat.of k k) ⟶ X := Over.mkIdTerminal.from _ ≫ y
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom
    (isClosed_singleton_ratPointImage (ratPoint (x ⟨0⟩)))
  obtain ⟨t, ht⟩ := exists_isUniformizerAt (ratPoint (x ⟨0⟩))
  obtain ⟨z, hz⟩ := exists_point_withConstant x
  refine ⟨z ≫ entryPoint X ⟨0⟩, fun V _ hV v hv E i c₀ => ?_⟩
  -- the representation and its dual
  obtain ⟨μ, κ, hμ, hκ, hκV, c, hc⟩ := exists_isDominant_weightSpace_neg h₂ hd₂ hdual₂ V
  rw [BorelTorus.loopPoint_eq_tpow hCl hCt, BorelTorus.loopPoint_eq_tpow hCl hCt, ← map_inv] at hc
  obtain ⟨V', -, hV'⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨w, hw, -⟩ := exists_representationClass hη
  obtain ⟨o, rfl⟩ := v.exists_rep
  obtain ⟨o', ho'⟩ := (w V').exists_rep
  obtain ⟨_⟩ := hV' hv (ho' ▸ hw V')
  obtain ⟨M, hM⟩ := exists_sheafClass_eq
    (pullbackClass (entryValue X D₂.BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton o))
  let O : RepresentationSheaf X D₂.η := ⟨M, V, _, hv, hM⟩
  have := Fintype.ofFinite J
  obtain ⟨w, _, hw, hw₀⟩ := exists_rootPoint_isZero_coeff h₂ hd₂ hdual₂ hη D₂.isSatakeMap ha ht C b
    R hCt hCr hCl hCp hCb D₂.nonempty_iso hg D₂.isVacuumCoefficient O hκ
    ⟨_, fun hM' => D₂.isSatakeMap.2.2.2.1 V μ _ inferInstance hμ
      (isGivenByRepresentation_ofComodule hv hM) hM' (x ⟨0⟩), c, _, hc⟩
  -- no bundle on the chart is induced
  let K := (hoPull (localSystemsMap X r)).obj E
  have hK : IsZero ((chartComplex w).obj ((ofHalfTwisted D₂.L).obj (D₂.e.obj K))) := by
    have hCD : IsCellDatumOf P₂.toBorelTorus C b := ⟨hCt, hC, hCl, hCp, hCb, hC'⟩
    refine isZero_chartComplex_of_isUniversalArrowTo h₁ h₂ h (hv₀ E) fun T q T₁ => ⟨fun m => hκV ?_⟩
    obtain ⟨l, hl⟩ := (((hw.of_hom h₂ q).isDegree h₂ hCD).exists_torsorMapAlong_iff h₁ h₂ h hCD).1
      ⟨T₁, ⟨m⟩⟩
    let I : AddSubgroup (Λ₂ →+ ℤ) := (AddMonoidHom.compHom' (P := ℤ) f).range
    have hI : ∑ᶠ l ∈ P₂.toBorelTorus.positiveCoroots, l ∈ I :=
      finsum_mem_induction (· ∈ I) I.zero_mem (fun _ _ => I.add_mem) fun c hc => by
        obtain ⟨c', -, rfl⟩ := (h.image_positiveCoroots h₁ h₂).ge hc
        exact ⟨c', rfl⟩
    obtain ⟨l', hl'⟩ : -κ.toAddMonoidHom ∈ I := by
      rw [← sub_sub_cancel_left (g • ∑ᶠ l ∈ P₂.toBorelTorus.positiveCoroots, l), ← hl]
      exact I.sub_mem ⟨l, rfl⟩ (I.zsmul_mem hI g)
    refine (congrArg (FDComod.weightSpace Pd₂.torus V) ?_).trans (hV l'.toIntLinearMap)
    exact LinearMap.ext fun n => (DFunLike.congr_fun hl' n).symm
  have hK' : IsZero ((chartComplex w).obj ((ofHalfTwisted D₂.L).obj ((D₂.e.obj K)⟦i⟧))) := by
    obtain ⟨q⟩ := Joint.nonempty_chartComplex_shift_iso w ((ofHalfTwisted D₂.L).obj (D₂.e.obj K)) i
    exact (Functor.map_isZero (shiftFunctor _ i) hK).of_iso
      ((chartComplex w).mapIso (((ofHalfTwisted D₂.L).commShiftIso i).app _) ≪≫ q)
  -- the values are maps from the vacuum object to the action of the representation
  let s : localSystems X D₂.BG ⟶ localSystemsWithTuples X D₂.BG (Labels.{u} 0) := atPoint _ z
  obtain ⟨j⟩ := hc₁.nonempty_comp_hoActionAtPoint_iso h₂ (hS := D₂.isSatakeMap) ha (hz _)
    (s := s) (prod.lift_fst _ _) (prod.lift_snd _ _) o o' hM D₂.adj
  rw [show pullbackClass (s ≫ restrictToTuple X D₂.BG (Labels.{u} 0)) (sheafClass M) =
      pullbackClass (evaluationAt (z ≫ entryPoint X ⟨0⟩) D₂.BG) (toSkeleton o) from
    (congrArg _ hM).trans (pullbackClass_atPoint_entryValue D₂.BG z ⟨0⟩ (toSkeleton o))] at j
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (preservesSmallColimits_actionAtPoint x M h₂ ha)
  let q : (D₂.e.obj ((productWith _).obj K))⟦i⟧ ≅ (satakeAt D₂.η a x O).obj ((D₂.e.obj K)⟦i⟧) :=
    (shiftFunctor _ i).mapIso (j.symm.app K) ≪≫
      ((satakeAt D₂.η a x O).commShiftIso i).symm.app _
  exact (cancel_mono q.hom).1 ((D₂.adj.homEquiv _ _).injective
    ((subsingleton_unitObject_hom hd₂ hη D₂.hasLanglandsLaws
      (hw₀ _ hK')).elim _ _))

end SatakeTheory.MainEquivalence

end
