/-
Two generic paths on the torus diagram of the three-sphere and the strips between them.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.StripJoining
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FloerTheory.StabilisedVertexValues
import Canon.Lemmas.FloerTheory.StripExamples.MovingShear
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Bounds
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Models.FloerAnalysis.CliffordGradientCurves

/-!
# Two paths on the torus of the three-sphere

On the diagram of genus one of the three-sphere whose circles cross once the complex structure and
a sheared one are two generic paths.  Every family of structures between them has the constant
strip at the crossing as its only strip, so its map of complexes is `[y, i] ↦ [y, i]`.

## Main definitions

* `FurtherNotions.MovedPath.vertex`: the vertex at the complex structure.

## Main results

* `FurtherNotions.MovedPath.mem_genericPaths`: both paths are generic.
* `FurtherNotions.MovedPath.continuationChainMap_eq_id`: the map of complexes of a family.
* `FurtherNotions.MovedPath.isContinuationChainMap_iff`: the continuation maps from the one path to the
  other.
-/

open scoped Manifold ContDiff ENNReal
open FloerTheory.StripExamples FloerAnalysis FloerAnalysis.ShearFamily HeegaardFloer Metric Set
open FloerAnalysis.AnalyticBridge (pointed data)
open StabilisationExample (baseSphere)

noncomputable section

namespace FurtherNotions.MovedPath

section Family

variable {U : Set (EndomorphismField 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ)
    shearDiagram.SymProduct)}
  {J J' : shearDiagram.StructurePath} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearDiagram.SymProduct}
  (hK : IsStripFamily (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
    shearDiagram.marked shearDiagram.nearDiagonal shearDiagram.metric U J J' T K)
include hK

/-- Every strip of a family is constant: the classes of strips at the crossing have no domain. -/
theorem eq_const {x y : shearDiagram.Generator}
    {φ : WhitneyClass (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper))
      x.1 y.1} {u : C(closedBall (0 : ℂ) 1, shearDiagram.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) K
      (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) x.1 y.1 φ) :
    u = ContinuousMap.const _ x.1 := by
  set D := pointed shearDiagram genus_pos
  set A := data shearDiagram genus_pos
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨N, R, hjoin, hN, hNK⟩ :=
    FurtherTheory.FloerNaturality.exists_isPathJoining_of_isStripFamily A hK
  obtain ⟨F, ⟨-, -, hV, hdiag, -, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, hC⟩ := Continuation.exists_taming A hjoin hN
  obtain ⟨C, hC0, htame⟩ := exists_isTamedField_of_taming A.metric G hV hdiag hC₁
  lift C to NNReal using hC0.le
  have hu' : u ∈ Continuation.discs N (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
      φ := (FurtherTheory.FloerNaturality.continuationModuli_congr (fun s hs t => (hNK s hs t).symm)
        φ).subset hu
  obtain ⟨hs, he⟩ := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds (x := x) (y := y) A
    hjoin hN hu'
  obtain ⟨-, hW, hφ, hsm, heq⟩ := hu'
  obtain rfl : y = x := subsingleton_generator.elim y x
  have := subsingleton_class y y
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine ContinuousMap.ext (eq_const_of_field_of_domain_eq_zero G
    (isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff)) hV hdiag hT hg
    (F := fun z => N (stripTime z) (stripCoordinate z))
    (fun z hz => (hN _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz))
    (fun z hz => htame _ (hC _ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz))) hW hφ hsm heq
    (EN.energy_ball_ne_top hs he) hf fun p hp => ?_).1
  have hW' : IsWhitneyDisk (torus (range ∘ shearDiagram.lower))
      (torus (range ∘ shearDiagram.upper)) y.1 y.1
      (ContinuousMap.const (closedBall (0 : ℂ) 1) y.1) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => y.2.1, fun _ _ _ => y.2.2⟩
  obtain rfl : φ = Quot.mk _ ⟨_, hW'⟩ := Subsingleton.elim _ _
  exact ((hf p hp 0).1 (hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff
    (notMem_of_mem_offCurves hp).1 y.2 (CPT.classEquiv_mk_of_forall_eq y.2 hW' fun _ => rfl))).symm

/-- The strips of a family are the constant ones. -/
theorem mem_continuationModuli_iff {x y : shearDiagram.Generator}
    {φ : WhitneyClass (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper))
      x.1 y.1} {u : C(closedBall (0 : ℂ) 1, shearDiagram.SymProduct)} :
    u ∈ continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) K
        (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) x.1 y.1 φ ↔
      u = ContinuousMap.const _ x.1 := by
  refine ⟨eq_const hK, ?_⟩
  rintro rfl
  obtain rfl : y = x := subsingleton_generator.elim y x
  have hsub := subsingleton_class y y
  have hev : ∀ w ∈ ball (0 : ℂ) 1,
      diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) y.1) w = y.1 := fun w hw => by
    simp [diskExtension, dif_pos (ball_subset_closedBall hw)]
  refine ⟨hK.1, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => y.2.1, fun _ _ _ => y.2.2⟩,
    hsub.elim _ _, contMDiffOn_const.congr hev, fun w hw => ?_⟩
  rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hev).mfderiv_eq, mfderiv_const]
  exact (map_zero _).symm

/-- **The map of complexes of every family is the identity.** -/
theorem continuationChainMap_eq_id (f : Flavour) (s : baseSphere.SpinClass) :
    continuationChainMap shearDiagram f s K = LinearMap.id := by
  have : Subsingleton (shearDiagram.spinGenerators s) :=
    ⟨fun p q => Subtype.ext (subsingleton_generator.elim p.1 q.1)⟩
  refine NaturalityContinuationSanity.continuationChainMap_eq_id _ f s _ fun x y k => ?_
  refine Eq.trans ?_ (continuationCount_shear x.1 y.1 k)
  unfold continuationCount
  simp only [mem_continuationModuli_iff hK, mem_continuationModuli_iff isStripFamily_shear]

end Family

/-- The path that stays at a structure of the moving family joins itself to itself. -/
theorem isPathJoining_const (r : ℝ) :
    Continuation.IsPathJoining (fun _ : ℝ => shearPath (Real.smoothTransition r))
      (shearPath (Real.smoothTransition r)) (shearPath (Real.smoothTransition r)) 1 where
  isPath _ := (isNearlySymmetricPathFor_shearPath _).1
  eq_bot _ _ := rfl
  eq_top _ _ := rfl
  contDiffOn x₀ := by
    have h : ContDiff ℝ ∞ fun a : ℝ × (ℝ × (Fin 1 → ℂ)) => ((r, a.2) : ℝ × (ℝ × (Fin 1 → ℂ))) :=
      contDiff_const.prodMk contDiff_snd
    exact (isPathJoining_shear.contDiffOn x₀).comp h.contDiffOn fun _ ha => ⟨mem_univ _, ha.2⟩

/-- The constant family at a structure of the moving family is a strip family. -/
theorem isStripFamily_const (r : ℝ) :
    IsStripFamily (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper) shearDiagram.marked
      shearDiagram.nearDiagonal shearDiagram.metric univ (shearPath r) (shearPath r) 1
      fun s _ => shearPath r s :=
  (NaturalityContinuationSanity.isStripFamily_const_iff
    shearDiagram.exists_isNearlySymmetric.choose_spec.1).2
    ⟨isNearlySymmetricPathFor_shearPath r, fun _ _ => trivial⟩

/-- The moduli spaces are cut out transversally at the structures of the moving family. -/
theorem isTransverse (r : ℝ) :
    GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ shearDiagram.lower)
      (range ∘ shearDiagram.upper) (shearPath (Real.smoothTransition r)) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hK : (data shearDiagram genus_pos).IsPath (shearPath (Real.smoothTransition r)) :=
    isNearlySymmetricPathFor_shearPath _
  have h := isPathJoining_const r
  refine GenericPaths.isTransverseStripFamily_const_iff.1
    (FloerTheory.ContinuationEdge.isTransverseStripFamily (p := 3) (data shearDiagram genus_pos)
    (by norm_num) ENNReal.ofNat_ne_top h (fun _ => hK)
    { tamed := fun _ => shearDiagram.isTamedPath hK
      eq_bot := fun _ _ => rfl
      eq_top := fun _ _ => rfl
      contDiffOn := h.contDiffOn
      straightα := fun _ _ hz =>
        TorusChart.exists_straightening_lower (data shearDiagram genus_pos).toNearlySymmetricData
          hK hz
      straightβ := fun _ _ hz =>
        TorusChart.exists_straightening_upper (data shearDiagram genus_pos).toNearlySymmetricData
          hK hz } fun a b φ u hu ⟨z, z', hne⟩ => ?_)
  exact absurd (by rw [eq_const (x := a) (y := b) (isStripFamily_const _) hu]; rfl) hne

/-- **The nearly symmetric structures** are a neighbourhood as in the theorem on boundary
degenerations: they are contractible and the torus has no spheres. -/
theorem isNeighbourhoodFor : GenericPaths.IsNeighbourhoodFor shearDiagram
    {F | IsNearlySymmetric (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
      shearDiagram.marked shearDiagram.nearDiagonal shearDiagram.metric F} := by
  obtain ⟨J₀, hd, hJ₀⟩ := shearDiagram.exists_isNearlySymmetric
  refine ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩,
    shearField_zero ▸ ⟨hd, isNearlySymmetricPathFor_shearPath 0⟩, ?_,
    TorusSpheres.isSphereFree _ _ _ _⟩
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ)
      shearDiagram.SymProduct | IsNearlySymmetric (range ∘ shearDiagram.lower)
        (range ∘ shearDiagram.upper) shearDiagram.marked shearDiagram.nearDiagonal
        shearDiagram.metric F} =
      NearlySymmetricContractible.structures shearDiagram.nearDiagonal
        shearDiagram.metric)).contractibleSpace

/-- **The structures of the moving family are generic paths.** -/
theorem mem_genericPaths (r : ℝ) :
    shearPath (Real.smoothTransition r) ∈ GenericPaths shearDiagram := by
  obtain ⟨J₀, hd, -⟩ := shearDiagram.exists_isNearlySymmetric
  exact ⟨isNearlySymmetricPathFor_shearPath _,
    ⟨_, isNeighbourhoodFor, fun _ _ => ⟨hd, isNearlySymmetricPathFor_shearPath _⟩⟩, isTransverse r⟩

/-- The two paths differ. -/
theorem shearPath_ne : shearPath 0 ≠ shearPath 1 := fun h =>
  zero_ne_one (shearField_crossing_injective (congrFun (congrFun h 0) TorusShear.crossing))

/-- The three-sphere based at the basepoint of the diagram. -/
abbrev sphere : BasedThreeManifold :=
  { baseSphere with basepoint := shearDiagram.inclusion shearDiagram.basepoint }

/-- The crossing of the two circles has every structure of the sphere. -/
theorem spinGenerators_eq_univ (s : sphere.SpinClass) : shearDiagram.spinGenerators s = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨t, ht⟩ := SpinClass.exists_mem_spinGenerators (D := shearDiagram)
    (CliffordGradient.isCompatibleField
      (FloerTheory.StabilisationValue.range_torusEmbed_lowerCircle 0)
      (FloerTheory.StabilisationValue.range_torusEmbed_upperCircle 0)) x
  rwa [SphereVectorField.subsingleton_vectorFieldClass.elim s t]

/-- The vertex of the diagram at the complex structure. -/
def vertex (f : Flavour) (s : sphere.SpinClass) : FloerVertex sphere f s :=
  ⟨shearDiagram, shearPath 0, rfl, ConjugateTorus.isAdmissibleFor_of_marked shearDiagram rfl f s,
    Real.smoothTransition.zero ▸ mem_genericPaths 0⟩

/-- No class of discs at the crossing has index one, so no disc is counted. -/
theorem levelCount_eq_zero (J : shearDiagram.StructurePath) (x y : shearDiagram.Generator)
    (k : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
      shearDiagram.basepoint J (x : shearDiagram.SymProduct) y.1 k = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact VanishingDifferential.diskCount_eq_zero _
      (FloerTheory.StabilisedVertexValues.not_hasClassMaslovIndex_one ⟨x.1, x.2⟩ ⟨y.1, y.2⟩) _

/-- The differential vanishes at every vertex on the diagram. -/
theorem chainDifferential_eq_zero {f : Flavour} {s : sphere.SpinClass}
    {J : shearDiagram.StructurePath} (hb had) (hJ : J ∈ GenericPaths shearDiagram) :
    (⟨shearDiagram, J, hb, had, hJ⟩ : FloerVertex sphere f s).chainDifferential = 0 := by
  have hc : (fun (a b : shearDiagram.spinGenerators s) => levelCount SymmetricProductSpace.mk
      (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper) shearDiagram.basepoint J
      (a.1 : shearDiagram.SymProduct) (b.1 : shearDiagram.SymProduct)) = fun _ _ _ => 0 :=
    funext fun a => funext fun b => funext (levelCount_eq_zero J a.1 b.1)
  show levelDifferential _ f.levels = 0
  exact (congrArg (fun c => levelDifferential c f.levels) hc).trans
    (Finsupp.lhom_ext fun p r => by simp [levelDifferential])

/-- **The continuation maps of complexes to a path that a regular family reaches** are the identity
alone, `[y, i] ↦ [y, i]` for the crossing `y`. -/
theorem isContinuationChainMap_iff {f : Flavour} {s : sphere.SpinClass}
    {J : shearDiagram.StructurePath} (hJ : J ∈ GenericPaths shearDiagram) {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearDiagram.SymProduct}
    (hK : IsStripFamily (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
      shearDiagram.marked shearDiagram.nearDiagonal shearDiagram.metric univ (shearPath 0) J T K)
    (hr : IsRegularStripFamily (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper) K)
    (φ : (vertex f s).Chains →ₗ[ZMod 2] (vertex f s).Chains) :
    IsContinuationChainMap (vertex f s) J hJ φ ↔ φ = LinearMap.id := by
  have h0 : (vertex f s).chainDifferential = 0 := chainDifferential_eq_zero _ _ _
  have h1 : ({ vertex f s with path := J, mem_generic := hJ } :
      FloerVertex sphere f s).chainDifferential = 0 := chainDifferential_eq_zero _ _ hJ
  constructor
  · rintro ⟨U, -, T, K, hK, -, -, -, H, -, hH⟩
    rw [h0, h1, LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at hH
    exact (sub_eq_zero.1 hH).trans (continuationChainMap_eq_id hK f s)
  · rintro rfl
    have hU : IsEquivariantChainMap (vertex f s).chainU (vertex f s).chainDifferential
        ({ vertex f s with path := J, mem_generic := hJ } : FloerVertex sphere f s).chainU
        ({ vertex f s with path := J, mem_generic := hJ } :
          FloerVertex sphere f s).chainDifferential LinearMap.id := by
      rw [h0, h1]
      exact ⟨rfl, rfl⟩
    refine ⟨_, isNeighbourhoodFor, T, K,
      ⟨hK.1, fun s hs t => ⟨⟨(hK.2 s hs t).1.1, (hK.2 s hs t).1.1⟩, (hK.2 s hs t).2⟩⟩, hr, hU, ?_, 0,
      rfl, ?_⟩
    · exact (continuationChainMap_eq_id hK f s).symm ▸ hU
    · rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
      exact sub_eq_zero.2 (continuationChainMap_eq_id hK f s).symm

end FurtherNotions.MovedPath
