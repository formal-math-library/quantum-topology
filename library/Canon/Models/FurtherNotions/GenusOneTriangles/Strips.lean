/-
The strips of an arbitrary family on the torus diagram of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.StripJoining
import Canon.Lemmas.FloerTheory.Naturality.System.TorusEdge
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Bounds

/-!
# Strips on the torus diagram

All classes of strips at the one crossing of the diagram of genus one of the three-sphere have
domain zero.  So every strip of every family of nearly symmetric structures is constant, and the
map of complexes of each family is the identity.

## Main results

* `FurtherNotions.GenusOneTriangles.mem_continuationModuli_iff`: the strips.
* `FurtherNotions.GenusOneTriangles.continuationChainMap_eq_id`: the map of complexes.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherNotions.GenusOneTriangles

open StabilisationExample (baseSphere stabilisedBase)

/-- The diagram has genus one. -/
theorem genus_pos : 0 < stabilisedBase.genus + 1 - 1 := Nat.one_pos

variable {U : Set (EndomorphismField 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ)
    stabilisedBase.SymProduct)}
  {J J' : stabilisedBase.StructurePath} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ) stabilisedBase.SymProduct}
  (hK : IsStripFamily (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper)
    stabilisedBase.marked stabilisedBase.nearDiagonal stabilisedBase.metric U J J' T K)
include hK

/-- Every strip of a family is constant. -/
theorem eq_const {x y : stabilisedBase.Generator}
    {φ : WhitneyClass (torus (range ∘ stabilisedBase.lower)) (torus (range ∘ stabilisedBase.upper))
      x.1 y.1} {u : C(closedBall (0 : ℂ) 1, stabilisedBase.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ) K
      (torus (range ∘ stabilisedBase.lower)) (torus (range ∘ stabilisedBase.upper)) x.1 y.1 φ) :
    u = ContinuousMap.const _ x.1 := by
  set D := pointed stabilisedBase genus_pos
  set A := data stabilisedBase genus_pos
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
  obtain rfl : y = x := Subtype.ext ((StabilisedVertex.coe_generator y).trans
    (StabilisedVertex.coe_generator x).symm)
  have := FloerTheory.NaturalitySystem.subsingleton_whitneyClass_stabilisedBase y y
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine ContinuousMap.ext (eq_const_of_field_of_domain_eq_zero G
    (isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff)) hV hdiag hT hg
    (F := fun z => N (stripTime z) (stripCoordinate z))
    (fun z hz => (hN _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz))
    (fun z hz => htame _ (hC _ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz))) hW hφ hsm heq
    (EN.energy_ball_ne_top hs he) hf fun p hp => ?_).1
  have hW' : IsWhitneyDisk (torus (range ∘ stabilisedBase.lower))
      (torus (range ∘ stabilisedBase.upper)) y.1 y.1 (ContinuousMap.const (closedBall (0 : ℂ) 1) y.1) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => y.2.1, fun _ _ _ => y.2.2⟩
  obtain rfl : φ = Quot.mk _ ⟨_, hW'⟩ := Subsingleton.elim _ _
  exact ((hf p hp 0).1 (hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff
    (notMem_of_mem_offCurves hp).1 y.2 (CPT.classEquiv_mk_of_forall_eq y.2 hW' fun _ => rfl))).symm

/-- The strips of a family are the constant ones. -/
theorem mem_continuationModuli_iff {x y : stabilisedBase.Generator}
    {φ : WhitneyClass (torus (range ∘ stabilisedBase.lower)) (torus (range ∘ stabilisedBase.upper))
      x.1 y.1} {u : C(closedBall (0 : ℂ) 1, stabilisedBase.SymProduct)} :
    u ∈ continuationModuli 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ) K
        (torus (range ∘ stabilisedBase.lower)) (torus (range ∘ stabilisedBase.upper)) x.1 y.1 φ ↔
      u = ContinuousMap.const _ x.1 := by
  refine ⟨eq_const hK, ?_⟩
  rintro rfl
  obtain rfl : y = x := Subtype.ext ((StabilisedVertex.coe_generator y).trans
    (StabilisedVertex.coe_generator x).symm)
  have hsub := FloerTheory.NaturalitySystem.subsingleton_whitneyClass_stabilisedBase y y
  have hev : ∀ w ∈ ball (0 : ℂ) 1, diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) y.1) w =
      y.1 := fun w hw => by simp [diskExtension, dif_pos (ball_subset_closedBall hw)]
  refine ⟨hK.1, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => y.2.1, fun _ _ _ => y.2.2⟩,
    hsub.elim _ _, contMDiffOn_const.congr hev, fun w hw => ?_⟩
  rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hev).mfderiv_eq, mfderiv_const]
  exact (map_zero _).symm

/-- **The map of complexes of every family is the identity.** -/
theorem continuationChainMap_eq_id (f : Flavour) (s : baseSphere.SpinClass) :
    continuationChainMap stabilisedBase f s K = LinearMap.id := by
  have hK₀ := (NaturalityContinuationSanity.isStripFamily_const_iff (T := 1)
    stabilisedBase.exists_isNearlySymmetric.choose_spec.1).2
    (⟨StabilisedVertex.isNearlySymmetricPathFor, fun _ _ => trivial⟩ :
      StabilisedVertex.path ∈ nearlySymmetricPaths SymmetricProductSpace.mk
        stabilisedBase.nearDiagonal stabilisedBase.metric univ)
  have := StabilisedVertex.subsingleton_spinGenerators s
  refine NaturalityContinuationSanity.continuationChainMap_eq_id _ f s _ fun x y k => ?_
  refine Eq.trans ?_ (StabilisedVertex.continuationCount_eq x.1 y.1 k)
  unfold continuationCount
  simp only [mem_continuationModuli_iff hK, mem_continuationModuli_iff hK₀]

end FurtherNotions.GenusOneTriangles

end
