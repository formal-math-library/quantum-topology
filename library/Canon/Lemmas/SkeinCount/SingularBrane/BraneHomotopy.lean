/-
Maps of manifolds with boundary two copies of a Lagrangian are homotopic to chains of branes.
-/
import Canon.Lemmas.Manifold.GermHomotopy
import Canon.Lemmas.Manifold.ProperCollar
import Canon.Lemmas.Manifold.RelativeSmoothing
import Canon.Lemmas.SkeinCount.SingularBrane.DualField
import Canon.Lemmas.SkeinCount.SingularBrane.Sheet

/-!
# Chains of branes from proper maps

Let `L` be a closed Lagrangian in a symplectic sixfold, and `W` a four-manifold with boundary two
copies of `L`.  A proper map of `W` that is the inclusion of `L` on them is properly homotopic,
relative to the boundary, to the four-chain of a brane.

## Main results

* `SkeinsOnBranes.exists_braneHomotopy`: the homotopy.
-/

open AlgebraicTopology Function Manifold Set Topology
open scoped ContDiff

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **Chains of branes from proper maps**: a proper map `F` of a four-manifold `W` that is the
inclusion of the Lagrangian on the two copies of it in the boundary is properly homotopic, relative
to the boundary, to a smooth map that starts along the rays and is transverse elsewhere. -/
theorem exists_braneHomotopy {i : C(M, X)} (hi : IsClosedEmbedding i)
    (h : σ.IsLagrangianEmbedding (𝓡 3) i) (T : CotangentTube σ (𝓡 3) i)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      fun m : M => TangentSpace (𝓡 3) m) {ξ : ∀ m : M, TangentSpace (𝓡 3) m}
    (hξ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m : M => (⟨m, ξ m⟩ : TangentBundle (𝓡 3) M))
    (hξ' : Transverse (𝓡 3) (𝓡 3) (𝓡 3).tangent
      (fun m => (⟨m, ξ m⟩ : TangentBundle (𝓡 3) M)) fun m => ⟨m, 0⟩)
    {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {j : M ⊕ M → W}
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hje : IsEmbedding j)
    (hjd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x)) (hjb : range j = (𝓡∂ 4).boundary W)
    {F : C(W, X)} (hF : IsProperMap F) (hFj : ∀ b, F (j b) = i (Sum.elim id id b)) :
    ∃ G : C(unitInterval × W, X), IsProperMap G ∧ (∀ w, G (0, w) = F w) ∧
      (∀ t b, G (t, j b) = i (Sum.elim id id b)) ∧
      ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (fun w => G (1, w)) ∧
      StartsAlongCovectors σ i (fun m => g.inner m (ξ m)) (fun w => G (1, w)) j ∧
      (∀ w ∉ range j, ∀ m, G (1, w) = i m →
        Surjective (sumDeriv (𝓡∂ 4) (𝓡 3) 𝓘(ℝ, E) (fun w => G (1, w)) i w m)) ∧
      ∀ b, ∀ᶠ w in 𝓝 (j b), w ∉ range j → ∀ m, G (1, w) = i m → ξ m = 0 := by
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have : SecondCountableTopology M := hi.isEmbedding.secondCountableTopology
  have hjc : IsClosed (range j) := hjb ▸ ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  -- the map near the boundary
  obtain ⟨f, V, hV, hjV, hf, hfj, hfs, hfV⟩ : ∃ (f : W → X) (V : Set W), IsOpen V ∧ (∀ b, j b ∈ V) ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, E) ∞ f V ∧ (∀ b, f (j b) = i (Sum.elim id id b)) ∧
      StartsAlongCovectors σ i (fun m => g.inner m (ξ m)) f j ∧
      ∀ w ∈ V, w ∉ range j → ∀ m, f w = i m →
        ξ m = 0 ∧ Surjective (sumDeriv (𝓡∂ 4) (𝓡 3) 𝓘(ℝ, E) f i w m) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨F, ∅, isOpen_empty, isEmptyElim, fun w hw => hw.elim, isEmptyElim, isEmptyElim,
        fun w hw => hw.elim⟩
    obtain ⟨c, hc, hinj, hcj, -⟩ := exists_collar_of_sigmaCompact (m := 3) (I := 𝓡 3) (by simp)
      hj hje hjd hjb
    obtain rfl : (fun b => c (halfLineMk 0, b)) = j := funext hcj
    obtain ⟨f, V, hV, hjV, hfc, hf, hfs, hfV⟩ := exists_sheet h T (contMDiff_dualField g hξ)
      (transverse_dualField g hξ hξ') hc hinj
    refine ⟨f, V, hV, hjV, hf, fun b => ?_, hfs,
      fun w hw hwj m hm => (hfV w hw hwj m hm).imp_left (inner_eq_zero_iff g).1⟩
    rw [hfc, halfLineCoord_mk_of_nonneg le_rfl, mul_zero, zero_smul]
    exact T.apply_zero _
  obtain ⟨O, hO, hFO, hp⟩ := exists_isOpen_isProperMap (E := E) hF
  -- first the germ at the boundary
  obtain ⟨G₀, h0₀, h1₀, hO₀, hj₀⟩ := exists_homotopy_eventuallyEq (E := E) F hjc (f := f)
    (Filter.mem_of_superset (hV.mem_nhdsSet.2 (range_subset_iff.2 hjV)) fun w hw =>
      (hf.contMDiffAt (hV.mem_nhds hw)).continuousAt)
    (by rintro _ ⟨b, rfl⟩; exact (hfj b).trans (hFj b).symm) hO hFO
  let F₁ : C(W, X) := homotopySlice G₀ 1
  obtain ⟨U, hU, hjU, hUV, hUf⟩ : ∃ U : Set W, IsOpen U ∧ range j ⊆ U ∧ U ⊆ V ∧
      ∀ w ∈ U, F₁ =ᶠ[𝓝 w] f :=
    ⟨interior {w | F₁ w = f w} ∩ V, isOpen_interior.inter hV,
      subset_inter (subset_interior_iff_mem_nhdsSet.2 h1₀) (range_subset_iff.2 hjV),
      inter_subset_right, fun w hw => mem_interior_iff_mem_nhds.1 hw.1⟩
  obtain ⟨u, hu, hju, huU⟩ := normal_exists_closure_subset hjc hU hjU
  -- then general position away from it
  obtain ⟨G₁, -, h0₁, hO₁, hC₁, hs₁, hd₁, ht₁⟩ := exists_properHomotopy_transverse
    (isProperMap_homotopySlice (hp G₀ hO₀) 1) (isClosed_closure (s := u))
    (hjb ▸ hju.trans subset_closure)
    (Filter.mem_of_superset (hU.mem_nhdsSet.2 huU) fun w hw =>
      (hf.contMDiffAt (hV.mem_nhds (hUV hw))).congr_of_eventuallyEq (hUf w hw))
    hO (fun w => hO₀ (1, w)) h.1.contMDiff
  let F₂ : C(W, X) := homotopySlice G₁ 1
  let H₀ : F.Homotopy F₁ := ⟨G₀, h0₀, fun _ => rfl⟩
  let H₁ : F₁.Homotopy F₂ := ⟨G₁, h0₁, fun _ => rfl⟩
  have hH (p : unitInterval × W) :
      (∃ t, H₀.trans H₁ p = G₀ (t, p.2)) ∨ ∃ t, H₀.trans H₁ p = G₁ (t, p.2) := by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  have hOH (p : unitInterval × W) : (p.2, H₀.trans H₁ p) ∈ O := by
    obtain ⟨t, h⟩ | ⟨t, h⟩ := hH p
    · exact h ▸ hO₀ (t, p.2)
    · exact h ▸ hO₁ (t, p.2)
  have h2 : (fun w => (H₀.trans H₁).toContinuousMap (1, w)) = F₂ := funext (H₀.trans H₁).apply_one
  -- near the boundary the map is `f`
  have h3 (w) (hw : w ∈ closure u) : F₂ w = f w := (hC₁ 1 w hw).trans (hUf w (huU hw)).self_of_nhds
  have h4 (w) (hw : w ∈ closure u) : @Eq (EuclideanSpace ℝ (Fin 4) →L[ℝ] E)
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) F₂ w) (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f w) :=
    (hd₁ w hw).trans (hUf w (huU hw)).mfderiv_eq
  refine ⟨(H₀.trans H₁).toContinuousMap, hp _ hOH, (H₀.trans H₁).apply_zero, fun t b => ?_, ?_⟩
  · obtain ⟨s, h⟩ | ⟨s, h⟩ := hH (t, j b)
    · exact h.trans ((hj₀ s _ (mem_range_self b)).trans (hFj b))
    · exact h.trans ((hC₁ s _ (subset_closure (hju (mem_range_self b)))).trans
        ((hj₀ 1 _ (mem_range_self b)).trans (hFj b)))
  have h5 (w) (m : M) (h : (H₀.trans H₁).toContinuousMap (1, w) = i m) : F₂ w = i m :=
    ((H₀.trans H₁).apply_one w).symm.trans h
  rw [h2]
  refine ⟨hs₁, fun b ν hν => ?_, fun w hw m hm => ?_, fun b => ?_⟩
  · obtain ⟨r, hr, h⟩ := hfs b ν hν
    refine ⟨r, hr, fun w => Eq.trans ?_ (h w)⟩
    exact congrArg (fun D : EuclideanSpace ℝ (Fin 4) →L[ℝ] E => σ.toFun (i (Sum.elim id id b))
      ![mfderiv (𝓡 3) 𝓘(ℝ, E) i (Sum.elim id id b) w, -D ν])
        (h4 (j b) (subset_closure (hju (mem_range_self b))))
  · by_cases hu : w ∈ closure u
    · have h6 := (hfV w (hUV (huU hu)) hw m ((h3 w hu).symm.trans (h5 w m hm))).2
      unfold sumDeriv at h6 ⊢
      rwa [h4 w hu]
    · exact ht₁ w hu m (h5 w m hm)
  · filter_upwards [hu.mem_nhds (hju (mem_range_self b))] with w hw hwj m hm
    exact (hfV w (hUV (huU (subset_closure hw))) hwj m
      ((h3 w (subset_closure hw)).symm.trans (h5 w m hm))).1

end SkeinsOnBranes
