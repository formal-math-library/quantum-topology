/-
The branched local parameters of a map to the closed disc.
-/
import Canon.Lemmas.RiemannSurface.BranchedAtlas

/-!
# Parameters of a branched cover of the disc

A nowhere constant map of a compact bordered Riemann surface to the closed disc is inside a power
of a coordinate and has local sections over the circle: it has branched local parameters.  So new
surfaces over the disc may be made from pieces of given ones as topological spaces, and
`HasBranchedParameters.exists_borderedRiemannSurface` gives the complex structure.

## Main results

* `DiscBranchedCover.IsDiscMap.hasBranchedParameters`.
-/

open Complex Set Metric Filter Topology EuclideanHalfSpace
open scoped Manifold ContDiff

noncomputable section

namespace DiscBranchedCover.IsDiscMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {f : X → ℂ}
  (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
include hf hnc

/-- **The parameters.** -/
theorem hasBranchedParameters : HasBranchedParameters f := by
  refine ⟨hf.continuous, hf.norm_le, fun q hq => ?_, fun q hq => ?_⟩
  · have hqb : q ∉ (𝓡∂ 2).boundary X := fun h => hq.ne (hf.norm_boundary q h)
    set e := chartAt (EuclideanHalfSpace 2) q
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
    have hqe : q ∈ e.source := mem_chart_source _ q
    set z₀ := coord e q
    have hpos : 0 < z₀.im := (coord_im_nonneg e q).lt_of_ne'
      fun h => hqb ((coord_im_eq_zero_iff he hqe).1 h)
    have hD : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} ∈ 𝓝 z₀ :=
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_preimage_target e)).mem_nhds
        ⟨hpos, (coord_mem_half e hqe).2⟩
    have hfq : f (param e z₀) = f q := congrArg f (param_coord e hqe)
    have hne : ¬ ∀ᶠ z in 𝓝 z₀, f (param e z) = f (param e z₀) := fun hcon => hnc q <| by
      filter_upwards [((continuousOn_coord e).continuousAt
        (e.open_source.mem_nhds hqe)).eventually hcon, e.open_source.mem_nhds hqe] with s hs hss
      rwa [hfq, param_coord e hss] at hs
    obtain ⟨n, φ, hn, hφ, hφ0, hφd, hpow⟩ := HolomorphicLocalFibres.exists_coordinate_pow
      ((hf.holomorphic e he).analyticAt hD : AnalyticAt ℂ (fun z => f (param e z)) z₀) hne
    have hs := hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv hφd
    set T := hs.toOpenPartialHomeomorph φ
    have hT : (T : ℂ → ℂ) = φ := hs.toOpenPartialHomeomorph_coe
    have hz₀T : z₀ ∈ T.source := hs.mem_toOpenPartialHomeomorph_source
    have h0 : (0 : ℂ) ∈ T.target := by rw [← hφ0, ← hT]; exact T.map_source hz₀T
    have hsymm0 : T.symm 0 = z₀ := by rw [← hφ0, ← hT, T.left_inv hz₀T]
    have hpow' : ∀ᶠ z in 𝓝 z₀, f (param e z) = f q + φ z ^ n :=
      hpow.mono fun z hz => by rw [← hfq]; exact hz
    -- small parameters
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ T.target ∧
        (0 < (T.symm w).im ∧ ofComplex (T.symm w) ∈ e.target) ∧
        f (param e (T.symm w)) = f q + φ (T.symm w) ^ n ∧ ‖f q + w ^ n‖ < 1 := by
      have hc : Tendsto T.symm (𝓝 0) (𝓝 z₀) := hsymm0 ▸ T.continuousAt_symm h0
      have hlt : ∀ᶠ w in 𝓝 (0 : ℂ), ‖f q + w ^ n‖ < 1 :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [zero_pow hn.ne', hq])
      filter_upwards [T.open_target.mem_nhds h0, hc.eventually hD, hc.eventually hpow', hlt]
        with w h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
    refine ⟨n, r, fun w => param e (T.symm w), hn, hr, ?_, ?_, ?_, ?_, fun w hw => ?_⟩
    · exact (continuousOn_param e).comp (T.continuousOn_symm.mono fun w hw => (hsub hw).1)
        fun w hw => (hsub hw).2.1.2
    · intro a ha b hb hab
      have h1 := congrArg (coord e) hab
      rw [coord_param e ⟨(hsub ha).2.1.1.le, (hsub ha).2.1.2⟩,
        coord_param e ⟨(hsub hb).2.1.1.le, (hsub hb).2.1.2⟩] at h1
      exact T.symm.injOn (hsub ha).1 (hsub hb).1 h1
    · show param e (T.symm 0) = q
      rw [hsymm0, param_coord e hqe]
    · have heq : (fun w => param e (T.symm w)) '' ball 0 r =
          e.source ∩ coord e ⁻¹' (T.source ∩ T ⁻¹' ball 0 r) := by
        ext s
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨h1, h2, -, -⟩ := hsub (ball_subset_closedBall hw)
          refine ⟨param_mem_source e ⟨h2.1.le, h2.2⟩, ?_⟩
          show coord e (param e (T.symm w)) ∈ T.source ∩ T ⁻¹' ball 0 r
          rw [coord_param e ⟨h2.1.le, h2.2⟩]
          exact ⟨T.map_target h1, by rw [mem_preimage, T.right_inv h1]; exact hw⟩
        · rintro ⟨hs', hsT, hsw⟩
          refine ⟨T (coord e s), hsw, ?_⟩
          show param e (T.symm (T (coord e s))) = s
          rw [T.left_inv hsT, param_coord e hs']
      rw [heq]
      exact (continuousOn_coord e).isOpen_inter_preimage e.open_source
        (T.isOpen_inter_preimage isOpen_ball)
    · obtain ⟨h1, -, h3, h4⟩ := hsub (ball_subset_closedBall hw)
      refine ⟨?_, h4⟩
      rw [h3, ← hT, T.right_inv h1]
  · have hb := hf.mem_boundary_of_norm_eq_one hnc hq
    obtain ⟨U₁, -, hU₁o, hqU₁, hinj, -⟩ := hf.exists_injOn_of_mem_boundary hnc hb univ_mem
    obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU₁o.mem_nhds hqU₁)
    obtain ⟨U, hUK, hUo, hqU, -, hev⟩ := hf.exists_injOn_of_mem_boundary hnc hb hK
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hev
    set S := ball (f q) r ∩ closedBall (0 : ℂ) 1
    have : Nonempty X := ⟨q⟩
    choose! σ hσU hσf using fun w (hw : w ∈ S) => hsub hw.1 (mem_closedBall_zero_iff.1 hw.2)
    have hqS : f q ∈ S := ⟨mem_ball_self hr, mem_closedBall_zero_iff.2 hq.le⟩
    refine ⟨r, σ, hr, ?_, hinj (hKU (hUK (hσU _ hqS))) hqU₁ (hσf _ hqS), ?_, hσf⟩
    · rw [continuousOn_iff_isClosed]
      intro C hC
      refine ⟨f '' (C ∩ K), ((hC.inter hKc).isCompact.image hf.continuous).isClosed, ?_⟩
      ext w
      constructor
      · rintro ⟨hw, hwS⟩
        exact ⟨⟨σ w, ⟨hw, hUK (hσU w hwS)⟩, hσf w hwS⟩, hwS⟩
      · rintro ⟨⟨p, ⟨hpC, hpK⟩, rfl⟩, hwS⟩
        refine ⟨?_, hwS⟩
        rwa [mem_preimage, hinj (hKU (hUK (hσU _ hwS))) (hKU hpK) (hσf _ hwS)]
    · have himg : σ '' S = U ∩ f ⁻¹' ball (f q) r := by
        ext s
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨hσU w hw, by rw [mem_preimage, hσf w hw]; exact hw.1⟩
        · rintro ⟨hs, hsr⟩
          have hsS : f s ∈ S := ⟨hsr, mem_closedBall_zero_iff.2 (hf.norm_le s)⟩
          exact ⟨f s, hsS, hinj (hKU (hUK (hσU _ hsS))) (hKU (hUK hs)) (hσf _ hsS)⟩
      rw [himg]
      exact hUo.inter (isOpen_ball.preimage hf.continuous)

end DiscBranchedCover.IsDiscMap
