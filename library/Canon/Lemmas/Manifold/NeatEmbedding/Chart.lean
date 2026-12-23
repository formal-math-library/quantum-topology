/-
An embedding in a half space, read in a chart.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Embeddings in a half space, read in a chart

Let `e` be an immersion of a manifold with boundary in the half space `{z | 0 ≤ z 0}` of a Euclidean
space under which exactly the boundary lies on the hyperplane `z 0 = 0`, and the first coordinate is
regular there.  In a chart the map extends smoothly across the boundary, its first coordinate is
that of the chart times a positive function, and its differences are those of the points under a
smooth family of injective linear maps.

## Main result

* `Manifold.exists_neatChart`
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The differences of a smooth map are those of the points under a smooth family of linear maps. -/
theorem exists_meanDifferential {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {f : V → W} (hf : ContDiff ℝ ∞ f) :
    ∃ K : V × V → V →L[ℝ] W, ContDiff ℝ ∞ K ∧ (∀ x y, K (x, y) (y - x) = f y - f x) ∧
      ∀ x, K (x, x) = fderiv ℝ f x := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine ⟨fun q => ∫ s in (0 : ℝ)..1, fderiv ℝ f (q.1 + s • (q.2 - q.1)),
    contDiff_intervalIntegral_of_contDiff
      (ψ := fun (q : V × V) (s : ℝ) => fderiv ℝ f (q.1 + s • (q.2 - q.1)))
      (hD.comp (contDiff_fst.fst.add (contDiff_snd.smul (contDiff_fst.snd.sub contDiff_fst.fst)))),
    fun x y => ?_, fun x => by simp⟩
  have h := Hadamard.meanFDeriv_apply (f := fun v => f (x + v))
    (hf.comp (contDiff_const.add contDiff_id)) (y - x)
  simpa only [Hadamard.meanFDeriv, fderiv_comp_add_left, add_sub_cancel, add_zero] using h

variable {n N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The differential of a map on the manifold, read in a chart, is its differential at the point
after a bijection. -/
theorem exists_bijective_fderivWithin_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : M → V} {x₀ p : M} (hp : p ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (hh : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, V) h p) :
    ∃ A : EuclideanSpace ℝ (Fin (n + 1)) → TangentSpace (𝓡∂ (n + 1)) p, Bijective A ∧
      ∀ v, fderivWithin ℝ (h ∘ (extChartAt (𝓡∂ (n + 1)) x₀).symm) (range (𝓡∂ (n + 1)))
        (extChartAt (𝓡∂ (n + 1)) x₀ p) v = mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) h p (A v) := by
  have hx := (extChartAt (𝓡∂ (n + 1)) x₀).map_source hp
  have hs := (extChartAt (𝓡∂ (n + 1)) x₀).left_inv hp
  have h1 := hh.hasMFDerivAt
  have h2 := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1)) hx).hasMFDerivWithinAt
  have h3 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡∂ (n + 1)) hx
  refine ⟨fun v => mfderivWithin (𝓡 (n + 1)) (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) x₀).symm
    (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x₀ p) v, h3.bijective, fun v => ?_⟩
  rw [← hs] at h1
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] V := (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) h
    ((extChartAt (𝓡∂ (n + 1)) x₀).symm (extChartAt (𝓡∂ (n + 1)) x₀ p))).comp
      (mfderivWithin (𝓡 (n + 1)) (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) x₀).symm
        (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x₀ p))
  have h4 : HasFDerivWithinAt (h ∘ (extChartAt (𝓡∂ (n + 1)) x₀).symm) L (range (𝓡∂ (n + 1)))
      (extChartAt (𝓡∂ (n + 1)) x₀ p) :=
    (h1.comp_hasMFDerivWithinAt (extChartAt (𝓡∂ (n + 1)) x₀ p) h2).hasFDerivWithinAt
  rw [h4.fderivWithin ((𝓡∂ (n + 1)).uniqueDiffOn _ (mem_range_self _))]
  exact congrArg (fun q =>
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) h q : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] V)
      (mfderivWithin (𝓡 (n + 1)) (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) x₀).symm
        (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x₀ p) v)) hs

variable {e : M → EuclideanSpace ℝ (Fin (N + 1))}

/-- **A neat embedding in a chart.**  Near the image of `p` the map `e` read in the chart at `x₀` is
the restriction of a smooth map `f`.  Differences of `f` are those of the points under the smooth
injective linear maps `K`, and the first coordinate of `f` is the one of the chart times the
positive function `g`. -/
theorem exists_neatChart (he : ContMDiff (𝓡∂ (n + 1)) (𝓡 (N + 1)) ∞ e)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡 (N + 1)) e x)) (h0 : ∀ x, 0 ≤ e x 0)
    (hb : ∀ x, e x 0 = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x)
    (hbd : ∀ x, (𝓡∂ (n + 1)).IsBoundaryPoint x →
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun y => e y 0) x ≠ 0) {x₀ p : M}
    (hp : p ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    ∃ (f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (N + 1)))
      (K : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)))
      (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (δ : ℝ),
      0 < δ ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ g ∧
      (∀ x y, K (x, y) (y - x) = f y - f x) ∧
      (∀ x ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ p) δ, 0 < g x ∧ f x 0 = x 0 * g x ∧
        ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ p) δ, Injective (K (x, y))) ∧
      ∀ x ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ p) δ ∩ range (𝓡∂ (n + 1)),
        x ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
          f x = e ((extChartAt (𝓡∂ (n + 1)) x₀).symm x) := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I x₀
  set c := φ p
  have hrange : range I = {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  have hc : c ∈ range I := mem_range_self _
  -- the map in the chart, extended across the boundary
  have heφ : ContDiffOn ℝ ∞ (e ∘ φ.symm) φ.target :=
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  obtain ⟨U, hU, hcU, hUφ⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin' (I := I) hp)
  obtain ⟨f₁, O, hO, hcO, hf₁, hf₁e⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (x := c) (U := U)
    (heφ.mono fun y hy => hUφ ⟨hy.1, by rw [hrange]; exact hy.2⟩) (hU.mem_nhds hcU)
  obtain ⟨f, hf, hff₁⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (g := f₁) (p := c)
    (eventually_of_mem (hO.mem_nhds hcO) fun y hy => hf₁.contDiffAt (hO.mem_nhds hy))
  have hfe : ∀ᶠ x in 𝓝 c, x ∈ range I → x ∈ φ.target ∧ f x = e (φ.symm x) := by
    filter_upwards [hff₁, hU.mem_nhds hcU, hO.mem_nhds hcO] with x h1 h2 h3 h4
    exact ⟨hUφ ⟨h2, h4⟩, h1.trans (hf₁e x h3 (by rw [hrange] at h4; exact h4))⟩
  have hfe' : f =ᶠ[𝓝[range I] c] e ∘ φ.symm := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hfe, self_mem_nhdsWithin] with x h1 h2
    exact (h1 h2).2
  obtain ⟨K, hK, hKf, hKd⟩ := exists_meanDifferential hf
  have hfd : Injective (fderiv ℝ f c) := by
    obtain ⟨A, hA, hAe⟩ := exists_bijective_fderivWithin_eq hp (he.mdifferentiableAt (by simp))
    rw [← (hf.differentiable (by simp) c).fderivWithin (I.uniqueDiffOn c hc),
      hfe'.fderivWithin_eq_of_mem hc, funext hAe]
    exact (hd p).comp hA.1
  have hKi : ∀ᶠ q in 𝓝 (c, c), Injective (K q) := by
    refine hK.continuous.continuousAt.eventually_mem
      (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    rwa [mem_ofPred_eq, hKd]
  have hcx : φ.symm c = p := φ.left_inv hp
  have hps : p ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
    rwa [← extChartAt_source (I := I)]
  -- the first coordinate
  have hg : ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ᶠ x in 𝓝 c, 0 < g x ∧ f x 0 = x 0 * g x := by
    have hf0 : ContDiff ℝ ∞ fun x => f x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (N + 1))).contDiff.comp hf
    rw [hrange] at hc
    rcases (show (0 : ℝ) ≤ c 0 from hc).eq_or_lt with hc0 | hc0
    · -- a boundary point
      let u : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
      let π : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun x => x - x 0 • u
      have hπ : ContDiff ℝ ∞ π := contDiff_id.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.smul contDiff_const)
      have hπc : π c = c := by simp [π, ← hc0]
      have hπ0 : ∀ x, π x 0 = 0 := fun x => by simp [π, u]
      let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x => K (π x, x) u 0
      have hg : ContDiff ℝ ∞ g := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (N + 1))).contDiff.comp
        ((hK.comp (hπ.prodMk contDiff_id)).clm_apply contDiff_const)
      have hgf : ∀ᶠ x in 𝓝 c, f x 0 = x 0 * g x := by
        have h1 : Tendsto π (𝓝 c) (𝓝 c) := by simpa [hπc] using hπ.continuous.tendsto c
        filter_upwards [h1.eventually hfe] with x hx
        obtain ⟨h2, h3⟩ := hx (by rw [hrange]; exact (hπ0 x).ge)
        have h4 : f (π x) 0 = 0 := by
          rw [h3, hb, HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := x₀)
            (by rw [← extChartAt_source (I := I)]; exact φ.map_target h2)]
          exact (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z 0) (φ.right_inv h2)).trans
            (hπ0 x)
        have h5 := congrArg (fun z : EuclideanSpace ℝ (Fin (N + 1)) => z 0) (hKf (π x) x)
        have h6 : x - π x = x 0 • u := by simp [π]
        simpa [h6, h4] using h5.symm
      refine ⟨g, hg, ?_⟩
      have hgc : 0 < g c := by
        refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_
        · have hl : Tendsto (fun t : ℝ => c + t • u) (𝓝[>] 0) (𝓝 c) := by
            have : Continuous fun t : ℝ => c + t • u := by fun_prop
            simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
          obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ := ((((hl.eventually hgf).and (hl.eventually hfe)).and
            (hl.eventually (hg.continuous.continuousAt.eventually_mem
              (isOpen_Iio.mem_nhds h)))).and self_mem_nhdsWithin).exists
          have ht0 : (c + t • u) 0 = t := by simp [u, ← hc0]
          have h4 := h0 (φ.symm (c + t • u))
          rw [← (h2 (by rw [hrange, mem_ofPred_eq, ht0]; exact (mem_Ioi.1 ht).le)).2, h1, ht0] at h4
          exact absurd h4 (not_le.2 (mul_neg_of_pos_of_neg ht h3))
        · refine hbd p ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hps).2 hc0.symm) ?_
          have h1 : HasFDerivAt (fun x => f x 0)
              (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) c := by
            have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt (x := c)).mul
              (hg.differentiable (by simp) c).hasFDerivAt
            refine (h2.congr_of_eventuallyEq hgf).congr_fderiv ?_
            simp [← hc0, ← h]
          have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => e y 0) p :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (N + 1))).contDiff.contMDiff.comp
              he).mdifferentiableAt (by simp)
          have h3 : (fun x => f x 0) =ᶠ[𝓝[range I] c] (fun y => e y 0) ∘ φ.symm :=
            hfe'.fun_comp fun z : EuclideanSpace ℝ (Fin (N + 1)) => z 0
          obtain ⟨A, hA, hAe⟩ := exists_bijective_fderivWithin_eq hp h2
          refine ContinuousLinearMap.ext fun w => ?_
          obtain ⟨v, rfl⟩ := hA.2 w
          refine (hAe v).symm.trans ?_
          rw [← h3.fderivWithin_eq_of_mem (mem_range_self _),
            h1.differentiableAt.fderivWithin (I.uniqueDiffOn c (mem_range_self _)), h1.fderiv]
          rfl
      exact (hg.continuous.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hgc)).and hgf
    · -- an interior point
      have h1 : 0 < f c 0 := by
        rw [(hfe.self_of_nhds (mem_range_self _)).2, hcx]
        exact (h0 p).lt_of_ne fun h => hc0.ne'
          ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hps).1 ((hb p).1 h.symm))
      have hpos : ∀ᶠ x : EuclideanSpace ℝ (Fin (n + 1)) in 𝓝 c, 0 < x 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds hc0)
      obtain ⟨g, hg, hgf⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
        (g := fun x : EuclideanSpace ℝ (Fin (n + 1)) => f x 0 / x 0) (p := c)
        (hpos.mono fun x hx => hf0.contDiffAt.div
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.contDiffAt hx.ne')
      refine ⟨g, hg, ?_⟩
      filter_upwards [hgf, hpos, hf0.continuous.continuousAt.eventually_mem
        (isOpen_Ioi.mem_nhds h1)] with x h2 h3 h4
      rw [h2]
      exact ⟨div_pos h4 h3, (mul_div_cancel₀ _ h3.ne').symm⟩
  obtain ⟨g, hg, hgf⟩ := hg
  rw [nhds_prod_eq] at hKi
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hKi
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 (hfe.and (hgf.and (hpa.and hpb)))
  exact ⟨f, K, g, δ, hδ, hf, hK, hg, hKf, fun x hx => ⟨(hsub x hx).2.1.1, (hsub x hx).2.1.2,
    fun y hy => hpab (hsub x hx).2.2.1 (hsub y hy).2.2.2⟩, fun x hx => (hsub x hx.1).1 hx.2⟩

end Manifold
