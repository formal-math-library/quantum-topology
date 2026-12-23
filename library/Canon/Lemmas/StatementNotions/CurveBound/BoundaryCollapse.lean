/-
A smooth homotopy that collapses a collar of the boundary of a compact manifold.
-/
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.DifferentialForm.CylinderHomotopy
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.Integral.TangentialStokes

/-!
# The collapse of a collar

The identity of a compact manifold with boundary is smoothly homotopic, relative to the boundary,
to a map that carries a neighbourhood of the boundary into the boundary.  The pull-back of a form
of top degree along this map vanishes on the neighbourhood and has the same integral.

## Main results

* `StatementNotions.exists_contMDiff_collapse`: the homotopy.
* `StatementNotions.pullback_eq_zero_of_eventually_boundary`,
  `StatementNotions.integral_pullback_of_homotopy`: the pull-back of a form of top degree.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

/-- A smooth function that is zero up to `1` and the identity from `2` on. -/
private def smoothCollapse (t : ℝ) : ℝ := Real.smoothTransition (t - 1) * t

private theorem smoothCollapse_of_le {t : ℝ} (ht : t ≤ 1) : smoothCollapse t = 0 := by
  rw [smoothCollapse, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht), zero_mul]

private theorem smoothCollapse_of_ge {t : ℝ} (ht : 2 ≤ t) : smoothCollapse t = t := by
  rw [smoothCollapse, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem smoothCollapse_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothCollapse t :=
  mul_nonneg (Real.smoothTransition.nonneg _) ht

private theorem contDiff_smoothCollapse : ContDiff ℝ ∞ smoothCollapse := by
  show ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t - 1) * t
  exact ContDiff.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    contDiff_id

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- **The collapse of a collar.**  The identity of a compact manifold with boundary is smoothly
homotopic, relative to the boundary, to a map that carries a neighbourhood of the boundary into
the boundary. -/
theorem exists_contMDiff_collapse : ∃ (G : M × ℝ → M) (U : Set M),
    ContMDiff ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) (𝓡∂ (m + 1)) ∞ G ∧ (∀ x, G (x, 0) = x) ∧
      (∀ x ∈ (𝓡∂ (m + 1)).boundary M, ∀ τ, G (x, τ) = x) ∧
      IsOpen U ∧ (𝓡∂ (m + 1)).boundary M ⊆ U ∧
      ∀ x ∈ U, G (x, 1) ∈ (𝓡∂ (m + 1)).boundary M := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  obtain ⟨c, hc, hce, hc0, -⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  have hinj := hce.injective
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  -- the profile at time `τ`
  let φ : ℝ → ℝ → ℝ := fun τ t =>
    (1 - Real.smoothTransition τ) * t + Real.smoothTransition τ * smoothCollapse t
  have hφ0 : ∀ τ t, 0 ≤ t → 0 ≤ φ τ t := fun τ t ht =>
    add_nonneg (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one τ)) ht)
      (mul_nonneg (Real.smoothTransition.nonneg τ) (smoothCollapse_nonneg ht))
  have hφ2 : ∀ τ t, 2 ≤ t → φ τ t = t := fun τ t ht => by
    simp only [φ, smoothCollapse_of_ge ht]
    ring
  have hcoord0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hcont : Continuous halfLineCoord :=
    ContMDiff.continuous (I := 𝓡∂ 1) (I' := 𝓘(ℝ)) (n := ∞) contMDiff_halfLineCoord
  have hopen : IsOpen {q : EuclideanHalfSpace 1 × ((𝓡∂ (m + 1)).boundary M) |
      halfLineCoord q.1 < 1} := isOpen_lt (hcont.comp continuous_fst) continuous_const
  refine ⟨fun p => collarTwist c (φ p.2) p.1, c '' {q | halfLineCoord q.1 < 1},
    ?_, fun x => ?_, fun x hx τ => ?_, hce.isOpenMap _ hopen,
    fun x hx => ⟨(halfLineMk 0, ⟨x, hx⟩), ?_, hc0 ⟨x, hx⟩⟩, ?_⟩
  · -- smoothness
    have hprof : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) (𝓡∂ 1) ∞
        (fun p : EuclideanHalfSpace 1 × ℝ => halfLineMap (φ p.2) p.1) := by
      refine contMDiff_iff_halfLineCoord_comp.2 (ContMDiff.congr (f := fun p =>
        φ p.2 (halfLineCoord p.1)) ?_ fun p => halfLineCoord_map (hφ0 _ _ (halfLineCoord_nonneg _)))
      have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.2 p.1 :=
        ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_snd)).mul
          contDiff_fst).add ((Real.smoothTransition.contDiff.comp contDiff_snd).mul
            (contDiff_smoothCollapse.comp contDiff_fst))
      exact hφ.contMDiff.comp ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space
        contMDiff_snd)
    rintro ⟨w, τ⟩
    by_cases hw : w ∈ range c
    · obtain ⟨q, rfl⟩ := hw
      have hq := hc q
      have h1 : ContMDiffAt ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) ((𝓡∂ 1).prod (𝓡 m)) ∞
          (fun p : M × ℝ => hq.localInverse p.1) (c q, τ) :=
        hq.localInverse_contMDiffAt.comp (c q, τ) contMDiffAt_fst
      refine (hc.contMDiff.contMDiffAt.comp (c q, τ)
        ((hprof.contMDiffAt.comp (c q, τ) (h1.fst.prodMk contMDiffAt_snd)).prodMk
          h1.snd)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.preimage_mem_nhds
        (hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source)] with p hp
      have h2 : c (hq.localInverse p.1) = p.1 := hq.localInverse_right_inv hp
      conv_lhs => rw [← h2]
      exact collarTwist_apply hinj _ _
    · have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ 2}) :=
        isClosed_image_halfLineCoord_le hc.contMDiff.continuous 2
      refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds
        fun ⟨q, _, h⟩ => hw ⟨q, h⟩)] with p hp
      exact collarTwist_of_notMem_image hinj (hφ2 p.2) hp
  · show collarTwist c (φ 0) x = x
    rw [show φ 0 = id from funext fun t => by simp [φ], collarTwist_id hinj, id]
  · obtain ⟨b, rfl⟩ : ∃ b, c (halfLineMk 0, b) = x := ⟨⟨x, hx⟩, hc0 ⟨x, hx⟩⟩
    refine collarTwist_apply_of_eq hinj ?_
    show φ τ (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
    rw [hcoord0]
    simp [φ, smoothCollapse_of_le zero_le_one]
  · show halfLineCoord (halfLineMk 0) < 1
    rw [hcoord0]
    exact one_pos
  · rintro _ ⟨q, hq, rfl⟩
    show collarTwist c (φ 1) (c q) ∈ _
    rw [show φ 1 = smoothCollapse from funext fun t => by simp [φ],
      show collarTwist c smoothCollapse (c q) = c (halfLineMap smoothCollapse q.1, q.2) from
        collarTwist_apply hinj _ _,
      show halfLineMap smoothCollapse q.1 = halfLineMk 0 from halfLine_ext (by
        rw [halfLineCoord_map (smoothCollapse_nonneg (halfLineCoord_nonneg _)), hcoord0]
        exact smoothCollapse_of_le (le_of_lt hq)), hc0]
    exact q.2.2

omit [T2Space M] [CompactSpace M] in
/-- The pull-back of a form of top degree along a map with values in the boundary vanishes. -/
theorem pullback_eq_zero_of_eventually_boundary {f : M → M} {x : M}
    (hf : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) f x)
    (hx : ∀ᶠ y in 𝓝 x, f y ∈ (𝓡∂ (m + 1)).boundary M)
    (β : (y : M) → TangentSpace (𝓡∂ (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ) :
    pullback (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) f β x = 0 := by
  set L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) f x
  set e := extChartAt (𝓡∂ (m + 1)) x
  let ℓ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hg : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) x f) L
      (range (𝓡∂ (m + 1))) (e x) := hf.hasMFDerivAt.2
  have hsymm : Tendsto e.symm (𝓝[range (𝓡∂ (m + 1))] (e x)) (𝓝 x) := by
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ (m + 1)) x).tendsto
    rw [extChartAt_to_inv] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ℓ ∘ writtenInExtChartAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) x f
      =ᶠ[𝓝[range (𝓡∂ (m + 1))] (e x)] fun _ => 0 := by
    filter_upwards [hsymm.eventually hx, hsymm.eventually (hf.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡∂ (m + 1)) (f x)))] with y hy hs
    exact (isBoundaryPoint_iff_extChartAt_apply_zero hs).1 hy
  have hL : ℓ.comp L = 0 := ((𝓡∂ (m + 1)).uniqueDiffOn _ (mem_range_self _)).eq
    (ℓ.hasFDerivAt.comp_hasFDerivWithinAt _ hg)
    ((hasFDerivWithinAt_const 0 _ _).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin (mem_range_self _)))
  ext v
  rw [pullback_apply]
  refine AlternatingMap.map_linearDependent (show EuclideanSpace ℝ (Fin (m + 1))
    [⋀^Fin (m + 1)]→L[ℝ] ℝ from β (f x)).toAlternatingMap (fun i => L (v i)) fun hv => ?_
  have htop := hv.span_eq_top_of_card_eq_finrank' (by simp)
  have h1 : EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ LinearMap.ker ℓ.toLinearMap :=
    (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact DFunLike.congr_fun hL (v i)) : _ ≤ _) (htop ▸ Submodule.mem_top)
  simp [ℓ] at h1

/-- The end of a smooth homotopy relative to the boundary does not change the integral. -/
theorem integral_pullback_of_homotopy (o : Orientation (𝓡∂ (m + 1)) M) {G : M × ℝ → M}
    (hG : ContMDiff ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) (𝓡∂ (m + 1)) ∞ G) (h0 : ∀ x, G (x, 0) = x)
    (hb : ∀ x ∈ (𝓡∂ (m + 1)).boundary M, ∀ τ, G (x, τ) = x)
    {β : (y : M) → TangentSpace (𝓡∂ (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡∂ (m + 1)) β) :
    integral (𝓡∂ (m + 1)) o (pullback (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (fun x => G (x, 1)) β) =
      integral (𝓡∂ (m + 1)) o β := by
  have hd : extDeriv (𝓡∂ (m + 1)) β = 0 := form_eq_zero_of_finrank_lt (by simp) _
  obtain ⟨ζ, hζ, hdζ, hζb⟩ := exists_cylinderPrimitive (hβ.pullback hG) (by
    rw [extDeriv_pullback hβ hG, hd]
    rfl)
  have hslice : ∀ τ : ℝ, ContMDiff (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) ∞
      fun x : M => (x, τ) := fun τ => contMDiff_id.prodMk contMDiff_const
  rw [← pullback_comp (hG.mdifferentiable (by simp)) ((hslice 1).mdifferentiable (by simp)),
    ← pullback_comp (hG.mdifferentiable (by simp)) ((hslice 0).mdifferentiable (by simp)),
    show G ∘ (fun x : M => (x, (0 : ℝ))) = id from funext h0, pullback_id] at hdζ
  have hint := integral_extDeriv_eq_zero_of_tangential o hζ fun x hx v _ => hζb x v fun t => by
    have hGt : mfderiv ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) (𝓡∂ (m + 1)) G (x, t)
        ((0, 1) : EuclideanSpace ℝ (Fin (m + 1)) × ℝ) = 0 := by
      have h := mfderiv_comp t ((hG (x, t)).mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
          MDifferentiableAt 𝓘(ℝ) ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) (fun s : ℝ => (x, s)) t)
      rw [show G ∘ (fun s : ℝ => (x, s)) = fun _ => x from funext (hb x hx), mfderiv_const,
        mfderiv_prod_right] at h
      exact (DFunLike.congr_fun h (1 : ℝ)).symm
    rw [pullback_apply]
    exact (β (G (x, t))).map_coord_zero 0 hGt
  have hadd := integral_add_of_continuousInCharts (𝓡∂ (m + 1)) o hβ.continuousInCharts
    hζ.extDeriv.continuousInCharts (by simp)
  rw [hint, add_zero] at hadd
  rw [← hadd]
  congr 1
  rw [hdζ]
  funext x
  exact (add_sub_cancel _ _).symm

end StatementNotions
