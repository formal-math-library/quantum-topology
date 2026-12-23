import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.HeightChange

/-!
# Critical points on the unit sphere

The two stereographic charts have differentials onto the planes orthogonal
to their points, so a point of the unit sphere is critical for a function on space exactly when
the differential vanishes on the vectors orthogonal to the point. If they are non-degenerate there
are only finitely many of them.

## Main statements

* `Canon.BridgeSphere.mem_sphereCritical_iff`.
* `Canon.BridgeSphere.IsSphereMorse.finite_sphereCritical`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Every point of the unit sphere is far from the pole of one of the two charts. -/
lemma exists_sphereChart_den_pos (x : E) : ∃ s : Bool, 0 < 1 + (if s then -1 else 1) * x 2 := by
  rcases le_or_gt 0 (x 2) with h | h
  · exact ⟨false, by simp; linarith⟩
  · exact ⟨true, by simp; linarith⟩

lemma injective_fderiv_sphereChart (s : Bool) (y : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (sphereChart s) y) := by
  have h := fderiv_comp y
    (differentiableAt_sphereChartInv s y)
    ((contDiff_sphereChart s).differentiable (by simp) y)
  rw [show sphereChartInv s ∘ sphereChart s = id from funext (sphereChartInv_sphereChart s),
    fderiv_id] at h
  exact fun v w e => by
    have hv := DFunLike.congr_fun h v
    have hw := DFunLike.congr_fun h w
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hv hw
    rw [hv, hw, e]

/-- The differential of a chart maps onto the vectors orthogonal to the point. -/
lemma exists_fderiv_sphereChart_eq_iff (s : Bool) (y : ℝ × ℝ) (v : E) :
    (∃ u, fderiv ℝ (sphereChart s) y u = v) ↔ ⟪sphereChart s y, v⟫ = 0 := by
  set L := (fderiv ℝ (sphereChart s) y).toLinearMap
  set K := (innerSL ℝ (sphereChart s y)).toLinearMap.ker
  have hle : L.range ≤ K := by
    rintro _ ⟨u, rfl⟩
    have hd := ((contDiff_sphereChart s).differentiable (by simp) y).hasFDerivAt
    have h1 := hd.norm_sq
    have h2 : HasFDerivAt (fun z => ‖sphereChart s z‖ ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [norm_sphereChart])
    simpa [L, K] using DFunLike.congr_fun (h1.unique h2) u
  have hK : Module.finrank ℝ K ≤ 2 := by
    have hne : innerSL ℝ (sphereChart s y) ≠ 0 := fun e => by
      simpa [norm_sphereChart] using congrArg norm e
    have hsurj : Function.Surjective (innerSL ℝ (sphereChart s y)).toLinearMap := by
      refine LinearMap.surjective_of_ne_zero fun e => hne ?_
      ext v
      exact DFunLike.congr_fun e v
    have := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ (sphereChart s y)).toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at this
    show Module.finrank ℝ (innerSL ℝ (sphereChart s y)).toLinearMap.ker ≤ 2
    omega
  have hL : Module.finrank ℝ L.range = 2 := by
    rw [LinearMap.finrank_range_of_inj (injective_fderiv_sphereChart s y), Module.finrank_prod,
      Module.finrank_self]
  have e := Submodule.eq_of_le_of_finrank_le hle (hL ▸ hK)
  constructor
  · rintro ⟨u, rfl⟩
    have h := hle ⟨u, rfl⟩
    simpa [K, L] using h
  · intro h
    have hv : v ∈ K := by simpa [K] using h
    rw [← e] at hv
    exact hv

/-- In a chart a function is critical exactly when its differential vanishes on the vectors
orthogonal to the point. -/
lemma fderiv_comp_sphereChart_eq_zero_iff {g : E → ℝ} {s : Bool} {y : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (sphereChart s y)) :
    fderiv ℝ (g ∘ sphereChart s) y = 0 ↔
      ∀ v, ⟪sphereChart s y, v⟫ = 0 → fderiv ℝ g (sphereChart s y) v = 0 := by
  rw [fderiv_comp y hg ((contDiff_sphereChart s).differentiable (by simp) y),
    ContinuousLinearMap.ext_iff]
  simp only [ContinuousLinearMap.comp_apply, _root_.zero_apply, ← exists_fderiv_sphereChart_eq_iff]
  exact ⟨fun h v ⟨u, hu⟩ => hu ▸ h u, fun h u => h _ ⟨u, rfl⟩⟩

/-- The critical points on the unit sphere are those at which the differential vanishes on the
orthogonal vectors. -/
theorem mem_sphereCritical_iff {g : E → ℝ} (hg : Differentiable ℝ g) {x : E} :
    x ∈ sphereCritical g ↔ ‖x‖ = 1 ∧ ∀ v, ⟪x, v⟫ = 0 → fderiv ℝ g x v = 0 := by
  constructor
  · intro hx
    refine ⟨norm_of_mem_sphereCritical hx, ?_⟩
    obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact (fderiv_comp_sphereChart_eq_zero_iff (hg _)).1 hy
  · rintro ⟨hn, hx⟩
    obtain ⟨s, hs⟩ := exists_sphereChart_den_pos x
    refine mem_iUnion.2 ⟨s, sphereChartInv s x, ?_, sphereChart_sphereChartInv s hn hs.ne'⟩
    refine (fderiv_comp_sphereChart_eq_zero_iff (hg _)).2 ?_
    rwa [sphereChart_sphereChartInv s hn hs.ne']

/-- The critical points in a chart are those whose points of the sphere are critical. -/
lemma fderiv_comp_sphereChart_eq_zero_iff_mem {g : E → ℝ} (hg : Differentiable ℝ g) (s : Bool)
    (y : ℝ × ℝ) :
    fderiv ℝ (g ∘ sphereChart s) y = 0 ↔ sphereChart s y ∈ sphereCritical g := by
  rw [fderiv_comp_sphereChart_eq_zero_iff (hg _), mem_sphereCritical_iff hg,
    and_iff_right (norm_sphereChart s y)]

/-- Every point of the unit sphere is the image of a point of the unit square in one of the two
charts. -/
lemma exists_mem_closedBall_sphereChart_eq {x : E} (hx : ‖x‖ = 1) :
    ∃ s : Bool, ∃ y ∈ Metric.closedBall (0 : ℝ × ℝ) 1, sphereChart s y = x := by
  set s : Bool := decide (x 2 < 0)
  have hd : 1 ≤ 1 + (if s then -1 else 1) * x 2 := by
    by_cases h : x 2 < 0
    · simp [s, h]; linarith
    · simp [s, h]; linarith
  have hb : ∀ i, |(1 + (if s then -1 else 1) * x 2)⁻¹ * x i| ≤ 1 := fun i => by
    rw [abs_mul, abs_inv, abs_of_pos (lt_of_lt_of_le one_pos hd)]
    calc (1 + (if s then -1 else 1) * x 2)⁻¹ * |x i| ≤ 1 * 1 :=
          mul_le_mul (inv_le_one_of_one_le₀ hd)
            ((Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le x i).trans hx.le))
            (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨s, sphereChartInv s x, ?_,
    sphereChart_sphereChartInv s hx (lt_of_lt_of_le one_pos hd).ne'⟩
  rw [mem_closedBall_zero_iff]
  exact max_le (hb 0) (hb 1)

/-- The critical points with non-degenerate second derivative are finitely many. -/
theorem IsSphereMorse.finite_sphereCritical {g : E → ℝ} (h : IsSphereMorse g)
    (hg : ContDiff ℝ ∞ g) : (sphereCritical g).Finite := by
  have hfin : ∀ s, {y ∈ Metric.closedBall (0 : ℝ × ℝ) 1 |
      fderiv ℝ (g ∘ sphereChart s) y = 0}.Finite := fun s => by
    have hd : ContDiff ℝ ∞ (fderiv ℝ (g ∘ sphereChart s)) :=
      (hg.comp (contDiff_sphereChart s)).fderiv_right (by simp)
    have hc : IsCompact {y ∈ Metric.closedBall (0 : ℝ × ℝ) 1 |
        fderiv ℝ (g ∘ sphereChart s) y = 0} :=
      (isCompact_closedBall _ _).inter_right (isClosed_eq hd.continuous continuous_const)
    refine hc.finite ?_
    rw [isDiscrete_iff_nhdsNE]
    intro y hy
    have hinj : Injective (fderiv ℝ (fderiv ℝ (g ∘ sphereChart s)) y) :=
      (injective_iff_map_eq_zero _).2 fun u hu => h s y hy.2 u fun v => by rw [hu]; rfl
    obtain ⟨K, -, hK⟩ := ((fderiv ℝ (fderiv ℝ (g ∘ sphereChart s)) y).toLinearMap
      ).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
    have hev : ∀ᶠ z in 𝓝[≠] y,
        fderiv ℝ (g ∘ sphereChart s) z ≠ fderiv ℝ (g ∘ sphereChart s) y :=
      (hd.differentiable (by simp) y).hasFDerivAt.eventually_ne ⟨K, hK⟩
    refine Filter.empty_mem_iff_bot.1 ?_
    rw [Filter.mem_inf_iff]
    refine ⟨_, hev, _, Filter.mem_principal_self _, ?_⟩
    refine (eq_empty_of_forall_notMem fun z hz => hz.1 (hz.2.2.trans hy.2.symm)).symm
  refine ((finite_univ (α := Bool)).biUnion fun s _ => (hfin s).image (sphereChart s)).subset
    fun x hx => ?_
  obtain ⟨s, y, hy, rfl⟩ := exists_mem_closedBall_sphereChart_eq (norm_of_mem_sphereCritical hx)
  exact mem_biUnion (mem_univ s)
    ⟨y, ⟨hy, (fderiv_comp_sphereChart_eq_zero_iff_mem (hg.differentiable (by simp)) s y).2 hx⟩,
      rfl⟩

end Canon.BridgeSphere

end
