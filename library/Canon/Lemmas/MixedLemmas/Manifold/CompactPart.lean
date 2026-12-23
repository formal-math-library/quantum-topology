/-
Compact sets in a manifold with boundary lie in compact parts with smooth boundary.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.MixedLemmas.Manifold.SmoothPart
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Compact parts of a manifold with boundary

In a manifold `M` with boundary every compact set lies in the interior of a compact smooth part
`K`, so statements about compact manifolds with boundary can be used for what happens over a
compact set of any `M`.  The part is the set `0 ≤ f - δ * q ^ 2`: the function `f` vanishes on the
boundary of `M` and grows inwards, `q` is a cut-off function with the value zero near the given
compact set and one far away, and `δ` is a regular value of `f / q ^ 2`.  Near the compact set the
boundaries of `K` and `M` agree; from there the boundary of `K` leaves that of `M` tangentially.

## Main results

* `MixedLemmas.isSmoothPart_superlevel`: regular superlevel sets in manifolds with boundary.
* `MixedLemmas.exists_isSmoothPart`: compact parts.
-/

open Set Filter Function Topology Manifold Module MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace MixedLemmas

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- A function which is nowhere positive on the edge of the half-space, and grows inwards at a
point of the edge, is negative beyond the edge near this point. -/
theorem eventually_neg_of_fderiv_pos {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ O) (h0 : z₀ 0 = 0)
    (hd : 0 < fderiv ℝ g z₀ (EuclideanSpace.single 0 1))
    (hedge : ∀ z ∈ O, z 0 = 0 → g z ≤ 0) : ∀ᶠ z in 𝓝 z₀, z 0 < 0 → g z < 0 := by
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hc : ContinuousAt (fun z => fderiv ℝ g z e₀) z₀ :=
    (((hg.fderiv_of_isOpen (m := 0) hO (by simp)).continuousOn).continuousAt
      (hO.mem_nhds hz₀)).clm_apply continuousAt_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hO.mem_nhds hz₀) (hc.eventually (lt_mem_nhds hd)))
  have hfoot : Continuous fun z : EuclideanSpace ℝ (Fin n) => z - z 0 • e₀ := by fun_prop
  have hz : z₀ - z₀ 0 • e₀ ∈ Metric.ball z₀ ρ := by simpa [h0] using hρ
  filter_upwards [Metric.ball_mem_nhds z₀ hρ, hfoot.continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hz)] with z hz1 hz2 hneg
  have hseg : ∀ s ∈ Icc (0 : ℝ) (-z 0), z + s • e₀ ∈ Metric.ball z₀ ρ := by
    intro s hs
    have hpos : 0 < -z 0 := neg_pos.2 hneg
    have := (convex_ball z₀ ρ) hz1 hz2 (a := 1 - s / (-z 0)) (b := s / (-z 0))
      (sub_nonneg.2 ((div_le_one hpos).2 hs.2)) (div_nonneg hs.1 hpos.le) (sub_add_cancel 1 _)
    convert this using 1
    have h1 : s = s / (-z 0) * (-z 0) := (div_mul_cancel₀ _ hpos.ne').symm
    nth_rw 1 [h1]
    module
  have hder : ∀ s ∈ Icc (0 : ℝ) (-z 0),
      HasDerivAt (fun s : ℝ => g (z + s • e₀)) (fderiv ℝ g (z + s • e₀) e₀) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => z + s • e₀) e₀ s := by
      simpa using ((hasDerivAt_id s).smul_const e₀).const_add z
    exact (((hg.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hball (hseg s hs)).1)).hasFDerivAt).comp_hasDerivAt s h1
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (-z 0))
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt) fun s hs => by
      rw [interior_Icc] at hs
      rw [(hder s (Ioo_subset_Icc_self hs)).deriv]
      exact (hball (hseg s (Ioo_subset_Icc_self hs))).2
  have hlt := hmono (left_mem_Icc.2 (neg_pos.2 hneg).le) (right_mem_Icc.2 (neg_pos.2 hneg).le)
    (neg_pos.2 hneg)
  simp only [zero_smul, add_zero] at hlt
  refine hlt.trans_le (hedge _ (hball (hseg _ (right_mem_Icc.2 (neg_pos.2 hneg).le))).1 ?_)
  simp [e₀]

/-- **Regular superlevel sets.**  Let `h` be a smooth function whose zeros in the interior are
regular, and which at the boundary is nowhere positive and grows inwards at its zeros.  Then the
set where it is nonnegative is a smooth part of the manifold. -/
theorem isSmoothPart_superlevel {h : M → ℝ} (hh : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ h)
    (hint : ∀ x, (𝓡∂ n).IsInteriorPoint x → h x = 0 → mfderiv (𝓡∂ n) 𝓘(ℝ) h x ≠ 0)
    (hbd : ∀ x, (𝓡∂ n).IsBoundaryPoint x → h x ≤ 0)
    (hin : ∀ x, (𝓡∂ n).IsBoundaryPoint x → h x = 0 → ∀ v : TangentSpace (𝓡∂ n) x,
      IsOutwardPointing (𝓡∂ n) x v → @id ℝ (mfderiv (𝓡∂ n) 𝓘(ℝ) h x v) < 0) :
    IsSmoothPart (𝓡∂ n) {x | 0 ≤ h x} := by
  intro x (hx : 0 ≤ h x)
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set φ := extChartAt (𝓡∂ n) x
  set z₀ := φ x
  set F : EuclideanSpace ℝ (Fin n) → ℝ := h ∘ φ.symm
  have hF : ContDiffOn ℝ ∞ F φ.target := contMDiffOn_iff_contDiffOn.1
    (hh.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hFx : F z₀ = h x := congrArg h (φ.left_inv (mem_extChartAt_source x))
  have hder : (fderivWithin ℝ F (range (𝓡∂ n)) z₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      mfderiv (𝓡∂ n) 𝓘(ℝ) h x := ((hh x).mdifferentiableAt (by simp)).mfderiv.symm
  have hmem : ∀ z ∈ φ.target, z ∈ inChart (𝓡∂ n) {x | 0 ≤ h x} x ↔ 0 ≤ F z := fun z hz =>
    ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  by_cases hxi : (𝓡∂ n).IsInteriorPoint x
  · have hz₀ : z₀ ∈ interior φ.target :=
      ((𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x)
        (mem_chart_source _ x)).1 hxi
    rcases hx.eq_or_lt with h0 | h0
    · refine DomainChart.exists_of_regular hn isOpen_interior hz₀ (hF.mono interior_subset)
        (fun hd => hint x hxi h0.symm ?_) fun z hz => hmem z (interior_subset hz)
      rw [← hder, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxi)]
      exact hd
    · refine DomainChart.exists_of_mem_interior hn (mem_interior_iff_mem_nhds.2 ?_)
      have hc := (hF.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 hz₀)).eventually
        (lt_mem_nhds (hFx.symm ▸ h0))
      filter_upwards [hc, mem_interior_iff_mem_nhds.1 hz₀] with z hz hzt
      exact (hmem z hzt).2 hz.le
  · have hxb : (𝓡∂ n).IsBoundaryPoint x := ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint _).2 hxi
    have h0 : h x = 0 := le_antisymm (hbd x hxb) hx
    have hr : range (𝓡∂ n) = {y | 0 ≤ y 0} := range_modelWithCornersEuclideanHalfSpace n
    set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    obtain ⟨U, hU, hz₀U, hUt⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) x)
    rw [hr] at hUt
    obtain ⟨g, O, hO, hz₀O, hg, hgF⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
      (EuclideanSpace.proj (0 : Fin n)) (e := e₀) (by simp [e₀]) (a := 0) (hF.mono hUt)
      (hU.mem_nhds hz₀U)
    have hz₀ : z₀ 0 = 0 :=
      (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hxb
    have hgd : fderiv ℝ g z₀ = fderivWithin ℝ F (range (𝓡∂ n)) z₀ := by
      have hz₀r : z₀ ∈ range (𝓡∂ n) := mem_range_self _
      rw [← ((hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz₀O)).fderivWithin
        ((𝓡∂ n).uniqueDiffOn _ hz₀r)]
      refine Filter.EventuallyEq.fderivWithin_eq_of_mem ?_ hz₀r
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz₀O)]
        with z hz hzO
      exact hgF z hzO (hr.subset hz)
    have hpos : 0 < fderiv ℝ g z₀ e₀ := by
      have h1 : (fderivWithin ℝ F (range (𝓡∂ n)) z₀) (-e₀) < 0 := by
        rw [hder]
        exact hin x hxb h0 _ ((isOutwardPointing_iff_apply_zero_neg x _).2 ⟨hxb, by simp [e₀]⟩)
      rw [map_neg, neg_lt_zero] at h1
      rwa [hgd]
    have hedge : ∀ z ∈ O ∩ U, z 0 = 0 → g z ≤ 0 := fun z hz hz0 => by
      have hzt : z ∈ φ.target := hUt ⟨hz.2, hz0.ge⟩
      rw [hgF z hz.1 hz0.ge]
      refine hbd _ ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := x) ?_).2 ?_)
      · rw [← extChartAt_source (𝓡∂ n)]
        exact φ.map_target hzt
      · rw [φ.right_inv hzt, hz0]
    obtain ⟨V, hVn, hV, hz₀V⟩ := eventually_nhds_iff.1 (eventually_neg_of_fderiv_pos (hO.inter hU)
      (hg.mono inter_subset_left) ⟨hz₀O, hz₀U⟩ hz₀ hpos hedge)
    refine DomainChart.exists_of_regular hn ((hO.inter hU).inter hV) ⟨⟨hz₀O, hz₀U⟩, hz₀V⟩
      (hg.mono fun z hz => hz.1.1) (fun hd => hpos.ne' (by rw [hd]; rfl)) fun z hz => ?_
    constructor
    · intro hzK
      have h1 : 0 ≤ z 0 := hr.subset (extChartAt_target_subset_range x hzK.1)
      rw [hgF z hz.1.1 h1]
      exact hzK.2
    · intro hgz
      have h1 : 0 ≤ z 0 := not_lt.1 fun h => (hVn z hz.2 h).not_ge hgz
      rw [hgF z hz.1.1 h1] at hgz
      exact (hmem z (hUt ⟨hz.1.2, h1⟩)).2 hgz

/-! ### Functions that vanish on the boundary -/

section EdgeFunction

variable {c : M} (b : SmoothBumpFunction (𝓡∂ n) c)

/-- The first coordinate of a chart of a manifold with boundary, cut off by a bump function: a
function which vanishes on the boundary. -/
def edgeFunction (y : M) : ℝ := b y * extChartAt (𝓡∂ n) c y 0

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The edge function is not negative. -/
theorem edgeFunction_nonneg (y : M) : 0 ≤ edgeFunction b y := by
  have h : extChartAt (𝓡∂ n) c y ∈ range (𝓡∂ n) := mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at h
  exact mul_nonneg b.nonneg h

/-- The edge function vanishes where the bump function does and on the boundary. -/
theorem edgeFunction_eq_zero_iff {y : M} :
    edgeFunction b y = 0 ↔ b y = 0 ∨ (𝓡∂ n).IsBoundaryPoint y := by
  by_cases hb : b y = 0
  · simp [edgeFunction, hb]
  · rw [HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (b.support_subset_source hb)]
    exact mul_eq_zero

variable [T2Space M]

/-- The edge function is smooth. -/
theorem contMDiff_edgeFunction : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ (edgeFunction b) :=
  b.contMDiff_smul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.contMDiff.comp_contMDiffOn
    contMDiffOn_extChartAt)

/-- Where the bump function does not vanish the edge function falls in the outward directions. -/
theorem mfderiv_edgeFunction_neg {y : M} (hy : b y ≠ 0) {v : TangentSpace (𝓡∂ n) y}
    (hv : IsOutwardPointing (𝓡∂ n) y v) :
    @id ℝ (mfderiv (𝓡∂ n) 𝓘(ℝ) (edgeFunction b) y v) < 0 := by
  have h0 := (edgeFunction_eq_zero_iff b).2 (.inr hv.1)
  refine hv.mfderiv_neg ((contMDiff_edgeFunction b y).mdifferentiableAt (by simp))
    (fun x => h0.trans_le (edgeFunction_nonneg b x)) fun hd => ?_
  have hys : y ∈ (extChartAt (𝓡∂ n) c).source := by
    rw [extChartAt_source]
    exact b.support_subset_source hy
  have hφ : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) c) y :=
    mdifferentiableAt_extChartAt (b.support_subset_source hy)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.hasMFDerivAt.comp y
    hφ.hasMFDerivAt
  have h2 := (b.contMDiff.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt.mul h1
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt hys
  obtain ⟨u, hu⟩ := A.surjective (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n))
  have hu' : mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) c) y u =
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) := by
    rw [← hu, ← hA]
    rfl
  have hz : extChartAt (𝓡∂ n) c y 0 = 0 :=
    (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (b.support_subset_source hy)).1 hv.1
  have h3 := DFunLike.congr_fun (h2.mfderiv.symm.trans hd) u
  have h4 : b y * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n))
      (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) c) y u) +
      extChartAt (𝓡∂ n) c y 0 * @id ℝ (mfderiv (𝓡∂ n) 𝓘(ℝ) b y u) = 0 := h3
  rw [hu', hz] at h4
  exact hy (by simpa using h4)

end EdgeFunction

/-- For almost every `δ` the interior zeros of `f - δ * q ^ 2` with `q ≠ 0` are regular, if
finitely many charts cover the points where `f` is not zero. -/
theorem exists_regular_sub_mul_sq {f q : M → ℝ} (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ f)
    (hq : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ q) {t : Set M} (ht : t.Finite)
    (hcov : ∀ x, f x ≠ 0 → ∃ c ∈ t, x ∈ (chartAt (EuclideanHalfSpace n) c).source) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x, (𝓡∂ n).IsInteriorPoint x → q x ≠ 0 → f x - δ * q x ^ 2 = 0 →
      mfderiv (𝓡∂ n) 𝓘(ℝ) (fun y => f y - δ * q y ^ 2) x ≠ 0 := by
  set O : M → Set (EuclideanSpace ℝ (Fin n)) := fun c =>
    interior (extChartAt (𝓡∂ n) c).target ∩ (q ∘ (extChartAt (𝓡∂ n) c).symm) ⁻¹' {0}ᶜ
  set u : M → EuclideanSpace ℝ (Fin n) → ℝ := fun c z =>
    f ((extChartAt (𝓡∂ n) c).symm z) / q ((extChartAt (𝓡∂ n) c).symm z) ^ 2
  have hread : ∀ {k : M → ℝ}, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ k → ∀ c,
      ContDiffOn ℝ ∞ (k ∘ (extChartAt (𝓡∂ n) c).symm) (interior (extChartAt (𝓡∂ n) c).target) :=
    fun hk c => (contMDiffOn_iff_contDiffOn.1 (hk.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm c))).mono interior_subset
  have hO : ∀ c, IsOpen (O c) := fun c =>
    (hread hq c).continuousOn.isOpen_inter_preimage isOpen_interior isOpen_compl_singleton
  have hu : ∀ c, ContDiffOn ℝ ∞ (u c) (O c) := fun c =>
    ((hread hf c).mono inter_subset_left).div (((hread hq c).mono inter_subset_left).pow 2)
      fun z hz => pow_ne_zero 2 hz.2
  obtain ⟨δ, hδ, hδu⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1,
      δ ∉ ⋃ c ∈ t, u c '' {z | z ∈ O c ∧ fderiv ℝ (u c) z = 0} := by
    refine not_subset.1 fun hsub => ?_
    have h0 := measure_mono_null hsub ((measure_biUnion_null_iff ht.countable).2 fun c _ =>
      Sard.volume_image_setOf_fderiv_eq_zero (hO c) (hu c))
    simp at h0
  refine ⟨δ, hδ, fun x hx hqx h0 hd => hδu ?_⟩
  obtain ⟨c, hc, hxc⟩ := hcov x fun hfx => by
    rw [hfx, zero_sub, neg_eq_zero] at h0
    exact mul_ne_zero hδ.1.ne' (pow_ne_zero 2 hqx) h0
  have hh : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ fun y => f y - δ * q y ^ 2 :=
    hf.sub (contMDiff_const.mul (hq.pow 2))
  obtain ⟨hz, hdz⟩ := fderiv_comp_extChartAt_symm_eq_zero hh c hxc hx hd
  set φ := extChartAt (𝓡∂ n) c
  have hφ : φ.symm (φ x) = x := φ.left_inv (by rwa [extChartAt_source])
  have hzO : φ x ∈ O c := ⟨hz, by
    show q (φ.symm (φ x)) ≠ 0
    rwa [hφ]⟩
  refine mem_iUnion₂.2 ⟨c, hc, φ x, ⟨hzO, ?_⟩, ?_⟩
  · have h1 : HasFDerivAt ((fun y => f y - δ * q y ^ 2) ∘ φ.symm)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (φ x) :=
      hdz ▸ (((hread hh c).differentiableOn (by simp)).differentiableAt
        (isOpen_interior.mem_nhds hz)).hasFDerivAt
    have h2 := ((((((hread hq c).mono inter_subset_left).pow 2).inv fun z (hz : z ∈ O c) =>
      pow_ne_zero 2 hz.2).differentiableOn (by simp)).differentiableAt
        ((hO c).mem_nhds hzO)).hasFDerivAt
    have h3 := (h1.mul h2).add_const δ
    rw [smul_zero, add_zero, comp_apply, hφ, h0, zero_smul] at h3
    refine (h3.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [(hO c).mem_nhds hzO] with z hz
    have hqz : q (φ.symm z) ≠ 0 := hz.2
    show f (φ.symm z) / q (φ.symm z) ^ 2 =
      (f (φ.symm z) - δ * q (φ.symm z) ^ 2) * (q (φ.symm z) ^ 2)⁻¹ + δ
    field_simp
    ring
  · show f (φ.symm (φ x)) / q (φ.symm (φ x)) ^ 2 = δ
    rw [hφ, div_eq_iff (pow_ne_zero 2 hqx)]
    linarith

/-- **Compact parts.**  In a manifold with boundary every compact set lies in the interior of a
compact smooth part. -/
theorem exists_isSmoothPart [T2Space M] {K₀ : Set M} (hK₀ : IsCompact K₀) :
    ∃ K : Set M, IsCompact K ∧ K₀ ⊆ interior K ∧ IsSmoothPart (𝓡∂ n) K := by
  classical
  let b : ∀ c : M, SmoothBumpFunction (𝓡∂ n) c := fun _ => Classical.choice inferInstance
  obtain ⟨t, -, hcov⟩ := hK₀.elim_nhds_subcover (fun c => interior {y | b c y = 1}) fun c _ =>
    interior_mem_nhds.2 (b c).eventuallyEq_one
  set f : M → ℝ := fun y => ∑ c ∈ t, edgeFunction (b c) y
  set q : M → ℝ := fun y => ∏ c ∈ t, (1 - b c y)
  have hf : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ f := contMDiff_finsetSum fun c _ => contMDiff_edgeFunction _
  have hq : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ q :=
    contMDiff_finsetProd fun c _ => contMDiff_const.sub (b c).contMDiff
  have hfc : ∀ c ∈ t, ∀ y, edgeFunction (b c) y ≤ f y := fun c hc y =>
    Finset.single_le_sum (f := fun c => edgeFunction (b c) y)
      (fun c _ => edgeFunction_nonneg (b c) y) hc
  have hfb : ∀ y, (𝓡∂ n).IsBoundaryPoint y → f y = 0 := fun y hy =>
    Finset.sum_eq_zero fun c _ => (edgeFunction_eq_zero_iff (b c)).2 (.inr hy)
  have hfi : ∀ y, (𝓡∂ n).IsInteriorPoint y → q y = 0 → f y ≠ 0 := fun y hy hqy => by
    obtain ⟨c, hc, h1⟩ := Finset.prod_eq_zero_iff.1 hqy
    refine (((edgeFunction_nonneg (b c) y).lt_of_ne' fun h => ?_).trans_le (hfc c hc y)).ne'
    rcases (edgeFunction_eq_zero_iff (b c)).1 h with h | h
    · rw [h, sub_zero] at h1
      exact one_ne_zero h1
    · exact ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy h
  obtain ⟨δ, hδ, hreg⟩ := exists_regular_sub_mul_sq hf hq t.finite_toSet fun x hx => by
    obtain ⟨c, hc, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨c, hc, (b c).support_subset_source fun h0 =>
      h ((edgeFunction_eq_zero_iff _).2 (.inl h0))⟩
  have hh : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ fun y => f y - δ * q y ^ 2 :=
    hf.sub (contMDiff_const.mul (hq.pow 2))
  refine ⟨{y | 0 ≤ f y - δ * q y ^ 2}, ?_, fun y hy => ?_, isSmoothPart_superlevel hh
    (fun x hx h0 => ?_) (fun x hx => ?_) fun x hx h0 v hv => ?_⟩
  · refine (t.isCompact_biUnion fun c _ => (b c).hasCompactSupport).of_isClosed_subset
      (isClosed_le continuous_const hh.continuous) fun y hy => ?_
    by_contra hn
    have h0 : ∀ c ∈ t, b c y = 0 := fun c hc => by
      by_contra h
      exact hn (mem_iUnion₂.2 ⟨c, hc, subset_tsupport _ h⟩)
    have h1 : f y = 0 := Finset.sum_eq_zero fun c hc =>
      (edgeFunction_eq_zero_iff (b c)).2 (.inl (h0 c hc))
    have h2 : q y = 1 := Finset.prod_eq_one fun c hc => by rw [h0 c hc, sub_zero]
    have h3 : 0 ≤ f y - δ * q y ^ 2 := hy
    rw [h1, h2] at h3
    linarith [hδ.1]
  · obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hcov hy)
    refine interior_mono (fun z (hz : b c z = 1) => ?_) hyc
    have h1 : q z = 0 := Finset.prod_eq_zero hc (by rw [hz, sub_self])
    show 0 ≤ f z - δ * q z ^ 2
    rw [h1]
    simpa using (edgeFunction_nonneg (b c) z).trans (hfc c hc z)
  · by_cases hqx : q x = 0
    · rw [hqx] at h0
      exact absurd (by simpa using h0) (hfi x hx hqx)
    · exact hreg x hx hqx h0
  · rw [hfb x hx, zero_sub, neg_nonpos]
    exact mul_nonneg hδ.1.le (sq_nonneg _)
  · have hqx : q x = 0 := by
      rw [hfb x hx, zero_sub, neg_eq_zero] at h0
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h0).resolve_left hδ.1.ne')
    obtain ⟨c, hc, h1⟩ := Finset.prod_eq_zero_iff.1 hqx
    set e := edgeFunction (b c)
    have he : ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ e := contMDiff_edgeFunction _
    have hex : e x = 0 := (edgeFunction_eq_zero_iff _).2 (.inr hx)
    have hD : ∀ {k : M → ℝ}, ContMDiff (𝓡∂ n) 𝓘(ℝ) ∞ k → ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        HasMFDerivAt (𝓡∂ n) 𝓘(ℝ) k x D ∧ D = mfderiv (𝓡∂ n) 𝓘(ℝ) k x := fun hk =>
      ⟨_, ((hk x).mdifferentiableAt (by simp)).hasMFDerivAt, rfl⟩
    obtain ⟨D₁, h₁, e₁⟩ := hD he
    obtain ⟨D₂, h₂, e₂⟩ := hD (hf.sub he)
    obtain ⟨D₃, h₃, -⟩ := hD hq
    obtain ⟨D₄, h₄, -⟩ := hD ((contMDiff_const (c := δ)).mul hq)
    have h₅ := (h₁.add h₂).sub (h₄.mul h₃)
    have n1 : @id ℝ (mfderiv (𝓡∂ n) 𝓘(ℝ) e x v) < 0 :=
      mfderiv_edgeFunction_neg (b c) (fun h => by simp [h] at h1) hv
    have n2 : @id ℝ (mfderiv (𝓡∂ n) 𝓘(ℝ) (fun y => f y - e y) x v) ≤ 0 :=
      hv.mfderiv_nonpos ((hf.sub he x).mdifferentiableAt (by simp)) fun y => by
        show f x - e x ≤ f y - e y
        rw [hfb x hx, hex, sub_self]
        exact sub_nonneg.2 (hfc c hc y)
    have hs : (fun y => f y - δ * q y ^ 2) =
        (e + fun y => f y - e y) - (fun _ => δ) * q * q := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      ring
    rw [hs, h₅.mfderiv]
    show (D₁ + D₂ - ((δ * q x) • D₃ + q x • D₄)) v < 0
    rw [hqx, mul_zero, zero_smul, zero_smul, add_zero, sub_zero]
    rw [← e₁] at n1
    rw [← e₂] at n2
    exact add_neg_of_neg_of_nonpos n1 n2

end MixedLemmas
