/-
A function that vanishes to first order on a face of a permutohedron controls the others.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Functions that vanish on a face

Let `h` be a function on a permutohedron that is not negative, vanishes on a facet, and has a
nonzero derivative at a point of this facet.  Near this point every differentiable function that
vanishes on the facet is bounded by a multiple of `h`.  So the function `h` keeps its sign and its
zeros when a small multiple of another such function is added.

## Main results

* `StatementNotions.KhovanovFlow.exists_deriv_eq_mul_sum`: the derivative of `h` in the tangent
  directions is a positive multiple of the slack.
* `StatementNotions.KhovanovFlow.exists_eventually_abs_le_mul`: the bound.
-/

open Set Topology Filter

namespace StatementNotions.KhovanovFlow

variable {Λ ι : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [Fintype ι] [DecidableEq ι]
  {S T : Finset ι} {L : Set Λ} {l : Λ} {p : ι → ℝ} {h : Λ × (ι → ℝ) → ℝ}
  {h' : Λ × (ι → ℝ) →L[ℝ] ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- The difference quotients of `h` from `p` towards another point `y` of a convex set converge to
the derivative. -/
theorem tendsto_quotient_segment (hh : HasFDerivAt h h' (l, p)) (y : ι → ℝ) :
    Tendsto (fun c : ℝ => c * (h (l, p + c⁻¹ • (y - p)) - h (l, p))) atTop (𝓝 (h' (0, y - p))) := by
  have := hh.lim (0, y - p) (c := fun c : ℝ => c) (l := atTop) tendsto_norm_atTop_atTop
  simpa using this

omit [NormedSpace ℝ Λ] [Fintype ι] [DecidableEq ι] in
/-- A statement that holds near a point `(l, p)` of a product with a convex set holds at all
points of a segment from `(l, p)` that are near `(l, p)`. -/
theorem eventually_segment {P : Set (ι → ℝ)} (hP : Convex ℝ P) (hl : l ∈ L) (hp : p ∈ P)
    {y : ι → ℝ} (hy : y ∈ P) {Q : Λ × (ι → ℝ) → Prop} (hQ : ∀ᶠ z in 𝓝[L ×ˢ P] (l, p), Q z) :
    ∀ᶠ c : ℝ in atTop, Q (l, p + c⁻¹ • (y - p)) := by
  have h1 : Tendsto (fun c : ℝ => (l, p + c⁻¹ • (y - p))) atTop (𝓝 (l, p)) := by
    have h2 : Tendsto (fun c : ℝ => p + c⁻¹ • (y - p)) atTop (𝓝 (p + (0 : ℝ) • (y - p))) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.smul_const _)
    rw [zero_smul, add_zero] at h2
    exact tendsto_const_nhds.prodMk_nhds h2
  refine (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩).eventually hQ
  filter_upwards [eventually_ge_atTop 1] with c hc
  exact ⟨hl, hP.add_smul_sub_mem hp hy ⟨by positivity, inv_le_one_of_one_le₀ hc⟩⟩

omit [Fintype ι] in
/-- **First order vanishing.**  Let `h` be a function on a permutohedron, depending on a parameter,
that is not negative and vanishes on the facet of `T`.  At a point of this facet its derivative in
the tangent directions is a multiple of the derivative of the slack of `T`, with a factor that is
positive if the derivative is not zero. -/
theorem exists_deriv_eq_mul_sum (hT : T ⊆ S) (hT0 : T.Nonempty) (hTS : T ≠ S) (hl : l ∈ L)
    (hp : p ∈ permutohedron S) (hpT : slack p T = 0) (hh : HasFDerivAt h h' (l, p))
    (hnonneg : ∀ᶠ z in 𝓝[L ×ˢ permutohedron S] (l, p), 0 ≤ h z)
    (hface : ∀ᶠ z in 𝓝[L ×ˢ permutohedron S] (l, p), slack z.2 T = 0 → h z = 0)
    (hne : ∃ u ∈ tangent S, h' (0, u) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ tangent S, h' (0, u) = c * ∑ i ∈ T, u i := by
  have hP := convex_permutohedron S
  have h0 : h (l, p) = 0 := (hface.self_of_nhdsWithin ⟨hl, hp⟩) hpT
  have hpos : ∀ y ∈ permutohedron S, 0 ≤ h' (0, y - p) := by
    intro y hy
    refine ge_of_tendsto (tendsto_quotient_segment hh y) ?_
    filter_upwards [eventually_segment hP hl hp hy hnonneg, eventually_ge_atTop 0] with c hc hc0
    rw [h0, sub_zero]
    exact mul_nonneg hc0 hc
  have hzero : ∀ y ∈ permutohedron S, slack y T = 0 → h' (0, y - p) = 0 := by
    intro y hy hyT
    refine tendsto_nhds_unique (tendsto_quotient_segment hh y) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_segment hP hl hp hy hface, eventually_ge_atTop 1] with c hc hc1
    have hs : slack (p + c⁻¹ • (y - p)) T = 0 := by
      have : p + c⁻¹ • (y - p) = (1 - c⁻¹) • p + c⁻¹ • y := by module
      rw [this, slack_combo (by ring), hpT, hyT, mul_zero, mul_zero, add_zero]
    rw [hc hs, h0, sub_zero, mul_zero]
  -- the derivative vanishes in the directions of the facet
  have hker : ∀ u ∈ tangent S, ∑ i ∈ T, u i = 0 → h' (0, u) = 0 := by
    intro u hu huT
    have hc := faceCenter_mem hT
    have hev := (eventually_add_mem_permutohedron hc)
    have hlim : Tendsto (fun s : ℝ => s • u) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 ((0 : ℝ) • u)) := tendsto_id.smul_const u
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
    have hsu : ∀ A : Finset ι, ∑ i ∈ A, (s • u) i = s * ∑ i ∈ A, u i := fun A => by
      simp [Finset.mul_sum]
    have hmem : faceCenter S T + s • u ∈ permutohedron S := by
      refine hs ((tangent S).smul_mem s hu) fun A hA hA0 => ?_
      rw [hsu]
      by_cases h1 : A = ∅
      · simp [h1]
      by_cases h2 : A = T
      · rw [h2, huT, mul_zero]
      by_cases h3 : A = S
      · rw [h3, hu.2, mul_zero]
      linarith [half_le_slack_faceCenter hA h1 h2 h3]
    have hmemT : slack (faceCenter S T + s • u) T = 0 := by
      rw [slack_add, slack_faceCenter_self hT, hsu, huT, mul_zero, add_zero]
    have e1 := hzero _ hmem hmemT
    have e2 := hzero _ hc (slack_faceCenter_self hT)
    have e3 : ((0 : Λ), faceCenter S T + s • u - p) = (0, faceCenter S T - p) + s • (0, u) := by
      ext1
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd]
        abel
    rw [e3, map_add, map_smul, e2, zero_add, smul_eq_mul] at e1
    exact (mul_eq_zero.1 e1).resolve_left (ne_of_gt hs0)
  -- the direction of the centre
  set e : ι → ℝ := faceCenter S ∅ - p with he
  have hc := faceCenter_mem (Finset.empty_subset S)
  have het : e ∈ tangent S := sub_mem_tangent hc hp
  have heT : ∑ i ∈ T, e i = slack (faceCenter S ∅) T := by
    have : slack (faceCenter S ∅) T = slack p T + ∑ i ∈ T, e i := by
      rw [← slack_add, he, add_sub_cancel]
    rw [this, hpT, zero_add]
  have hσ : 0 < ∑ i ∈ T, e i := by
    rw [heT]
    have := half_le_slack_faceCenter hT hT0.ne_empty hT0.ne_empty hTS
    linarith
  have hall : ∀ u ∈ tangent S, h' (0, u) = h' (0, e) / (∑ i ∈ T, e i) * ∑ i ∈ T, u i := by
    intro u hu
    have h1 := hker (u - ((∑ i ∈ T, u i) / ∑ i ∈ T, e i) • e)
      ((tangent S).sub_mem hu ((tangent S).smul_mem _ het)) (by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        field_simp
        ring)
    have h2 : ((0 : Λ), u - ((∑ i ∈ T, u i) / ∑ i ∈ T, e i) • e) =
        (0, u) - ((∑ i ∈ T, u i) / ∑ i ∈ T, e i) • (0, e) := by
      ext1 <;> simp
    rw [h2, map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h1
    rw [h1]
    ring
  refine ⟨_, lt_of_le_of_ne (div_nonneg (hpos _ hc) hσ.le) fun h0 => ?_, hall⟩
  obtain ⟨u, hu, hu0⟩ := hne
  exact hu0 (by rw [hall u hu, ← h0, zero_mul])

/-- **The bound.**  Let `h` be a function as in `exists_deriv_eq_mul_sum`.  Near a point of the
facet every function `k` that vanishes on the facet is bounded by a multiple of `h`. -/
theorem exists_eventually_abs_le_mul (hT : T ⊆ S) (hT0 : T.Nonempty) (hTS : T ≠ S) (hl : l ∈ L)
    (hp : p ∈ permutohedron S) (hpT : slack p T = 0) (hh : HasStrictFDerivAt h h' (l, p))
    (hnonneg : ∀ᶠ z in 𝓝[L ×ˢ permutohedron S] (l, p), 0 ≤ h z)
    (hface : ∀ᶠ z in 𝓝[L ×ˢ permutohedron S] (l, p), slack z.2 T = 0 → h z = 0)
    (hne : ∃ u ∈ tangent S, h' (0, u) ≠ 0) {k : Λ × (ι → ℝ) → ℝ} {k' : Λ × (ι → ℝ) →L[ℝ] ℝ}
    (hk : HasStrictFDerivAt k k' (l, p))
    (hkface : ∀ᶠ z in 𝓝[L ×ˢ permutohedron S] (l, p), slack z.2 T = 0 → k z = 0) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[L ×ˢ permutohedron S] (l, p), |k z| ≤ C * h z := by
  obtain ⟨c, hc, hder⟩ := exists_deriv_eq_mul_sum hT hT0 hTS hl hp hpT hh.hasFDerivAt hnonneg hface
    hne
  obtain ⟨D, hD, hdist⟩ := exists_dist_face_le hT hT0 hTS
  have hδ : 0 < c / (2 * (D + 1)) := by positivity
  -- the estimates for pairs of points near `(l, p)`
  obtain ⟨r₁, hr₁, hball⟩ : ∃ r > 0, ∀ z ∈ Metric.ball (l, p) r, ∀ z' ∈ Metric.ball (l, p) r,
      ‖h z - h z' - h' (z - z')‖ ≤ c / (2 * (D + 1)) * ‖z - z'‖ ∧
      ‖k z - k z' - k' (z - z')‖ ≤ 1 * ‖z - z'‖ := by
    obtain ⟨N, hN, N', hN', hNN⟩ := mem_nhds_prod_iff.1
      ((hh.isLittleO.def hδ).and (hk.isLittleO.def one_pos))
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN hN')
    exact ⟨r, hr, fun z hz z' hz' => hNN (mk_mem_prod (hrN hz).1 (hrN hz').2)⟩
  obtain ⟨r₂, hr₂, hzero⟩ := Metric.mem_nhdsWithin_iff.1 (hface.and hkface)
  set r := min r₁ r₂ with hr
  have hnear : ∀ᶠ z in 𝓝[L ×ˢ permutohedron S] (l, p), dist z (l, p) + D * slack z.2 T < r := by
    have h1 : Continuous fun z : Λ × (ι → ℝ) => dist z (l, p) + D * slack z.2 T := by
      have := continuous_slack (T := T)
      fun_prop
    refine nhdsWithin_le_nhds (h1.continuousAt.eventually_lt_const ?_)
    simpa [hpT, hr] using ⟨hr₁, hr₂⟩
  refine ⟨(‖k'‖ + 1) * D * (2 / c), ?_⟩
  filter_upwards [hnear, self_mem_nhdsWithin] with z hz hzL
  obtain ⟨y, hy, hyT, hyz⟩ := hdist z.2 hzL.2
  have hs : 0 ≤ slack z.2 T := slack_nonneg hzL.2 hT
  have hzy : z - (z.1, y) = (0, z.2 - y) := by
    ext1 <;> simp
  have hzyn : ‖z - (z.1, y)‖ ≤ D * slack z.2 T := by
    rw [hzy, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact hyz
  have hd : dist (z.1, y) (l, p) < r := by
    calc dist (z.1, y) (l, p) ≤ dist (z.1, y) z + dist z (l, p) := dist_triangle _ _ _
      _ ≤ D * slack z.2 T + dist z (l, p) := by
        rw [dist_comm, dist_eq_norm]
        gcongr
      _ < r := by rwa [add_comm]
  have hd' : dist z (l, p) < r := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hz
  obtain ⟨h0, k0⟩ := hzero ⟨lt_of_lt_of_le hd (min_le_right _ _), mk_mem_prod hzL.1 hy⟩
  obtain ⟨e1, e2⟩ := hball z (lt_of_lt_of_le hd' (min_le_left _ _)) (z.1, y)
    (lt_of_lt_of_le hd (min_le_left _ _))
  have hsum : ∑ i ∈ T, (z.2 - y) i = slack z.2 T := by
    have : slack z.2 T = slack y T + ∑ i ∈ T, (z.2 - y) i := by
      rw [← slack_add, add_sub_cancel]
    rw [this, hyT, zero_add]
  rw [h0 hyT, sub_zero, hzy, hder _ (sub_mem_tangent hzL.2 hy), hsum, ← hzy, Real.norm_eq_abs] at e1
  rw [k0 hyT, sub_zero] at e2
  have h1 : c / 2 * slack z.2 T ≤ h z := by
    have h2 : c / (2 * (D + 1)) * ‖z - (z.1, y)‖ ≤ c / 2 * slack z.2 T := by
      calc c / (2 * (D + 1)) * ‖z - (z.1, y)‖ ≤ c / (2 * (D + 1)) * (D * slack z.2 T) := by gcongr
        _ = c / 2 * slack z.2 T * (D / (D + 1)) := by field_simp
        _ ≤ c / 2 * slack z.2 T * 1 := by
          gcongr
          exact div_le_one_of_le₀ (by linarith) (by positivity)
        _ = c / 2 * slack z.2 T := mul_one _
    have h3 := neg_abs_le (h z - c * slack z.2 T)
    linarith
  calc |k z| = ‖k' (z - (z.1, y)) + (k z - k' (z - (z.1, y)))‖ := by
        rw [add_sub_cancel, Real.norm_eq_abs]
    _ ≤ ‖k'‖ * ‖z - (z.1, y)‖ + 1 * ‖z - (z.1, y)‖ :=
        (norm_add_le _ _).trans (add_le_add (k'.le_opNorm _) e2)
    _ = (‖k'‖ + 1) * ‖z - (z.1, y)‖ := by ring
    _ ≤ (‖k'‖ + 1) * (D * slack z.2 T) := by gcongr
    _ = (‖k'‖ + 1) * D * (2 / c) * (c / 2 * slack z.2 T) := by field_simp
    _ ≤ (‖k'‖ + 1) * D * (2 / c) * h z := by gcongr

end StatementNotions.KhovanovFlow
