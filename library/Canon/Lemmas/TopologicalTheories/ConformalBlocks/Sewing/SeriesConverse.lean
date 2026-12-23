/-
Every function on a smoothed curve is the sum of the series of a function of the nodal curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.BranchSums

/-!
# Functions on smoothed curves are series

For small `z` a function which agrees across the node `ξ η = z` is, off small discs, a function of
the nodal curve plus the sum of branch functions with its principal parts on the annulus.  A
difference with no nodal part has regular parts which are small multiples of themselves, so it is
zero: the function is the sum of the series of its nodal part.

## Main results

* `FarTopology.ConformalBlocks.exists_nodalPart`.
* `FarTopology.ConformalBlocks.IsNodalSeries.seriesFunction_eq_add_branchSum`.
* `FarTopology.ConformalBlocks.IsMatched.exists_eq_expansionSum`.
-/

open Set Filter Metric CFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A power series which vanishes on an annulus within its disc has no coefficients. -/
theorem eq_zero_of_hasSum_zero {c : ℕ → ℂ} {C ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hc : ∀ n, ‖c n‖ * ρ ^ n ≤ C)
    (h : ∀ w : ℂ, r < ‖w‖ → ‖w‖ < ρ → HasSum (fun n => c n * w ^ n) 0) : c = 0 := by
  obtain ⟨σ, hrσ, hσρ⟩ := exists_between hrρ
  have hρ : 0 < ρ := hr.trans hrρ
  obtain ⟨h1, h2, h3⟩ := analyticOnNhd_tsum_pow (a := c) (A := C) (S := ρ⁻¹) (inv_nonneg.2 hρ.le)
    (fun n => by rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ n)]; exact hc n)
    (r := σ) (by rw [← div_eq_mul_inv, div_lt_one hρ]; exact hσρ)
  obtain ⟨w₀, hw₁, hw₂⟩ : ∃ x : ℝ, r < x ∧ x < σ := exists_between hrσ
  have hw₀ : ((w₀ : ℝ) : ℂ) ∈ {w : ℂ | r < ‖w‖} ∩ ball 0 σ := by
    have hn : ‖((w₀ : ℝ) : ℂ)‖ = w₀ := Complex.norm_of_nonneg (hr.trans hw₁).le
    exact ⟨hw₁.trans_eq hn.symm, mem_ball_zero_iff.2 (hn.trans_lt hw₂)⟩
  have heq := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) σ).isPreconnected hw₀.2 (eventually_of_mem
      (((isOpen_lt continuous_const continuous_norm).inter isOpen_ball).mem_nhds hw₀)
      fun w hw => (h2 w hw.2).unique (h w hw.1 ((mem_ball_zero_iff.1 hw.2).trans hσρ)))
  funext n
  have ht := congrArg (PowerSeries.coeff n) ((h3 (hr.trans hrσ)).symm.trans
    ((TopologicalRecursion.taylorSeries_congr (g := fun _ => 0) (eventually_of_mem
      (ball_mem_nhds 0 (hr.trans hrσ)) heq)).trans (TopologicalRecursion.taylorSeries_const 0)))
  rwa [PowerSeries.coeff_mk, map_zero, map_zero] at ht

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  [Finite κ] {P : InsertionData X κ} {a b : κ} {g : Bool → ℕ → markedFunctions P} {n₀ : ℕ}
  {r ρ M R : ℝ} {z : ℂ}
  (hg : ∀ s N, 1 ≤ N →
    (∀ s', ∀ j ≤ (0 : ℤ), (expansionHom P (g s N) (branchPoint a b s')).coeff j =
      if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
    (∀ i, i ≠ a → i ≠ b → ∀ j < -(n₀ : ℤ), (expansionHom P (g s N) i).coeff j = 0) ∧
    ∀ y ∈ discExterior P r, ‖(g s N).1 y‖ ≤ M * R ^ N)
  (hM : 0 ≤ M) (hR : 0 ≤ R) (hr : IsDiscRadius P r) (hρ : r < ρ) (hρr : ρ < 2 * r)
  (hzr : ‖z‖ < r * r) (hz0 : z ≠ 0) (hzR : ‖z‖ * (R / ρ) < 1)
include hg hM hR hr hρ hρr hzr hz0 hzR

omit [Finite κ] hzr hz0 in
/-- On the overlap of the annulus with the exterior, a difference is a power series. -/
theorem hasSum_sub_branchSum {f : X → ℂ} {q : Bool → ℕ → ℂ}
    (hq : HasBranchCoefficients P a b ρ z f q) (s : Bool) {w : ℂ} (hw : ‖z‖ < ρ * ‖w‖)
    (hw' : ‖w‖ < ρ) :
    HasSum (fun n => (q s n - branchRegular a b g q z s n) * w ^ n)
      (f ((P.coord (branchPoint a b s)).symm w) -
        branchSum g q z ((P.coord (branchPoint a b s)).symm w)) := by
  obtain ⟨C, hC⟩ := hq.bound
  obtain ⟨A, B, hA, hB, hf⟩ := hq.sums s w hw hw'
  obtain ⟨E, B', hE, hB', hH⟩ := hasSum_branchSum hg hM hR (hr.pos.trans hρ) hC hr hzR s hw
    (hw'.trans hρr)
  rw [hf, hH, hB.unique hB', add_sub_add_right_eq_sub]
  exact (hA.sub hE).congr_fun fun n => sub_mul _ _ _

omit hz0 in
/-- **The nodal part of a matched function.** -/
theorem exists_nodalPart (hab : a ≠ b) {f : X → ℂ} (hf : IsMatched P a b r z f)
    {q : Bool → ℕ → ℂ} (hq : HasBranchCoefficients P a b ρ z f q) :
    ∃ f₀ ∈ nodalFunctions P a b, ∀ y ∈ discExterior P r, f₀.1 y = f y - branchSum g q z y := by
  classical
  have hρ0 : 0 < ρ := hr.pos.trans hρ
  obtain ⟨C, hC⟩ := hq.bound
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ ‖q false 0‖ * ρ ^ 0).trans (hC false 0)
  obtain ⟨σ, hrσ, hσρ⟩ := exists_between hρ
  set e : Bool → ℕ → ℂ := fun s n => q s n - branchRegular a b g q z s n
  set C' := C + 2 * (C * M * ((1 - ‖z‖ * (R / ρ))⁻¹ - 1))
  have he : ∀ s n, ‖e s n‖ ≤ C' * ρ⁻¹ ^ n := by
    intro s n
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ0 n)]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add (hC s n) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ0.le hρr.le n) (norm_nonneg _))
      (norm_branchRegular_le hg hM hR hρ0 hC hr hzR s n))
  have han := fun s => analyticOnNhd_tsum_pow (inv_nonneg.2 hρ0.le) (he s) (r := σ)
    (by rw [← div_eq_mul_inv, div_lt_one hρ0]; exact hσρ)
  set E : Bool → ℂ → ℂ := fun s w => ∑' n, e s n * w ^ n
  set U : Bool → Set X := fun s => (P.coord (branchPoint a b s)).symm '' ball 0 σ
  have hσ2 : σ < 2 * r := hσρ.trans hρr
  have hball : ball (0 : ℂ) σ ⊆ closedBall 0 (2 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hσ2.le)
  have hU : ∀ s, IsOpen (U s) := fun s => (P.coord _).symm.isOpen_image_of_subset_source
    isOpen_ball (hball.trans (hr.subset_target _))
  have hUd : ∀ s s', s ≠ s' → Disjoint (U s) (U s') := fun s s' hs =>
    (hr.disjoint _ _ ((branchPoint_injective hab).ne hs)).mono (image_mono hball) (image_mono hball)
  set F : X → ℂ := fun y => if y ∈ U false then E false (P.coord a y) else
    if y ∈ U true then E true (P.coord b y) else f y - branchSum g q z y
  have hFU : ∀ s, ∀ w ∈ ball (0 : ℂ) σ, F ((P.coord (branchPoint a b s)).symm w) = E s w := by
    intro s w hw
    have hm : (P.coord (branchPoint a b s)).symm w ∈ U s := ⟨w, hw, rfl⟩
    have hinv := (P.coord (branchPoint a b s)).right_inv (hr.subset_target _ (hball hw))
    cases s with
    | false => exact (if_pos hm).trans (congrArg (E false) hinv)
    | true =>
      exact ((if_neg fun h => (hUd true false (by decide)).le_bot ⟨hm, h⟩).trans
        (if_pos hm)).trans (congrArg (E true) hinv)
  have hzlt : ∀ w : ℂ, r ≤ ‖w‖ → ‖z‖ < ρ * ‖w‖ := fun w hw =>
    hzr.trans_le (mul_le_mul hρ.le hw hr.pos.le hρ0.le)
  have hFext : ∀ y, (∀ s, y ∉ (P.coord (branchPoint a b s)).symm '' ball 0 r) →
      F y = f y - branchSum g q z y := by
    intro y hy
    by_cases hU' : ∃ s, y ∈ U s
    · obtain ⟨s, w, hw, rfl⟩ := hU'
      rw [hFU s w hw]
      exact (hasSum_sub_branchSum hg hM hR hr hρ hρr hzR hq s
        (hzlt w (not_lt.1 fun h => hy s ⟨w, mem_ball_zero_iff.2 h, rfl⟩))
        ((mem_ball_zero_iff.1 hw).trans hσρ)).tsum_eq
    · rw [not_exists] at hU'
      simp only [F, if_neg (hU' false), if_neg (hU' true)]
  have hout : ∀ i, i ≠ a → i ≠ b → ∀ s, ∀ w ∈ closedBall (0 : ℂ) (2 * r),
      (P.coord i).symm w ∉ (P.coord (branchPoint a b s)).symm '' closedBall 0 r := by
    rintro i hia hib s w hw ⟨v, hv, hvw⟩
    refine (hr.disjoint (branchPoint a b s) i (by cases s <;> exact Ne.symm ‹_›)).le_bot
      ⟨⟨v, closedBall_subset_closedBall (by linarith [hr.pos]) hv, hvw⟩, ⟨w, hw, rfl⟩⟩
  have hsmall : ‖z‖ / (2 * r) ≤ r := by
    rw [div_le_iff₀ (by linarith [hr.pos])]
    nlinarith [hr.pos]
  have hd : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y := by
    intro y hy
    by_cases hU' : ∃ s, y ∈ U s
    · obtain ⟨s, w, hw, rfl⟩ := hU'
      refine mdifferentiableAt_of_comp hr _ (hball hw) (((han s).1 w hw).differentiableAt
        |>.congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact hFU s v hv
    · rw [not_exists] at hU'
      have hy' : ∀ s, y ∉ (P.coord (branchPoint a b s)).symm '' closedBall 0 r := fun s h =>
        hU' s (image_mono (closedBall_subset_ball hrσ) h)
      refine ((hf.mdifferentiableAt y hy
        (fun h => hy' false (image_mono (closedBall_subset_closedBall hsmall) h))
        fun h => hy' true (image_mono (closedBall_subset_closedBall hsmall) h)).sub
        (mdifferentiableAt_branchSum hg hM hR hρ0 hC hr hzR hy hy')).congr_of_eventuallyEq ?_
      have hcl : ∀ s, IsClosed ((P.coord (branchPoint a b s)).symm '' closedBall 0 r) := fun s =>
        ((isCompact_closedBall _ _).image_of_continuousOn ((P.coord _).continuousOn_symm.mono
          ((closedBall_subset_closedBall (by linarith [hr.pos])).trans
            (hr.subset_target _)))).isClosed
      filter_upwards [((hcl false).isOpen_compl.inter (hcl true).isOpen_compl).mem_nhds
        ⟨hy' false, hy' true⟩] with y' hy''
      exact hFext y' fun s h => by
        cases s
        exacts [hy''.1 (image_mono ball_subset_closedBall h),
          hy''.2 (image_mono ball_subset_closedBall h)]
  -- the expansions
  have hser : ∀ s, ∃ c : LaurentSeries ℂ,
      c.IsExpansionAtZero (F ∘ (P.coord (branchPoint a b s)).symm) ∧
        ∀ j : ℤ, c.coeff j = if 0 ≤ j then e s j.toNat else 0 := by
    intro s
    refine ⟨HahnSeries.ofSuppBddBelow (fun j => if 0 ≤ j then e s j.toNat else 0)
      ⟨0, fun j hj => le_of_not_gt fun h => hj (if_neg (not_le.2 h))⟩, ?_, fun _ => rfl⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (hr.pos.trans hrσ))]
      with w hw
    rw [Function.comp_apply, hFU s w hw]
    refine ((Nat.cast_injective (R := ℤ)).hasSum_iff fun j hj => ?_).1
      (((han s).2.1 w hw).congr_fun fun n => ?_)
    · exact mul_eq_zero_of_left (if_neg fun h => hj ⟨j.toNat, Int.toNat_of_nonneg h⟩) _
    · rw [Function.comp_apply, zpow_natCast]
      show (if (0 : ℤ) ≤ n then e s (n : ℤ).toNat else 0) * w ^ n = _
      rw [if_pos (Int.natCast_nonneg n), Int.toNat_natCast]
  choose c hc hcc using hser
  have hex : ∀ i, ∃ d : LaurentSeries ℂ, d.IsExpansionAtZero (F ∘ (P.coord i).symm) := by
    intro i
    by_cases hi : ∃ s, branchPoint a b s = i
    · obtain ⟨s, rfl⟩ := hi
      exact ⟨c s, hc s⟩
    have hia : i ≠ a := fun h => hi ⟨false, h.symm⟩
    have hib : i ≠ b := fun h => hi ⟨true, h.symm⟩
    obtain ⟨d, hd⟩ := hf.expansion i hia hib
    obtain ⟨d', hd'⟩ := exists_expansion_branchSum hg hM hR hρ0 hC hr hzR hia hib
    refine ⟨d + (-1 : ℂ) • d', (hd.add_series (hd'.smul_series _)).of_eventuallyEq ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds (0 : ℂ) (by linarith [hr.pos] : (0 : ℝ) < 2 * r))] with w hw
    simp [hFext _ fun s h => hout i hia hib s w hw (image_mono ball_subset_closedBall h),
      sub_eq_add_neg]
  refine ⟨⟨F, hd, hex⟩, (mem_nodalFunctions_iff P a b).2 ⟨fun s j hj => ?_, ?_⟩, fun y hy =>
    hFext y fun s h => hy (mem_iUnion.2 ⟨_, h⟩)⟩
  · rw [(isExpansionAtZero_expansionHom P _ _).eq_series (hc s), hcc, if_neg (not_le.2 hj)]
  · have h : ∀ s, (expansionHom P ⟨F, hd, hex⟩ (branchPoint a b s)).coeff 0 = q s 0 := fun s => by
      rw [(isExpansionAtZero_expansionHom P _ _).eq_series (hc s), hcc, if_pos le_rfl]
      simp only [Int.toNat_zero, e, branchRegular]
      rw [sub_eq_self]
      refine Finset.sum_eq_zero fun s' _ => ?_
      refine (tsum_congr fun k => ?_).trans tsum_zero
      rcases eq_or_ne k 0 with rfl | hk
      · simp [polarTerm]
      · rw [polarTerm, if_neg hk, map_smul, Pi.smul_apply, HahnSeries.coeff_smul, Nat.cast_zero,
          (hg s' k (Nat.one_le_iff_ne_zero.2 hk)).1 s 0 le_rfl, if_neg (fun h => hk (by omega)),
          smul_zero, mul_zero]
    exact ((h false).trans hq.zero_eq).trans (h true).symm

omit [Finite κ] in
/-- A function without nodal part has no coefficients. -/
theorem eq_zero_of_eq_branchSum (hsm : 2 * M * ((1 - ‖z‖ * (R / ρ))⁻¹ - 1) < 1) {f : X → ℂ}
    {q : Bool → ℕ → ℂ} (hq : HasBranchCoefficients P a b ρ z f q)
    (hf : ∀ y ∈ discExterior P r, f y = branchSum g q z y) : q = 0 := by
  have hρ0 : 0 < ρ := hr.pos.trans hρ
  obtain ⟨C₀, hC₀⟩ := hq.bound
  set θ := 2 * M * ((1 - ‖z‖ * (R / ρ))⁻¹ - 1)
  have hθ : 0 ≤ θ := mul_nonneg (by linarith) (sub_nonneg.2 ((one_le_inv₀ (sub_pos.2 hzR)).2
    (sub_le_self _ (by positivity))))
  have hfix : ∀ s, (fun n => q s n - branchRegular a b g q z s n) = 0 := fun s => by
    refine eq_zero_of_hasSum_zero (C := C₀ + θ * C₀) hr.pos hρ (fun n => ?_) fun w hw hw' => ?_
    · refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
      rw [add_mul]
      refine add_le_add (hC₀ s n) ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρr.le n)
        (norm_nonneg _)).trans ((norm_branchRegular_le hg hM hR hρ0 hC₀ hr hzR s n).trans_eq ?_))
      simp only [θ]
      ring
    · have h := hasSum_sub_branchSum hg hM hR hr hρ hρr hzR hq s
        (hzr.trans_le (mul_le_mul hρ.le hw.le hr.pos.le hρ0.le)) hw'
      rwa [hf _ (coord_symm_mem_discExterior hr
        (mem_closedBall_zero_iff.2 (hw'.trans hρr).le) hw.le), sub_self] at h
  have hiter : ∀ k : ℕ, ∀ s n, ‖q s n‖ * ρ ^ n ≤ θ ^ k * C₀ := by
    intro k
    induction k with
    | zero => simpa using hC₀
    | succ k ih =>
      intro s n
      rw [show q s n = branchRegular a b g q z s n from sub_eq_zero.1 (congrFun (hfix s) n)]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρr.le n) (norm_nonneg _)).trans
        ((norm_branchRegular_le hg hM hR hρ0 ih hr hzR s n).trans_eq ?_)
      simp only [θ]
      ring
  funext s n
  have h0 : ‖q s n‖ * ρ ^ n ≤ 0 := by
    have ht : Tendsto (fun k => θ ^ k * C₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hsm).mul_const C₀
    exact ge_of_tendsto' ht fun k => hiter k s n
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left h0 (pow_pos hρ0 n))

omit [Finite κ] hzr in
/-- **The sum of a series is its first term and branch functions.** -/
theorem IsNodalSeries.seriesFunction_eq_add_branchSum {S : ℝ} (hS : 0 ≤ S) (hzS : ‖z‖ * S < 1)
    {u : ℕ → markedFunctions P} (hu : IsNodalSeries P a b r S u)
    (hspan : ∀ k, 1 ≤ k →
      u k ∈ Submodule.span ℂ (g false '' Icc 1 k ∪ g true '' Icc 1 k))
    {y : X} (hy : y ∈ discExterior P r) :
    seriesFunction P u z y = (u 0).1 y + branchSum g
      (fun s n => ∑' k, z ^ k * (expansionHom P (u k) (branchPoint a b s)).coeff n) z y := by
  classical
  have hρ0 : 0 < ρ := hr.pos.trans hρ
  obtain ⟨A, hA⟩ := hu.exists_norm_coeff_le hr
  let qj : ℕ → Bool → ℕ → ℂ := fun j s n =>
    (expansionHom P (u j) (branchPoint a b s)).coeff n
  have hqj : ∀ j s n, ‖qj j s n‖ * ρ ^ n ≤ A * S ^ j := fun j s n => by
    refine (mul_le_mul (hA j _ _) (pow_le_pow_left₀ hρ0.le hρr.le n) (pow_nonneg hρ0.le n)
      ((norm_nonneg _).trans (hA j (branchPoint a b s) n))).trans_eq ?_
    rw [zpow_neg, zpow_natCast, inv_mul_cancel_right₀ (pow_ne_zero n (by linarith [hr.pos]))]
  let G : Bool → ℕ × ℕ → ℂ := fun s p => z ^ p.1 * z ^ p.2 * (polarTerm g (qj p.1) s p.2).1 y
  have hG : ∀ s, Summable (G s) := fun s => by
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (by positivity) hzS).mul_of_nonneg
        (summable_geometric_of_lt_one (by positivity) hzR) (fun _ => by positivity)
          fun _ => by positivity).mul_left (A * M)) fun p => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    refine (mul_le_mul_of_nonneg_left (norm_polarTerm_le hg hM hR hρ0 (hqj p.1) s p.2 hy)
      (by positivity)).trans_eq ?_
    rw [mul_pow, mul_pow]
    ring
  have hdiag : ∀ k, u k = (if k = 0 then u 0 else 0) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ∑ s, polarTerm g (qj p.1) s p.2 := by
    intro k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ∑ s, polarTerm g (qj i) s j), ← Finset.sum_range_reflect]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [polarTerm]
    rw [if_neg hk.ne', zero_add]
    let T : markedFunctions P →ₗ[ℂ] markedFunctions P := ∑ m ∈ Finset.Icc 1 k, ∑ s,
      (expansionCoeff P (branchPoint a b s) (-(m : ℤ))).smulRight (g s m)
    have hT : u k = T (u k) := by
      refine LinearMap.eqOn_span' (f := LinearMap.id) (g := T) ?_ (hspan k hk)
      rintro _ (⟨N, hN, rfl⟩ | ⟨N, hN, rfl⟩) <;>
      · simp only [T, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
          expansionCoeff, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single N (fun m _ hm => Finset.sum_eq_zero fun s _ => by
          rw [(hg _ N hN.1).1 s _ (by omega), if_neg fun h => hm (by have := h.2; omega),
            zero_smul]) fun h => absurd (Finset.mem_Icc.2 hN) h]
        simp [(hg _ N hN.1).1 _ _ (show (-(N : ℤ)) ≤ 0 by omega)]
    rw [hT, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot k.succ_pos]
    simp only [Nat.sub_zero, Nat.sub_self, polarTerm, ↓reduceIte, Finset.sum_const_zero, zero_add,
      T, LinearMap.sum_apply, LinearMap.smulRight_apply, expansionCoeff, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← Finset.Ico_add_one_right_eq_Icc 1 k]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.1 hm
    rw [if_neg (by omega), show k - (k - m) = m by omega]
    refine congrArg (· • g s m) ?_
    have h1 := hu.matching (k - m) k
    have h2 := hu.matching k (k - m)
    rw [show ((k - m : ℕ) : ℤ) - k = -(m : ℤ) by omega,
      show (k : ℤ) - ((k - m : ℕ) : ℤ) = m by omega] at h1 h2
    cases s
    · exact h1
    · exact h2.symm
  have hrows : ∀ s, ∀ m, HasSum (fun j => G s (j, m)) (z ^ m *
      (polarTerm g (fun s n => ∑' k, z ^ k * qj k s n) s m).1 y) := by
    intro s m
    have h := ((hG s).comp_injective
      (i := fun j : ℕ => (j, m)) fun i j hij => (Prod.ext_iff.1 hij).1).hasSum
    simp only [Function.comp_def] at h
    suffices he : ∑' j, G s (j, m) = z ^ m *
        (polarTerm g (fun s n => ∑' k, z ^ k * qj k s n) s m).1 y from he ▸ h
    rcases eq_or_ne m 0 with rfl | hm
    · simp [G, polarTerm]
    · simp only [G, polarTerm, if_neg hm, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← tsum_mul_right, ← tsum_mul_left]
      exact tsum_congr fun j => by ring
  have htot : ∀ s, seriesFunction P (polarTerm g (fun s n => ∑' k, z ^ k * qj k s n) s) z y =
      ∑' p, G s p := fun s =>
    ((((Equiv.prodComm ℕ ℕ).hasSum_iff.2 (hG s).hasSum)).prod_fiberwise fun m =>
      hrows s m).tsum_eq
  have hanti : HasSum (fun k => z ^ k * (u k).1 y - if k = 0 then (u 0).1 y else 0)
      (∑ s, ∑' p, G s p) := by
    have hs : HasSum (fun p => ∑ s, G s p) (∑ s, ∑' p, G s p) :=
      hasSum_sum fun s _ => (hG s).hasSum
    refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hs).sigma fun k =>
      hasSum_fintype _).congr_fun fun k => ?_
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k) (fun p => ∑ s, G s p)]
    conv_lhs => rw [hdiag k]
    simp only [Submodule.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      mul_add, Finset.mul_sum]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [G]
    · simp only [if_neg hk, Submodule.coe_zero, Pi.zero_apply, mul_zero, zero_add, sub_zero, G]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun s _ => ?_
      rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
  have h := hanti.add (hasSum_ite_eq 0 ((u 0).1 y))
  simp only [sub_add_cancel] at h
  rw [seriesFunction, h.tsum_eq, branchSum, add_comm]
  simp only [qj] at htot
  simp only [htot]

/-- **Every matched function is a series of a nodal one**, as far as its expansions show. -/
theorem IsMatched.exists_eq_expansionSum (hab : a ≠ b) {S : ℝ} (hS : 0 ≤ S) (hzS : ‖z‖ * S < 1)
    (hsm : 2 * M * ((1 - ‖z‖ * (R / ρ))⁻¹ - 1) < 1) {f : X → ℂ} (hf : IsMatched P a b r z f) :
    ∃ f₀ ∈ nodalFunctions P a b, ∀ u, u 0 = f₀ → IsNodalSeries P a b r S u →
      (∀ k, 1 ≤ k → u k ∈ Submodule.span ℂ (g false '' Icc 1 k ∪ g true '' Icc 1 k)) →
        ∀ i, i ≠ a → i ≠ b → ∀ c : LaurentSeries ℂ,
          c.IsExpansionAtZero (f ∘ (P.coord i).symm) → c = expansionSum P u z i := by
  have hρ0 : 0 < ρ := hr.pos.trans hρ
  obtain ⟨q, hq⟩ := hf.exists_hasBranchCoefficients hab hr hρ0 hρr hz0
    (hzr.trans_le (mul_le_mul hρ.le hρ.le hr.pos.le hρ0.le))
  obtain ⟨f₀, hf₀, hff₀⟩ := exists_nodalPart hg hM hR hr hρ hρr hzr hzR hab hf hq
  refine ⟨f₀, hf₀, fun u hu0 hu hspan i hia hib c hc => ?_⟩
  obtain ⟨Cq, hCq⟩ := hq.bound
  have hF := hu.hasBranchCoefficients hr hS hzS hz0 hρ0 hρr
  set qF : Bool → ℕ → ℂ :=
    fun s n => ∑' k, z ^ k * (expansionHom P (u k) (branchPoint a b s)).coeff n
  obtain ⟨CF, hCF⟩ := hF.bound
  -- the difference has no nodal part, hence no coefficients
  have hlin : ∀ y ∈ discExterior P r,
      branchSum g (q - qF) z y = branchSum g q z y - branchSum g qF z y := by
    intro y hy
    have hs : ∀ {q' : Bool → ℕ → ℂ} {C}, (∀ s n, ‖q' s n‖ * ρ ^ n ≤ C) → ∀ s,
        Summable fun k => z ^ k * (polarTerm g q' s k).1 y := fun {q' C} hC s => by
      refine Summable.of_norm_bounded
        (((summable_geometric_of_lt_one (by positivity) hzR).mul_left (C * M))) fun k => ?_
      rw [norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (norm_polarTerm_le hg hM hR hρ0 hC s k hy)
        (by positivity)).trans_eq ?_
      rw [mul_pow]
      ring
    simp only [branchSum, seriesFunction, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← (hs hCq s).tsum_sub (hs hCF s)]
    refine tsum_congr fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [polarTerm]
    · simp only [polarTerm, if_neg hk, Submodule.coe_smul, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
  have hqq : q - qF = 0 := eq_zero_of_eq_branchSum hg hM hR hr hρ hρr hzr hz0 hzR hsm
    (hq.sub hρ0.le hF) fun y hy => by
      have h1 := hff₀ y hy
      rw [Pi.sub_apply, hlin y hy, hu.seriesFunction_eq_add_branchSum hg hM hR hr hρ hρr hz0
        hzR hS hzS hspan hy, hu0, h1]
      ring
  have hext : ∀ y ∈ discExterior P r, f y = seriesFunction P u z y := fun y hy => by
    rw [hu.seriesFunction_eq_add_branchSum hg hM hR hr hρ hρr hz0 hzR hS hzS hspan hy, hu0,
      hff₀ y hy, sub_eq_zero.1 hqq, sub_add_cancel]
  -- so the expansions agree
  have hd := hu.isExpansionAtZero_expansionSum hr hS hzS hia hib
  refine sub_eq_zero.1 (HahnSeries.ext (funext fun j => ?_))
  set d := c - expansionSum P u z i
  set D : ℂ → ℂ := fun w => f ((P.coord i).symm w) - seriesFunction P u z ((P.coord i).symm w)
  have hdD : d.IsExpansionAtZero D := by
    filter_upwards [hc, hd] with w h1 h2
    exact (h1.sub h2).congr_fun fun j => by simp [d, sub_mul]
  have hdiff : ∀ w ∈ closedBall (0 : ℂ) (2 * r), w ≠ 0 → DifferentiableAt ℂ D w := by
    intro w hw hw0
    have hmem := coord_symm_notMem_range hr (j := i) hw hw0
    have hnot : ∀ s, (P.coord i).symm w ∉
        (P.coord (branchPoint a b s)).symm '' closedBall 0 (‖z‖ / (2 * r)) := by
      rintro s ⟨v, hv, hvw⟩
      have hle : ‖z‖ / (2 * r) ≤ 2 * r := by
        rw [div_le_iff₀ (by linarith [hr.pos])]
        nlinarith [hr.pos]
      exact (hr.disjoint (branchPoint a b s) i (by cases s <;> exact Ne.symm ‹_›)).le_bot
        ⟨⟨v, closedBall_subset_closedBall hle hv, hvw⟩, ⟨w, hw, rfl⟩⟩
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp w
      ((hf.mdifferentiableAt _ hmem (hnot false) (hnot true)).sub
        (hu.mdifferentiableAt_seriesFunction hr hS hzS hmem (hnot false) (hnot true)))
      (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 i).1).mdifferentiableOn (by simp) w
        (hr.subset_target i hw)).mdifferentiableAt
          ((P.coord i).open_target.mem_nhds (hr.subset_target i hw))))
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn (f := D)
    fun w hw => (hdiff w (closedBall_subset_closedBall hρr.le (sphere_subset_closedBall hw))
      (norm_pos_iff.1 (hρ0.trans_eq (mem_sphere_zero_iff_norm.1 hw).symm))
        ).continuousAt.continuousWithinAt
  set N := min j d.order
  have hz' : (fun n : ℕ => d.coeff (N + n)) = 0 := by
    refine eq_zero_of_hasSum_zero (C := B * ρ ^ (-N)) hr.pos hρ (fun n => ?_) fun w hw hw' => ?_
    · refine (mul_le_mul_of_nonneg_right (hdD.norm_coeff_le hρ0 (fun v hv hv0 => hdiff v
        (closedBall_subset_closedBall hρr.le hv) hv0) hB (N + n)) (by positivity)).trans_eq ?_
      rw [neg_add, zpow_add₀ hρ0.ne', zpow_neg _ (n : ℤ), zpow_natCast]
      field_simp
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (hr.pos.trans hw)
      have hsum := hasSum_expansion_of_differentiableAt hdD (ρ := ρ)
        (fun v hv hv0 => hdiff v
          (closedBall_subset_closedBall hρr.le (ball_subset_closedBall hv)) hv0)
        (mem_ball_zero_iff.2 hw') hw0
      have hD : D w = 0 := sub_eq_zero.2 (hext _ (coord_symm_mem_discExterior hr
        (mem_closedBall_zero_iff.2 (hw'.trans hρr).le) hw.le))
      rw [hD] at hsum
      have hinj : Function.Injective fun m : ℕ => N + (m : ℤ) := fun a b h => by simpa using h
      have h := ((hinj.hasSum_iff (f := fun j : ℤ => d.coeff j * w ^ j) fun j' hj' => by
        have hlt : j' < N := lt_of_not_ge fun hle => hj' ⟨(j' - N).toNat, by
          show N + ((j' - N).toNat : ℤ) = j'
          omega⟩
        rw [HahnSeries.coeff_eq_zero_of_lt_order (hlt.trans_le (min_le_right _ _)), zero_mul]).2
          hsum).mul_left (w ^ (-N))
      rw [mul_zero] at h
      refine h.congr_fun fun m => ?_
      rw [Function.comp_apply, zpow_add₀ hw0, zpow_natCast, zpow_neg]
      field_simp
  obtain ⟨k, hk⟩ := Int.le.dest (min_le_left j d.order)
  rw [← hk]
  exact congrFun hz' k

end FarTopology.ConformalBlocks

end
