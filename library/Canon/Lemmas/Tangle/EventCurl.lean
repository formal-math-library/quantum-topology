/-
Passing a cusp event of a smooth family of tangles is a first Reidemeister move from the earlier
member of the family to the hybrid at the cusp.
-/
import Canon.Lemmas.Tangle.EventLocal
import Canon.Lemmas.Tangle.EventWindows
import Canon.Lemmas.Reidemeister.Smooth.EventCusp

/-!
# The first Reidemeister move at a cusp event

At a cusp event of a smooth family of tangles one branch of the projection has a nondegenerate
cusp over a point `x₀` of the plane, and nothing else lies over `x₀`.  For times `s` before and
`t` after the event, both close to it, the hybrid `H` follows the family up to the time `t` over
a small square round `x₀` and up to the time `s` away from it.  This file shows that `F s` and
`H` are related by the first Reidemeister move, the addition or removal of a curl, inside the
square of half-side `3ρ` round `x₀`.

## Main results

* `TangleB.exists_addsCurl_of_window`: the bookkeeping of the move.  Two tangles that agree off an
  open rectangle, each meeting the closed rectangle in one window of a curve that crosses the
  rectangle cleanly, the windows having the same end points, one with injective projection and
  the other with exactly one double point, are related by the addition of a curl.
* `TangleB.IsCuspEvent.exists_isCurlMove`: passing a cusp event is a first Reidemeister move.

The local picture of the cusp is `Reidemeister.Smooth.exists_cusp`; the clean crossing of the
square by the branch is `Reidemeister.Smooth.eventually_exists_clean_crossing`.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Windows of curves and strands -/

/-- A curve that is injective on a window, lies over the open rectangle at the interior
parameters of the window and over the boundary of the rectangle at its two ends gives, after the
affine change of parameter to the unit interval, a strand across the rectangle. -/
theorem isStrandIn_comp_affine {A B : ℝ × ℝ} {f : ℝ → ℝ × ℝ × ℝ} {τm τp : ℝ} (hlt : τm < τp)
    (hf : Continuous f) (hinj : InjOn f (Icc τm τp))
    (hin : ∀ τ ∈ Ioo τm τp, proj (f τ) ∈ openRect A B)
    (hm : proj (f τm) ∈ rect A B \ openRect A B) (hp : proj (f τp) ∈ rect A B \ openRect A B) :
    IsStrandIn A B fun u : ℝ => f (τm + u * (τp - τm)) := by
  have hpos : 0 < τp - τm := sub_pos.2 hlt
  refine ⟨(hf.comp (by fun_prop)).continuousOn, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have h1 : τm + u * (τp - τm) ∈ Icc τm τp := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have h2 : τm + v * (τp - τm) ∈ Icc τm τp := ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
    have h3 := hinj h1 h2 huv
    have h4 : u * (τp - τm) = v * (τp - τm) := by linarith
    exact mul_right_cancel₀ hpos.ne' h4
  · intro u hu
    exact hin _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  · simpa using hm
  · have h1 : τm + 1 * (τp - τm) = τp := by ring
    show proj (f (τm + 1 * (τp - τm))) ∈ rect A B \ openRect A B
    rw [h1]
    exact hp

/-- Bookkeeping for the first Reidemeister move.  Two tangles in generic position agree away
from an open rectangle.  Over the closed rectangle the first is the window from `τm` to `τp` of
a curve `C` and the second the same window of a curve `C'`; the interiors of the windows lie
over the open rectangle, and at the two ends the curves agree and do not lie over it.  If the
projection of `C` is injective on the window and that of `C'` has exactly one double point
there, then the second tangle is obtained from the first by adding a curl. -/
theorem exists_addsCurl_of_window {T T' : TangleB a c} {A B : ℝ × ℝ}
    (hAO : AgreeOutside A B T T') {C C' : ℝ → ℝ × ℝ × ℝ} (hC : Continuous C)
    (hC' : Continuous C') {τm τp : ℝ} (hlt : τm < τp) (hinj' : InjOn C' (Icc τm τp))
    (hcar : T.carrier ∩ proj ⁻¹' rect A B = C '' Icc τm τp)
    (hcar' : T'.carrier ∩ proj ⁻¹' rect A B = C' '' Icc τm τp)
    (hin : ∀ τ ∈ Ioo τm τp, proj (C τ) ∈ openRect A B)
    (hin' : ∀ τ ∈ Ioo τm τp, proj (C' τ) ∈ openRect A B)
    (hm : proj (C τm) ∉ openRect A B) (hp : proj (C τp) ∉ openRect A B)
    (hm' : C' τm = C τm) (hp' : C' τp = C τp)
    (hinj : InjOn (fun τ => proj (C τ)) (Icc τm τp))
    (hdbl : ∃ x y, x ∈ Icc τm τp ∧ y ∈ Icc τm τp ∧ x < y ∧ proj (C' x) = proj (C' y) ∧
      ∀ x' ∈ Icc τm τp, ∀ y' ∈ Icc τm τp, x' < y' → proj (C' x') = proj (C' y') →
        x' = x ∧ y' = y) :
    ∃ pos : Bool, AddsCurl pos T T' := by
  classical
  obtain ⟨x, y, hx, hy, hxy, heq, huniq⟩ := hdbl
  have hrect : ∀ τ ∈ Icc τm τp, proj (C τ) ∈ rect A B := fun τ hτ =>
    (hcar.symm.subset (mem_image_of_mem C hτ)).2
  have hrect' : ∀ τ ∈ Icc τm τp, proj (C' τ) ∈ rect A B := fun τ hτ =>
    (hcar'.symm.subset (mem_image_of_mem C' hτ)).2
  have hinjC : InjOn C (Icc τm τp) := fun u hu v hv huv =>
    hinj hu hv (by show proj (C u) = proj (C v); rw [huv])
  have hmI : τm ∈ Icc τm τp := left_mem_Icc.2 hlt.le
  have hpI : τp ∈ Icc τm τp := right_mem_Icc.2 hlt.le
  have hm2 : proj (C' τm) ∈ rect A B \ openRect A B := by
    rw [hm']
    exact ⟨hrect τm hmI, hm⟩
  have hp2 : proj (C' τp) ∈ rect A B \ openRect A B := by
    rw [hp']
    exact ⟨hrect τp hpI, hp⟩
  refine ⟨decide (T'.IsPositiveCrossing (proj (C' x))), A, B, hAO,
    fun u => C (τm + u * (τp - τm)), fun u => C' (τm + u * (τp - τm)),
    isStrandIn_comp_affine hlt hC hinjC hin ⟨hrect τm hmI, hm⟩ ⟨hrect τp hpI, hp⟩,
    isStrandIn_comp_affine hlt hC' hinj' hin' hm2 hp2,
    ?_, ?_, hcar.trans (image_window_eq C hlt).symm, hcar'.trans (image_window_eq C' hlt).symm,
    ?_, proj (C' x), ?_, ?_⟩
  · simp [hm']
  · have h1 : τm + 1 * (τp - τm) = τp := by ring
    show C (τm + 1 * (τp - τm)) = C' (τm + 1 * (τp - τm))
    rw [h1, hp']
  · refine disjoint_left.2 fun z hz hzR => ?_
    obtain ⟨p, hp, q, hq, hne, hpz, hqz⟩ := hz
    obtain ⟨u, hu, rfl⟩ := hcar.subset ⟨hp, by rw [mem_preimage, hpz]; exact hzR⟩
    obtain ⟨v, hv, rfl⟩ := hcar.subset ⟨hq, by rw [mem_preimage, hqz]; exact hzR⟩
    have h1 : u = v := hinj hu hv (by show proj (C u) = proj (C v); rw [hpz, hqz])
    exact hne (by rw [h1])
  · ext z
    constructor
    · rintro ⟨⟨p, hp, q, hq, hne, hpz, hqz⟩, hzR⟩
      obtain ⟨u, hu, rfl⟩ := hcar'.subset ⟨hp, by rw [mem_preimage, hpz]; exact hzR⟩
      obtain ⟨v, hv, rfl⟩ := hcar'.subset ⟨hq, by rw [mem_preimage, hqz]; exact hzR⟩
      rw [mem_singleton_iff]
      rcases lt_trichotomy u v with h | h | h
      · obtain ⟨h1, -⟩ := huniq u hu v hv h (by rw [hpz, hqz])
        rw [← hpz, h1]
      · exact absurd (by rw [h]) hne
      · obtain ⟨h1, -⟩ := huniq v hv u hu h (by rw [hpz, hqz])
        rw [← hqz, h1]
    · intro hz
      rw [mem_singleton_iff] at hz
      subst hz
      refine ⟨⟨C' x, (hcar'.symm.subset (mem_image_of_mem C' hx)).1, C' y,
        (hcar'.symm.subset (mem_image_of_mem C' hy)).1, ?_, rfl, heq.symm⟩, hrect' x hx⟩
      intro h
      exact hxy.ne (hinj' hx hy h)
  · simp

/-! ### Families and hybrids near an event time -/

/-- A parameter of a component of a member of a family whose point projects into the open strip
has a window round it inside the parameter set of the component: it is not an end of an arc. -/
theorem exists_window_subset_familyDomain (F : ℝ → TangleB a c) {e : ℝ} {k : Fin a ⊕ Fin c}
    {t₀ : ℝ} (ht₀ : t₀ ∈ familyDomain k)
    (hx : projCurve F k e t₀ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ w > 0, Icc (t₀ - w) (t₀ + w) ⊆ familyDomain k := by
  cases k with
  | inl i =>
    have hz : ((F e).arc i t₀).2.2 ∈ Ioo 0 (F e).height := hx.2
    have h0 : t₀ ≠ 0 := by
      rintro rfl
      obtain ⟨-, -, -, h4⟩ := (F e).arc_zero_mem i
      rcases h4 with h4 | h4 <;> rw [h4] at hz
      · exact lt_irrefl _ hz.1
      · exact lt_irrefl _ hz.2
    have h1 : t₀ ≠ 1 := by
      rintro rfl
      obtain ⟨-, -, -, h4⟩ := (F e).arc_one_mem i
      rcases h4 with h4 | h4 <;> rw [h4] at hz
      · exact lt_irrefl _ hz.1
      · exact lt_irrefl _ hz.2
    have h2 : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm h0)
    have h3 : t₀ < 1 := lt_of_le_of_ne ht₀.2 h1
    refine ⟨min t₀ (1 - t₀), lt_min h2 (by linarith), fun τ hτ => ⟨?_, ?_⟩⟩
    · linarith [hτ.1, min_le_left t₀ (1 - t₀)]
    · linarith [hτ.2, min_le_right t₀ (1 - t₀)]
  | inr j => exact ⟨1, one_pos, fun _ _ => mem_univ _⟩

/-- The members of a smooth family of tangles at times near `e` are uniformly close to the member
at time `e`, parameter by parameter. -/
theorem IsSmoothFamily.exists_pos_forall_dist_lt {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (e : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u, |u - e| < δ → ∀ k τ, τ ∈ familyDomain (a := a) (c := c) k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ε := by
  have key : ∀ k : Fin a ⊕ Fin c, ∀ᶠ u in 𝓝 e, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ε := by
    intro k
    have hc : Continuous fun z : ℝ × ℝ => familyCurve F k z.1 z.2 :=
      (hF.contDiff_familyCurve k).continuous
    have hc1 : Continuous fun z : ℝ × ℝ =>
        dist (familyCurve F k z.1 z.2) (familyCurve F k e z.2) :=
      hc.dist (hc.comp (continuous_const.prodMk continuous_snd))
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    have h1 : (fun z : ℝ × ℝ => dist (familyCurve F k z.1 z.2) (familyCurve F k e z.2)) (e, τ)
        < ε := by
      simp only [dist_self]
      exact hε
    exact hc1.continuousAt.eventually (gt_mem_nhds h1)
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  refine ⟨δ, hδ, fun u hu k τ hτ => ?_⟩
  have h2 := h1 (y := u) (by rwa [Real.dist_eq]) k
  cases k with
  | inl i => exact h2 τ hτ
  | inr j =>
    have h3 := h2 (Int.fract τ) ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩
    have h4 : ∀ v, familyCurve F (Sum.inr j) v (Int.fract τ) = familyCurve F (Sum.inr j) v τ := by
      intro v
      have := ((F v).circle_periodic j).sub_int_mul_eq (x := τ) ⌊τ⌋
      rw [mul_one] at this
      exact this
    rwa [h4, h4] at h3

/-- The curves of a hybrid tangle are injective on every window of their parameter set that is
shorter than the period. -/
theorem IsHybrid.injOn_hybridCurve {F : ℝ → TangleB a c} {e : ℝ} {χ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {H : TangleB a c} (hH : IsHybrid F e χ p H) {k : Fin a ⊕ Fin c} {τm τp : ℝ}
    (hdom : Icc τm τp ⊆ familyDomain k) (hlen : τp - τm < 1) :
    InjOn (hybridCurve F e χ k p) (Icc τm τp) := by
  obtain ⟨-, -, harc, hcirc⟩ := hH
  intro x hx y hy hxy
  cases k with
  | inl i =>
    rw [← harc i x, ← harc i y] at hxy
    exact (H.arc_injective i i x (hdom hx) y (hdom hy) hxy).2
  | inr j =>
    rw [← hcirc j x, ← hcirc j y] at hxy
    obtain ⟨-, n, hn⟩ := H.circle_eq_imp hxy
    have h1 : |(n : ℝ)| < 1 := by
      rw [← hn, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h2 : |n| < 1 := by exact_mod_cast h1
    have h3 : n = 0 := Int.abs_lt_one_iff.1 h2
    rw [h3, Int.cast_zero] at hn
    linarith

/-- Nonvanishing of the extended slope of a family of curves on a compact set of pairs of
parameters is an open condition on the parameter of the family. -/
theorem eventually_forall_dslope_ne_zero {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {h : A × ℝ → V}
    (hh : ContDiff ℝ 1 h) {a₀ : A} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h0 : ∀ z ∈ K, dslope (fun x => h (a₀, x)) z.1 z.2 ≠ 0) :
    ∀ᶠ a in 𝓝 a₀, ∀ z ∈ K, dslope (fun x => h (a, x)) z.1 z.2 ≠ 0 := by
  refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
  have hc := Reidemeister.continuous_dslope_of_contDiff hh
  exact hc.continuousAt.eventually_ne (h0 z hz)

/-! ### The move -/

/-- **Passing a cusp event is a first Reidemeister move.**  In a smooth family of tangles the
component `k` has at time `e` a nondegenerate cusp of the projection over a point `x₀` of the
open strip.  Then for every small `ρ`, every smooth cut-off function `χ` with values in the unit
interval that is `1` on the closed square of half-side `ρ` round `x₀` and `0` off the open
square of half-side `2ρ`, and all times `s < e < t` close to `e`: if `F s` and the hybrid `H` of
the family for `χ` and the pair `(s, t)` are in generic position, then one of them is obtained
from the other by adding a curl inside the square of half-side `3ρ` round `x₀`.  The curl sits
on the later side or on the earlier side of the event according to the sign of the number `κ` of
`Reidemeister.Smooth.exists_cusp`. -/
theorem IsCuspEvent.exists_isCurlMove {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {e : ℝ} {k : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsCuspEvent F e k t₀)
    (hx : projCurve F k e t₀ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F k e t₀) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F k e t₀) (2 * ρ) → χ x = 0) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB a c, IsHybrid F e χ (s, t) H →
          H.HasGenericProjection → ∃ pos : Bool, (F s).IsCurlMove pos H := by
  have hγ := hF.contDiff_projCurve k
  have hγe : ContDiff ℝ ∞ (projCurve F k e) := hγ.comp (contDiff_const.prodMk contDiff_id)
  have hγec : Continuous (projCurve F k e) := hγe.continuous
  have hγe'c : Continuous (deriv (projCurve F k e)) :=
    (contDiff_infty_iff_deriv.1 hγe).2.continuous
  -- the window of the cusp branch
  have ha₂ : iteratedDeriv 2 (projCurve F k e) t₀ ≠ 0 := by
    intro h0
    apply h.det_ne_zero
    rw [h0]
    simp [det2]
  obtain ⟨w₀, hw₀, hclean₀⟩ := exists_isCleanWindow_of_cusp h.deriv_eq_zero ha₂
  obtain ⟨w₀', hw₀', hdom₀⟩ := exists_window_subset_familyDomain F h.mem hx
  obtain ⟨κ, hκ, hcusp⟩ := exists_cusp isAreaForm_det2L hγ h.deriv_eq_zero h.injective_fderiv
    (by rw [det2L_apply]; exact h.det_ne_zero)
  obtain ⟨w, hw, hwle, ε₁, hε₁, hzero, hinjW, hdblW⟩ :=
    hcusp (min w₀ (min w₀' (1 / 4))) (lt_min hw₀ (lt_min hw₀' (by norm_num)))
  have hww₀ : w ≤ w₀ := hwle.trans (min_le_left _ _)
  have hww₀' : w ≤ w₀' := hwle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw4 : w ≤ 1 / 4 := hwle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdomW : Icc (t₀ - w) (t₀ + w) ⊆ familyDomain k := fun τ hτ =>
    hdom₀ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hclean : IsCleanWindow (deriv (projCurve F k e)) t₀ w := hclean₀ w hw hww₀
  obtain ⟨hdm, hdp⟩ := hclean.dist_pos hγec hγe'c hw
  -- localisation at the event time
  obtain ⟨r, hr, hloc⟩ := exists_pos_forall_mem_closedBall_imp hF e
    (x₀ := projCurve F k e t₀) (fun _ : Unit => k) (fun _ => t₀) (by
      intro k' τ' hτ' hp
      obtain ⟨h1, m, hm, h2⟩ := familyCurve_eq_imp F e hτ' h.mem (h.alone k' τ' hτ' hp)
      exact ⟨(), h1, m, hm, h2⟩) hw
  obtain ⟨μ, hμ, hstrip⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, projCurve F k e t₀ = x₀ := ⟨_, rfl⟩
  rw [hx₀] at hdm hdp hloc hstrip ⊢
  refine ⟨min (min (dist (projCurve F k e (t₀ - w)) x₀) (dist (projCurve F k e (t₀ + w)) x₀) / 6)
    (min (r / 4) (μ / 3)), lt_min (div_pos (lt_min hdm hdp) (by norm_num))
      (lt_min (by positivity) (by positivity)), fun ρ hρ hρ₀ χ hχ hχ1 hχ0 hχ01 => ?_⟩
  have hρd : 3 * ρ < dist (projCurve F k e (t₀ - w)) x₀ ∧
      3 * ρ < dist (projCurve F k e (t₀ + w)) x₀ := by
    have h1 := hρ₀.trans (min_le_left _ _)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)] at h1
    exact ⟨by linarith [h1.trans (min_le_left _ _)], by linarith [h1.trans (min_le_right _ _)]⟩
  have hρr : 4 * ρ ≤ r := by
    have h1 := hρ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρμ : 3 * ρ ≤ μ := by
    have h1 := hρ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  -- the zone of parameters over the square where the cut-off function is `1`
  obtain ⟨c₁, hc₁, hc₁w, hzone⟩ : ∃ c₁ > 0, c₁ ≤ w ∧
      ∀ τ, |τ - t₀| ≤ c₁ → projCurve F k e τ ∈ Metric.ball x₀ ρ := by
    have h1 : ∀ᶠ τ in 𝓝 t₀, projCurve F k e τ ∈ Metric.ball x₀ ρ := by
      refine hγec.continuousAt.eventually ?_
      rw [hx₀]
      exact Metric.ball_mem_nhds x₀ hρ
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (δ / 2) w, lt_min (by positivity) hw, min_le_right _ _, fun τ hτ => h2 ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hτ.trans (min_le_left _ _)) (by linarith)
  obtain ⟨w', hw', hw'c, ε₂, hε₂, -, -, hdblW'⟩ := hcusp c₁ hc₁
  -- the hybrid curves of the cusp branch as a family of plane curves
  have hhyb := contDiff_hybridCurve hF e hχ k
  have hPj : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => proj (hybridCurve F e χ k q.1 q.2) :=
    projL.contDiff.comp hhyb
  have hdiag : ∀ τ, proj (hybridCurve F e χ k (e, e) τ) = projCurve F k e τ := fun τ => by
    rw [hybridCurve_diag]
    rfl
  have hfun : (fun τ => proj (hybridCurve F e χ k (e, e) τ)) = projCurve F k e := funext hdiag
  have hE1 : ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ), ∃ τm τp, t₀ - w < τm ∧ τm < t₀ ∧ t₀ < τp ∧
      τp < t₀ + w ∧
      (∀ τ ∈ Icc (t₀ - w) (t₀ + w),
        proj (hybridCurve F e χ k p τ) ∈ Metric.closedBall x₀ (3 * ρ) ↔ τ ∈ Icc τm τp) ∧
      (∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ k p τ) ∈ Metric.ball x₀ (3 * ρ)) ∧
      proj (hybridCurve F e χ k p τm) ∈ Metric.sphere x₀ (3 * ρ) ∧
      proj (hybridCurve F e χ k p τp) ∈ Metric.sphere x₀ (3 * ρ) := by
    have h1 := eventually_exists_clean_crossing
      (γ := fun (p : ℝ × ℝ) τ => proj (hybridCurve F e χ k p τ)) (p₀ := (e, e)) (τ₀ := t₀)
      (w := w) (r := 3 * ρ) hPj.continuous
      (Reidemeister.continuous_deriv_curve (hPj.of_le (by simp))) hw
      (by have := hclean; rwa [← hfun] at this) (by positivity)
      (by simp only [hdiag, hx₀]; exact hρd.1) (by simp only [hdiag, hx₀]; exact hρd.2)
    simpa only [hdiag, hx₀] using h1
  have hinj_e : InjOn (projCurve F k e) (Icc (t₀ - w) (t₀ + w)) :=
    hinjW e (by simpa using hε₁) (by simp)
  have hK : IsCompact ((Icc (t₀ - w) (t₀ + w) ×ˢ Icc (t₀ - w) (t₀ + w)) ∩
      {z : ℝ × ℝ | c₁ ≤ |z.1 - t₀|}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hE2 : ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ),
      ∀ z ∈ (Icc (t₀ - w) (t₀ + w) ×ˢ Icc (t₀ - w) (t₀ + w)) ∩ {z : ℝ × ℝ | c₁ ≤ |z.1 - t₀|},
        dslope (fun x => proj (hybridCurve F e χ k p x)) z.1 z.2 ≠ 0 := by
    refine eventually_forall_dslope_ne_zero
      (h := fun q : (ℝ × ℝ) × ℝ => proj (hybridCurve F e χ k q.1 q.2)) (hPj.of_le (by simp)) hK
      fun z hz => ?_
    show dslope (fun x => proj (hybridCurve F e χ k (e, e) x)) z.1 z.2 ≠ 0
    rw [hfun]
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
    by_cases hzz : z.2 = z.1
    · rw [hzz, dslope_same]
      intro h0
      have h1 := (hzero e z.1 (by simpa using hε₁)
        (by rw [abs_le]; constructor <;> linarith [hz1.1, hz1.2]) h0).2
      have h2 : c₁ ≤ |z.1 - t₀| := hz3
      rw [h1, sub_self, abs_zero] at h2
      linarith
    · rw [dslope_of_ne _ hzz, slope_def_module]
      intro h0
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact hzz (sub_eq_zero.1 (inv_eq_zero.1 h1))
      · exact hzz (hinj_e hz2 hz1 (sub_eq_zero.1 h1))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 (hE1.and hE2)
  obtain ⟨δ₂, hδ₂, hclose₀⟩ := hF.exists_pos_forall_dist_lt e hρ
  refine ⟨min (min δ₁ δ₂) (min ε₁ ε₂), lt_min (lt_min hδ₁ hδ₂) (lt_min hε₁ hε₂),
    fun s t hs1 hs2 ht1 ht2 hgs H hH hgH => ?_⟩
  have hsabs : |s - e| < min (min δ₁ δ₂) (min ε₁ ε₂) := by
    rw [abs_lt]
    constructor <;> linarith
  have htabs : |t - e| < min (min δ₁ δ₂) (min ε₁ ε₂) := by
    rw [abs_lt]
    constructor <;> linarith
  have hsδ₁ : |s - e| < δ₁ := hsabs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htδ₁ : |t - e| < δ₁ := htabs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsδ₂ : |s - e| < δ₂ := hsabs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htδ₂ : |t - e| < δ₂ := htabs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsε₁ : |s - e| < ε₁ := hsabs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htε₁ : |t - e| < ε₁ := htabs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsε₂ : |s - e| < ε₂ := hsabs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htε₂ : |t - e| < ε₂ := htabs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- closeness of the hybrids to the member at the event time
  have hclose : ∀ p : ℝ × ℝ, |p.1 - e| < δ₂ → |p.2 - e| < δ₂ → ∀ k' τ, τ ∈ familyDomain k' →
      dist (proj (hybridCurve F e χ k' p τ)) (projCurve F k' e τ) < ρ := fun p h1 h2 k' τ hτ =>
    lt_of_le_of_lt (dist_proj_le _ _) (hclose₀ _ (abs_hybridTime_sub_lt F e hχ01 k' h1 h2 τ) k' τ hτ)
  have hχzero : ∀ p : ℝ × ℝ, |p.1 - e| < δ₂ → |p.2 - e| < δ₂ → ∀ k' τ, τ ∈ familyDomain k' →
      proj (hybridCurve F e χ k' p τ) ∉ Metric.ball x₀ (3 * ρ) →
      χ (projCurve F k' e τ) = 0 := by
    intro p h1 h2 k' τ hτ hnot
    refine hχ0 _ fun hmem => hnot ?_
    have h3 := hclose p h1 h2 k' τ hτ
    rw [Metric.mem_ball] at hmem ⊢
    have h4 := dist_triangle (proj (hybridCurve F e χ k' p τ)) (projCurve F k' e τ) x₀
    linarith
  have hrectA := rect_sub_add_eq_closedBall x₀ (3 * ρ)
  have hopenA := openRect_sub_add_eq_ball x₀ (3 * ρ)
  -- a hybrid tangle meets the square in one window of the cusp branch
  have hdata : ∀ (p : ℝ × ℝ) (S : TangleB a c), IsHybrid F e χ p S → |p.1 - e| < δ₂ →
      |p.2 - e| < δ₂ → ∀ τm τp, t₀ - w < τm → τp < t₀ + w →
      (∀ τ ∈ Icc (t₀ - w) (t₀ + w),
        proj (hybridCurve F e χ k p τ) ∈ Metric.closedBall x₀ (3 * ρ) ↔ τ ∈ Icc τm τp) →
      S.carrier ∩ proj ⁻¹' rect (x₀ - (3 * ρ, 3 * ρ)) (x₀ + (3 * ρ, 3 * ρ)) =
        hybridCurve F e χ k p '' Icc τm τp := by
    intro p S hS h1 h2 τm τp hm hp hc1
    rw [hrectA]
    ext q
    constructor
    · rintro ⟨hq, hqr⟩
      obtain ⟨k', τ', hτ', rfl⟩ := hS.mem_carrier_iff.1 hq
      rw [mem_preimage] at hqr
      have h3 := hclose p h1 h2 k' τ' hτ'
      have h4 : projCurve F k' e τ' ∈ Metric.closedBall x₀ r := by
        rw [Metric.mem_closedBall] at hqr ⊢
        have h5 := dist_triangle (projCurve F k' e τ') (proj (hybridCurve F e χ k' p τ')) x₀
        rw [dist_comm] at h3
        linarith
      obtain ⟨-, hk', m, hm0, hmw⟩ := hloc k' τ' hτ' h4
      rw [hk'] at hqr hm0 ⊢
      have h5 : hybridCurve F e χ k p (τ' - m) = hybridCurve F e χ k p τ' :=
        hybridCurve_sub_int F e χ k p τ' m fun i hi => hm0 (by rw [hi]; rfl)
      have h6 : τ' - m ∈ Icc (t₀ - w) (t₀ + w) := by
        rw [abs_lt] at hmw
        exact ⟨by linarith [hmw.1], by linarith [hmw.2]⟩
      refine ⟨τ' - m, (hc1 _ h6).1 ?_, h5⟩
      rw [h5]
      exact hqr
    · rintro ⟨τ, hτ, rfl⟩
      have h6 : τ ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      exact ⟨hS.mem_carrier_iff.2 ⟨k, τ, hdomW h6, rfl⟩, (hc1 τ h6).2 hτ⟩
  -- the windows of `F s` and of the hybrid
  have hd₁ : dist ((s, s) : ℝ × ℝ) (e, e) < δ₁ := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt hsδ₁ hsδ₁
  have hd₂ : dist ((s, t) : ℝ × ℝ) (e, e) < δ₁ := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt hsδ₁ htδ₁
  obtain ⟨⟨τm, τp, hm1, hm2, hp1, hp2, hc1, hc2, hsm, hsp⟩, -⟩ := hball₁ hd₁
  obtain ⟨⟨τm', τp', hm1', hm2', hp1', hp2', hc1', hc2', hsm', hsp'⟩, hds⟩ := hball₁ hd₂
  have hbd : ∀ τ ∈ Icc (t₀ - w) (t₀ + w),
      proj (hybridCurve F e χ k (s, s) τ) ∈ Metric.sphere x₀ (3 * ρ) →
      hybridCurve F e χ k (s, t) τ = hybridCurve F e χ k (s, s) τ := by
    intro τ hτ hsph
    have h0 := hχzero (s, s) hsδ₂ hsδ₂ k τ (hdomW hτ) (fun hb => by
      rw [Metric.mem_sphere] at hsph
      rw [Metric.mem_ball] at hb
      linarith)
    rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
  have hτm_eq : τm = τm' := by
    have hτw : τm ∈ Icc (t₀ - w) (t₀ + w) := ⟨hm1.le, by linarith⟩
    have h3 := hbd τm hτw hsm
    have h1 : proj (hybridCurve F e χ k (s, t) τm) ∈ Metric.sphere x₀ (3 * ρ) := by
      rw [h3]
      exact hsm
    have h4 : τm ∈ Icc τm' τp' := (hc1' τm hτw).1 (Metric.sphere_subset_closedBall h1)
    rcases eq_or_lt_of_le h4.1 with h6 | h6
    · exact h6.symm
    · exfalso
      have h7 := hc2' τm ⟨h6, by linarith⟩
      rw [Metric.mem_sphere] at h1
      rw [Metric.mem_ball] at h7
      linarith
  have hτp_eq : τp = τp' := by
    have hτw : τp ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, hp2.le⟩
    have h3 := hbd τp hτw hsp
    have h1 : proj (hybridCurve F e χ k (s, t) τp) ∈ Metric.sphere x₀ (3 * ρ) := by
      rw [h3]
      exact hsp
    have h4 : τp ∈ Icc τm' τp' := (hc1' τp hτw).1 (Metric.sphere_subset_closedBall h1)
    rcases eq_or_lt_of_le h4.2 with h6 | h6
    · exact h6
    · exfalso
      have h7 := hc2' τp ⟨by linarith, h6⟩
      rw [Metric.mem_sphere] at h1
      rw [Metric.mem_ball] at h7
      linarith
  subst hτm_eq hτp_eq
  have hlt : τm < τp := by linarith
  have hlen : τp - τm < 1 := by linarith
  have hIcc : ∀ τ ∈ Icc τm τp, τ ∈ Icc (t₀ - w) (t₀ + w) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdomI : Icc τm τp ⊆ familyDomain k := fun τ hτ => hdomW (hIcc τ hτ)
  have hS₁ : IsHybrid F e χ (s, s) (F s) := isHybrid_diag hF e χ s
  have hcar₁ := hdata (s, s) (F s) hS₁ hsδ₂ hsδ₂ τm τp hm1 hp2 hc1
  have hcar₂ := hdata (s, t) H hH hsδ₂ htδ₂ τm τp hm1 hp2 hc1'
  have hin₁ : ∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ k (s, s) τ) ∈
      openRect (x₀ - (3 * ρ, 3 * ρ)) (x₀ + (3 * ρ, 3 * ρ)) := fun τ hτ => by
    rw [hopenA]
    exact hc2 τ hτ
  have hin₂ : ∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ k (s, t) τ) ∈
      openRect (x₀ - (3 * ρ, 3 * ρ)) (x₀ + (3 * ρ, 3 * ρ)) := fun τ hτ => by
    rw [hopenA]
    exact hc2' τ hτ
  have hnot : ∀ q : ℝ × ℝ, q ∈ Metric.sphere x₀ (3 * ρ) →
      q ∉ openRect (x₀ - (3 * ρ, 3 * ρ)) (x₀ + (3 * ρ, 3 * ρ)) := by
    intro q hq hb
    rw [hopenA, Metric.mem_ball] at hb
    rw [Metric.mem_sphere] at hq
    linarith
  have hendm : hybridCurve F e χ k (s, t) τm = hybridCurve F e χ k (s, s) τm :=
    hbd τm (hIcc τm (left_mem_Icc.2 hlt.le)) hsm
  have hendp : hybridCurve F e χ k (s, t) τp = hybridCurve F e χ k (s, s) τp :=
    hbd τp (hIcc τp (right_mem_Icc.2 hlt.le)) hsp
  have hcont₁ : Continuous (hybridCurve F e χ k (s, s)) :=
    hhyb.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont₂ : Continuous (hybridCurve F e χ k (s, t)) :=
    hhyb.continuous.comp (continuous_const.prodMk continuous_id)
  have hinjS₁ : InjOn (hybridCurve F e χ k (s, s)) (Icc τm τp) :=
    hS₁.injOn_hybridCurve hdomI hlen
  have hinjS₂ : InjOn (hybridCurve F e χ k (s, t)) (Icc τm τp) :=
    hH.injOn_hybridCurve hdomI hlen
  -- the two tangles agree off the open square
  have hAO : AgreeOutside (x₀ - (3 * ρ, 3 * ρ)) (x₀ + (3 * ρ, 3 * ρ)) (F s) H := by
    refine ⟨(hF.width_eq s e).trans hH.1.symm, (hF.height_eq s e).trans hH.2.1.symm, hgs, hgH,
      ?_, ?_, ?_⟩
    · rw [hrectA, hF.width_eq s e, hF.height_eq s e]
      exact (Metric.closedBall_subset_closedBall hρμ).trans hstrip
    · rw [hopenA]
      exact ⟨x₀, Metric.mem_ball_self (by positivity)⟩
    · rw [hopenA]
      ext q
      constructor
      · rintro ⟨hq, hqn⟩
        obtain ⟨k', τ', hτ', rfl⟩ := hS₁.mem_carrier_iff.1 hq
        have h0 := hχzero (s, s) hsδ₂ hsδ₂ k' τ' hτ' hqn
        refine ⟨hH.mem_carrier_iff.2 ⟨k', τ', hτ', ?_⟩, hqn⟩
        rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
      · rintro ⟨hq, hqn⟩
        obtain ⟨k', τ', hτ', rfl⟩ := hH.mem_carrier_iff.1 hq
        have h0 := hχzero (s, t) hsδ₂ htδ₂ k' τ' hτ' hqn
        refine ⟨hS₁.mem_carrier_iff.2 ⟨k', τ', hτ', ?_⟩, hqn⟩
        rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
  have hAO' : AgreeOutside (x₀ - (3 * ρ, 3 * ρ)) (x₀ + (3 * ρ, 3 * ρ)) H (F s) :=
    ⟨hAO.1.symm, hAO.2.1.symm, hAO.2.2.2.1, hAO.2.2.1, by
      rw [← hAO.1, ← hAO.2.1]
      exact hAO.2.2.2.2.1, hAO.2.2.2.2.2.1, hAO.2.2.2.2.2.2.symm⟩
  -- double points of the members of the family and of the hybrid on the window
  have hw'w : w' ≤ w := hw'c.trans hc₁w
  have hdesc : ∀ u, |u - e| < ε₁ → |u - e| < ε₂ → 0 < κ * (u - e) →
      ∃ x y, t₀ - w' < x ∧ x < y ∧ y < t₀ + w' ∧ projCurve F k u x = projCurve F k u y ∧
        ∀ x' ∈ Icc (t₀ - w) (t₀ + w), ∀ y' ∈ Icc (t₀ - w) (t₀ + w), x' < y' →
          projCurve F k u x' = projCurve F k u y' → x' = x ∧ y' = y := by
    intro u h1 h2 h3
    obtain ⟨x, y, -, -, -, -, -, huniq⟩ := hdblW u h1 h3
    obtain ⟨x', y', hx', hxy', hy', heq', -, -⟩ := hdblW' u h2 h3
    obtain ⟨rfl, rfl⟩ := huniq x' ⟨by linarith, by linarith⟩ y' ⟨by linarith, by linarith⟩
      hxy' heq'
    exact ⟨x', y', hx', hxy', hy', heq', huniq⟩
  have hzone1 : ∀ τ, |τ - t₀| ≤ c₁ → χ (projCurve F k e τ) = 1 := fun τ hτ =>
    hχ1 _ (Metric.ball_subset_closedBall (hzone τ hτ))
  have hzoneW : ∀ τ, |τ - t₀| ≤ c₁ → τ ∈ Icc (t₀ - w) (t₀ + w) := fun τ hτ => by
    rw [abs_le] at hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hzone_ball : ∀ p : ℝ × ℝ, |p.1 - e| < δ₂ → |p.2 - e| < δ₂ → ∀ τ, |τ - t₀| ≤ c₁ →
      proj (hybridCurve F e χ k p τ) ∈ Metric.closedBall x₀ (3 * ρ) := by
    intro p h1 h2 τ hτ
    have h3 := hclose p h1 h2 k τ (hdomW (hzoneW τ hτ))
    have h4 := hzone τ hτ
    rw [Metric.mem_ball] at h4
    rw [Metric.mem_closedBall]
    have h5 := dist_triangle (proj (hybridCurve F e χ k p τ)) (projCurve F k e τ) x₀
    linarith
  have hHt : ∀ τ, |τ - t₀| ≤ c₁ → hybridCurve F e χ k (s, t) τ = familyCurve F k t τ :=
    fun τ hτ => hybridCurve_of_eq_one (hzone1 τ hτ)
  have hSs : ∀ τ, hybridCurve F e χ k (s, s) τ = familyCurve F k s τ := fun τ =>
    hybridCurve_diag F e χ k s τ
  have hDH : ∀ x y, x ∈ Icc (t₀ - w) (t₀ + w) → y ∈ Icc (t₀ - w) (t₀ + w) → x ≠ y →
      proj (hybridCurve F e χ k (s, t) x) = proj (hybridCurve F e χ k (s, t) y) →
      |x - t₀| < c₁ ∧ |y - t₀| < c₁ := by
    have key : ∀ x y, x ∈ Icc (t₀ - w) (t₀ + w) → y ∈ Icc (t₀ - w) (t₀ + w) → x ≠ y →
        proj (hybridCurve F e χ k (s, t) x) = proj (hybridCurve F e χ k (s, t) y) →
        |x - t₀| < c₁ := by
      intro x y hx hy hne heq
      by_contra hcon
      rw [not_lt] at hcon
      refine hds (x, y) ⟨⟨hx, hy⟩, hcon⟩ ?_
      show dslope (fun x' => proj (hybridCurve F e χ k (s, t) x')) x y = 0
      rw [dslope_of_ne _ hne.symm, slope_def_module]
      show (y - x)⁻¹ • (proj (hybridCurve F e χ k (s, t) y) -
        proj (hybridCurve F e χ k (s, t) x)) = 0
      rw [heq, sub_self, smul_zero]
    exact fun x y hx hy hne heq => ⟨key x y hx hy hne heq, key y x hy hx hne.symm heq.symm⟩
  -- the two cases: the curl is on the earlier or on the later side of the event
  rcases lt_or_gt_of_ne hκ with hκ | hκ
  · have h1 : 0 < κ * (s - e) := mul_pos_of_neg_of_neg hκ (by linarith)
    have h2 : κ * (t - e) ≤ 0 := (mul_neg_of_neg_of_pos hκ (by linarith)).le
    obtain ⟨x, y, hx, hxy, hy, heq, huniq⟩ := hdesc s hsε₁ hsε₂ h1
    have hinj_t := hinjW t htε₁ h2
    have hxz : |x - t₀| ≤ c₁ := by
      rw [abs_le]
      constructor <;> linarith
    have hyz : |y - t₀| ≤ c₁ := by
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨pos, hpos⟩ := exists_addsCurl_of_window (T := H) (T' := F s)
      (C := hybridCurve F e χ k (s, t)) (C' := hybridCurve F e χ k (s, s)) hAO' hcont₂ hcont₁
      hlt hinjS₁ hcar₂ hcar₁ hin₂ hin₁ (hnot _ hsm') (hnot _ hsp') hendm.symm hendp.symm
      (by
        intro u hu v hv huv
        by_contra hne
        obtain ⟨hu1, hv1⟩ := hDH u v (hIcc u hu) (hIcc v hv) hne huv
        have huv' : proj (hybridCurve F e χ k (s, t) u) =
            proj (hybridCurve F e χ k (s, t) v) := huv
        rw [hHt u hu1.le, hHt v hv1.le] at huv'
        exact hne (hinj_t (hIcc u hu) (hIcc v hv) huv'))
      ⟨x, y, (hc1 x (hzoneW x hxz)).1 (hzone_ball (s, s) hsδ₂ hsδ₂ x hxz),
        (hc1 y (hzoneW y hyz)).1 (hzone_ball (s, s) hsδ₂ hsδ₂ y hyz), hxy, by
          rw [hSs, hSs]
          exact heq, by
          intro x' hx' y' hy' hlt' heq'
          rw [hSs, hSs] at heq'
          exact huniq x' (hIcc x' hx') y' (hIcc y' hy') hlt' heq'⟩
    exact ⟨pos, Or.inr hpos⟩
  · have h1 : κ * (s - e) ≤ 0 := (mul_neg_of_pos_of_neg hκ (by linarith)).le
    have h2 : 0 < κ * (t - e) := mul_pos hκ (by linarith)
    obtain ⟨x, y, hx, hxy, hy, heq, huniq⟩ := hdesc t htε₁ htε₂ h2
    have hinj_s := hinjW s hsε₁ h1
    have hxz : |x - t₀| ≤ c₁ := by
      rw [abs_le]
      constructor <;> linarith
    have hyz : |y - t₀| ≤ c₁ := by
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨pos, hpos⟩ := exists_addsCurl_of_window (T := F s) (T' := H)
      (C := hybridCurve F e χ k (s, s)) (C' := hybridCurve F e χ k (s, t)) hAO hcont₁ hcont₂
      hlt hinjS₂ hcar₁ hcar₂ hin₁ hin₂ (hnot _ hsm) (hnot _ hsp) hendm hendp
      (by
        intro u hu v hv huv
        have huv' : proj (hybridCurve F e χ k (s, s) u) =
            proj (hybridCurve F e χ k (s, s) v) := huv
        rw [hSs, hSs] at huv'
        exact hinj_s (hIcc u hu) (hIcc v hv) huv')
      ⟨x, y, (hc1' x (hzoneW x hxz)).1 (hzone_ball (s, t) hsδ₂ htδ₂ x hxz),
        (hc1' y (hzoneW y hyz)).1 (hzone_ball (s, t) hsδ₂ htδ₂ y hyz), hxy, by
          rw [hHt x hxz, hHt y hyz]
          exact heq, by
          intro x' hx' y' hy' hlt' heq'
          obtain ⟨hx1, hy1⟩ := hDH x' y' (hIcc x' hx') (hIcc y' hy') hlt'.ne heq'
          rw [hHt x' hx1.le, hHt y' hy1.le] at heq'
          exact huniq x' (hIcc x' hx') y' (hIcc y' hy') hlt' heq'⟩
    exact ⟨pos, Or.inl hpos⟩

end TangleB
