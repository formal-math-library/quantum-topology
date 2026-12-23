/-
The width of a Morse function of period one does not grow under small changes.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Separate
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Replace
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Small changes of a height along a closed curve

A function of period one with finitely many extrema rises and falls strictly between them, so a
periodic function which rises and falls with it, strictly, and turns at its extrema only makes it
Morse when added in a small multiple, without new rising pairs. A small change of a Morse function
keeps it Morse and makes no new rising pair either.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_morse_shift`
* `Manifold3.SeifertIsotopy.Thin.eventually_morse_pairWidth_le`
-/

open Set Function Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- At a local minimum the second derivative is not negative. -/
theorem deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ}
    (h : IsLocalMin g r) : 0 ≤ deriv (deriv g) r := by
  by_contra hlt
  rw [not_le] at hlt
  have hmax := isLocalMax_of_deriv_deriv_neg hlt h.deriv_eq_zero hg.continuousAt
  have hconst : g =ᶠ[𝓝 r] fun _ => g r := (h.and hmax).mono fun x hx => le_antisymm hx.2 hx.1
  rw [hconst.deriv.deriv_eq] at hlt
  simp at hlt

/-- At a local maximum the second derivative is not positive. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ}
    (h : IsLocalMax g r) : deriv (deriv g) r ≤ 0 := by
  have h1 := deriv_deriv_nonneg_of_isLocalMin (g := fun x => -g x) hg.neg h.neg
  rw [show deriv (fun x => -g x) = fun x => -deriv g x from funext fun _ => deriv.fun_neg,
    deriv.fun_neg] at h1
  linarith

/-- The derivative of a function of period one has period one. -/
theorem periodic_deriv {g : ℝ → ℝ} (hg : Periodic g 1) : Periodic (deriv g) 1 := fun r => by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · r) (funext hg)

/-- A Morse function of period one has finitely many extrema. -/
theorem hasFiniteExtrema_of_morse {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hm : ∀ r, deriv g r = 0 → deriv (deriv g) r ≠ 0) :
    HasFiniteExtrema g ∧ {r | r ∈ Icc (0 : ℝ) 1 ∧ deriv g r = 0}.Finite := by
  have hd := (contDiff_infty_iff_deriv.1 hg).2
  have hfin : {r | r ∈ Icc (0 : ℝ) 1 ∧ deriv g r = 0}.Finite := by
    refine finite_setOf_of_isolated isCompact_Icc
      (isClosed_eq hd.continuous continuous_const) fun r hr =>
        eventually_eq_of_zero (((hd.differentiable (by simp)) r).hasFDerivAt)
          ((injective_iff_map_eq_zero _).2 fun u hu => ?_) hr
    by_contra hu0
    refine hm r hr ?_
    rw [← fderiv_apply_one_eq_deriv, ← smul_right_injective ℝ hu0 |>.eq_iff, smul_zero, ← map_smul,
      smul_eq_mul, mul_one]
    exact hu
  exact ⟨⟨hfin.subset fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2.deriv_eq_zero⟩,
    hfin.subset fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2.deriv_eq_zero⟩⟩, hfin⟩

/-- An interval with no extremum inside is one of strict rise or fall. -/
theorem strictMono_or_strictAnti_of_not_isLocalExtr {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, ¬IsLocalExtr g x) :
    StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b) := by
  refine hg.continuousOn.strictMonoOn_of_injOn_Icc' hab fun x hx y hy he => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, hc, hce⟩ := exists_isLocalExtr_Ioo hlt hg.continuousOn he
    exact h c ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩ hce
  · obtain ⟨c, hc, hce⟩ := exists_isLocalExtr_Ioo hlt hg.continuousOn he.symm
    exact h c ⟨hy.1.trans_lt hc.1, hc.2.trans_le hx.2⟩ hce

/-- A function positive somewhere in the period has positive integral after weighting. -/
theorem exists_pos_weighted {p : ℝ → ℝ} (hp : Continuous p) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hpx : 0 < p x) : ∃ l : ℝ, 0 < ∫ r in (0 : ℝ)..1, p r * Real.exp (l * p r) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (((hp.tendsto x).eventually (lt_mem_nhds (half_lt_self hpx))).and (isOpen_Ioo.mem_nhds hx))
  set a := x - ρ / 2
  set b := x + ρ / 2
  have hab : ∀ r ∈ Icc a b, p x / 2 < p r ∧ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    hball (by
      simp only [a, b, mem_Icc] at hr
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2])
  have ha := (hab a ⟨le_rfl, by simp only [a, b]; linarith⟩).2
  have hb := (hab b ⟨by simp only [a, b]; linarith, le_rfl⟩).2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuousOn
  set δ := p x / 2
  have hδ : 0 < δ := half_pos hpx
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (Ioo_subset_Icc_self hx))
  set l := (C + 1) / (ρ * δ ^ 2) with hl
  have hl0 : 0 ≤ l := by positivity
  refine ⟨l, ?_⟩
  set f := fun r => p r * Real.exp (l * p r)
  have hf : Continuous f := hp.mul (Real.continuous_exp.comp (continuous_const.mul hp))
  have hlow : ∀ r ∈ Icc (0 : ℝ) 1, -C ≤ f r := fun r hr => by
    have hb := abs_le.1 (Real.norm_eq_abs _ ▸ hC r hr)
    rcases le_or_gt 0 (p r) with h | h
    · exact (neg_nonpos.2 hC0).trans (mul_nonneg h (Real.exp_pos _).le)
    · calc -C ≤ p r := hb.1
        _ = p r * 1 := (mul_one _).symm
        _ ≤ f r := mul_le_mul_of_nonpos_left
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl0 h.le)) h.le
  have hhigh : ∀ r ∈ Icc a b, δ * (l * δ) ≤ f r := fun r hr => by
    have h1 := (hab r hr).1
    calc δ * (l * δ) ≤ p r * (l * δ) := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ ≤ p r * Real.exp (l * p r) := by
        refine mul_le_mul_of_nonneg_left ?_ (hδ.trans h1).le
        nlinarith [Real.add_one_le_exp (l * p r), mul_le_mul_of_nonneg_left h1.le hl0]
  have hi : ∀ u v, IntervalIntegrable f volume u v := hf.intervalIntegrable
  have h1 := intervalIntegral.integral_mono_on ha.1.le (intervalIntegrable_const (c := -C))
    (hi 0 a) fun r hr => hlow r ⟨hr.1, hr.2.trans ha.2.le⟩
  have h2 := intervalIntegral.integral_mono_on (show a ≤ b by simp only [a, b]; linarith)
    (intervalIntegrable_const (c := δ * (l * δ))) (hi a b) hhigh
  have h3 := intervalIntegral.integral_mono_on hb.2.le (intervalIntegrable_const (c := -C))
    (hi b 1) fun r hr => hlow r ⟨hb.1.le.trans hr.1, hr.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2 h3
  have hρδ : (b - a) * (δ * (l * δ)) = C + 1 := by
    simp only [a, b, hl]
    field_simp
    ring
  rw [hρδ] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b 1)]
  nlinarith [mul_nonneg (show 0 ≤ b - a by simp only [a, b]; linarith) hC0]

variable {g : ℝ → ℝ}

/-- The function rises near the point. -/
def IsRising (g : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ δ > 0, StrictMonoOn g (Icc (r - δ) (r + δ))

/-- Inside an interval of rise it rises, inside one of fall it does not. -/
theorem isRising_iff_of_monotone {a b x : ℝ} (hx : x ∈ Ioo a b) :
    (StrictMonoOn g (Icc a b) → IsRising g x) ∧ (StrictAntiOn g (Icc a b) → ¬IsRising g x) := by
  have h1 := hx.1
  have h2 := hx.2
  refine ⟨fun h => ⟨min (x - a) (b - x), lt_min (by linarith) (by linarith), h.mono ?_⟩, ?_⟩
  · exact Icc_subset_Icc (by linarith [min_le_left (x - a) (b - x)])
      (by linarith [min_le_right (x - a) (b - x)])
  · rintro h ⟨δ, hδ, hm⟩
    set d := min δ (b - x)
    have hd : 0 < d := lt_min hδ (by linarith)
    exact lt_asymm (h ⟨h1.le, h2.le⟩ ⟨by linarith, by linarith [min_le_right δ (b - x)]⟩
        (lt_add_of_pos_right x hd))
      (hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [min_le_left δ (b - x)]⟩
        (lt_add_of_pos_right x hd))

open Classical in
/-- **A speed with the rises and falls of the function**: smooth, of period one, zero and
transverse at the extrema only. -/
theorem exists_sign_speed (hg : ContDiff ℝ ∞ g) (hper : Periodic g 1)
    (hfin : HasFiniteExtrema g) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ Periodic p 1 ∧
      (∀ r, ¬IsLocalExtr g r → p r ≠ 0 ∧ 0 ≤ p r * deriv g r) ∧
      (∀ r, IsLocalMin g r → p r = 0 ∧ 0 < deriv p r) ∧
      ∀ r, IsLocalMax g r → p r = 0 ∧ deriv p r < 0 := by
  obtain ⟨E, hE⟩ : ∃ E : Finset ℝ, ∀ r, r ∈ E ↔ r ∈ Ico (0 : ℝ) 1 ∧ IsLocalExtr g r :=
    ⟨(hfin.1.union hfin.2).toFinset, fun r => by
      simp only [Set.Finite.mem_toFinset, periodMinima, periodMaxima, IsLocalExtr, IsExtrFilter,
        mem_union, mem_ofPred_eq, IsLocalMin, IsLocalMax]
      tauto⟩
  set Q : Finset ℝ → ℝ → ℝ := fun F r => ∏ e ∈ F, Real.sin (Real.pi * (r - e))
  have hQ : ∀ F, ContDiff ℝ ∞ (Q F) := fun F =>
    contDiff_prod fun e _ => Real.contDiff_sin.comp (contDiff_const.mul
      (contDiff_id.sub contDiff_const))
  set p : ℝ → ℝ := fun r => (if IsRising g r then 1 else -1) * |Q E r|
  have hzero : ∀ e r : ℝ, Real.sin (Real.pi * (r - e)) = 0 ↔ ∃ k : ℤ, r = e + k := fun e r => by
    rw [Real.sin_eq_zero_iff]
    refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    rw [mul_comm (k : ℝ)] at h
    linarith [mul_left_cancel₀ Real.pi_ne_zero h]
  have hext : ∀ r, IsLocalExtr g r ↔ ∃ e ∈ E, ∃ k : ℤ, r = e + k := fun r => by
    have hsh : ∀ (v : ℝ) (k : ℤ), IsLocalExtr g v → IsLocalExtr g (v + k) := fun v k hv =>
      hv.elim (fun h => Or.inl (isLocalMin_add_int hper k h))
        fun h => Or.inr (isLocalMax_add_int hper k h)
    constructor
    · intro h
      refine ⟨Int.fract r, (hE _).2 ⟨⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, ?_⟩, ⌊r⌋,
        (Int.fract_add_floor r).symm⟩
      have := hsh r (-⌊r⌋) h
      rwa [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this
    · rintro ⟨e, he, k, rfl⟩
      exact hsh e k ((hE e).1 he).2
  have hQne : ∀ r, ¬IsLocalExtr g r → Q E r ≠ 0 := fun r hr =>
    Finset.prod_ne_zero_iff.2 fun e he h0 =>
      hr ((hext r).2 ⟨e, he, (hzero e r).1 h0⟩)
  -- the extrema do not accumulate
  have hiso : ∀ r, ∃ d > 0, ∀ x ∈ Icc (r - d) (r + d), IsLocalExtr g x → x = r := fun r => by
    have hF : {x | x ∈ Ico (r - 1) (r + 1) ∧ IsLocalExtr g x}.Finite := by
      refine ((E.finite_toSet.prod (finite_Icc (⌊r⌋ - 3) (⌊r⌋ + 3))).image
        fun q : ℝ × ℤ => q.1 + (q.2 : ℝ)).subset fun x hx => ?_
      obtain ⟨e, he, k, rfl⟩ := (hext x).1 hx.2
      refine ⟨(e, k), ⟨he, ?_⟩, rfl⟩
      have he' := ((hE e).1 he).1
      have h1 : ((⌊r⌋ - 3 : ℤ) : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ ((⌊r⌋ + 3 : ℤ) : ℝ) := by
        push_cast
        constructor <;> linarith [hx.1.1, hx.1.2, he'.1, he'.2, Int.floor_le r,
          Int.lt_floor_add_one r]
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1
      (((hF.sdiff (t := {r})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
    refine ⟨min (d / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun x hx he => ?_⟩
    have h1 := min_le_left (d / 2) (1 / 2)
    have h2 := min_le_right (d / 2) (1 / 2)
    by_contra hne
    exact hball (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
      ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, he⟩, hne⟩
  have hrising : ∀ x, IsRising g x → 0 ≤ deriv g x := by
    rintro x ⟨δ, hδ, hm⟩
    rw [← derivWithin_of_mem_nhds (s := Icc (x - δ) (x + δ))
      (Icc_mem_nhds (by linarith) (by linarith))]
    exact hm.monotoneOn.derivWithin_nonneg
  -- near a point which is no extremum
  have hmid : ∀ r, ¬IsLocalExtr g r → ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ p =ᶠ[𝓝 r] fun x => c * Q E x := by
    intro r hr
    obtain ⟨d, hd, hd'⟩ := hiso r
    have hno : ∀ x ∈ Ioo (r - d) (r + d), ¬IsLocalExtr g x := fun x hx he =>
      hr (hd' x (Ioo_subset_Icc_self hx) he ▸ he)
    obtain ⟨τ, hτ, hσ⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
        ∀ x ∈ Ioo (r - d) (r + d), (if IsRising g x then (1 : ℝ) else -1) = τ := by
      rcases strictMono_or_strictAnti_of_not_isLocalExtr hg.continuous (by linarith) hno with h | h
      · exact ⟨1, Or.inl rfl, fun x hx => if_pos ((isRising_iff_of_monotone hx).1 h)⟩
      · exact ⟨-1, Or.inr rfl, fun x hx => if_neg ((isRising_iff_of_monotone hx).2 h)⟩
    have hnear : ∀ᶠ x in 𝓝 r, x ∈ Ioo (r - d) (r + d) ∧ 0 < Q E x * Q E r :=
      (isOpen_Ioo.eventually_mem ⟨by linarith, by linarith⟩).and
        (((hQ E).continuous.mul continuous_const).continuousAt.eventually
          (lt_mem_nhds (mul_self_pos.2 (hQne r hr))))
    rcases lt_or_gt_of_ne (hQne r hr) with hneg | hpos
    · refine ⟨-τ, by rcases hτ with rfl | rfl <;> simp, hnear.mono fun x hx => ?_⟩
      show _ * |Q E x| = -τ * Q E x
      rw [hσ x hx.1, abs_of_neg (neg_of_mul_pos_left hx.2 hneg.le)]
      ring
    · refine ⟨τ, hτ, hnear.mono fun x hx => ?_⟩
      show _ * |Q E x| = τ * Q E x
      rw [hσ x hx.1, abs_of_pos (pos_of_mul_pos_left hx.2 hpos.le)]
  -- near an extremum
  have hend : ∀ r (τ : ℝ), (IsLocalMin g r ∧ τ = 1 ∨ IsLocalMax g r ∧ τ = -1) →
      ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ 0 < F r * τ ∧
        p =ᶠ[𝓝 r] fun x => Real.sin (Real.pi * (x - r)) * F x := by
    intro r τ hτ
    have hre : IsLocalExtr g r := hτ.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
    obtain ⟨e, he, k, hk⟩ := (hext r).1 hre
    obtain ⟨d, hd, hd'⟩ := hiso r
    have hd1 : ∀ x ∈ Ioo (r - d) (r + d), x ≠ r → ¬IsLocalExtr g x := fun x hx hne hxe =>
      hne (hd' x (Ioo_subset_Icc_self hx) hxe)
    have hside : StrictAntiOn g (Icc (r - d) r) ∧ τ = 1 ∧ StrictMonoOn g (Icc r (r + d)) ∨
        StrictMonoOn g (Icc (r - d) r) ∧ τ = -1 ∧ StrictAntiOn g (Icc r (r + d)) := by
      have hl := strictMono_or_strictAnti_of_not_isLocalExtr hg.continuous
        (show r - d ≤ r by linarith) fun x hx => hd1 x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne
      have hr := strictMono_or_strictAnti_of_not_isLocalExtr hg.continuous
        (show r ≤ r + d by linarith) fun x hx => hd1 x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne'
      rcases hτ with ⟨hmin, rfl⟩ | ⟨hmax, rfl⟩
      · obtain ⟨x, hx, hxI⟩ := ((hmin.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT (show r - d < r by linarith))).exists
        obtain ⟨y, hy, hyI⟩ := ((hmin.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT (show r < r + d by linarith))).exists
        refine Or.inl ⟨hl.resolve_left fun h => ?_, rfl, hr.resolve_right fun h => ?_⟩
        · exact hx.not_gt (h (Ioo_subset_Icc_self hxI) (right_mem_Icc.2 (by linarith)) hxI.2)
        · exact hy.not_gt (h (left_mem_Icc.2 (by linarith)) (Ioo_subset_Icc_self hyI) hyI.1)
      · obtain ⟨x, hx, hxI⟩ := ((hmax.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT (show r - d < r by linarith))).exists
        obtain ⟨y, hy, hyI⟩ := ((hmax.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT (show r < r + d by linarith))).exists
        refine Or.inr ⟨hl.resolve_right fun h => ?_, rfl, hr.resolve_left fun h => ?_⟩
        · exact hx.not_gt (h (Ioo_subset_Icc_self hxI) (right_mem_Icc.2 (by linarith)) hxI.2)
        · exact hy.not_gt (h (left_mem_Icc.2 (by linarith)) (Ioo_subset_Icc_self hyI) hyI.1)
    have hrest : Q (E.erase e) r ≠ 0 := Finset.prod_ne_zero_iff.2 fun e' he' h0 => by
      obtain ⟨hne, he'E⟩ := Finset.mem_erase.1 he'
      obtain ⟨k', hk'⟩ := (hzero e' r).1 h0
      refine hne ?_
      have h1 := ((hE e).1 he).1
      have h2 := ((hE e').1 he'E).1
      exact (eq_of_eq_add_int (a := e) (b := e') (k := k - k') (by push_cast; linarith [hk, hk'])
        (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])).symm
    set c : ℝ := if 0 < Q (E.erase e) r then 1 else -1
    have hc : 0 < c * Q (E.erase e) r := by
      simp only [c]
      split_ifs with h
      · linarith
      · linarith [lt_of_le_of_ne (not_lt.1 h) hrest]
    refine ⟨fun x => τ * (c * Q (E.erase e) x), contDiff_const.mul (contDiff_const.mul (hQ _)),
      ?_, ?_⟩
    · show 0 < τ * (c * Q (E.erase e) r) * τ
      rcases hτ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
    have hnear : ∀ᶠ x in 𝓝 r, x ∈ Ioo (r - min d 1) (r + min d 1) ∧ 0 < c * Q (E.erase e) x :=
      (isOpen_Ioo.eventually_mem ⟨by linarith [lt_min hd one_pos],
        by linarith [lt_min hd one_pos]⟩).and
        ((continuous_const.mul (hQ _).continuous).continuousAt.eventually (lt_mem_nhds hc))
    refine hnear.mono fun x ⟨hx, hcx⟩ => ?_
    show _ * |Q E x| = _
    have hsplit : |Q E x| = |Real.sin (Real.pi * (x - r))| * (c * Q (E.erase e) x) := by
      simp only [Q]
      rw [← Finset.mul_prod_erase E _ he, abs_mul]
      congr 1
      · rw [show Real.pi * (x - e) = Real.pi * (x - r) + k * Real.pi by rw [hk]; ring,
          Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      · have hcc : c = 1 ∨ c = -1 := by simp only [c]; split_ifs <;> simp
        rcases hcc with h1 | h1
        · rw [h1, one_mul] at hcx ⊢
          exact abs_of_pos hcx
        · rw [h1, neg_one_mul] at hcx ⊢
          exact abs_of_neg (neg_pos.1 hcx)
    rw [hsplit]
    have hm := min_le_left d 1
    have hm1 := min_le_right d 1
    rcases lt_trichotomy x r with hlt | rfl | hgt
    · have hs : Real.sin (Real.pi * (x - r)) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos (by linarith))
          (by nlinarith [Real.pi_pos, hx.1])
      have hxI : x ∈ Ioo (r - d) r := ⟨by linarith [hx.1], hlt⟩
      rcases hside with ⟨hl, rfl, -⟩ | ⟨hl, rfl, -⟩
      · rw [if_neg ((isRising_iff_of_monotone hxI).2 hl), abs_of_neg hs]; ring
      · rw [if_pos ((isRising_iff_of_monotone hxI).1 hl), abs_of_neg hs]; ring
    · simp
    · have hs : 0 < Real.sin (Real.pi * (x - r)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
          (by nlinarith [Real.pi_pos, hx.2])
      have hxI : x ∈ Ioo r (r + d) := ⟨hgt, by linarith [hx.2]⟩
      rcases hside with ⟨-, rfl, hl⟩ | ⟨-, rfl, hl⟩
      · rw [if_pos ((isRising_iff_of_monotone hxI).1 hl), abs_of_pos hs]; ring
      · rw [if_neg ((isRising_iff_of_monotone hxI).2 hl), abs_of_pos hs]; ring
  have hderiv : ∀ r (τ : ℝ), (IsLocalMin g r ∧ τ = 1 ∨ IsLocalMax g r ∧ τ = -1) →
      p r = 0 ∧ 0 < deriv p r * τ := fun r τ hτ => by
    obtain ⟨F, hF, hFr, he⟩ := hend r τ hτ
    refine ⟨by rw [he.self_of_nhds]; simp, ?_⟩
    have h1 : HasDerivAt (fun x => Real.sin (Real.pi * (x - r))) Real.pi r := by
      simpa using (((hasDerivAt_id r).sub_const r).const_mul Real.pi).sin
    rw [he.deriv_eq, (h1.fun_mul (hF.differentiable (by simp) r).hasDerivAt).deriv]
    simp only [sub_self, mul_zero, Real.sin_zero, zero_mul, add_zero]
    nlinarith [Real.pi_pos]
  refine ⟨p, ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun r => ?_
    by_cases hr : IsLocalExtr g r
    · rcases hr with hr | hr
      · obtain ⟨F, hF, -, he⟩ := hend r 1 (Or.inl ⟨hr, rfl⟩)
        exact ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
          hF).contDiffAt.congr_of_eventuallyEq he
      · obtain ⟨F, hF, -, he⟩ := hend r (-1) (Or.inr ⟨hr, rfl⟩)
        exact ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
          hF).contDiffAt.congr_of_eventuallyEq he
    · obtain ⟨c, -, he⟩ := hmid r hr
      exact (contDiff_const.mul (hQ E)).contDiffAt.congr_of_eventuallyEq he
  · intro r
    have hsh : ∀ x δ, StrictMonoOn g (Icc (x - δ) (x + δ)) →
        ∀ c : ℝ, (∀ y, g (y + c) = g y) → StrictMonoOn g (Icc (x + c - δ) (x + c + δ)) :=
      fun x δ h c hc u hu v hv huv => by
        rw [← sub_add_cancel u c, ← sub_add_cancel v c, hc, hc]
        exact h ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩
          (by linarith)
    have hr : IsRising g (r + 1) ↔ IsRising g r := by
      refine exists_congr fun δ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · simpa using hsh _ δ h (-1) fun y => by simpa using (hper (y + -1)).symm
      · exact hsh _ δ h 1 hper
    show _ * _ = _ * _
    congr 1
    · simp only [hr]
    · simp only [Q, Finset.abs_prod]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [show Real.pi * (r + 1 - e) = Real.pi * (r - e) + Real.pi by ring, Real.sin_add_pi,
        abs_neg]
  · refine ⟨mul_ne_zero (by split_ifs <;> norm_num) (abs_ne_zero.2 (hQne r hr)), ?_⟩
    show 0 ≤ _ * _ * _
    by_cases hR : IsRising g r
    · rw [if_pos hR, one_mul]
      exact mul_nonneg (abs_nonneg _) (hrising r hR)
    · obtain ⟨d, hd, hd'⟩ := hiso r
      have hno : ∀ x ∈ Ioo (r - d) (r + d), ¬IsLocalExtr g x := fun x hx he =>
        hr (hd' x (Ioo_subset_Icc_self hx) he ▸ he)
      have hanti := (strictMono_or_strictAnti_of_not_isLocalExtr hg.continuous
        (by linarith) hno).resolve_left fun h =>
          hR ((isRising_iff_of_monotone (⟨by linarith, by linarith⟩ : r ∈ Ioo (r - d) (r + d))).1 h)
      have hle : deriv g r ≤ 0 := by
        rw [← derivWithin_of_mem_nhds (s := Icc (r - d) (r + d))
          (Icc_mem_nhds (by linarith) (by linarith))]
        exact hanti.antitoneOn.derivWithin_nonpos
      rw [if_neg hR]
      nlinarith [abs_nonneg (Q E r)]
  · simpa using hderiv r 1 (Or.inl ⟨hr, rfl⟩)
  · simpa using hderiv r (-1) (Or.inr ⟨hr, rfl⟩)

/-- **A periodic shift makes a function Morse without new rising pairs.** -/
theorem exists_morse_shift (hg : ContDiff ℝ ∞ g) (hper : Periodic g 1)
    (hfin : HasFiniteExtrema g) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ Periodic q 1 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ r, deriv (fun x => g x + s * q x) r = 0 →
        deriv (deriv fun x => g x + s * q x) r ≠ 0) ∧
      pairWidth (fun x => g x + s * q x) ≤ pairWidth g := by
  obtain ⟨p, hp, hpp, hout, hpmin, hpmax⟩ := exists_sign_speed hg hper hfin
  obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hg.continuous.continuousOn
  have hglob : ∀ r, g xm ≤ g r := fun r => by
    have h1 : g r ∈ g '' Icc 0 1 := by
      have := hper.image_Icc one_pos 0
      rw [zero_add] at this
      exact this ▸ mem_range_self r
    obtain ⟨r', hr', he⟩ := h1
    exact he ▸ hxm hr'
  obtain ⟨hp0, hp1⟩ := hpmin xm (Eventually.of_forall hglob)
  -- it takes both signs inside the period
  have hsign : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∃ x ∈ Ioo (0 : ℝ) 1, 0 < τ * p x := by
    intro τ hτ
    obtain ⟨y, hy⟩ : ∃ y, 0 < τ * p y := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      have hmax : IsLocalMax (fun x => τ * p x) xm :=
        Eventually.of_forall fun x => by simpa [hp0] using hcon x
      have := hmax.deriv_eq_zero
      rw [deriv_const_mul τ (hp.differentiable (by simp) xm)] at this
      rcases hτ with rfl | rfl <;> linarith
    have hc : Continuous fun x => τ * p x := continuous_const.mul hp.continuous
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto y).eventually (lt_mem_nhds hy))
    set f := Int.fract y
    have hf := Int.fract_nonneg y
    have hf1 := Int.fract_lt_one y
    refine ⟨f + min (d / 2) ((1 - f) / 2), ⟨?_, ?_⟩, ?_⟩
    · linarith [lt_min (half_pos hd) (half_pos (sub_pos.2 hf1))]
    · linarith [min_le_right (d / 2) ((1 - f) / 2)]
    · rw [show f + min (d / 2) ((1 - f) / 2) = y + min (d / 2) ((1 - f) / 2) - ⌊y⌋ * 1 by
        simp only [f, Int.fract]; ring, hpp.sub_int_mul_eq ⌊y⌋]
      refine hball ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (lt_min (half_pos hd)
        (half_pos (sub_pos.2 hf1)))]
      linarith [min_le_left (d / 2) ((1 - f) / 2)]
  obtain ⟨x, hx, hpx⟩ := hsign 1 (Or.inl rfl)
  obtain ⟨y, hy, hpy⟩ := hsign (-1) (Or.inr rfl)
  obtain ⟨l₁, hl₁⟩ := exists_pos_weighted hp.continuous hx (by simpa using hpx)
  obtain ⟨l₂, hl₂⟩ := exists_pos_weighted hp.continuous.neg hy (by simpa using hpy)
  have hl₂' : ∫ r in (0 : ℝ)..1, p r * Real.exp (-l₂ * p r) < 0 := by
    simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg, mul_neg] at hl₂ ⊢
    linarith
  have hF : Continuous fun l => ∫ r in (0 : ℝ)..1, p r * Real.exp (l * p r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hp.continuous.comp continuous_snd).mul
        (Real.continuous_exp.comp (continuous_fst.mul (hp.continuous.comp continuous_snd)))) 0 1
  obtain ⟨l, hl⟩ := intermediate_value_univ _ _ hF ⟨hl₂'.le, hl₁.le⟩
  set P := fun r => p r * Real.exp (l * p r)
  have hP : ContDiff ℝ ∞ P := hp.mul (Real.contDiff_exp.comp (contDiff_const.mul hp))
  set q := fun r => ∫ x in (0 : ℝ)..r, P x
  have hq : ∀ r, HasDerivAt q (P r) r := fun r =>
    (hP.continuous.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hqd : deriv q = P := funext fun r => (hq r).deriv
  have hqs : ContDiff ℝ ∞ q :=
    contDiff_infty_iff_deriv.2 ⟨fun r => (hq r).differentiableAt, hqd ▸ hP⟩
  have hPp : Periodic P 1 := fun r => by
    show p (r + 1) * _ = _
    rw [hpp r]
  have hqp : Periodic q 1 := fun r => by
    have h1 := hPp.intervalIntegral_add_eq r 0
    rw [zero_add] at h1
    show (∫ x in (0 : ℝ)..r + 1, P x) = ∫ x in (0 : ℝ)..r, P x
    rw [← intervalIntegral.integral_add_adjacent_intervals (hP.continuous.intervalIntegrable 0 r)
      (hP.continuous.intervalIntegrable r (r + 1)), h1]
    exact add_eq_left.2 hl
  have hgd := (contDiff_infty_iff_deriv.1 hg).2
  have hd1 : ∀ s, deriv (fun x => g x + s * q x) = fun r => deriv g r + s * P r := fun s =>
    funext fun r => ((hg.differentiable (by simp) r).hasDerivAt.add ((hq r).const_mul s)).deriv
  -- the sign of the new derivatives
  have hkey : ∀ s > 0, ∀ r, deriv (fun x => g x + s * q x) r = 0 →
      (IsLocalMin g r ∧ 0 < deriv (deriv fun x => g x + s * q x) r) ∨
        IsLocalMax g r ∧ deriv (deriv fun x => g x + s * q x) r < 0 := by
    intro s hs r hr
    rw [hd1] at hr
    have he : IsLocalExtr g r := by
      by_contra hne
      obtain ⟨h0, hsign⟩ := hout r hne
      have := Real.exp_pos (l * p r)
      have h2 : 0 < p r * p r := mul_self_pos.2 h0
      replace hr : deriv g r + s * (p r * Real.exp (l * p r)) = 0 := hr
      have h3 : p r * deriv g r = -(s * Real.exp (l * p r) * (p r * p r)) := by
        linear_combination p r * hr
      linarith [mul_pos (mul_pos hs this) h2]
    have hP' : ∀ r, p r = 0 → HasDerivAt P (deriv p r) r := fun r h0 => by
      have h1 := (hp.differentiable (by simp) r).hasDerivAt
      exact (h1.mul ((h1.const_mul l).exp)).congr_deriv (by simp [h0])
    have h2 : p r = 0 → deriv (deriv fun x => g x + s * q x) r =
        deriv (deriv g) r + s * deriv p r := fun h0 => by
      rw [hd1]
      exact ((hgd.differentiable (by simp) r).hasDerivAt.add ((hP' r h0).const_mul s)).deriv
    rcases he with he | he
    · obtain ⟨h0, h1⟩ := hpmin r he
      exact Or.inl ⟨he, by
        rw [h2 h0]
        nlinarith [deriv_deriv_nonneg_of_isLocalMin hg.continuous he]⟩
    · obtain ⟨h0, h1⟩ := hpmax r he
      exact Or.inr ⟨he, by
        rw [h2 h0]
        nlinarith [deriv_deriv_nonpos_of_isLocalMax hg.continuous he]⟩
  refine ⟨q, hqs, hqp, ?_⟩
  have hgap : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ periodMinima g, ∀ y ∈ periodMaxima g,
      g y < g x → g y + s * q y < g x + s * q x := by
    refine (eventually_all_finite hfin.1).2 fun x _ => (eventually_all_finite hfin.2).2 fun y _ =>
      eventually_imp_distrib_left.2 fun hlt => Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_lt
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        (by simpa using hlt))
  filter_upwards [hgap, self_mem_nhdsWithin] with s hs hs0
  refine ⟨fun r hr => ?_, ncard_le_ncard (fun q' hq' => ?_)
    ((hfin.1.prod hfin.2).subset fun q' h => h.1)⟩
  · rcases hkey s hs0 r hr with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h.ne', h.ne]
  · obtain ⟨⟨⟨hxI, hxmin⟩, ⟨hyI, hymax⟩⟩, hle⟩ := hq'
    have hcont : Continuous fun x => g x + s * q x :=
      hg.continuous.add (continuous_const.mul hqs.continuous)
    have hx : IsLocalMin g q'.1 := ((hkey s hs0 _ hxmin.deriv_eq_zero).resolve_right fun h =>
      h.2.not_ge (deriv_deriv_nonneg_of_isLocalMin hcont hxmin)).1
    have hy : IsLocalMax g q'.2 := ((hkey s hs0 _ hymax.deriv_eq_zero).resolve_left fun h =>
      h.2.not_ge (deriv_deriv_nonpos_of_isLocalMax hcont hymax)).1
    refine ⟨⟨⟨hxI, hx⟩, hyI, hy⟩, ?_⟩
    by_contra hlt
    exact (hs _ ⟨hxI, hx⟩ _ ⟨hyI, hy⟩ (not_le.1 hlt)).not_ge hle

/-- **The width of a Morse function is upper semicontinuous**: nearby members of a smooth family
are Morse and have no more rising pairs. -/
theorem eventually_morse_pairWidth_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hper : ∀ v, Periodic (fun r => G (v, r)) 1)
    (hm : ∀ r, deriv (fun x => G (0, x)) r = 0 → deriv (deriv fun x => G (0, x)) r ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : V), (∀ r, deriv (fun x => G (v, x)) r = 0 →
        deriv (deriv fun x => G (v, x)) r ≠ 0) ∧
      pairWidth (fun x => G (v, x)) ≤ pairWidth fun x => G (0, x) := by
  classical
  set D₁ : V × ℝ → ℝ := fun q => fderiv ℝ G q (0, 1)
  set D₂ : V × ℝ → ℝ := fun q => fderiv ℝ D₁ q (0, 1)
  have hD₁ : ContDiff ℝ ∞ D₁ := (hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hD₂ : Continuous D₂ :=
    ((hD₁.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
  have hslice : ∀ {F : V × ℝ → ℝ}, ContDiff ℝ ∞ F → ∀ v r,
      HasDerivAt (fun x => F (v, x)) (fderiv ℝ F (v, r) (0, 1)) r := fun {F} hF v r =>
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r v).prodMk (hasDerivAt_id r))
  have e₁ : ∀ v, deriv (fun x => G (v, x)) = fun r => D₁ (v, r) := fun v =>
    funext fun r => (hslice hG v r).deriv
  have e₂ : ∀ v r, deriv (deriv fun x => G (v, x)) r = D₂ (v, r) := fun v r => by
    rw [e₁]
    exact (hslice hD₁ v r).deriv
  set g₀ := fun x => G (0, x)
  have hg₀ : ContDiff ℝ ∞ g₀ := hG.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hfin₀, hC⟩ := hasFiniteExtrema_of_morse hg₀ hm
  set C := {r | r ∈ Icc (0 : ℝ) 1 ∧ deriv g₀ r = 0}
  -- close to a critical point
  have hnear : ∀ c ∈ C, ∃ d > 0, ∀ᶠ v in 𝓝 (0 : V), ∀ r ∈ Metric.ball c d,
      0 < D₂ (v, r) * D₂ (0, c) := by
    intro c hc
    have hpos : 0 < D₂ (0, c) * D₂ (0, c) := mul_self_pos.2 (e₂ 0 c ▸ hm c hc.2)
    obtain ⟨A, hA, N, hN, hAN⟩ := mem_nhds_prod_iff.1
      ((hD₂.mul continuous_const).continuousAt.eventually (lt_mem_nhds hpos) :
        ∀ᶠ q in 𝓝 ((0 : V), c), 0 < D₂ q * D₂ (0, c))
    obtain ⟨d, hd, hdN⟩ := Metric.mem_nhds_iff.1 hN
    exact ⟨d, hd, eventually_of_mem hA fun v hv r hr => hAN (mk_mem_prod hv (hdN hr))⟩
  choose! d hd hev using hnear
  have hgap : ∀ x ∈ C, ∀ y ∈ C, g₀ y < g₀ x → ∃ ε > 0, ε ≤ min (d x) (d y) ∧
      ∀ᶠ v in 𝓝 (0 : V), ∀ r ∈ Metric.ball x ε, ∀ r' ∈ Metric.ball y ε, G (v, r') < G (v, r) := by
    intro x hx y hy hlt
    obtain ⟨A, hA, N, hN, hAN⟩ := mem_nhds_prod_iff.1
      (((hG.continuous.comp (continuous_fst.prodMk (continuous_snd.snd))).continuousAt.eventually_lt
        (hG.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).continuousAt hlt) :
        ∀ᶠ q in 𝓝 ((0 : V), x, y), G (q.1, q.2.2) < G (q.1, q.2.1))
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨min ε (min (d x) (d y)), lt_min hε (lt_min (hd x hx) (hd y hy)), min_le_right _ _,
      eventually_of_mem hA fun v hv r hr r' hr' =>
        (hAN (mk_mem_prod hv (hεN (a := (r, r')) ?_)) :)⟩
    show dist (r, r') (x, y) < ε
    rw [Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.1 hr).trans_le (min_le_left _ _))
      ((Metric.mem_ball.1 hr').trans_le (min_le_left _ _))
  choose! ε hε hεd hεev using hgap
  -- one radius for all
  obtain ⟨ρ, hρ, hρ4, hρd, hρε⟩ : ∃ ρ > 0, ρ ≤ 1 / 4 ∧ (∀ c ∈ C, ρ ≤ d c) ∧
      ∀ x ∈ C, ∀ y ∈ C, g₀ y < g₀ x → ρ ≤ ε x y := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 / 4 ∧ (∀ c ∈ C, ρ ≤ d c) ∧
        ∀ x ∈ C, ∀ y ∈ C, g₀ y < g₀ x → ρ ≤ ε x y := by
      refine Eventually.filter_mono nhdsWithin_le_nhds (Eventually.and (Iic_mem_nhds (by norm_num))
        (Eventually.and ((eventually_all_finite hC).2 fun c hc => Iic_mem_nhds (hd c hc))
          ((eventually_all_finite hC).2 fun x hx => (eventually_all_finite hC).2 fun y hy =>
            eventually_imp_distrib_left.2 fun hlt => Iic_mem_nhds (hε x hx y hy hlt))))
    obtain ⟨ρ, h, hρ⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, h⟩
  set K := Icc (0 : ℝ) 1 \ ⋃ c ∈ C, Metric.ball c ρ
  have hfar : ∀ᶠ v in 𝓝 (0 : V), ∀ r ∈ K, D₁ (v, r) ≠ 0 := by
    refine (isCompact_Icc.diff (isOpen_biUnion fun c _ => Metric.isOpen_ball))
      |>.eventually_forall_of_forall_eventually fun r hr =>
        hD₁.continuous.continuousAt.eventually_ne ?_
    intro h0
    exact hr.2 (mem_biUnion (⟨hr.1, (congrFun (e₁ 0) r).trans h0⟩ : r ∈ C)
      (Metric.mem_ball_self hρ))
  have hclose : ∀ᶠ v in 𝓝 (0 : V), ∀ c ∈ C, ∀ r ∈ Metric.ball c (d c), 0 < D₂ (v, r) * D₂ (0, c) :=
    (eventually_all_finite hC).2 hev
  have hvals : ∀ᶠ v in 𝓝 (0 : V), ∀ x ∈ C, ∀ y ∈ C, g₀ y < g₀ x → ∀ r ∈ Metric.ball x (ε x y),
      ∀ r' ∈ Metric.ball y (ε x y), G (v, r') < G (v, r) :=
    (eventually_all_finite hC).2 fun x hx => (eventually_all_finite hC).2 fun y hy =>
      eventually_imp_distrib_left.2 (hεev x hx y hy)
  filter_upwards [hfar, hclose, hvals] with v hv₁ hv₂ hv₃
  set g₁ := fun x => G (v, x)
  have hg₁ : ContDiff ℝ ∞ g₁ := hG.comp (contDiff_const.prodMk contDiff_id)
  have hcentre : ∀ r ∈ Icc (0 : ℝ) 1, deriv g₁ r = 0 →
      ∃ c ∈ C, r ∈ Metric.ball c ρ := fun r hr h0 => by
    by_contra hcon
    exact hv₁ r ⟨hr, fun hm => hcon (by simpa using mem_iUnion₂.1 hm)⟩
      ((congrFun (e₁ v) r).symm.trans h0)
  have hmorse : ∀ r, deriv g₁ r = 0 → deriv (deriv g₁) r ≠ 0 := fun r h0 => by
    rw [← apply_fract_of_periodic (periodic_deriv (periodic_deriv (hper v)))]
    rw [← apply_fract_of_periodic (periodic_deriv (hper v))] at h0
    obtain ⟨c, hc, hrc⟩ :=
      hcentre _ ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩ h0
    rw [e₂]
    intro hz
    have := hv₂ c hc _ (Metric.ball_subset_ball (hρd c hc) hrc)
    rw [hz, zero_mul] at this
    exact lt_irrefl 0 this
  refine ⟨hmorse, ?_⟩
  -- the critical point of origin
  choose! ctr hctrC hctr using hcentre
  have hsame : ∀ r ∈ Icc (0 : ℝ) 1, deriv g₁ r = 0 →
      (IsLocalMin g₁ r → IsLocalMin g₀ (ctr r)) ∧ (IsLocalMax g₁ r → IsLocalMax g₀ (ctr r)) := by
    intro r hr h0
    have hc := hctrC r hr h0
    have hsign := hv₂ _ hc r (Metric.ball_subset_ball (hρd _ hc) (hctr r hr h0))
    rw [← e₂ v r, ← e₂ 0 (ctr r)] at hsign
    constructor <;> intro hl
    · exact isLocalMin_of_deriv_deriv_pos (pos_of_mul_pos_right hsign
        (deriv_deriv_nonneg_of_isLocalMin hg₁.continuous hl)) hc.2 hg₀.continuous.continuousAt
    · exact isLocalMax_of_deriv_deriv_neg (neg_of_mul_pos_right hsign
        (deriv_deriv_nonpos_of_isLocalMax hg₁.continuous hl)) hc.2 hg₀.continuous.continuousAt
  set ι := fun r => Int.fract (ctr r)
  have hinj : ∀ r ∈ Ico (0 : ℝ) 1, ∀ r' ∈ Ico (0 : ℝ) 1, deriv g₁ r = 0 → deriv g₁ r' = 0 →
      ι r = ι r' → r = r' := by
    intro r hr r' hr' h0 h0' he
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 he
    have hc := hctrC r (Ico_subset_Icc_self hr) h0
    have hb := hctr r (Ico_subset_Icc_self hr) h0
    have hb' := hctr r' (Ico_subset_Icc_self hr') h0'
    rw [Metric.mem_ball, Real.dist_eq] at hb hb'
    set r'' := r' + k
    have hb'' : |r'' - ctr r| < ρ := by
      simp only [r'']
      rwa [show r' + (k : ℝ) - ctr r = r' - ctr r' by linarith]
    have h0'' : deriv g₁ r'' = 0 := by
      have := (periodic_deriv (hper v)).int_mul k r'
      rw [mul_one] at this
      exact this.trans h0'
    have hmono : InjOn (deriv g₁) (Metric.ball (ctr r) ρ) := by
      have hd₁ := (contDiff_infty_iff_deriv.1 hg₁).2
      have hne : ∀ x ∈ Metric.ball (ctr r) ρ, 0 < deriv (deriv g₁) x * D₂ (0, ctr r) := fun x hx =>
        (e₂ v x).symm ▸ hv₂ _ hc x (Metric.ball_subset_ball (hρd _ hc) hx)
      rcases lt_or_gt_of_ne (e₂ 0 (ctr r) ▸ hm _ hc.2 : D₂ (0, ctr r) ≠ 0) with hs | hs
      · exact (strictAntiOn_of_deriv_neg (convex_ball _ _) hd₁.continuous.continuousOn fun x hx =>
          neg_of_mul_pos_left (hne x (interior_subset hx)) hs.le).injOn
      · exact (strictMonoOn_of_deriv_pos (convex_ball _ _) hd₁.continuous.continuousOn fun x hx =>
          pos_of_mul_pos_left (hne x (interior_subset hx)) hs.le).injOn
    have heq : r = r'' := hmono (by rwa [Metric.mem_ball, Real.dist_eq])
      (by rwa [Metric.mem_ball, Real.dist_eq]) (h0.trans h0''.symm)
    exact (eq_of_eq_add_int (k := k) heq (by linarith [hr.2, hr'.1])
      (by linarith [hr.1, hr'.2])).symm
  refine ncard_le_ncard_of_injOn (Prod.map ι ι) (fun q hq => ?_) (fun q hq q' hq' he => ?_)
    ((hfin₀.1.prod hfin₀.2).subset fun q h => h.1)
  · obtain ⟨⟨⟨hxI, hx⟩, hyI, hy⟩, hle⟩ := hq
    have hxI' := Ico_subset_Icc_self hxI
    have hyI' := Ico_subset_Icc_self hyI
    have hshift : ∀ c : ℝ, Int.fract c = c + ((-⌊c⌋ : ℤ) : ℝ) := fun c => by
      rw [Int.fract, Int.cast_neg, sub_eq_add_neg]
    refine ⟨⟨⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        (?_ : IsLocalMin g₀ (Int.fract (ctr q.1)))⟩,
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        (?_ : IsLocalMax g₀ (Int.fract (ctr q.2)))⟩, ?_⟩
    · rw [hshift]
      exact isLocalMin_add_int (hper 0) _ ((hsame q.1 hxI' hx.deriv_eq_zero).1 hx)
    · rw [hshift]
      exact isLocalMax_add_int (hper 0) _ ((hsame q.2 hyI' hy.deriv_eq_zero).2 hy)
    show g₀ (ι q.1) ≤ g₀ (ι q.2)
    simp only [ι]
    have hf : ∀ c, g₀ (Int.fract c) = g₀ c := apply_fract_of_periodic (hper 0)
    rw [hf, hf]
    by_contra hlt
    rw [not_le] at hlt
    have hcx := hctrC q.1 hxI' hx.deriv_eq_zero
    have hcy := hctrC q.2 hyI' hy.deriv_eq_zero
    exact (hv₃ _ hcx _ hcy hlt q.1
      (Metric.ball_subset_ball (hρε _ hcx _ hcy hlt) (hctr q.1 hxI' hx.deriv_eq_zero)) q.2
      (Metric.ball_subset_ball (hρε _ hcx _ hcy hlt) (hctr q.2 hyI' hy.deriv_eq_zero))).not_ge hle
  · simp only [Prod.map, Prod.mk.injEq] at he
    exact Prod.ext (hinj _ hq.1.1.1 _ hq'.1.1.1 hq.1.1.2.deriv_eq_zero hq'.1.1.2.deriv_eq_zero he.1)
      (hinj _ hq.1.2.1 _ hq'.1.2.1 hq.1.2.2.deriv_eq_zero hq'.1.2.2.deriv_eq_zero he.2)

end Manifold3.SeifertIsotopy.Thin
