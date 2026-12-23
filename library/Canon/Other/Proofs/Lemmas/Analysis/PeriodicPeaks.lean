import Canon.Other.Proofs.Lemmas.Analysis.PeriodicCircle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Peaks of functions of period one

The local maxima of a function of period one form a subset of the circle. When all critical
points are simple there are finitely many, as many as there are local minima, and their number
does not change with the parameter.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

/-- Every critical point of the function is simple. -/
def HasSimpleCriticalPoints (f : ℝ → ℝ) : Prop :=
  ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0

/-- The points of the circle under the local maxima. -/
def peaks (f : ℝ → ℝ) : Set UnitAddCircle :=
  (fun t : ℝ => (t : UnitAddCircle)) '' {t | IsLocalMax f t}

variable {f g : ℝ → ℝ}

/-- Local maxima of a periodic function are invariant under integer translations. -/
lemma isLocalMax_add_intCast_iff (hper : Periodic f 1) (t : ℝ) (k : ℤ) :
    IsLocalMax f (t + k) ↔ IsLocalMax f t := by
  have key : ∀ (u : ℝ) (m : ℤ), IsLocalMax f (u + m) → IsLocalMax f u := fun u m h => by
    have h' := IsLocalMax.comp_continuous (f := f) (g := fun y : ℝ => y + m) (b := u) h
      (continuous_id.add continuous_const).continuousAt
    have he : f ∘ (fun y : ℝ => y + m) = f := funext fun y => by
      simpa using (hper.int_mul m) y
    rwa [he] at h'
  refine ⟨key t k, fun h => key (t + k) (-k) ?_⟩
  simpa using h

/-- A point of the circle is a peak exactly when its parameters are local maxima. -/
lemma coe_mem_peaks (hper : Periodic f 1) {t : ℝ} :
    (t : UnitAddCircle) ∈ peaks f ↔ IsLocalMax f t := by
  refine ⟨?_, fun h => ⟨t, h, rfl⟩⟩
  rintro ⟨u, hu, he⟩
  obtain ⟨k, rfl⟩ := unitAddCircle_coe_eq_iff.1 he
  exact (isLocalMax_add_intCast_iff hper u k).2 hu

/-- Every point of the circle has a parameter in each half open interval of length one. -/
lemma exists_coe_eq_mem_Ico (a : ℝ) (t : ℝ) :
    ∃ s ∈ Ico a (a + 1), (s : UnitAddCircle) = t :=
  ⟨t - ⌊t - a⌋, ⟨by linarith [Int.floor_le (t - a)], by linarith [Int.lt_floor_add_one (t - a)]⟩,
    unitAddCircle_coe_eq_iff.2 ⟨⌊t - a⌋, by ring⟩⟩

/-- The peaks are counted by the local maxima in any one period. -/
lemma ncard_peaks (hper : Periodic f 1) (a : ℝ) :
    (peaks f).ncard = {s ∈ Ico a (a + 1) | IsLocalMax f s}.ncard := by
  have himg : (fun t : ℝ => (t : UnitAddCircle)) '' {s ∈ Ico a (a + 1) | IsLocalMax f s} =
      peaks f := by
    refine subset_antisymm (image_mono fun s hs => hs.2) ?_
    rintro - ⟨t, ht, rfl⟩
    obtain ⟨s, hs, he⟩ := exists_coe_eq_mem_Ico a t
    exact ⟨s, ⟨hs, (coe_mem_peaks hper).1 ⟨t, ht, he.symm⟩⟩, he⟩
  rw [← himg, InjOn.ncard_image]
  intro s hs t ht h
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hs.1 ht.1).1 h

/-- A peak is a critical point of negative second derivative. -/
lemma HasSimpleCriticalPoints.isLocalMax_iff (hM : HasSimpleCriticalPoints f)
    (hc : Continuous f) {t : ℝ} :
    IsLocalMax f t ↔ deriv f t = 0 ∧ deriv (deriv f) t < 0 := by
  refine ⟨fun h => ⟨h.deriv_eq_zero, ?_⟩, fun h => isLocalMax_of_deriv_deriv_neg h.2 h.1
    hc.continuousAt⟩
  refine (hM t h.deriv_eq_zero).lt_or_gt.resolve_right fun hpos => ?_
  have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc.continuousAt
  have he : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [h, hmin] with x h₁ h₂ using le_antisymm h₁ h₂
  rw [he.deriv.deriv_eq] at hpos
  simp at hpos

/-- Simple critical points are finitely many in a compact interval. -/
lemma HasSimpleCriticalPoints.finite_critical (hM : HasSimpleCriticalPoints f)
    (hf : ContDiff ℝ ∞ f) (a b : ℝ) : {t ∈ Icc a b | deriv f t = 0}.Finite := by
  have hd : Continuous (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hc : IsCompact {t ∈ Icc a b | deriv f t = 0} :=
    isCompact_Icc.inter_right (isClosed_eq hd continuous_const)
  refine hc.finite (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
  have := ((differentiableAt_of_deriv_ne_zero (hM z hz.2)).hasDerivAt).eventually_ne
    (hM z hz.2) (c := 0)
  exact inf_principal_eq_bot.2 (mem_of_superset this fun y hy h => hy h.2)

/-- A periodic function with simple critical points has finitely many peaks. -/
lemma HasSimpleCriticalPoints.finite_peaks (hM : HasSimpleCriticalPoints f)
    (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) : (peaks f).Finite := by
  refine ((hM.finite_critical hf 0 1).image fun t : ℝ => (t : UnitAddCircle)).subset ?_
  rintro - ⟨t, ht, rfl⟩
  obtain ⟨s, hs, he⟩ := exists_coe_eq_mem_Ico 0 t
  exact ⟨s, ⟨⟨hs.1, by linarith [hs.2]⟩,
    ((coe_mem_peaks hper).1 ⟨t, ht, he.symm⟩).deriv_eq_zero⟩, he⟩

/-- Simple critical points stay simple under negation. -/
lemma HasSimpleCriticalPoints.neg (hM : HasSimpleCriticalPoints f) :
    HasSimpleCriticalPoints fun t => -f t := fun t h => by
  have e : deriv (fun t => -f t) = fun t => -deriv f t := funext fun _ => deriv.fun_neg
  rw [e] at h ⊢
  simp only [neg_eq_zero] at h
  simpa [deriv.fun_neg] using hM t h

/-- Near a point where the derivative vanishes and the second derivative is negative, the
derivative is negative to the right and positive to the left. -/
lemma eventually_deriv_sign {t : ℝ} (h₂ : deriv (deriv f) t < 0) (h₁ : deriv f t = 0) :
    ∀ᶠ s in 𝓝 t, (t < s → deriv f s < 0) ∧ (s < t → 0 < deriv f s) := by
  have hs : ∀ᶠ s in 𝓝[≠] t, slope (deriv f) t s < 0 :=
    (differentiableAt_of_deriv_ne_zero h₂.ne).hasDerivAt.tendsto_slope.eventually_lt_const h₂
  filter_upwards [eventually_nhdsWithin_iff.1 hs] with s h
  simp only [slope_def_field, h₁, sub_zero, mem_compl_iff, mem_singleton_iff] at h
  constructor
  · intro hlt
    have h' := h hlt.ne'
    rw [div_lt_iff₀ (by linarith)] at h'
    linarith
  · intro hlt
    have h' := h hlt.ne
    rw [div_lt_iff_of_neg (by linarith)] at h'
    linarith

/-- The first critical point after a peak is a minimum. -/
lemma HasSimpleCriticalPoints.exists_next_min (hM : HasSimpleCriticalPoints f)
    (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) {m : ℝ} (hm : IsLocalMax f m) :
    ∃ c ∈ Ioo m (m + 1), IsLocalMax (fun t => -f t) c ∧
      ∀ x ∈ Ioo m c, deriv f x ≠ 0 := by
  have hd : Continuous (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.continuous
  obtain ⟨hm1, hm2⟩ := (hM.isLocalMax_iff hf.continuous).1 hm
  have hm1' : IsLocalMax f (m + 1) := by
    simpa using (isLocalMax_add_intCast_iff hper m 1).2 hm
  set S := {t ∈ Icc m (m + 1) | deriv f t = 0} \ {m}
  have hfin : S.Finite := (hM.finite_critical hf m (m + 1)).sdiff
  have hne : S.Nonempty :=
    ⟨m + 1, ⟨⟨by linarith, le_rfl⟩, hm1'.deriv_eq_zero⟩, by simp⟩
  obtain ⟨c, ⟨⟨hcI, hc0⟩, hcm⟩, hmin⟩ := S.exists_min_image id hfin hne
  have hmc : m < c := lt_of_le_of_ne hcI.1 fun e => hcm e.symm
  have hnz : ∀ x ∈ Ioo m c, deriv f x ≠ 0 := fun x hx h0 => by
    have := hmin x ⟨⟨⟨hx.1.le, hx.2.le.trans hcI.2⟩, h0⟩, hx.1.ne'⟩
    simp only [id_eq] at this
    linarith [hx.2]
  obtain ⟨l, r, hml, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 (eventually_deriv_sign hm2 hm1)
  have hneg : ∀ x ∈ Ioo m c, deriv f x < 0 := fun x hx => by
    by_contra h
    have hx0 := lt_of_le_of_ne (not_lt.1 h) (hnz x hx).symm
    obtain ⟨p, hp1, hp2⟩ := exists_between (lt_min hml.2 hx.1 : m < min r x)
    have hp : deriv f p < 0 :=
      (hlr ⟨hml.1.trans hp1, hp2.trans_le (min_le_left _ _)⟩).1 hp1
    have hpx : p < x := hp2.trans_le (min_le_right _ _)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hpx.le hd.continuousOn ⟨hp, hx0⟩
    exact hnz z ⟨hp1.trans hz.1, hz.2.trans hx.2⟩ hz0
  have hc2 : 0 < deriv (deriv f) c := by
    refine (hM c hc0).lt_or_gt.resolve_left fun h => ?_
    obtain ⟨l', r', hcl, hlr'⟩ := mem_nhds_iff_exists_Ioo_subset.1 (eventually_deriv_sign h hc0)
    obtain ⟨p, hp1, hp2⟩ := exists_between (max_lt hcl.1 hmc : max l' m < c)
    exact (hneg p ⟨(le_max_right _ _).trans_lt hp1, hp2⟩).not_gt
      ((hlr' ⟨(le_max_left _ _).trans_lt hp1, hp2.trans hcl.2⟩).2 hp2)
  have hne1 : c ≠ m + 1 := fun e => by
    subst e
    exact (((hM.isLocalMax_iff hf.continuous).1 hm1').2).not_gt hc2
  exact ⟨c, ⟨hmc, lt_of_le_of_ne hcI.2 hne1⟩,
    (isLocalMin_of_deriv_deriv_pos hc2 hc0 hf.continuous.continuousAt).neg, hnz⟩

/-- There are at most as many peaks as troughs. -/
lemma HasSimpleCriticalPoints.ncard_peaks_le_neg (hM : HasSimpleCriticalPoints f)
    (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) :
    (peaks f).ncard ≤ (peaks fun t => -f t).ncard := by
  choose N hN hNmax hNz using fun (m : ℝ) (hm : IsLocalMax f m) => hM.exists_next_min hf hper hm
  classical
  let F : ℝ → UnitAddCircle := fun m => if h : IsLocalMax f m then (N m h : UnitAddCircle) else 0
  rw [Canon.ncard_peaks hper 0]
  refine ncard_le_ncard_of_injOn F (fun m hm => ?_) ?_
    (hM.neg.finite_peaks hf.neg fun t => by simp [hper t])
  · simp only [F, dif_pos hm.2]
    exact ⟨_, hNmax m hm.2, rfl⟩
  · have key : ∀ m m' : ℝ, ∀ (h : IsLocalMax f m) (h' : IsLocalMax f m'),
        m < m' → m' < m + 1 → (N m h : UnitAddCircle) ≠ N m' h' := by
      intro m m' h h' hlt hlt1 he
      obtain ⟨k, hk⟩ := unitAddCircle_coe_eq_iff.1 he
      have hneq : N m h ≠ m' := fun e => by
        have h1 := ((hM.neg).isLocalMax_iff hf.continuous.neg).1 (hNmax m h)
        have h2 := ((hM.isLocalMax_iff hf.continuous).1 h').2
        have e' : deriv (fun t => -f t) = fun t => -deriv f t := funext fun _ => deriv.fun_neg
        simp only [e', deriv.fun_neg, e] at h1
        linarith [h1.2]
      have hle : N m h < m' := by
        refine lt_of_le_of_ne (not_lt.1 fun hgt => hNz m h m' ⟨hlt, hgt⟩ h'.deriv_eq_zero) hneq
      have hle1 : N m' h' ≤ m + 1 := not_lt.1 fun hgt =>
        hNz m' h' (m + 1) ⟨hlt1, hgt⟩
          (IsLocalMax.deriv_eq_zero (by simpa using (isLocalMax_add_intCast_iff hper m 1).2 h))
      have hk0 : (0 : ℝ) < k := by linarith [(hN m' h').1]
      have hk1 : (k : ℝ) < 1 := by linarith [(hN m h).1]
      have h0 : (0 : ℤ) < k := by exact_mod_cast hk0
      have h1 : (k : ℤ) < 1 := by exact_mod_cast hk1
      omega
    intro m hm m' hm' he
    simp only [F, dif_pos hm.2, dif_pos hm'.2] at he
    rcases lt_trichotomy m m' with h | h | h
    · exact absurd he (key m m' hm.2 hm'.2 h (by linarith [hm.1.1, hm'.1.2]))
    · exact h
    · exact absurd he.symm (key m' m hm'.2 hm.2 h (by linarith [hm'.1.1, hm.1.2]))

/-- There are as many peaks as troughs. -/
theorem HasSimpleCriticalPoints.ncard_peaks_neg (hM : HasSimpleCriticalPoints f)
    (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) :
    (peaks fun t => -f t).ncard = (peaks f).ncard :=
  le_antisymm (by simpa using hM.neg.ncard_peaks_le_neg hf.neg fun t => by simp [hper t])
    (hM.ncard_peaks_le_neg hf hper)

/-- An increasing change of parameter commuting with the unit translation keeps simple critical
points simple. -/
lemma HasSimpleCriticalPoints.comp (hM : HasSimpleCriticalPoints f) (hf : ContDiff ℝ ∞ f)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t) :
    HasSimpleCriticalPoints (f ∘ h) := by
  have hf' := contDiff_infty_iff_deriv.1 hf
  have hh' := contDiff_infty_iff_deriv.1 hh
  have e : deriv (f ∘ h) = fun t => deriv f (h t) * deriv h t :=
    funext fun t => deriv_comp t (hf'.1 _) (hh'.1 _)
  intro t ht
  rw [e] at ht ⊢
  have h1 : deriv f (h t) = 0 := by simpa [(hd t).ne'] using ht
  have hder : HasDerivAt (fun t => deriv f (h t) * deriv h t)
      (deriv (deriv f) (h t) * deriv h t * deriv h t + deriv f (h t) * deriv (deriv h) t) t :=
    (((hf'.2.differentiable (by simp) (h t)).hasDerivAt).comp t (hh'.1 t).hasDerivAt).mul
      (hh'.2.differentiable (by simp) t).hasDerivAt
  rw [hder.deriv, h1, zero_mul, add_zero]
  exact mul_ne_zero (mul_ne_zero (hM _ h1) (hd t).ne') (hd t).ne'

/-- Peaks are counted alike in a new parameter. -/
lemma ncard_peaks_comp (hper : Periodic f 1) (h : ℝ ≃o ℝ) (hh : ∀ t, h (t + 1) = h t + 1) :
    (peaks (f ∘ h)).ncard = (peaks f).ncard := by
  have hper' : Periodic (f ∘ h) 1 := fun t => by simp [hh t, hper (h t)]
  rw [ncard_peaks hper' 0, ncard_peaks hper (h 0)]
  have himg : h '' {s ∈ Ico (0 : ℝ) (0 + 1) | IsLocalMax (f ∘ h) s} =
      {u ∈ Ico (h 0) (h 0 + 1) | IsLocalMax f u} := by
    have hloc : ∀ s, IsLocalMax (f ∘ h) s ↔ IsLocalMax f (h s) := fun s => by
      refine ⟨fun H => ?_, fun H => H.comp_continuous h.continuous.continuousAt⟩
      have H' : IsLocalMax (f ∘ h) (h.symm (h s)) := by rwa [h.symm_apply_apply]
      have := H'.comp_continuous h.symm.continuous.continuousAt
      simpa [Function.comp_def] using this
    ext u
    simp only [mem_image, mem_ofPred_eq, mem_Ico, hloc, ← hh]
    constructor
    · rintro ⟨s, ⟨⟨h0, h1⟩, hs⟩, rfl⟩
      exact ⟨⟨h.monotone h0, h.strictMono h1⟩, hs⟩
    · rintro ⟨⟨h0, h1⟩, hu⟩
      refine ⟨h.symm u, ⟨⟨?_, ?_⟩, by rwa [h.apply_symm_apply]⟩, h.apply_symm_apply u⟩
      · exact h.le_symm_apply.2 h0
      · exact h.symm_apply_lt.2 h1
  rw [← himg, h.injective.injOn.ncard_image]

/-- A positive rescaling and a shift of values do not move the peaks and keep critical points
simple. -/
lemma HasSimpleCriticalPoints.const_mul_add (hM : HasSimpleCriticalPoints f) {c : ℝ}
    (hc : 0 < c) (d : ℝ) :
    HasSimpleCriticalPoints (fun t => c * f t + d) ∧
      peaks (fun t => c * f t + d) = peaks f := by
  refine ⟨fun t h => ?_, congrArg (Set.image _) (Set.ext fun t => ?_)⟩
  · have e : deriv (fun t => c * f t + d) = fun t => c * deriv f t :=
      funext fun s => by rw [deriv_add_const, deriv_const_mul_field]
    rw [e] at h ⊢
    simp only [mul_eq_zero, hc.ne', false_or] at h
    simpa [hc.ne'] using hM t h
  · refine eventually_congr (Eventually.of_forall fun s => ?_)
    simp [mul_le_mul_iff_of_pos_left hc]

/-- A function that agrees with `f` outside a window round a peak, and in the window has no
other critical point than a simple one there, has simple critical points and no new peaks. -/
lemma HasSimpleCriticalPoints.window (hM : HasSimpleCriticalPoints f) (hf0 : IsLocalMax f 0)
    (hperg : Periodic g 1) {b : ℝ} (h₂ : deriv (deriv g) 0 ≠ 0)
    (hin : ∀ t, |t| ≤ b → t ≠ 0 → deriv g t ≠ 0)
    (hout : ∀ t, b < |t| → |t| ≤ 1 / 2 → g =ᶠ[𝓝 t] f) :
    HasSimpleCriticalPoints g ∧ peaks g ⊆ peaks f := by
  have hdp : ∀ (F : ℝ → ℝ), Periodic F 1 → ∀ (t : ℝ) (k : ℤ), deriv F (t + k) = deriv F t :=
    fun F hF t k => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun G => deriv G t) (funext fun u => by simpa using hF.int_mul k u)
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, k, rfl⟩ : ∃ u : ℝ, |u| ≤ 1 / 2 ∧ ∃ k : ℤ, t = u + k :=
      ⟨_, abs_sub_round t, round t, by ring⟩
    rw [hdp g hperg] at ht
    have hpd : Periodic (deriv g) 1 := fun s => by simpa using hdp g hperg s 1
    rw [hdp _ hpd]
    rcases eq_or_ne u 0 with rfl | hu0
    · exact h₂
    · have hb : b < |u| := not_le.1 fun h => hin u h hu0 ht
      rw [(hout u hb hu).deriv.deriv_eq]
      exact hM u ((hout u hb hu).deriv_eq ▸ ht)
  · rintro - ⟨t, ht, rfl⟩
    obtain ⟨u, hu, k, rfl⟩ : ∃ u : ℝ, |u| ≤ 1 / 2 ∧ ∃ k : ℤ, t = u + k :=
      ⟨_, abs_sub_round t, round t, by ring⟩
    have hu' := (isLocalMax_add_intCast_iff hperg u k).1 ht
    refine ⟨u, ?_, (unitAddCircle_coe_eq_iff.2 ⟨k, rfl⟩)⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · exact hf0
    · have hb : b < |u| := not_le.1 fun h => hin u h hu0 hu'.deriv_eq_zero
      exact (hout u hb hu).isLocalMax_iff.1 hu'

end Canon

end
