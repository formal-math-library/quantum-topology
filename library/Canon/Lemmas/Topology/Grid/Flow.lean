/-
Staircases and smoothed levels along a flow that crosses the grid lines upwards.
-/
import Canon.Lemmas.Topology.Grid.Step
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Dynamics.Flow
import Mathlib.Topology.TietzeExtension

/-!
# Staircases and smoothed levels along a rising flow

Let a flow move both coordinates of a map to the plane upwards, at speed at least `α`, wherever
they are within `δ` of an integer. If `w < δ` and `w < 1 / 2`, then every orbit meets a staircase
and the smoothed level beside it at most once each, and if it meets one then it meets the other
within the time `w / α`. The times are continuous, so one of the two sets is a retract of the
space if and only if the other is.

## Main definitions

* `Topology.Grid.IsRising`: a continuous function of time rises at speed `α` near the integers.

## Main results

* `Flow.isRetractOf_of_hits`: two closed sets, each crossed at most once by every orbit, that are
  within bounded time of each other are retracts together.
* `Topology.Grid.IsRising.of_hasDerivAt`
* `Topology.Grid.isRetractOf_level_iff_isRetractOf_staircase`
-/

noncomputable section

open Set Filter Topology Real

namespace Flow

variable {X : Type*} [TopologicalSpace X]

/-- The time at which the orbit of a point of `A` meets a closed set is continuous if it is
bounded and unique. -/
private theorem exists_continuous_hit (ϕ : Flow ℝ X) {A B : Set X} (hB : IsClosed B) {T : ℝ}
    (hex : ∀ x ∈ A, ∃ s ∈ Icc (-T) T, ϕ s x ∈ B) (huniq : ∀ x ∈ B, ∀ s, ϕ s x ∈ B → s = 0) :
    ∃ η : C(↥A, ℝ), ∀ x : ↥A, ϕ (η x) x ∈ B ∧ ∀ s, ϕ s x ∈ B → s = η x := by
  choose η hη hηB using fun x : ↥A => hex x x.2
  have hu : ∀ x : ↥A, ∀ s, ϕ s x ∈ B → s = η x := fun x s hs => by
    have h : ϕ (s - η x) (ϕ (η x) x) ∈ B := by
      rw [← ϕ.map_add, sub_add_cancel]
      exact hs
    linarith [huniq _ (hηB x) _ h]
  let η' : ↥A → Icc (-T) T := fun x => ⟨η x, hη x⟩
  have hc : Continuous η' := continuous_iff_isClosed.2 fun C hC => by
    have himage : η' ⁻¹' C = Prod.fst ''
        {z : ↥A × Icc (-T) T | z.2 ∈ C ∧ ϕ (z.2 : ℝ) (z.1 : X) ∈ B} := by
      ext x
      refine ⟨fun hx => ⟨(x, η' x), ⟨hx, hηB x⟩, rfl⟩, ?_⟩
      rintro ⟨⟨y, s⟩, ⟨hs, hsB⟩, rfl⟩
      have : η' y = s := Subtype.ext (hu y s hsB).symm
      show η' y ∈ C
      rw [this]
      exact hs
    rw [himage]
    exact isClosedMap_fst_of_compactSpace _ ((hC.preimage continuous_snd).inter
      (hB.preimage (ϕ.continuous (continuous_subtype_val.comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst))))
  exact ⟨⟨η, continuous_subtype_val.comp hc⟩, fun x => ⟨hηB x, hu x⟩⟩

/-- If every orbit meets each of two closed sets at most once, and each set is within bounded time
of the other, then the one is a retract of a normal space when the other is. -/
theorem isRetractOf_of_hits [NormalSpace X] (ϕ : Flow ℝ X) {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) {T : ℝ} (hAB : ∀ x ∈ A, ∃ s ∈ Icc (-T) T, ϕ s x ∈ B)
    (hBA : ∀ x ∈ B, ∃ s ∈ Icc (-T) T, ϕ s x ∈ A)
    (huA : ∀ x ∈ A, ∀ s, ϕ s x ∈ A → s = 0) (huB : ∀ x ∈ B, ∀ s, ϕ s x ∈ B → s = 0)
    (h : A.IsRetractOf univ) : B.IsRetractOf univ := by
  obtain ⟨-, r, hr, hrA, hrfix⟩ := h
  rw [continuousOn_univ] at hr
  obtain ⟨η, hη⟩ := ϕ.exists_continuous_hit hB hAB huB
  obtain ⟨ξ, hξ⟩ := ϕ.exists_continuous_hit hA hBA huA
  obtain ⟨Ξ, hΞ⟩ := ξ.exists_restrict_eq hB
  let a : X → ↥A := fun x => ⟨r (ϕ (Ξ x) x), hrA (mem_univ _)⟩
  have ha : Continuous a := (hr.comp (ϕ.continuous Ξ.continuous continuous_id)).subtype_mk _
  refine ⟨subset_univ _, fun x => ϕ (η (a x)) (a x),
    (ϕ.continuous (η.continuous.comp ha) (continuous_subtype_val.comp ha)).continuousOn,
    fun x _ => (hη _).1, fun x hx => ?_⟩
  have hΞx : Ξ x = ξ ⟨x, hx⟩ := DFunLike.congr_fun hΞ ⟨x, hx⟩
  have hax : (a x : X) = ϕ (Ξ x) x := hrfix (by rw [hΞx]; exact (hξ ⟨x, hx⟩).1)
  have hs : -Ξ x = η (a x) := (hη (a x)).2 _ (by
    rw [hax, ← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]
    exact hx)
  show ϕ (η (a x)) (a x) = x
  rw [← hs, hax, ← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]

end Flow

namespace Topology.Grid

/-- A continuous function of time that rises at speed at least `α` wherever it is within `δ` of
an integer. -/
structure IsRising (δ α : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  le_sub : ∀ (k : ℤ) (s s' : ℝ), s ≤ s' → (∀ r ∈ Icc s s', |f r - k| < δ) →
    α * (s' - s) ≤ f s' - f s

namespace IsRising

variable {δ α w : ℝ} {f : ℝ → ℝ} {k : ℤ} {r s s' : ℝ}

/-- A value near an integer is left for good upwards. -/
theorem lt_apply_of_le (hf : IsRising δ α f) (hα : 0 < α) (hr : |r - k| < δ) (hs : r ≤ f s)
    (hss : s < s') : r < f s' := by
  by_contra hcon
  push Not at hcon
  -- where the value is close to `r` the function increases
  have hloc : ∀ u, f u = r → ∃ ε > 0, ∀ v, |v - u| < ε →
      (u < v → r < f v) ∧ (v < u → f v < r) := by
    intro u hu
    have hnear : ∀ᶠ v in 𝓝 u, |f v - k| < δ :=
      ((hf.continuous.sub continuous_const).abs.continuousAt).eventually_lt_const
        (show |f u - k| < δ by rw [hu]; exact hr)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    refine ⟨ε, hε, fun v hv => ⟨fun huv => ?_, fun hvu => ?_⟩⟩ <;> rw [abs_lt] at hv
    · have := hf.le_sub k u v huv.le fun z hz => hball (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
      nlinarith
    · have := hf.le_sub k v u hvu.le fun z hz => hball (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
      nlinarith
  -- a time after `s` with a larger value
  obtain ⟨s₁, hs₁, hs₁', hfs₁⟩ : ∃ v, s < v ∧ v < s' ∧ r < f v := by
    rcases hs.lt_or_eq with hlt | heq
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((hf.continuous.continuousAt (x := s)).eventually_const_lt hlt)
      refine ⟨s + min ε (s' - s) / 2, ?_, ?_, hball ?_⟩
      · linarith [lt_min hε (sub_pos.2 hss)]
      · linarith [min_le_right ε (s' - s)]
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [lt_min hε (sub_pos.2 hss), min_le_left ε (s' - s)]
    · obtain ⟨ε, hε, hball⟩ := hloc s heq.symm
      refine ⟨s + min ε (s' - s) / 2, ?_, ?_, (hball _ ?_).1 ?_⟩
      · linarith [lt_min hε (sub_pos.2 hss)]
      · linarith [min_le_right ε (s' - s)]
      · rw [abs_lt]
        constructor <;> linarith [lt_min hε (sub_pos.2 hss), min_le_left ε (s' - s)]
      · linarith [lt_min hε (sub_pos.2 hss)]
  obtain ⟨z, ⟨⟨hz₁, hz₂⟩, hfz⟩, hmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_le hf.continuous continuous_const)).exists_isLeast
      (s := Icc s₁ s' ∩ {u | f u ≤ r}) ⟨s', ⟨hs₁'.le, le_rfl⟩, hcon⟩
  replace hfz : f z ≤ r := hfz
  have hz : s₁ < z := lt_of_le_of_ne hz₁ fun h => by rw [← h] at hfz; linarith
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' hz₁ hf.continuous.continuousOn
    (show r ∈ Icc (f z) (f s₁) from ⟨hfz, hfs₁.le⟩)
  obtain rfl : u = z := le_antisymm hu.2 (hmin ⟨⟨hu.1, hu.2.trans hz₂⟩, hu'.le⟩)
  obtain ⟨ε, hε, hball⟩ := hloc u hu'
  have h1 : s₁ ≤ u - min ε (u - s₁) / 2 := by
    linarith [lt_min hε (sub_pos.2 hz), min_le_right ε (u - s₁)]
  have h2 := (hball (u - min ε (u - s₁) / 2) (by
    rw [abs_lt]
    constructor <;> linarith [lt_min hε (sub_pos.2 hz), min_le_left ε (u - s₁)])).2
      (by linarith [lt_min hε (sub_pos.2 hz)])
  linarith [hmin (⟨⟨h1, by linarith [lt_min hε (sub_pos.2 hz)]⟩, h2.le⟩ :
    u - min ε (u - s₁) / 2 ∈ Icc s₁ s' ∩ {u | f u ≤ r}), lt_min hε (sub_pos.2 hz)]

/-- A rising function that has reached a level near an integer stays above it afterwards. -/
theorem le_apply_of_le (hf : IsRising δ α f) (hα : 0 < α) (hr : |r - k| < δ) (hs : r ≤ f s)
    (hss : s ≤ s') : r ≤ f s' :=
  hss.eq_or_lt.elim (fun h => h ▸ hs) fun h => (hf.lt_apply_of_le hα hr hs h).le

/-- A rising function below a level near an integer was below it before. -/
theorem apply_le_of_le (hf : IsRising δ α f) (hα : 0 < α) (hr : |r - k| < δ) (hs : f s' ≤ r)
    (hss : s ≤ s') : f s ≤ r := by
  rcases hss.eq_or_lt with rfl | h
  · exact hs
  · exact le_of_not_gt fun h' => (hf.lt_apply_of_le hα hr h'.le h).not_ge hs

/-- From `r` on the function gains `α T` in time `T` as long as this stays near the integer. -/
theorem add_le_apply (hf : IsRising δ α f) (hα : 0 < α) {T : ℝ} (hT : 0 ≤ T) (hr : |r - k| < δ)
    (hr' : |r + α * T - k| < δ) (hs : r ≤ f s) : r + α * T ≤ f (s + T) := by
  by_contra hcon
  have hin : ∀ u ∈ Icc s (s + T), |f u - k| < δ := fun u hu => by
    have h1 := hf.le_apply_of_le hα hr hs hu.1
    have h2 : f u < r + α * T :=
      lt_of_not_ge fun h => hcon (hf.le_apply_of_le hα hr' h hu.2)
    rw [abs_lt] at hr hr' ⊢
    constructor <;> linarith
  have := hf.le_sub k s (s + T) (by linarith) hin
  rw [add_sub_cancel_left] at this
  linarith

/-- Up to `r` the function has gained `α T` in time `T` as long as this stays near the integer. -/
theorem apply_le_sub (hf : IsRising δ α f) (hα : 0 < α) {T : ℝ} (hT : 0 ≤ T) (hr : |r - k| < δ)
    (hr' : |r - α * T - k| < δ) (hs : f s ≤ r) : f (s - T) ≤ r - α * T := by
  by_contra hcon
  have hin : ∀ u ∈ Icc (s - T) s, |f u - k| < δ := fun u hu => by
    have h1 := hf.apply_le_of_le hα hr hs hu.2
    have h2 : r - α * T < f u :=
      lt_of_not_ge fun h => hcon (hf.apply_le_of_le hα hr' h hu.1)
    rw [abs_lt] at hr hr' ⊢
    constructor <;> linarith
  have := hf.le_sub k (s - T) s (by linarith) hin
  rw [show s - (s - T) = T by ring] at this
  linarith

/-- The steps of a rising function are monotone. -/
theorem monotone_step_comp (hf : IsRising δ α f) (hα : 0 < α) (hw : 0 < w) (hw' : w < 1 / 2)
    (hwδ : w < δ) : Monotone (step w ∘ f) := by
  intro s s' hss
  rcases le_or_gt (f s) (f s') with h | h
  · exact monotone_step hw h
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, (k : ℝ) - w ≤ f s ∧ f s < k + 1 - w :=
    ⟨⌊f s + w⌋, by linarith [Int.floor_le (f s + w)], by linarith [Int.lt_floor_add_one (f s + w)]⟩
  rcases lt_or_ge (f s) (k + w) with h' | h'
  · exact absurd
      (hf.le_apply_of_le (k := k) hα (by rw [abs_lt]; constructor <;> linarith) le_rfl hss)
      h.not_ge
  · show step w (f s) ≤ step w (f s')
    rw [step_eq_add_half (k := k) hw hw' ⟨h', hk'.le⟩,
      ← step_eq_add_half (k := k) (t := k + w) hw hw' ⟨le_rfl, by linarith⟩]
    exact monotone_step hw (hf.le_apply_of_le (k := k) hα
      (by rw [add_sub_cancel_left, abs_of_pos hw]; exact hwδ) h' hss)

/-- A differentiable function with derivative at least `α` near the integers is rising. -/
theorem of_hasDerivAt {f' : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (f' u) u)
    (hf' : ∀ (k : ℤ) (u : ℝ), |f u - k| < δ → α ≤ f' u) : IsRising δ α f where
  continuous := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  le_sub k s s' hss hnear := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc s s')
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u).deriv ▸ hf' k u (hnear u (interior_subset hu)))
    s (left_mem_Icc.2 hss) s' (right_mem_Icc.2 hss) hss

end IsRising

/-- The smooth transition increases strictly on the unit interval. -/
private theorem strictMonoOn_smoothTransition : StrictMonoOn smoothTransition (Icc 0 1) := by
  intro a ha b hb hab
  have hE : expNegInvGlue a < expNegInvGlue b := by
    rcases ha.1.eq_or_lt with rfl | ha0
    · rw [expNegInvGlue.zero_of_nonpos le_rfl]
      exact expNegInvGlue.pos_of_pos hab
    · simp only [expNegInvGlue, not_le.2 ha0, not_le.2 (ha0.trans hab), ↓reduceIte]
      exact Real.exp_lt_exp.2 (neg_lt_neg ((inv_lt_inv₀ (ha0.trans hab) ha0).2 hab))
  have h1 : expNegInvGlue (1 - b) ≤ expNegInvGlue (1 - a) :=
    expNegInvGlue.monotone (by linarith)
  simp only [smoothTransition]
  rw [div_lt_div_iff₀ (smoothTransition.pos_denom a) (smoothTransition.pos_denom b)]
  have h2 : 0 < expNegInvGlue (1 - a) := expNegInvGlue.pos_of_pos (by linarith [hb.2])
  nlinarith [expNegInvGlue.nonneg a, expNegInvGlue.nonneg b]

/-- The step increases strictly across a window. -/
theorem strictMonoOn_step {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2) (k : ℤ) :
    StrictMonoOn (step w) (Icc (k - w) (k + w)) := by
  intro a ha b hb hab
  rw [step_eq_transition (k := k) hw hw' ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    step_eq_transition (k := k) hw hw' ⟨by linarith [hb.1], by linarith [hb.2]⟩]
  refine add_lt_add_right (strictMonoOn_smoothTransition ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_) _
  · exact div_nonneg (by linarith [ha.1]) (by linarith)
  · rw [div_le_one (by linarith)]; linarith [ha.2]
  · exact div_nonneg (by linarith [hb.1]) (by linarith)
  · rw [div_le_one (by linarith)]; linarith [hb.2]
  · gcongr

namespace IsRising

variable {δ α w : ℝ} {f : ℝ → ℝ} {k : ℤ} {s s' : ℝ}

/-- In a window the step of a rising function increases strictly. -/
theorem step_lt_step (hf : IsRising δ α f) (hα : 0 < α) (hw : 0 < w) (hw' : w < 1 / 2)
    (hwδ : w < δ) (hk : |f s - k| < w) (hss : s < s') : step w (f s) < step w (f s') := by
  have h := hf.lt_apply_of_le hα (hk.trans hwδ) le_rfl hss
  rw [abs_lt] at hk
  calc step w (f s) < step w (min (f s') (k + w)) :=
        strictMonoOn_step hw hw' k ⟨by linarith, by linarith⟩
          ⟨by linarith [lt_min h (show f s < k + w by linarith)], min_le_right _ _⟩
          (lt_min h (by linarith))
    _ ≤ step w (f s') := monotone_step hw (min_le_left _ _)

end IsRising

/-- Off the windows the step is half way between two integers. -/
theorem exists_step_eq_add_half {w t : ℝ} (hw : 0 < w) (hw' : w < 1 / 2)
    (ht : ∀ k : ℤ, w ≤ |t - k|) : ∃ k : ℤ, step w t = k + 1 / 2 := by
  refine ⟨⌊t⌋, step_eq_add_half hw hw' ⟨?_, ?_⟩⟩
  · have := ht ⌊t⌋
    rw [abs_of_nonneg (by linarith [Int.floor_le t])] at this
    linarith
  · have := ht (⌊t⌋ + 1)
    push_cast at this
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one t])] at this
    linarith

variable {X : Type*} [TopologicalSpace X] {τ : C(X, ℝ × ℝ)} {Φ : Flow ℝ X} {δ α w : ℝ} (hα : 0 < α)
  (hfst : ∀ x, IsRising δ α fun s => (τ (Φ s x)).1)
  (hsnd : ∀ x, IsRising δ α fun s => (τ (Φ s x)).2) (hw : 0 < w) (hw' : w < 1 / 2)
  (hwδ : w < δ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c : ℤ} {t : ℝ}

include hα hfst hsnd hw hw' hwδ hp hq

/-- An orbit meets a level beside a staircase at most once. -/
private theorem eq_zero_of_mem_level (ht : t ∈ Ioo ((c : ℝ) - 1 + (p + q) / 2) (c + (p + q) / 2))
    {x : X} {s : ℝ} (hx : heightFn τ hw hw' p q x = t)
    (hs : heightFn τ hw hw' p q (Φ s x) = t) : s = 0 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hzero : ∀ x, Φ 0 x = x := Φ.map_zero_apply
  let H : X → ℝ → ℝ := fun x s => p * step w (τ (Φ s x)).1 + q * step w (τ (Φ s x)).2
  have hH : ∀ x s, heightFn τ hw hw' p q (Φ s x) = H x s := fun x s => rfl
  suffices ∀ x ∈ {x | heightFn τ hw hw' p q x = t}, ∀ s,
      Φ s x ∈ {x | heightFn τ hw hw' p q x = t} → s = 0 from this x hx s hs
  clear hx hs s x
  set Z := {x | heightFn τ hw hw' p q x = t}
  intro x hx s hs
  have hlt : ∀ y, ∀ u, 0 < u → y ∈ Z → t < H y u := by
    intro y u hu hy
    have hy' : H y 0 = t := by rw [← hH, hzero]; exact hy
    have m1 : Monotone fun s => step w (τ (Φ s y)).1 :=
      (hfst y).monotone_step_comp hα hw hw' hwδ
    have m2 : Monotone fun s => step w (τ (Φ s y)).2 :=
      (hsnd y).monotone_step_comp hα hw hw' hwδ
    by_cases h1 : ∃ k : ℤ, |(τ (Φ 0 y)).1 - k| < w
    · obtain ⟨k, hk⟩ := h1
      have h3 : step w (τ (Φ 0 y)).1 < step w (τ (Φ u y)).1 :=
        (hfst y).step_lt_step hα hw hw' hwδ hk hu
      have h4 : step w (τ (Φ 0 y)).2 ≤ step w (τ (Φ u y)).2 := m2 hu.le
      rw [← hy']
      simp only [H]
      nlinarith
    by_cases h2 : ∃ k : ℤ, |(τ (Φ 0 y)).2 - k| < w
    · obtain ⟨k, hk⟩ := h2
      have h3 : step w (τ (Φ 0 y)).2 < step w (τ (Φ u y)).2 :=
        (hsnd y).step_lt_step hα hw hw' hwδ hk hu
      have h4 : step w (τ (Φ 0 y)).1 ≤ step w (τ (Φ u y)).1 := m1 hu.le
      rw [← hy']
      simp only [H]
      nlinarith
    push Not at h1 h2
    obtain ⟨k, hk⟩ := exists_step_eq_add_half hw hw' h1
    obtain ⟨l, hl⟩ := exists_step_eq_add_half hw hw' h2
    exfalso
    have hv : (p * k + q * l : ℤ) + (p + q) / 2 = t := by
      rw [← hy']
      simp only [H, hk, hl]
      push_cast
      ring
    have hlo : ((c - 1 : ℤ) : ℝ) < ((p * k + q * l : ℤ) : ℝ) := by
      push_cast at hv ⊢; linarith [ht.1]
    have hhi : ((p * k + q * l : ℤ) : ℝ) < (c : ℝ) := by linarith [ht.2]
    have hlo' := Int.cast_lt.1 hlo
    have hhi' := Int.cast_lt.1 hhi
    omega
  rcases lt_trichotomy s 0 with h | h | h
  · have := hlt _ (-s) (by linarith) hs
    rw [← hH, ← Φ.map_add, neg_add_cancel, hzero, show heightFn τ hw hw' p q x = t from hx] at this
    exact absurd this (lt_irrefl t)
  · exact h
  · have := hlt x s h hx
    rw [← hH, show heightFn τ hw hw' p q (Φ s x) = t from hs] at this
    exact absurd this (lt_irrefl t)

omit hw' hp hq in
/-- An orbit meets a staircase at most once. -/
private theorem eq_zero_of_mem_staircase {x : X} {s : ℝ} (hx : x ∈ staircase τ p q c)
    (hs : Φ s x ∈ staircase τ p q c) : s = 0 := by
  have hd : ∀ (k : ℤ) (r : ℝ), |r - k| ≤ w → |r - k| < δ := fun k r h => h.trans_lt hwδ
  have hzero : ∀ x, Φ 0 x = x := Φ.map_zero_apply
  suffices ∀ x ∈ staircase τ p q c, ∀ s, Φ s x ∈ staircase τ p q c → s = 0 from
    this x hx s hs
  clear hx hs s x
  have key : ∀ y, ∀ u, 0 < u → y ∈ upperRegion τ p q c → Φ u y ∉ lowerRegion τ p q c := by
    intro y u hu hy hlow
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hlow
    obtain ⟨⟨a, -⟩, b, -⟩ := hyi
    obtain ⟨⟨-, a'⟩, -, b'⟩ := hyj
    have h1 : (i.1 : ℝ) < (τ (Φ u y)).1 := (hfst y).lt_apply_of_le (k := i.1) hα
      (hd _ _ (by simp [hw.le])) (s := 0) (by show _ ≤ (τ (Φ 0 y)).1; rwa [hzero]) hu
    have h2 : (i.2 : ℝ) < (τ (Φ u y)).2 := (hsnd y).lt_apply_of_le (k := i.2) hα
      (hd _ _ (by simp [hw.le])) (s := 0) (by show _ ≤ (τ (Φ 0 y)).2; rwa [hzero]) hu
    have h1' : i.1 < j.1 + 1 := by
      have : (i.1 : ℝ) < ((j.1 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2' : i.2 < j.2 + 1 := by
      have : (i.2 : ℝ) < ((j.2 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    change c ≤ value p q i at hi
    change value p q j < c at hj
    simp only [value] at hi hj
    nlinarith
  intro x hx s hs
  rcases lt_trichotomy s 0 with h | h | h
  · refine absurd ?_ (key _ (-s) (by linarith) hs.1)
    rw [← Φ.map_add, neg_add_cancel, hzero]
    exact hx.2
  · exact h
  · exact absurd hs.2 (key x s h hx.1)

/-- From a level the staircase is at most `w / α` away. -/
private theorem exists_mem_staircase
    (ht : t ∈ Ioo ((c : ℝ) - 1 + (p + q) / 2) (c + (p + q) / 2)) {x : X}
    (hx : heightFn τ hw hw' p q x = t) :
    ∃ s ∈ Icc (-(w / α)) (w / α), Φ s x ∈ staircase τ p q c := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hd : ∀ (k : ℤ) (r : ℝ), |r - k| ≤ w → |r - k| < δ := fun k r h => h.trans_lt hwδ
  set T := w / α with hTdef
  have hT : 0 ≤ T := (div_pos hw hα).le
  have hαT : α * T = w := mul_div_cancel₀ w hα.ne'
  have hzero : ∀ x, Φ 0 x = x := Φ.map_zero_apply
  replace hx : (p : ℝ) * step w (τ x).1 + q * step w (τ x).2 = t := hx
  -- later the point is above the staircase
  have hup : ∃ i, c ≤ value p q i ∧ τ (Φ T x) ∈ square i := by
    refine ⟨_, ?_, mem_square_floor _⟩
    have hge : ∀ (f : ℝ → ℝ), IsRising δ α f → step w (f 0) ≤ (⌊f T⌋ : ℝ) + 1 / 2 := by
      intro f hf
      set k := ⌊f 0 + w⌋ with hk
      have h0 : (k : ℝ) - w ≤ f 0 := by linarith [Int.floor_le (f 0 + w)]
      have h1 : f 0 < k + 1 - w := by linarith [Int.lt_floor_add_one (f 0 + w)]
      have h2 : step w (f 0) ≤ (k : ℝ) + 1 / 2 := by
        rw [← step_eq_add_half (k := k) (t := k + 1 - w) hw hw' ⟨by linarith, le_rfl⟩]
        exact monotone_step hw h1.le
      have h3 := hf.add_le_apply (k := k) hα hT (r := k - w) (s := 0)
        (hd _ _ (by simp [abs_of_pos hw])) (hd _ _ (by rw [hαT]; simp [hw.le])) h0
      rw [hαT, zero_add, sub_add_cancel] at h3
      have : (k : ℝ) ≤ ⌊f T⌋ := by exact_mod_cast Int.le_floor.2 h3
      linarith
    have a := hge _ (hfst x)
    have b := hge _ (hsnd x)
    simp only [hzero] at a b
    have : ((c - 1 : ℤ) : ℝ) < (value p q (⌊(τ (Φ T x)).1⌋, ⌊(τ (Φ T x)).2⌋) : ℝ) := by
      simp only [value]; push_cast; nlinarith [ht.1]
    have := Int.cast_lt.1 this
    omega
  -- earlier it is below
  have hlow : ∃ i, value p q i < c ∧ τ (Φ (-T) x) ∈ square i := by
    have hle : ∀ (f : ℝ → ℝ), IsRising δ α f →
        ∃ j : ℤ, f (-T) ∈ Icc (j : ℝ) (j + 1) ∧ (j : ℝ) + 1 / 2 ≤ step w (f 0) := by
      intro f hf
      set k := ⌊f 0 - w⌋ with hk
      have h0 : (k : ℝ) + w ≤ f 0 := by linarith [Int.floor_le (f 0 - w)]
      have h1 : f 0 ≤ k + 1 + w := by linarith [Int.lt_floor_add_one (f 0 - w)]
      have h2 : (k : ℝ) + 1 / 2 ≤ step w (f 0) := by
        rw [← step_eq_add_half (k := k) (t := k + w) hw hw' ⟨le_rfl, by linarith⟩]
        exact monotone_step hw h0
      have h3 := hf.apply_le_sub (k := k + 1) hα hT (r := k + 1 + w) (s := 0)
        (hd _ _ (by push_cast; simp [abs_of_pos hw]))
        (hd _ _ (by rw [hαT]; push_cast; simp [hw.le])) h1
      rw [hαT, zero_sub, add_sub_cancel_right] at h3
      rcases lt_or_ge (f (-T)) (k + 1) with h | h
      · refine ⟨⌊f (-T)⌋, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, ?_⟩
        have : ⌊f (-T)⌋ ≤ k := by
          have := Int.floor_lt.2 (show f (-T) < ((k + 1 : ℤ) : ℝ) by push_cast; exact h)
          omega
        have : (⌊f (-T)⌋ : ℝ) ≤ k := by exact_mod_cast this
        linarith
      · exact ⟨k, ⟨by linarith, h3⟩, h2⟩
    obtain ⟨j, hj, hj'⟩ := hle _ (hfst x)
    obtain ⟨l, hl, hl'⟩ := hle _ (hsnd x)
    simp only [hzero] at hj' hl'
    refine ⟨(j, l), ?_, hj, hl⟩
    have : ((value p q (j, l) : ℤ) : ℝ) < (c : ℝ) := by
      simp only [value]; push_cast; nlinarith [ht.2]
    exact Int.cast_lt.1 this
  obtain ⟨i, hi, hiT⟩ := hup
  obtain ⟨j, hj, hjT⟩ := hlow
  have hc : Continuous fun s => Φ s x := Φ.continuous continuous_id continuous_const
  obtain ⟨s, hs, hsU, hsL⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
    ((isClosed_upperRegion τ p q c).preimage hc) ((isClosed_lowerRegion τ p q c).preimage hc)
    (fun s _ => show Φ s x ∈ upperRegion τ p q c ∪ lowerRegion τ p q c by
      rw [upperRegion_union_lowerRegion]; exact mem_univ _)
    ⟨T, ⟨by linarith, le_rfl⟩, mem_biUnion hi hiT⟩
    ⟨-T, ⟨le_rfl, by linarith⟩, mem_biUnion hj hjT⟩
  exact ⟨s, hs, hsU, hsL⟩

/-- From a staircase a level beside it is at most `w / α` away. -/
private theorem exists_mem_level
    (ht : t ∈ Ioo ((c : ℝ) - 1 + (p + q) / 2) (c + (p + q) / 2)) {x : X}
    (hx : x ∈ staircase τ p q c) :
    ∃ s ∈ Icc (-(w / α)) (w / α), heightFn τ hw hw' p q (Φ s x) = t := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hd : ∀ (k : ℤ) (r : ℝ), |r - k| ≤ w → |r - k| < δ := fun k r h => h.trans_lt hwδ
  set T := w / α with hTdef
  have hT : 0 ≤ T := (div_pos hw hα).le
  have hαT : α * T = w := mul_div_cancel₀ w hα.ne'
  have hzero : ∀ x, Φ 0 x = x := Φ.map_zero_apply
  let H : X → ℝ → ℝ := fun x s => p * step w (τ (Φ s x)).1 + q * step w (τ (Φ s x)).2
  have hH : ∀ x s, heightFn τ hw hw' p q (Φ s x) = H x s := fun x s => rfl
  have hHc : ∀ x, Continuous (H x) := fun x =>
    (map_continuous (heightFn τ hw hw' p q)).comp (Φ.continuous continuous_id continuous_const)
  obtain ⟨i, hi, ⟨a, -⟩, b, -⟩ := mem_iUnion₂.1 hx.1
  obtain ⟨j, hj, ⟨-, a'⟩, -, b'⟩ := mem_iUnion₂.1 hx.2
  have hge : ∀ (f : ℝ → ℝ) (k : ℤ), IsRising δ α f → (k : ℝ) ≤ f 0 →
      (k : ℝ) + 1 / 2 ≤ step w (f T) := by
    intro f k hf h
    have h3 := hf.add_le_apply (k := k) hα hT (r := k) (s := 0) (hd _ _ (by simp [hw.le]))
      (hd _ _ (by rw [hαT]; simp [abs_of_pos hw])) h
    rw [hαT, zero_add] at h3
    rw [← step_eq_add_half (k := k) (t := k + w) hw hw' ⟨le_rfl, by linarith⟩]
    exact monotone_step hw h3
  have hle : ∀ (f : ℝ → ℝ) (k : ℤ), IsRising δ α f → f 0 ≤ k + 1 →
      step w (f (-T)) ≤ (k : ℝ) + 1 / 2 := by
    intro f k hf h
    have h3 := hf.apply_le_sub (k := k + 1) hα hT (r := k + 1) (s := 0)
      (hd _ _ (by push_cast; simp [hw.le]))
      (hd _ _ (by rw [hαT]; push_cast; simp [abs_of_pos hw])) h
    rw [hαT, zero_sub] at h3
    rw [← step_eq_add_half (k := k) (t := k + 1 - w) hw hw' ⟨by linarith, le_rfl⟩]
    exact monotone_step hw h3
  have a1 := hge _ i.1 (hfst x) (by show _ ≤ (τ (Φ 0 x)).1; rwa [hzero])
  have b1 := hge _ i.2 (hsnd x) (by show _ ≤ (τ (Φ 0 x)).2; rwa [hzero])
  have a2 := hle _ j.1 (hfst x) (by show (τ (Φ 0 x)).1 ≤ _; rwa [hzero])
  have b2 := hle _ j.2 (hsnd x) (by show (τ (Φ 0 x)).2 ≤ _; rwa [hzero])
  have hi' : (c : ℝ) ≤ p * (i.1 : ℝ) + q * i.2 := by
    have h : c ≤ value p q i := hi
    simp only [value] at h
    exact_mod_cast h
  have hj' : p * (j.1 : ℝ) + q * j.2 ≤ c - 1 := by
    have h : value p q j ≤ c - 1 := by change value p q j < c at hj; omega
    simp only [value] at h
    exact_mod_cast h
  have h1 : t ≤ H x T := by simp only [H]; nlinarith [ht.2]
  have h2 : H x (-T) ≤ t := by simp only [H]; nlinarith [ht.1]
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (by linarith : -T ≤ T) (hHc x).continuousOn
    ⟨h2, h1⟩
  exact ⟨s, hs, hst⟩

/-- A staircase is a retract of the space if and only if a smoothed level beside it is, when a
flow moves both coordinates upwards near the integers. -/
theorem isRetractOf_level_iff_isRetractOf_staircase [NormalSpace X]
    (ht : t ∈ Ioo ((c : ℝ) - 1 + (p + q) / 2) (c + (p + q) / 2)) :
    {x | heightFn τ hw hw' p q x = t}.IsRetractOf univ ↔
      (staircase τ p q c).IsRetractOf univ :=
  have hZ : IsClosed {x | heightFn τ hw hw' p q x = t} :=
    isClosed_eq (map_continuous _) continuous_const
  have hK : IsClosed (staircase τ p q c) := isClosed_staircase τ p q c
  have hZK := fun x hx => exists_mem_staircase hα hfst hsnd hw hw' hwδ hp hq ht (x := x) hx
  have hKZ := fun x hx => exists_mem_level hα hfst hsnd hw hw' hwδ hp hq ht (x := x) hx
  have huZ := fun x hx s hs =>
    eq_zero_of_mem_level hα hfst hsnd hw hw' hwδ hp hq ht (x := x) (s := s) hx hs
  have huK := fun x hx s hs =>
    eq_zero_of_mem_staircase hα hfst hsnd hw hwδ (x := x) (s := s) hx hs
  ⟨Φ.isRetractOf_of_hits hZ hK hZK hKZ huZ huK, Φ.isRetractOf_of_hits hK hZ hKZ hZK huK huZ⟩

end Topology.Grid
