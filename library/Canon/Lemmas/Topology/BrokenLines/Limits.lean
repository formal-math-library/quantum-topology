/-
Limits of lines which run between rest points in a pseudometric space.
-/
import Canon.Lemmas.Topology.BrokenLines.Steps
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits of lines between rest points

Let `W` be a set of lines between rest points along which a height falls, and `γ n` lines whose
bounded translates subconverge to lines in `W`. If the lines `γ n` stay near a rest point for a long
time and then leave it, they do so along a line in `W`. Since the height falls, this happens only
finitely often.

## Main results

* `BrokenLines.dist_eq_zero_or_transGen`: a limit at later times comes later.
* `BrokenLines.exists_forall_le`: functions that grow slowly along the limits stay bounded.
* `BrokenLines.exists_forall_dist_le`: the lines stay bounded.
* `BrokenLines.exists_dist_eq_zero_or_transGen`: limits lie between the ends of the lines.
* `BrokenLines.tendstoUniformly_of_runsBetween`: limits between the ends are uniform.
* `BrokenLines.runsBetween_of_le_add_one`: limits of lines with room for one step.
-/

open Filter Topology Set Relation

namespace BrokenLines

variable {X : Type*} [PseudoMetricSpace X] {P : Set X} {W : Set (ℝ → X)} {h : X → ℕ}

section

variable {F : ℕ → ℝ → X} {v : ℝ → X} (hv : TendstoLocallyUniformly F v atTop)
include hv

/-- A subsequence converges locally uniformly. -/
theorem comp_tendsto {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoLocallyUniformly (fun n => F (φ n)) v atTop := fun u hu x =>
  let ⟨t, ht, h⟩ := hv u hu x
  ⟨t, ht, hφ.eventually h⟩

/-- A locally uniform limit is uniform on intervals. -/
theorem eventually_dist_lt (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, dist (v t) (F n t) < ε :=
  Metric.tendstoUniformlyOn_iff.1
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hv _ isCompact_Icc) ε hε

/-- A locally uniform limit is a limit at each time. -/
theorem tendsto_at (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 (v t)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => (eventually_dist_lt hv t t hε).mono fun n h => ?_
  rw [dist_comm]
  exact h t ⟨le_rfl, le_rfl⟩

end

variable (hW : IsDescending P W h) {γ : ℕ → ℝ → X} (hγ : ∀ n, Continuous (γ n))
  (hs : SubconvergesTo γ W)
include hW hγ hs

/-- Lines which stay near a rest point for a long time and then leave it converge, after a
translation, to a line that leaves the rest point. -/
theorem exists_isStep {χ : ℕ → ℕ} (hχ : StrictMono χ) {σ : ℕ → ℝ} {v : ℝ → X}
    (hv : TendstoLocallyUniformly (fun n t => γ (χ n) (σ n + t)) v atTop) {p : X} (hp : p ∈ P)
    {r : ℝ} (hr : 0 < r) (hrP : ∀ q ∈ P, dist q p = 0 ∨ r < dist q p) {T : ℝ}
    (hT : ∀ t ≥ T, dist (v t) p < r / 2)
    (hE : ∃ᶠ n in atTop, ∃ t ≥ T, r ≤ dist (γ (χ n) (σ n + t)) p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      (∀ n, ∀ t ∈ Icc T (s n), dist (γ (χ (φ n)) (σ (φ n) + t)) p ≤ r) ∧
      ∃ w ∈ W, TendstoLocallyUniformly (fun n t => γ (χ (φ n)) (σ (φ n) + s n + t)) w atTop ∧
        ∃ p' ∈ P, IsStep P W p p' ∧ Tendsto w atTop (𝓝 p') := by
  have hnear (K : ℝ) : ∀ᶠ n in atTop, ∀ t ∈ Icc T K, dist (γ (χ n) (σ n + t)) p < r :=
    (eventually_dist_lt hv T K (half_pos hr)).mono fun n h t ht => by
      have h₁ := h t ht
      have h₂ := hT t ht.1
      have h₃ := dist_triangle_left (γ (χ n) (σ n + t)) p (v t)
      linarith
  obtain ⟨ψ, hψ, hE'⟩ := extraction_of_frequently_atTop (hE.and_eventually (hnear T))
  let g (n : ℕ) (t : ℝ) : ℝ := dist (γ (χ (ψ n)) (σ (ψ n) + t)) p
  have hg (n : ℕ) : Continuous (g n) :=
    ((hγ _).comp (continuous_const.add continuous_id)).dist continuous_const
  let S (n : ℕ) : Set ℝ := {t | T ≤ t ∧ r ≤ g n t}
  have hSb (n : ℕ) : BddBelow (S n) := ⟨T, fun t ht => ht.1⟩
  have hS (n : ℕ) : sInf (S n) ∈ S n :=
    ((isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (hg n))).csInf_mem (hE' n).1 (hSb n)
  have hlt (n : ℕ) : ∀ t ∈ Ico T (sInf (S n)), g n t < r := fun t ht =>
    not_le.1 fun h => notMem_of_lt_csInf ht.2 (hSb n) ⟨ht.1, h⟩
  have hT' (n : ℕ) : T < sInf (S n) := (hS n).1.lt_of_ne fun h =>
    ((hE' n).2 T ⟨le_rfl, le_rfl⟩).not_ge (h ▸ (hS n).2)
  have hle (n : ℕ) : ∀ t ∈ Icc T (sInf (S n)), g n t ≤ r := by
    rw [← closure_Ico (hT' n).ne]
    exact closure_minimal (fun t ht => (hlt n t ht).le) (isClosed_le (hg n) continuous_const)
  have htop : Tendsto (fun n => sInf (S n)) atTop atTop := tendsto_atTop.2 fun K =>
    (hψ.tendsto_atTop.eventually (hnear K)).mono fun n h => not_lt.1 fun h' =>
      (h _ ⟨(hS n).1, h'.le⟩).not_ge (hS n).2
  obtain ⟨φ, hφ, w, hw, hlim⟩ := hs (χ ∘ ψ) (fun n => σ (ψ n) + sInf (S n)) (hχ.comp hψ)
    (Metric.isBounded_closedBall.subset (range_subset_iff.2 fun n => hle n _ ⟨(hS n).1, le_rfl⟩))
  refine ⟨ψ ∘ φ, hψ.comp hφ, fun n => sInf (S (φ n)), htop.comp hφ.tendsto_atTop,
    fun n => hle (φ n), w, hw, hlim, ?_⟩
  obtain ⟨q, hq, p', hp', hwq, hwp'⟩ := hW.exists_runsBetween w hw
  have h₀ (t : ℝ) (ht : t ≤ 0) : dist (w t) p ≤ r := by
    refine le_of_tendsto ((tendsto_at hlim t).dist tendsto_const_nhds)
      (((htop.comp hφ.tendsto_atTop).eventually_ge_atTop (T - t)).mono fun n h => ?_)
    rw [add_assoc]
    exact hle (φ n) _ ⟨sub_le_iff_le_add.1 h, add_le_of_nonpos_right ht⟩
  have h₁ : r ≤ dist (w 0) p := ge_of_tendsto ((tendsto_at hlim 0).dist tendsto_const_nhds)
    (.of_forall fun n => by rw [add_zero]; exact (hS (φ n)).2)
  have h₂ : dist q p = 0 := (hrP q hq).resolve_right (le_of_tendsto
    (hwq.dist tendsto_const_nhds) ((eventually_le_atBot 0).mono h₀)).not_gt
  exact ⟨p', hp', ⟨hp, hp', w, hw, ⟨tendsto_of_dist_eq_zero hwq h₂, hwp'⟩, 0,
    (hr.trans_le h₁).ne'⟩, hwp'⟩

/-- A limit at a later time comes later, for a subsequence. -/
theorem dist_eq_zero_or_transGen {p' : X} (hp' : p' ∈ P) {w : ℝ → X}
    (hwp : Tendsto w atBot (𝓝 p')) {χ : ℕ → ℕ} (hχ : StrictMono χ) {σ τ : ℕ → ℝ}
    (hστ : Tendsto (fun n => τ n - σ n) atTop atTop) {v : ℝ → X}
    (hσ : TendstoLocallyUniformly (fun n t => γ (χ n) (σ n + t)) v atTop)
    (hτ : TendstoLocallyUniformly (fun n t => γ (χ n) (τ n + t)) w atTop) {p : X} (hp : p ∈ P)
    (hvp : Tendsto v atTop (𝓝 p)) : dist p p' = 0 ∨ TransGen (IsStep P W) p p' := by
  induction hN : h p using Nat.strong_induction_on generalizing χ σ τ v p with
  | _ N ih =>
  subst hN
  obtain ⟨R, hR, hRP⟩ := hW.exists_le_dist
  refine (eq_or_ne (dist p p') 0).imp_right fun hpp' => ?_
  have hR' : R ≤ dist p p' := (hRP p hp p' hp').resolve_left hpp'
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hvp (R / 4 / 2) (by positivity))
  obtain ⟨S, hS⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hwp (R / 3) (by positivity))
  have hfar (K : ℝ) (hK : K ≤ S) : ∀ᶠ n in atTop, R / 3 ≤ dist (γ (χ n) (τ n + K)) p := by
    refine (Metric.tendsto_nhds.1 (tendsto_at hτ K) (R / 3) (by positivity)).mono fun n h => ?_
    have h₁ := hS K hK
    have h₂ := dist_triangle4 p (γ (χ n) (τ n + K)) (w K) p'
    rw [dist_comm p (γ _ _)] at h₂
    linarith
  have hE : ∀ᶠ n in atTop, ∃ t ≥ T, R / 4 ≤ dist (γ (χ n) (σ n + t)) p :=
    ((hfar S le_rfl).and (hστ.eventually_ge_atTop (T - S))).mono fun n h =>
      ⟨τ n + S - σ n, by linarith [h.2], by rw [add_sub_cancel]; linarith [h.1]⟩
  obtain ⟨φ, hφ, s, -, hle, w₁, -, hlim, p₂, hp₂, hstep, hwp₂⟩ :=
    exists_isStep hW hγ hs hχ hσ hp (by positivity)
      (fun q hq => (hRP q hq p hp).imp_right fun h => by linarith) hT hE.frequently
  have h₁ : Tendsto (fun n => τ (φ n) - (σ (φ n) + s n)) atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    have h₂ := hφ.tendsto_atTop.eventually ((hfar (min S (-K)) (min_le_left _ _)).and
      (hστ.eventually_ge_atTop (T - min S (-K))))
    refine h₂.mono fun n h => not_lt.1 fun h' => ?_
    have h₃ := hle n (τ (φ n) + min S (-K) - σ (φ n))
      ⟨by linarith [h.2], by linarith [min_le_right S (-K)]⟩
    rw [add_sub_cancel] at h₃
    linarith [h.1]
  exact hstep.transGen hp' (ih _ (hW.lt _ _ hstep) (hχ.comp hφ) h₁ hlim
    (comp_tendsto hτ hφ.tendsto_atTop) hp₂ hwp₂ rfl)

/-- Functions that grow slowly along limits stay bounded, for a subsequence. -/
theorem exists_frequently_forall_le {f : ℕ → ℝ → ℝ} {σ : ℕ → ℝ}
    (hw : ∀ w ∈ W, ∀ (χ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono χ →
      TendstoLocallyUniformly (fun n t => γ (χ n) (τ n + t)) w atTop →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B, ∀ l T, ∀ᶠ n in atTop, ∀ s t, -T ≤ s → s ≤ t → t ≤ T →
          f (χ (φ n)) (τ (φ n) + s) ≤ l → f (χ (φ n)) (τ (φ n) + t) ≤ l + B)
    (hP : ∀ p ∈ P, ∃ l₀, ∀ l ≥ l₀, ∃ η > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t →
      (∀ τ ∈ Icc s t, dist (γ n τ) p ≤ η) → f n s ≤ l → f n t ≤ l + 1)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) {τ : ℕ → ℝ} {l : ℝ}
    (hl : ∀ᶠ n in atTop, σ (χ n) ≤ τ n ∧ ∀ t ∈ Icc (σ (χ n)) (τ n), f (χ n) t ≤ l) {v : ℝ → X}
    (hv : v ∈ W) (hlim : TendstoLocallyUniformly (fun n t => γ (χ n) (τ n + t)) v atTop) {p : X}
    (hp : p ∈ P) (hvp : Tendsto v atTop (𝓝 p)) :
    ∃ L', ∃ᶠ n in atTop, ∀ t, σ (χ n) ≤ t → f (χ n) t ≤ L' := by
  induction hN : h p using Nat.strong_induction_on generalizing χ τ l v p with
  | _ N ih =>
  subst hN
  obtain ⟨φ, hφ, B, hB⟩ := hw v hv χ τ hχ hlim
  obtain ⟨l₀, hl₀⟩ := hP p hp
  let l₁ := max (max l (l + B)) l₀
  obtain ⟨η, hη, hηf⟩ := hl₀ l₁ (le_max_right _ _)
  obtain ⟨R, hR, hRP⟩ := hW.exists_le_dist
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hvp (min η (R / 2) / 2)
    (by positivity)).and (eventually_ge_atTop 0))
  have hT₀ : 0 ≤ T := (hT T le_rfl).2
  have hl₁ : l ≤ l₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hl₂ : l + B ≤ l₁ := (le_max_right _ _).trans (le_max_left _ _)
  have key : ∀ᶠ n in atTop, ∀ S, (∀ t ∈ Icc T S, dist (γ (χ (φ n)) (τ (φ n) + t)) p ≤ η) →
      ∀ t ∈ Icc (σ (χ (φ n))) (τ (φ n) + S), f (χ (φ n)) t ≤ l₁ + 1 := by
    filter_upwards [hφ.tendsto_atTop.eventually hl, hB l T,
      (hχ.comp hφ).tendsto_atTop.eventually hηf] with n h₁ h₂ h₃ S hS t ht
    have h₄ (t : ℝ) (h₀ : 0 ≤ t) (h : t ≤ T) : f (χ (φ n)) (τ (φ n) + t) ≤ l₁ :=
      (h₂ 0 t (neg_nonpos.2 hT₀) h₀ h (by rw [add_zero]; exact h₁.2 _ ⟨h₁.1, le_rfl⟩)).trans hl₂
    rcases le_total t (τ (φ n)) with h | h
    · linarith [h₁.2 t ⟨ht.1, h⟩]
    rcases le_total t (τ (φ n) + T) with h' | h'
    · have := h₄ (t - τ (φ n)) (by linarith) (by linarith)
      rw [add_sub_cancel] at this
      linarith
    · refine h₃ _ t h' (fun t' ht' => ?_) (h₄ T hT₀ le_rfl)
      have := hS (t' - τ (φ n)) ⟨by linarith [ht'.1], by linarith [ht'.2, ht.2]⟩
      rwa [add_sub_cancel] at this
  by_cases hE : ∃ᶠ n in atTop, ∃ t ≥ T, min η (R / 2) ≤ dist (γ (χ (φ n)) (τ (φ n) + t)) p
  · obtain ⟨ψ, hψ, s, hs', hle, w₁, hw₁, hlim₁, p₂, hp₂, hstep, hwp₂⟩ :=
      exists_isStep hW hγ hs (hχ.comp hφ) (comp_tendsto hlim hφ.tendsto_atTop) hp (by positivity)
        (fun q hq => (hRP q hq p hp).imp_right fun h => (min_le_right _ _).trans_lt (by linarith))
        (fun t ht => (hT t ht).1) hE
    have hl' : ∀ᶠ n in atTop, σ (χ (φ (ψ n))) ≤ τ (φ (ψ n)) + s n ∧
        ∀ t ∈ Icc (σ (χ (φ (ψ n)))) (τ (φ (ψ n)) + s n), f (χ (φ (ψ n))) t ≤ l₁ + 1 := by
      filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually hl, hψ.tendsto_atTop.eventually key,
        hs'.eventually_ge_atTop 0] with n h₁ h₂ h₃
      exact ⟨h₁.1.trans (le_add_of_nonneg_right h₃),
        h₂ _ fun t ht => (hle n t ht).trans (min_le_left _ _)⟩
    obtain ⟨L', hL'⟩ := ih _ (hW.lt _ _ hstep) ((hχ.comp hφ).comp hψ) hl' hw₁ hlim₁ hp₂ hwp₂ rfl
    exact ⟨L', (hφ.comp hψ).tendsto_atTop.frequently hL'⟩
  · refine ⟨l₁ + 1, hφ.tendsto_atTop.frequently (Eventually.frequently ?_)⟩
    filter_upwards [key, not_frequently.1 hE] with n h₁ h₂ t ht
    refine h₁ (t - τ (φ n)) (fun t' ht' => ?_) t ⟨ht, by rw [add_sub_cancel]⟩
    exact (not_le.1 fun h => h₂ ⟨t', ht'.1, h⟩).le.trans (min_le_left _ _)

/-- **Functions that grow slowly along the limits stay bounded.** -/
theorem exists_forall_le {f : ℕ → ℝ → ℝ} {σ : ℕ → ℝ} {L : ℝ} (hL : ∀ n, f n (σ n) ≤ L)
    (hb : Bornology.IsBounded (range fun n => γ n (σ n)))
    (hw : ∀ w ∈ W, ∀ (χ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono χ →
      TendstoLocallyUniformly (fun n t => γ (χ n) (τ n + t)) w atTop →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B, ∀ l T, ∀ᶠ n in atTop, ∀ s t, -T ≤ s → s ≤ t → t ≤ T →
          f (χ (φ n)) (τ (φ n) + s) ≤ l → f (χ (φ n)) (τ (φ n) + t) ≤ l + B)
    (hp : ∀ p ∈ P, ∃ l₀, ∀ l ≥ l₀, ∃ η > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t →
      (∀ τ ∈ Icc s t, dist (γ n τ) p ≤ η) → f n s ≤ l → f n t ≤ l + 1) :
    ∃ L', ∀ᶠ n in atTop, ∀ t, σ n ≤ t → f n t ≤ L' := by
  by_contra! H
  obtain ⟨χ, hχ, hχf⟩ := extraction_forall_of_frequently fun n : ℕ => H n
  obtain ⟨φ, hφ, v, hv, hlim⟩ := hs χ (σ ∘ χ) hχ (hb.subset
    (range_subset_iff.2 fun n => mem_range_self (χ n)))
  obtain ⟨-, -, p, hp', -, hvp⟩ := hW.exists_runsBetween v hv
  obtain ⟨L', hL'⟩ := exists_frequently_forall_le hW hγ hs hw hp (hχ.comp hφ) (l := L) (σ := σ)
    (.of_forall fun n => ⟨le_rfl, fun t ht => by rw [le_antisymm ht.2 ht.1]; exact hL _⟩)
    hv hlim hp' hvp
  obtain ⟨n, hn, hn'⟩ := (hL'.and_eventually (eventually_ge_atTop ⌈L'⌉₊)).exists
  obtain ⟨t, ht, ht'⟩ := hχf (φ n)
  exact ht'.not_ge ((hn t ht).trans ((Nat.ceil_le.1 hn').trans (Nat.cast_le.2 (hφ.id_le n))))

variable {p₀ : X} (h₀ : p₀ ∈ P) {B : Set X} (hB : B ⊆ P) {c c' : ℕ → X}
  (hc : ∀ n, RunsBetween (γ n) (c n) (c' n)) (hc₀ : Tendsto c atTop (𝓝 p₀))
  (hc₁ : ∀ ε > 0, ∀ᶠ n in atTop, ∃ p ∈ B, dist (c' n) p ≤ ε)

include hc hB hc₁ in
/-- A limit comes before one of the possible ends of the lines. -/
theorem exists_dist_eq_zero_or_transGen_end {χ : ℕ → ℕ} (hχ : StrictMono χ) {τ : ℕ → ℝ}
    {w : ℝ → X} (hτ : TendstoLocallyUniformly (fun n t => γ (χ n) (τ n + t)) w atTop) {p : X}
    (hp : p ∈ P) (hwp : Tendsto w atTop (𝓝 p)) :
    ∃ q ∈ B, dist p q = 0 ∨ TransGen (IsStep P W) p q := by
  induction hN : h p using Nat.strong_induction_on generalizing χ τ w p with
  | _ N ih =>
  subst hN
  obtain ⟨R, hR, hRP⟩ := hW.exists_le_dist
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hwp (R / 2 / 2) (by positivity))
  by_cases hE : ∃ᶠ n in atTop, ∃ t ≥ T, R / 2 ≤ dist (γ (χ n) (τ n + t)) p
  · obtain ⟨φ, hφ, s, -, -, w₁, -, hlim, p₂, hp₂, hstep, hwp₂⟩ :=
      exists_isStep hW hγ hs hχ hτ hp (by positivity)
        (fun q hq => (hRP q hq p hp).imp_right fun h => by linarith) hT hE
    obtain ⟨q, hq, h⟩ := ih _ (hW.lt _ _ hstep) (hχ.comp hφ) hlim hp₂ hwp₂ rfl
    exact ⟨q, hq, .inr (hstep.transGen (hB hq) h)⟩
  · obtain ⟨n, hn, q, hq, hnq⟩ := ((not_frequently.1 hE).and
      (hχ.tendsto_atTop.eventually (hc₁ (R / 4) (by positivity)))).exists
    refine ⟨q, hq, .inl ((hRP p hp q (hB hq)).resolve_right fun h' => ?_)⟩
    have h₁ : dist (c' (χ n)) p ≤ R / 2 := by
      refine le_of_tendsto ((hc (χ n)).2.dist tendsto_const_nhds)
        ((eventually_ge_atTop (τ n + T)).mono fun t ht => ?_)
      by_contra! h
      exact hn ⟨t - τ n, by linarith, by rw [add_sub_cancel]; exact h.le⟩
    linarith [dist_triangle_left p q (c' (χ n))]

include hc hc₀

/-- **Lines with convergent starts stay bounded.** -/
theorem exists_forall_dist_le : ∃ L, ∀ᶠ n in atTop, ∀ t, dist (γ n t) p₀ ≤ L := by
  have hσ (n : ℕ) : ∃ a, ∀ t ≤ a, dist (γ n t) (c n) < 1 :=
    eventually_atBot.1 (Metric.tendsto_nhds.1 (hc n).1 1 one_pos)
  choose σ hσ using hσ
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto c hc₀).subset_closedBall p₀
  have hσC (n : ℕ) (t : ℝ) (ht : t ≤ σ n) : dist (γ n t) p₀ ≤ 1 + C :=
    (dist_triangle _ (c n) _).trans (add_le_add (hσ n t ht).le (hC (mem_range_self n)))
  obtain ⟨L, hL⟩ : ∃ L, ∀ᶠ n in atTop, ∀ t, σ n ≤ t → dist (γ n t) p₀ ≤ L := by
    refine exists_forall_le hW hγ hs (L := 1 + C) (fun n => hσC n _ le_rfl)
      (Metric.isBounded_closedBall.subset (range_subset_iff.2 fun n => hσC n _ le_rfl))
      (fun w hw χ τ _ hlim => ?_) fun p _ => ⟨dist p p₀, fun l hl => ⟨1, one_pos,
        .of_forall fun n s t hst h _ => ?_⟩⟩
    · obtain ⟨_, _, _, _, hpp⟩ := hW.exists_runsBetween w hw
      obtain ⟨D, hD⟩ := hpp.exists_dist_le (hW.continuous w hw) p₀
      refine ⟨id, strictMono_id, 1 + D, fun l T => (eventually_dist_lt hlim (-T) T one_pos).mono
        fun n h s t hs hst ht hl => ?_⟩
      have h₁ := h t ⟨hs.trans hst, ht⟩
      have h₂ := dist_triangle_left (γ (χ n) (τ n + t)) p₀ (w t)
      have h₃ : 0 ≤ l := dist_nonneg.trans hl
      exact h₂.trans (by linarith [hD t])
    · exact (dist_triangle _ p _).trans (by linarith [h t ⟨hst, le_rfl⟩])
  exact ⟨max L (1 + C), hL.mono fun n h t => (le_total (σ n) t).elim
    (fun h' => (h t h').trans (le_max_left _ _)) fun h' => (hσC n t h').trans (le_max_right _ _)⟩

include h₀

/-- A limit comes after the common start of the lines. -/
theorem dist_eq_zero_or_transGen_start {χ : ℕ → ℕ} (hχ : StrictMono χ) {τ : ℕ → ℝ} {w : ℝ → X}
    (hτ : TendstoLocallyUniformly (fun n t => γ (χ n) (τ n + t)) w atTop) {p : X} (hp : p ∈ P)
    (hwp : Tendsto w atBot (𝓝 p)) : dist p₀ p = 0 ∨ TransGen (IsStep P W) p₀ p := by
  have ha (n : ℕ) : ∃ a, ∀ t ≤ a, dist (γ n t) (c n) < 1 / (n + 1 : ℝ) :=
    eventually_atBot.1 (Metric.tendsto_nhds.1 (hc n).1 _ (by positivity))
  choose a ha using ha
  let σ (n : ℕ) : ℝ := min (a (χ n)) (τ n) - n
  have hσ (n : ℕ) (t : ℝ) (ht : t ≤ n) :
      dist (γ (χ n) (σ n + t)) (c (χ n)) < 1 / ((χ n : ℕ) + 1 : ℝ) :=
    ha _ _ (by linarith [min_le_left (a (χ n)) (τ n)])
  have hσ' (t : ℝ) : Tendsto (fun n => γ (χ n) (σ n + t)) atTop (𝓝 p₀) := by
    refine (tendsto_iff_of_dist ?_).2 (hc₀.comp hχ.tendsto_atTop)
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ.tendsto_atTop)
    exact (eventually_ge_atTop ⌈t⌉₊).mono fun n h => (hσ n t (Nat.ceil_le.1 h)).le
  obtain ⟨φ, hφ, v, hv, hlim⟩ := hs χ σ hχ
    (by simpa using Metric.isBounded_range_of_tendsto _ (hσ' 0))
  have hv' (t : ℝ) : dist (v t) p₀ = 0 :=
    tendsto_nhds_unique ((tendsto_at hlim t).dist ((hσ' t).comp hφ.tendsto_atTop)) (by simp)
  refine dist_eq_zero_or_transGen hW hγ hs hp hwp (hχ.comp hφ) (τ := τ ∘ φ) ?_ hlim
    (comp_tendsto hτ hφ.tendsto_atTop) h₀ (Metric.tendsto_nhds.2 fun ε hε => .of_forall fun t => ?_)
  · refine tendsto_atTop_mono (fun n => ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop)
    change ((φ n : ℕ) : ℝ) ≤ τ (φ n) - (min (a (χ (φ n))) (τ (φ n)) - (φ n : ℕ))
    linarith [min_le_right (a (χ (φ n))) (τ (φ n))]
  · rwa [hv']

variable {w : ℝ → X} (hγw : TendstoLocallyUniformly γ w atTop)
include hB hc₁ hγw

/-- **Limits lie between the ends of the lines.** -/
theorem exists_dist_eq_zero_or_transGen {p p' : X} (hp : p ∈ P) (hp' : p' ∈ P)
    (hwp : RunsBetween w p p') : (dist p₀ p = 0 ∨ TransGen (IsStep P W) p₀ p) ∧
      ∃ p₁ ∈ B, dist p' p₁ = 0 ∨ TransGen (IsStep P W) p' p₁ := by
  have h₁ : TendstoLocallyUniformly (fun n t => γ (id n) (0 + t)) w atTop := by simpa using hγw
  exact ⟨dist_eq_zero_or_transGen_start hW hγ hs h₀ hc hc₀ strictMono_id h₁ hp hwp.1,
    exists_dist_eq_zero_or_transGen_end hW hγ hs hB hc hc₁ strictMono_id h₁ hp' hwp.2⟩

/-- **Limits between the ends of the lines are uniform**, if no steps lead from one of the possible
ends to another one. -/
theorem tendstoUniformly_of_runsBetween (hBB : ∀ p ∈ B, ∀ p' ∈ B, ¬ TransGen (IsStep P W) p p')
    {p₁ : X} (hp₁ : p₁ ∈ B) (hwp : RunsBetween w p₀ p₁) : TendstoUniformly γ w atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  by_contra! H
  have hnot (w' : ℝ → X) (χ : ℕ → ℕ) (τ : ℕ → ℝ) (q : X)
      (hlim : TendstoLocallyUniformly (fun n t => γ (χ n) (τ n + t)) w' atTop)
      (hτ : ∀ n, ε ≤ dist (w (τ n)) (γ (χ n) (τ n))) (hq : Tendsto (fun n => w (τ n)) atTop (𝓝 q)) :
      dist (w' 0) q ≠ 0 := fun h => by
    have h₁ := ge_of_tendsto (hq.dist (tendsto_at hlim 0)) (.of_forall fun n => by
      simpa only [add_zero] using hτ n)
    rw [dist_comm, h] at h₁
    exact h₁.not_gt hε
  obtain ⟨L, hL⟩ := exists_forall_dist_le hW hγ hs hc hc₀
  obtain ⟨χ, hχ, hχ'⟩ := extraction_of_frequently_atTop (H.and_eventually hL)
  choose τ hτ using fun n => (hχ' n).1
  have htop : Tendsto (fun n => |τ n|) atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    refine (hχ.tendsto_atTop.eventually (eventually_dist_lt hγw (-K) K hε)).mono fun n h => ?_
    by_contra! h'
    exact (h (τ n) (abs_le.1 h'.le)).not_ge (hτ n)
  have hsub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w' ∈ W,
      TendstoLocallyUniformly (fun n t => γ (χ (ψ (φ n))) (τ (ψ (φ n)) + t)) w' atTop :=
    hs (χ ∘ ψ) (τ ∘ ψ) (hχ.comp hψ) (Metric.isBounded_closedBall.subset
      (range_subset_iff.2 fun n => (hχ' (ψ n)).2 _))
  have hγ₀ {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
      TendstoLocallyUniformly (fun n t => γ (χ (ψ n)) (0 + t)) w atTop := by
    simpa using comp_tendsto hγw (hχ.comp hψ).tendsto_atTop
  by_cases hpos : ∃ᶠ n in atTop, 0 ≤ τ n
  · obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop hpos
    obtain ⟨φ, hφ, w', hw', hlim⟩ := hsub ψ hψ
    have hτ' : Tendsto (fun n => τ (ψ (φ n))) atTop atTop :=
      (htop.comp (hψ.comp hφ).tendsto_atTop).congr fun n => abs_of_nonneg (hψ' (φ n))
    obtain ⟨p, hp, p', hp', h⟩ := hW.exists_runsBetween w' hw'
    obtain ⟨q, hq, h₂⟩ := exists_dist_eq_zero_or_transGen_end hW hγ hs hB hc hc₁
      (hχ.comp (hψ.comp hφ)) hlim hp' h.2
    have h₁ := dist_eq_zero_or_transGen hW hγ hs hp h.1 (hχ.comp (hψ.comp hφ))
      (σ := fun _ => 0) (by simpa using hτ') (hγ₀ (hψ.comp hφ)) hlim (hB hp₁) hwp.2
    refine (transGen_of_runsBetween hw' h hp hp' (hB hp₁) (hB hq) h₁ h₂).elim (fun h => ?_)
      (hBB p₁ hp₁ q hq)
    exact hnot w' _ _ p₁ hlim (fun n => hτ _) (hwp.2.comp hτ') (h 0)
  · obtain ⟨φ, hφ, w', hw', hlim⟩ := hsub id strictMono_id
    have hτ' : Tendsto (fun n => τ (φ n)) atTop atBot := by
      refine tendsto_neg_atTop_iff.1 ((htop.comp hφ.tendsto_atTop).congr' ?_)
      exact (hφ.tendsto_atTop.eventually (not_frequently.1 hpos)).mono fun n h =>
        abs_of_neg (not_le.1 h)
    obtain ⟨p, hp, p', hp', h⟩ := hW.exists_runsBetween w' hw'
    have h₁ := dist_eq_zero_or_transGen_start hW hγ hs h₀ hc hc₀ (hχ.comp hφ) hlim hp h.1
    have h₂ := dist_eq_zero_or_transGen hW hγ hs h₀ hwp.1 (hχ.comp hφ)
      (τ := fun _ => 0) (by simpa using tendsto_neg_atTop_iff.2 hτ') hlim (hγ₀ hφ) hp' h.2
    refine (transGen_of_runsBetween hw' h hp hp' h₀ h₀ h₁ h₂).elim (fun h => ?_) fun h => ?_
    · exact hnot w' _ _ p₀ hlim (fun n => hτ _) (hwp.1.comp hτ') (h 0)
    · exact (hW.lt_of_transGen h).false

omit hB hc₁ in
/-- **Limits of lines with room for one step** are uniform, if they move. -/
theorem runsBetween_of_le_add_one {d : X → ℤ} (hd : ∀ p p', IsStep P W p p' → d p < d p') {p₁ : X}
    (h₁ : p₁ ∈ P) (hc₁ : Tendsto c' atTop (𝓝 p₁)) (hp₁ : d p₁ ≤ d p₀ + 1) (hw : w ∈ W)
    (hwP : ∃ t, ∀ p ∈ P, dist (w t) p ≠ 0) :
    RunsBetween w p₀ p₁ ∧ TendstoUniformly γ w atTop := by
  have hB : {p₁} ⊆ P := singleton_subset_iff.2 h₁
  have hB₁ (ε : ℝ) (hε : ε > 0) : ∀ᶠ n in atTop, ∃ p ∈ ({p₁} : Set X), dist (c' n) p ≤ ε :=
    ((Metric.tendsto_nhds.1 hc₁) ε hε).mono fun n hn => ⟨p₁, rfl, hn.le⟩
  have hd' {p p' : X} (h : TransGen (IsStep P W) p p') : d p < d p' := by
    induction h with
    | single h => exact hd _ _ h
    | tail _ h ih => exact ih.trans (hd _ _ h)
  obtain ⟨p, hp, p', hp', hr⟩ := hW.exists_runsBetween w hw
  obtain ⟨t, ht⟩ := hwP
  have hstep : IsStep P W p p' := ⟨hp, hp', w, hw, hr, t, ht p hp⟩
  obtain ⟨h2, _, rfl, h3⟩ :=
    exists_dist_eq_zero_or_transGen hW hγ hs h₀ hB hc hc₀ hB₁ hγw hp hp' hr
  have h4 : dist p p₀ = 0 := by
    rw [dist_comm]
    refine h2.resolve_right fun h2 => ?_
    have h5 := hd' h2
    have h6 := hd' (hstep.transGen h₁ h3)
    omega
  have h5 : dist p' _ = 0 := h3.resolve_right fun h3 => by
    have h5 := hd _ _ (hstep.congr_left h₀ h4)
    have h6 := hd' h3
    omega
  have h6 := (⟨tendsto_of_dist_eq_zero hr.1 h4, tendsto_of_dist_eq_zero hr.2 h5⟩ :
    RunsBetween w p₀ _)
  refine ⟨h6, tendstoUniformly_of_runsBetween hW hγ hs h₀ hB hc hc₀ hB₁ hγw ?_ rfl h6⟩
  rintro _ rfl _ rfl h
  exact (hd' h).false

end BrokenLines
