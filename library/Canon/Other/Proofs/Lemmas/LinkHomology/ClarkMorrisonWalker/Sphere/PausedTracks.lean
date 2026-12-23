import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepPlan
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Tracks

/-!
# Tracks of sweeps that pause

A bend run at times that pause at the ends of given stretches and rest near the ends has a track
whose slices are its stages and whose morphism is that of the swing by the same angle.

## Main definitions

* `Link.FarArc.pauseTime`.

## Main results

* `Link.FarArc.IsBend.exists_track`.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon

namespace Link.FarArc

/-- The `j`-th of the times that cut the unit interval into `n` stretches and `n + 1` pauses. -/
def pauseTime (n j : ℕ) : ℝ :=
  j / (2 * n + 1)

theorem pauseTime_zero (n : ℕ) : pauseTime n 0 = 0 := by simp [pauseTime]

theorem pauseTime_last (n : ℕ) : pauseTime n (2 * n + 1) = 1 := by
  rw [pauseTime]
  push_cast
  exact div_self (by positivity)

theorem pauseTime_lt {n i j : ℕ} (h : i < j) : pauseTime n i < pauseTime n j :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

theorem pauseTime_mem {n j : ℕ} (h : j ≤ 2 * n + 1) : pauseTime n j ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold pauseTime; positivity, (div_le_one (by positivity)).2 (by exact_mod_cast h)⟩

/-- Times that run through given marks and pause at each. -/
def pausedTime (n : ℕ) (c : ℕ → ℝ) (τ : ℝ) : ℝ :=
  c 0 + ∑ i ∈ Finset.range n, (c (i + 1) - c i) * smoothTransition ((2 * n + 1) * τ - (2 * i + 1))

theorem contDiff_pausedTime (n : ℕ) (c : ℕ → ℝ) : ContDiff ℝ ∞ (pausedTime n c) :=
  contDiff_const.add (ContDiff.sum fun _ _ => contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- In the time after the `k`-th pause the marks below are passed and those above not begun. -/
theorem pausedTime_eq {n k : ℕ} (c : ℕ → ℝ) (hk : k ≤ n) {τ : ℝ}
    (h₁ : (2 * k : ℝ) ≤ (2 * n + 1) * τ ∨ k = 0) (h₂ : (2 * n + 1) * τ ≤ 2 * k + 1 ∨ k = n) :
    pausedTime n c τ = c k := by
  have hone : ∀ i < k, smoothTransition ((2 * n + 1) * τ - (2 * i + 1)) = 1 := fun i hi => by
    have : ((i : ℝ) + 1) ≤ k := by exact_mod_cast hi
    rcases h₁ with h | rfl
    · exact smoothTransition.one_of_one_le (by linarith)
    · exact absurd hi (Nat.not_lt_zero i)
  have hzero : ∀ i, k ≤ i → i < n → smoothTransition ((2 * n + 1) * τ - (2 * i + 1)) = 0 :=
    fun i hi hin => by
      have : (k : ℝ) ≤ i := by exact_mod_cast hi
      rcases h₂ with h | rfl
      · exact smoothTransition.zero_of_nonpos (by linarith)
      · exact absurd hin (not_lt.2 hi)
  rw [pausedTime, ← Finset.sum_subset (Finset.range_mono hk) fun i hi hik => by
    rw [hzero i (not_lt.1 fun h => hik (Finset.mem_range.2 h)) (Finset.mem_range.1 hi), mul_zero],
    Finset.sum_congr rfl fun i hi => by rw [hone i (Finset.mem_range.1 hi), mul_one],
    Finset.sum_range_sub]
  ring

/-- In the `k`-th pause the time rests at the `k`-th mark. -/
theorem pausedTime_pause {n k : ℕ} (c : ℕ → ℝ) (hk : k ≤ n) {τ : ℝ}
    (hτ : τ ∈ Icc (pauseTime n (2 * k)) (pauseTime n (2 * k + 1))) : pausedTime n c τ = c k := by
  obtain ⟨h₁, h₂⟩ := hτ
  rw [pauseTime, div_le_iff₀ (by positivity)] at h₁
  rw [pauseTime, le_div_iff₀ (by positivity)] at h₂
  push_cast at h₁ h₂
  exact pausedTime_eq c hk (.inl (by linarith)) (.inl (by linarith))

/-- In the `k`-th stretch the time runs between its marks. -/
theorem pausedTime_stretch {n k : ℕ} (c : ℕ → ℝ) (hk : k < n) (hc : c k ≤ c (k + 1)) {τ : ℝ}
    (hτ : τ ∈ Icc (pauseTime n (2 * k + 1)) (pauseTime n (2 * k + 2))) :
    pausedTime n c τ ∈ Icc (c k) (c (k + 1)) := by
  obtain ⟨h₁, h₂⟩ := hτ
  rw [pauseTime, div_le_iff₀ (by positivity)] at h₁
  rw [pauseTime, le_div_iff₀ (by positivity)] at h₂
  push_cast at h₁ h₂
  have h : pausedTime n c τ =
      c k + (c (k + 1) - c k) * smoothTransition ((2 * n + 1) * τ - (2 * k + 1)) := by
    rw [pausedTime, ← Finset.sum_subset (Finset.range_mono hk) fun i hi hik => by
      have : (k : ℝ) + 1 ≤ i := by
        exact_mod_cast (not_lt.1 fun h => hik (Finset.mem_range.2 h) : k + 1 ≤ i)
      rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero],
      Finset.sum_range_succ, Finset.sum_congr rfl fun i hi => by
        have : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hi
        rw [smoothTransition.one_of_one_le (by linarith), mul_one],
      Finset.sum_range_sub]
    ring
  rw [h]
  set s := smoothTransition ((2 * n + 1) * τ - (2 * k + 1))
  have hs₀ : 0 ≤ s := smoothTransition.nonneg _
  have hs₁ : s ≤ 1 := smoothTransition.le_one _
  constructor <;> nlinarith

variable {L : Link} {F : L.FarArc}

/-- The track of a bend run at paused times, with the morphism of the swing of the same angle. -/
theorem IsBend.exists_track {β α : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} (h : F.IsBend β θ d)
    (hc : Real.cos β = Real.cos α) (hs : Real.sin β = Real.sin α) {n : ℕ} {c : ℕ → ℝ}
    (hc₀ : c 0 = 0) (hcn : c n = 1) :
    ∃ S : CollaredCobordism L (F.swung α),
      S.toHom = SphereIsotopy.trackHom (F.swing β α hc hs) (F.avoidsPole_swing _ _ _ _) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, S.toLinkCobordism.IsSliceAt τ (h.stage (pausedTime n c τ)) := by
  have h0 : ∀ τ, τ ≤ 0 → pausedTime n c τ ≤ 0 := fun τ hτ => by
    rw [pausedTime_eq c (Nat.zero_le n) (.inr rfl)
      (.inl (by push_cast; nlinarith [n.cast_nonneg (α := ℝ)])), hc₀]
  have h1 : ∀ τ, 1 ≤ τ → 1 ≤ pausedTime n c τ := fun τ hτ => by
    rw [pausedTime_eq c le_rfl (.inl (by nlinarith [n.cast_nonneg (α := ℝ)])) (.inr rfl), hcn]
  set f := h.isotopy hc hs
  set g := f.retime (pausedTime n c) (contDiff_pausedTime n c) h0 h1
  have hf : f.AvoidsPole := h.avoidsPole hc hs
  have hg : g.AvoidsPole := fun i τ t => hf i _ t
  have hrest : g.RestsNearEnds := by
    refine ⟨1 / (2 * n + 1), by positivity, fun i => ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩⟩
    · show f.curve i (pausedTime n c τ) = _
      rw [le_div_iff₀ (by positivity)] at hτ
      rw [pausedTime_eq c (Nat.zero_le n) (.inr rfl) (.inl (by push_cast; linarith)), hc₀,
        f.start_eq i 0 le_rfl]
    · show f.curve i (pausedTime n c τ) = f.curve i (pausedTime n c 1)
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at hτ
      rw [pausedTime_eq c le_rfl (.inl (by nlinarith)) (.inr rfl),
        pausedTime_eq c le_rfl (.inl (by nlinarith [n.cast_nonneg (α := ℝ)])) (.inr rfl)]
  obtain ⟨S, hS⟩ := SphereIsotopy.exists_isTrackOf hg hrest
  refine ⟨S, SphereIsotopy.toHom_eq_trackHom hS hrest (F.avoidsPole_swing _ _ _ _)
    (SphereIsotopy.IsIsotopicIn.trans (SphereIsotopy.isIsotopicIn_retime_self
      (fun i τ t => hf i τ t) _ h0 h1).symm (h.isIsotopicOff hc hs)), fun τ hτ => ?_⟩
  obtain ⟨K, e, hK, hcurve⟩ := hS τ hτ
  exact hK.of_reparam e (fun _ => .id) fun i t =>
    toSphereThree_injective (Subtype.ext (hcurve i t))

end Link.FarArc

end Canon

end
