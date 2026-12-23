/-
Merging curves along chains: the curve of a chain of curves joined end to end.
-/
import Canon.Lemmas.RibbonGraph.Chains
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Merging curves along chains

Curves `γ p : ℝ → E`, for `p : P`, are joined end to end along a matching of their ends. If
matched ends fit together smoothly, the curves of each chain merge into one smooth curve,
parametrised by `[0, 1]`: the chain with `L` curves runs through its `j`-th curve on
`[j / L, (j + 1) / L]`.
-/

open Set Filter
open scoped Topology ContDiff

namespace RibbonGraphB

open Chain

variable {P : Type*} {E : Type*}

/-- The curve `γ x.1` traversed from its end `x.2`: forwards from the end `false`, which is the
parameter `0`, and backwards from the end `true`, which is the parameter `1`. -/
def trav (γ : P → ℝ → E) (x : P × Bool) (u : ℝ) : E :=
  γ x.1 (if x.2 then 1 - u else u)

theorem trav_turn (γ : P → ℝ → E) (x : P × Bool) (u : ℝ) :
    trav γ (turn x) u = trav γ x (1 - u) := by
  rcases x with ⟨p, e⟩
  cases e <;> simp [trav, turn]

namespace Matching

variable [Finite P] (M : Matching P)

/-- The index of the curve of a chain that is run through at the time `s`, where `m` is the
integer part of `L * s`. A path stays on its first curve before the time `0` and on its last
curve after the time `1`; a cycle goes round. -/
noncomputable def ind (R : M.Chain) (m : ℤ) : ℕ :=
  open Classical in
  if M.IsPath R then min m.toNat (M.len R - 1) else (m % (M.len R : ℤ)).toNat

/-- The time at which the curve with index `M.ind R m` starts, in units of `1 / L`. -/
noncomputable def off (R : M.Chain) (m : ℤ) : ℝ :=
  open Classical in
  if M.IsPath R then (M.ind R m : ℝ) else (m : ℝ)

/-- The curve of a chain: the curves of the chain one after the other, the `j`-th one on
`[j / L, (j + 1) / L]`. -/
noncomputable def merged (γ : P → ℝ → E) (R : M.Chain) (s : ℝ) : E :=
  trav γ (M.piece R (M.ind R ⌊(M.len R : ℝ) * s⌋))
    ((M.len R : ℝ) * s - M.off R ⌊(M.len R : ℝ) * s⌋)

theorem ind_of_lt (R : M.Chain) {j : ℕ} (hj : j < M.len R) : M.ind R (j : ℤ) = j := by
  unfold ind
  split_ifs with h
  · simp only [Int.toNat_natCast]
    exact min_eq_left (by omega)
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp

theorem off_of_lt (R : M.Chain) {j : ℕ} (hj : j < M.len R) : M.off R (j : ℤ) = j := by
  unfold off
  split_ifs with h
  · rw [M.ind_of_lt R hj]
  · simp

/-- Matched ends fit together: near a matched end, the curve that is left and the curve that is
entered are pieces of one curve. -/
def Fits (γ : P → ℝ → E) : Prop :=
  ∀ x, M.mate (turn x) ≠ turn x →
    ∀ᶠ t in 𝓝 (0 : ℝ), trav γ x (1 + t) = trav γ (M.mate (turn x)) t

variable {M}

/-- Across the time `m / L` the curve of a chain is continued by the next curve of the chain. -/
theorem Fits.transition {γ : P → ℝ → E} (hγ : M.Fits γ) (R : M.Chain) (m : ℤ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), trav γ (M.piece R (M.ind R (m - 1))) (m + t - M.off R (m - 1)) =
      trav γ (M.piece R (M.ind R m)) (m + t - M.off R m) := by
  have hL := M.len_pos R
  by_cases h : M.IsPath R
  · simp only [Matching.off, if_pos h]
    simp only [Matching.ind, if_pos h]
    rcases le_or_gt m 0 with hm | hm
    · have h1 : (m - 1).toNat = 0 := by omega
      have h2 : m.toNat = 0 := by omega
      rw [h1, h2]
      exact Eventually.of_forall fun t => rfl
    rcases lt_or_ge m (M.len R) with hm' | hm'
    · have h1 : min (m - 1).toNat (M.len R - 1) = m.toNat - 1 := by omega
      have h2 : min m.toNat (M.len R - 1) = m.toNat - 1 + 1 := by omega
      rw [h1, h2, M.piece_succ]
      have hfit := hγ (M.piece R (m.toNat - 1))
        (M.mate_turn_piece_ne (Or.inl (by omega)))
      filter_upwards [hfit] with t ht
      have e1 : (m : ℝ) + t - ((m.toNat - 1 : ℕ) : ℝ) = 1 + t := by
        have : ((m.toNat - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have h3 : ((m.toNat - 1 : ℕ) : ℤ) = m - 1 := by omega
          exact_mod_cast congrArg (Int.cast (R := ℝ)) h3
        rw [this]; ring
      have e2 : (m : ℝ) + t - ((m.toNat - 1 + 1 : ℕ) : ℝ) = t := by
        have : ((m.toNat - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
          have h3 : ((m.toNat - 1 + 1 : ℕ) : ℤ) = m := by omega
          exact_mod_cast congrArg (Int.cast (R := ℝ)) h3
        rw [this]; ring
      rw [e1, e2, ht]
    · have h1 : min (m - 1).toNat (M.len R - 1) = M.len R - 1 := by omega
      have h2 : min m.toNat (M.len R - 1) = M.len R - 1 := by omega
      rw [h1, h2]
      exact Eventually.of_forall fun t => rfl
  · simp only [Matching.off, if_neg h]
    simp only [Matching.ind, if_neg h]
    have hLz : (0 : ℤ) < (M.len R : ℤ) := by omega
    have ha0 : (0 : ℤ) ≤ (m - 1) % (M.len R : ℤ) := Int.emod_nonneg _ (by omega)
    have ha1 : (m - 1) % (M.len R : ℤ) < (M.len R : ℤ) := Int.emod_lt_of_pos _ hLz
    have hpiece : M.piece R (m % (M.len R : ℤ)).toNat =
        M.mate (turn (M.piece R ((m - 1) % (M.len R : ℤ)).toNat)) := by
      rw [← M.piece_succ]
      have hm : m % (M.len R : ℤ) = ((m - 1) % (M.len R : ℤ) + 1) % (M.len R : ℤ) := by
        rw [Int.emod_add_emod]; simp
      by_cases hlt : (m - 1) % (M.len R : ℤ) + 1 < (M.len R : ℤ)
      · rw [hm, Int.emod_eq_of_lt (by omega) hlt]
        congr 1
        omega
      · have heq : (m - 1) % (M.len R : ℤ) + 1 = (M.len R : ℤ) := by omega
        rw [hm, heq, Int.emod_self]
        have h3 : ((m - 1) % (M.len R : ℤ)).toNat + 1 = 0 + M.len R := by omega
        rw [h3, M.piece_add_len h]
        rfl
    have hfit := hγ (M.piece R ((m - 1) % (M.len R : ℤ)).toNat)
      (M.mate_turn_piece_ne (Or.inr h))
    filter_upwards [hfit] with t ht
    have e1 : (m : ℝ) + t - ((m - 1 : ℤ) : ℝ) = 1 + t := by push_cast; ring
    have e2 : (m : ℝ) + t - (m : ℝ) = t := by ring
    rw [e1, e2, hpiece, ht]

/-- Near every time the curve of a chain is one of its curves, run through at the speed `L`. -/
theorem Fits.merged_eventually_eq {γ : P → ℝ → E} (hγ : M.Fits γ) (R : M.Chain) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, M.merged γ R s =
      trav γ (M.piece R (M.ind R ⌊(M.len R : ℝ) * s₀⌋))
        ((M.len R : ℝ) * s - M.off R ⌊(M.len R : ℝ) * s₀⌋) := by
  have hL := M.len_pos R
  set L : ℝ := (M.len R : ℝ) with hLdef
  set m : ℤ := ⌊L * s₀⌋ with hm
  have hcont : Continuous fun s : ℝ => L * s := continuous_const.mul continuous_id
  have hlo : ∀ᶠ s in 𝓝 s₀, (m : ℝ) - 1 < L * s := by
    have : (m : ℝ) - 1 < L * s₀ := by
      have := Int.floor_le (L * s₀)
      linarith
    exact hcont.continuousAt.eventually (lt_mem_nhds this)
  have hhi : ∀ᶠ s in 𝓝 s₀, L * s < (m : ℝ) + 1 := by
    have : L * s₀ < (m : ℝ) + 1 := Int.lt_floor_add_one (L * s₀)
    exact hcont.continuousAt.eventually (gt_mem_nhds this)
  have htrans : ∀ᶠ s in 𝓝 s₀, L * s < m →
      trav γ (M.piece R (M.ind R (m - 1))) (L * s - M.off R (m - 1)) =
      trav γ (M.piece R (M.ind R m)) (L * s - M.off R m) := by
    by_cases hs₀ : L * s₀ = m
    · have ht : Tendsto (fun s : ℝ => L * s - m) (𝓝 s₀) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => L * s - m) (𝓝 s₀) (𝓝 (L * s₀ - m)) :=
          (hcont.sub continuous_const).continuousAt
        rwa [hs₀, sub_self] at h1
      filter_upwards [ht.eventually (hγ.transition R m)] with s hs _
      have e : (m : ℝ) + (L * s - m) = L * s := by ring
      rw [e] at hs
      exact hs
    · have : (m : ℝ) < L * s₀ := lt_of_le_of_ne (Int.floor_le _) (Ne.symm hs₀)
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds this)] with s hs hs'
      exact absurd hs' (not_lt.2 hs.le)
  filter_upwards [hlo, hhi, htrans] with s h1 h2 h3
  unfold Matching.merged
  rcases lt_or_ge (L * s) m with hlt | hge
  · have hfl : ⌊L * s⌋ = m - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl]
    exact h3 hlt
  · have hfl : ⌊L * s⌋ = m := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [hfl]

/-- On `[j / L, (j + 1) / L]` the curve of a chain is its `j`-th curve. -/
theorem Fits.merged_apply {γ : P → ℝ → E} (hγ : M.Fits γ) (R : M.Chain) {j : ℕ}
    (hj : j < M.len R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    M.merged γ R ((j + u) / (M.len R : ℝ)) = trav γ (M.piece R j) u := by
  have hL := M.len_pos R
  have hLr : (0 : ℝ) < (M.len R : ℝ) := by exact_mod_cast hL
  have hmul : (M.len R : ℝ) * ((j + u) / (M.len R : ℝ)) = j + u := by
    field_simp
  unfold Matching.merged
  rw [hmul]
  rcases lt_or_eq_of_le hu.2 with hu1 | hu1
  · have hfl : ⌊(j : ℝ) + u⌋ = (j : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hu.1]
    rw [hfl, M.ind_of_lt R hj, M.off_of_lt R hj]
    congr 1
    ring
  · have hfl : ⌊(j : ℝ) + u⌋ = (j : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hu.1]
    rw [hfl, hu1]
    have h1 := (hγ.transition R ((j : ℤ) + 1)).self_of_nhds
    have e0 : ((j : ℤ) + 1 - 1) = (j : ℤ) := by ring
    rw [e0, M.ind_of_lt R hj, M.off_of_lt R hj] at h1
    have e1 : (((j : ℤ) + 1 : ℤ) : ℝ) + 0 - (j : ℝ) = 1 := by push_cast; ring
    have e2 : (((j : ℤ) + 1 : ℤ) : ℝ) + 0 = (j : ℝ) + 1 := by push_cast; ring
    rw [e1, e2] at h1
    rw [← h1]

/-- Near a time of `[j / L, (j + 1) / L]` the curve of a chain is its `j`-th curve, run through
at the speed `L`. -/
theorem Fits.merged_eventually_eq_piece {γ : P → ℝ → E} (hγ : M.Fits γ) (R : M.Chain) {j : ℕ}
    (hj : j < M.len R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 ((j + u) / (M.len R : ℝ)), M.merged γ R s =
      trav γ (M.piece R j) ((M.len R : ℝ) * s - j) := by
  have hL := M.len_pos R
  have hLr : (0 : ℝ) < (M.len R : ℝ) := by exact_mod_cast hL
  have hmul : (M.len R : ℝ) * ((j + u) / (M.len R : ℝ)) = j + u := by
    field_simp
  have h0 := hγ.merged_eventually_eq R ((j + u) / (M.len R : ℝ))
  rw [hmul] at h0
  rcases lt_or_eq_of_le hu.2 with hu1 | hu1
  · have hfl : ⌊(j : ℝ) + u⌋ = (j : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hu.1]
    rw [hfl, M.ind_of_lt R hj, M.off_of_lt R hj] at h0
    exact h0
  · have hfl : ⌊(j : ℝ) + u⌋ = (j : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hu.1]
    rw [hfl] at h0
    have hcont : Continuous fun s : ℝ => (M.len R : ℝ) * s - ((j : ℤ) + 1 : ℤ) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have ht : Tendsto (fun s : ℝ => (M.len R : ℝ) * s - ((j : ℤ) + 1 : ℤ))
        (𝓝 ((j + u) / (M.len R : ℝ))) (𝓝 0) := by
      have e : (M.len R : ℝ) * ((j + u) / (M.len R : ℝ)) - (((j : ℤ) + 1 : ℤ) : ℝ) = 0 := by
        rw [hmul, hu1]; push_cast; ring
      have h1 : Tendsto (fun s : ℝ => (M.len R : ℝ) * s - ((j : ℤ) + 1 : ℤ))
          (𝓝 ((j + u) / (M.len R : ℝ)))
          (𝓝 ((M.len R : ℝ) * ((j + u) / (M.len R : ℝ)) - (((j : ℤ) + 1 : ℤ) : ℝ))) :=
        hcont.continuousAt
      rwa [e] at h1
    have h1 := ht.eventually (hγ.transition R ((j : ℤ) + 1))
    have e0 : ((j : ℤ) + 1 - 1) = (j : ℤ) := by ring
    rw [e0, M.ind_of_lt R hj, M.off_of_lt R hj] at h1
    filter_upwards [h0, h1] with s hs0 hs1
    simp only [add_sub_cancel] at hs1
    rw [hs0, ← hs1]

/-- Every time of `[0, 1]` lies in an interval `[j / L, (j + 1) / L]` with `j < L`. -/
theorem exists_eq_add_div (R : M.Chain) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ j < M.len R, ∃ u ∈ Icc (0 : ℝ) 1, s = (j + u) / (M.len R : ℝ) := by
  have hL := M.len_pos R
  have hLr : (0 : ℝ) < (M.len R : ℝ) := by exact_mod_cast hL
  set j : ℕ := min ⌊(M.len R : ℝ) * s⌋₊ (M.len R - 1) with hj
  have hnn : 0 ≤ (M.len R : ℝ) * s := mul_nonneg hLr.le hs.1
  have hle : (M.len R : ℝ) * s ≤ M.len R := by nlinarith [hs.2]
  have hjle : (j : ℝ) ≤ (M.len R : ℝ) * s := by
    have h1 : (j : ℝ) ≤ (⌊(M.len R : ℝ) * s⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
    exact h1.trans (Nat.floor_le hnn)
  have hjge : (M.len R : ℝ) * s ≤ (j : ℝ) + 1 := by
    rcases le_or_gt ⌊(M.len R : ℝ) * s⌋₊ (M.len R - 1) with h | h
    · have : j = ⌊(M.len R : ℝ) * s⌋₊ := min_eq_left h
      rw [this]
      exact (Nat.lt_floor_add_one _).le
    · have : j = M.len R - 1 := min_eq_right h.le
      rw [this]
      have h2 : ((M.len R - 1 : ℕ) : ℝ) = (M.len R : ℝ) - 1 := by
        rw [Nat.cast_sub hL]; simp
      rw [h2]; linarith
  refine ⟨j, lt_of_le_of_lt (min_le_right _ _) (by omega), (M.len R : ℝ) * s - j,
    ⟨by linarith, by linarith⟩, ?_⟩
  field_simp
  ring

theorem Fits.contDiff_merged [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : P → ℝ → E}
    (hγ : M.Fits γ) {n : WithTop ℕ∞} (hsm : ∀ p, ContDiff ℝ n (γ p)) (R : M.Chain) :
    ContDiff ℝ n (M.merged γ R) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hγ.merged_eventually_eq R s₀)
  apply ContDiff.contDiffAt
  set x := M.piece R (M.ind R ⌊(M.len R : ℝ) * s₀⌋)
  set c := M.off R ⌊(M.len R : ℝ) * s₀⌋
  have h1 : ContDiff ℝ n (fun s : ℝ => if x.2 then 1 - ((M.len R : ℝ) * s - c)
      else (M.len R : ℝ) * s - c) := by
    split_ifs <;> fun_prop
  exact (hsm x.1).comp h1

/-- The velocity of the curve of a chain on `[j / L, (j + 1) / L]`: that of its `j`-th curve, at
the speed `L` and with the sign of the direction in which that curve is run through. -/
theorem Fits.hasDerivAt_merged [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : P → ℝ → E}
    (hγ : M.Fits γ) (R : M.Chain) {j : ℕ} (hj : j < M.len R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {v : E} (hv : HasDerivAt (γ (M.piece R j).1) v (if (M.piece R j).2 then 1 - u else u)) :
    HasDerivAt (M.merged γ R) (((M.len R : ℝ) * (if (M.piece R j).2 then -1 else 1)) • v)
      ((j + u) / (M.len R : ℝ)) := by
  have hL := M.len_pos R
  have hLr : (0 : ℝ) < (M.len R : ℝ) := by exact_mod_cast hL
  have hmul : (M.len R : ℝ) * ((j + u) / (M.len R : ℝ)) - j = u := by
    field_simp
    ring
  have h1 : HasDerivAt (fun s : ℝ => (M.len R : ℝ) * s - j) (M.len R : ℝ)
      ((j + u) / (M.len R : ℝ)) := by
    simpa using (HasDerivAt.const_mul (M.len R : ℝ)
      (hasDerivAt_id ((j + u) / (M.len R : ℝ)))).sub_const (j : ℝ)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hγ.merged_eventually_eq_piece R hj hu)
  unfold trav
  rcases h : (M.piece R j).2 with _ | _
  · rw [h] at hv
    simp only [Bool.false_eq_true, if_false, mul_one] at hv ⊢
    have hv' : HasDerivAt (γ (M.piece R j).1) v
        ((fun s : ℝ => (M.len R : ℝ) * s - j) ((j + u) / (M.len R : ℝ))) := by
      simp only
      rw [hmul]
      exact hv
    exact hv'.scomp ((j + u) / (M.len R : ℝ)) h1
  · rw [h] at hv
    simp only [if_true] at hv ⊢
    have h2 : HasDerivAt (fun s : ℝ => 1 - ((M.len R : ℝ) * s - j)) ((M.len R : ℝ) * -1)
        ((j + u) / (M.len R : ℝ)) := by
      simpa using HasDerivAt.const_sub 1 h1
    have hv' : HasDerivAt (γ (M.piece R j).1) v
        ((fun s : ℝ => 1 - ((M.len R : ℝ) * s - j)) ((j + u) / (M.len R : ℝ))) := by
      simp only
      rw [hmul]
      exact hv
    exact hv'.scomp ((j + u) / (M.len R : ℝ)) h2

/-- The curve of a cycle has period `1`. -/
theorem merged_add_one {γ : P → ℝ → E} {R : M.Chain} (h : ¬M.IsPath R) (s : ℝ) :
    M.merged γ R (s + 1) = M.merged γ R s := by
  have hL := M.len_pos R
  unfold Matching.merged
  have h1 : (M.len R : ℝ) * (s + 1) = (M.len R : ℝ) * s + ((M.len R : ℤ) : ℝ) := by
    push_cast; ring
  have h2 : ⌊(M.len R : ℝ) * (s + 1)⌋ = ⌊(M.len R : ℝ) * s⌋ + (M.len R : ℤ) := by
    rw [h1, Int.floor_add_intCast]
  rw [h2]
  simp only [Matching.off, Matching.ind, if_neg h, Int.add_emod_right]
  congr 1
  push_cast
  ring

/-- A matching is determined by its mates. -/
theorem eq_of_mate_eq {P : Type*} {M M' : Matching P} (h : M.mate = M'.mate) :
    M = M' := by
  cases M
  cases M'
  cases h
  rfl

end Matching

end RibbonGraphB
