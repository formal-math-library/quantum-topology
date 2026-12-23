import Canon.Other.Proofs.Lemmas.Analysis.TransversalMeeting
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TripleEvent

/-!
# Unfolding of a triple point

Three moving plane curves through one point, transversal in pairs, whose common point does not
persist to first order, cross in pairs at nearby times, and on each curve the two crossings change
places as the time passes.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- The crossings of three moving plane curves through a triple point: `s τ l m` is the parameter
on the curve `l` of its crossing with the curve `m`, and `k l m n` the speed at which it leaves
the crossing with the curve `n`. -/
theorem exists_triple_unfolding {f : Fin 3 → ℝ × ℝ → ℝ × ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l))
    {τ₀ : ℝ} {t₀ : Fin 3 → ℝ} (h₀ : ∀ l m, f l (τ₀, t₀ l) = f m (τ₀, t₀ m))
    (hne : ∀ l m, l ≠ m → (partialParam (f l) (τ₀, t₀ l)).1 * (partialParam (f m) (τ₀, t₀ m)).2 -
      (partialParam (f l) (τ₀, t₀ l)).2 * (partialParam (f m) (τ₀, t₀ m)).1 ≠ 0)
    (hspeed : ∀ l m n, l ≠ m → l ≠ n → m ≠ n → ¬∃ α β γ : ℝ,
      partialTime (f l) (τ₀, t₀ l) + α • partialParam (f l) (τ₀, t₀ l) =
          partialTime (f m) (τ₀, t₀ m) + β • partialParam (f m) (τ₀, t₀ m) ∧
        partialTime (f l) (τ₀, t₀ l) + α • partialParam (f l) (τ₀, t₀ l) =
          partialTime (f n) (τ₀, t₀ n) + γ • partialParam (f n) (τ₀, t₀ n)) :
    ∃ (s : ℝ → Fin 3 → Fin 3 → ℝ) (k : Fin 3 → Fin 3 → Fin 3 → ℝ),
      (∀ l m n, l ≠ m → l ≠ n → m ≠ n → k l m n ≠ 0) ∧
      (∀ l m n, l ≠ m → l ≠ n → m ≠ n →
        k l m n * ((partialParam (f l) (τ₀, t₀ l)).1 * (partialParam (f n) (τ₀, t₀ n)).2 -
            (partialParam (f l) (τ₀, t₀ l)).2 * (partialParam (f n) (τ₀, t₀ n)).1) =
          k m l n * ((partialParam (f m) (τ₀, t₀ m)).1 * (partialParam (f n) (τ₀, t₀ n)).2 -
            (partialParam (f m) (τ₀, t₀ m)).2 * (partialParam (f n) (τ₀, t₀ n)).1)) ∧
      (∀ l m, s τ₀ l m = t₀ l) ∧
      (∀ l m, DifferentiableAt ℝ (fun τ => s τ l m) τ₀) ∧
      (∀ l m, l ≠ m → ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, t₀ l, t₀ m),
        f l (z.1, z.2.1) = f m (z.1, z.2.2) → z.2.1 = s z.1 l m ∧ z.2.2 = s z.1 m l) ∧
      ∀ᶠ τ in 𝓝 τ₀, (∀ l m, l ≠ m → f l (τ, s τ l m) = f m (τ, s τ m l)) ∧
        (τ ≠ τ₀ → ∀ l m n, l ≠ m → l ≠ n → m ≠ n →
          0 < k l m n * (τ - τ₀) * (s τ l m - s τ l n)) := by
  have hex : ∀ l m, ∃ S T : ℝ → ℝ, l ≠ m → S τ₀ = t₀ l ∧ T τ₀ = t₀ m ∧
      DifferentiableAt ℝ S τ₀ ∧ DifferentiableAt ℝ T τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, f l (τ, S τ) = f m (τ, T τ)) ∧
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, t₀ l, t₀ m),
        f l (z.1, z.2.1) = f m (z.1, z.2.2) → z.2.1 = S z.1 ∧ z.2.2 = T z.1 := fun l m => by
    by_cases hlm : l = m
    · exact ⟨0, 0, fun h => absurd hlm h⟩
    obtain ⟨S, T, h⟩ := exists_meeting_continuation (hf l) (hf m) (h₀ l m) (hne l m hlm)
    exact ⟨S, T, fun _ => h⟩
  choose S T hST using hex
  let s : ℝ → Fin 3 → Fin 3 → ℝ := fun τ l m =>
    if l < m then S l m τ else if m < l then T m l τ else t₀ l
  have hs : ∀ l m, s τ₀ l m = t₀ l := fun l m => by
    rcases lt_trichotomy l m with h | rfl | h
    · simp [s, h, (hST l m h.ne).1]
    · simp [s]
    · simp [s, h, h.not_gt, (hST m l h.ne).2.1]
  have hsd : ∀ l m, DifferentiableAt ℝ (fun τ => s τ l m) τ₀ := fun l m => by
    rcases lt_trichotomy l m with h | rfl | h
    · simp only [s, h, if_true]; exact (hST l m h.ne).2.2.1
    · simp only [s, lt_irrefl, if_false]; exact differentiableAt_const _
    · simp only [s, h, h.not_gt, if_true, if_false]; exact (hST m l h.ne).2.2.2.1
  have huniq : ∀ l m, l ≠ m → ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, t₀ l, t₀ m),
      f l (z.1, z.2.1) = f m (z.1, z.2.2) → z.2.1 = s z.1 l m ∧ z.2.2 = s z.1 m l := by
    intro l m hlm
    rcases lt_or_gt_of_ne hlm with h | h
    · simp only [s, h, h.not_gt, if_true, if_false]
      exact (hST l m h.ne).2.2.2.2.2
    · simp only [s, h, h.not_gt, if_true, if_false]
      have hswap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2, z.2.1))
          (𝓝 (τ₀, t₀ l, t₀ m)) (𝓝 (τ₀, t₀ m, t₀ l)) :=
        (show Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2, z.2.1) by fun_prop).tendsto _
      filter_upwards [hswap.eventually (hST m l h.ne).2.2.2.2.2] with z hz he
      exact (hz he.symm).symm
  have hmeet : ∀ l m, l ≠ m → ∀ᶠ τ in 𝓝 τ₀, f l (τ, s τ l m) = f m (τ, s τ m l) := by
    intro l m hlm
    rcases lt_or_gt_of_ne hlm with h | h
    · simp only [s, h, h.not_gt, if_true, if_false]
      exact (hST l m h.ne).2.2.2.2.1
    · simp only [s, h, h.not_gt, if_true, if_false]
      exact (hST m l h.ne).2.2.2.2.1.mono fun τ hτ => hτ.symm
  let k : Fin 3 → Fin 3 → Fin 3 → ℝ := fun l m n =>
    deriv (fun τ => s τ l m) τ₀ - deriv (fun τ => s τ l n) τ₀
  -- two crossings leaving one parameter at one speed would carry the common point along
  have hvel : ∀ l m, l ≠ m →
      partialTime (f l) (τ₀, t₀ l) + deriv (fun τ => s τ l m) τ₀ • partialParam (f l) (τ₀, t₀ l) =
      partialTime (f m) (τ₀, t₀ m) + deriv (fun τ => s τ m l) τ₀ • partialParam (f m)
        (τ₀, t₀ m) := by
    intro l m hlm
    have h₁ := hasDerivAt_along (hsd l m).hasDerivAt ((hf l).differentiable (by simp) _)
    have h₂ := hasDerivAt_along (hsd m l).hasDerivAt ((hf m).differentiable (by simp) _)
    rw [hs] at h₁ h₂
    exact h₁.unique (h₂.congr_of_eventuallyEq (hmeet l m hlm))
  have hk : ∀ l m n, l ≠ m → l ≠ n → m ≠ n → k l m n ≠ 0 := fun l m n hlm hln hmn h0 => by
    refine hspeed l m n hlm hln hmn ⟨_, _, deriv (fun τ => s τ n l) τ₀, hvel l m hlm, ?_⟩
    rw [sub_eq_zero.1 h0]
    exact hvel l n hln
  refine ⟨s, k, hk, fun l m n hlm hln hmn => ?_, hs, hsd, huniq, ?_⟩
  · -- the velocities of the three crossings agree in pairs
    obtain ⟨e₁, e₁'⟩ := Prod.ext_iff.1 (hvel l m hlm)
    obtain ⟨e₂, e₂'⟩ := Prod.ext_iff.1 (hvel l n hln)
    obtain ⟨e₃, e₃'⟩ := Prod.ext_iff.1 (hvel m n hmn)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at e₁ e₁' e₂ e₂' e₃ e₃'
    simp only [k]
    linear_combination (partialParam (f n) (τ₀, t₀ n)).2 * (e₁ - e₂ + e₃) -
      (partialParam (f n) (τ₀, t₀ n)).1 * (e₁' - e₂' + e₃')
  have h₁ : ∀ᶠ τ in 𝓝 τ₀, ∀ l m, l ≠ m → f l (τ, s τ l m) = f m (τ, s τ m l) := by
    refine eventually_all.2 fun l => eventually_all.2 fun m => ?_
    by_cases hlm : l = m
    · exact Eventually.of_forall fun τ h => absurd hlm h
    · exact (hmeet l m hlm).mono fun τ hτ _ => hτ
  have h₂ : ∀ᶠ τ in 𝓝 τ₀, ∀ l m n, l ≠ m → l ≠ n → m ≠ n → τ ≠ τ₀ →
      0 < k l m n * (τ - τ₀) * (s τ l m - s τ l n) := by
    refine eventually_all.2 fun l => eventually_all.2 fun m => eventually_all.2 fun n => ?_
    by_cases hd : l ≠ m ∧ l ≠ n ∧ m ≠ n
    · filter_upwards [eventually_mul_pos_of_hasDerivAt
        ((hsd l m).hasDerivAt.sub (hsd l n).hasDerivAt) (by simp [hs])
        (hk l m n hd.1 hd.2.1 hd.2.2)] with τ hτ _ _ _
      exact hτ
    · exact Eventually.of_forall fun τ a b c => absurd ⟨a, b, c⟩ hd
  filter_upwards [h₁, h₂] with τ a b
  exact ⟨a, fun hne l m n x y z => b l m n x y z hne⟩

end Canon
