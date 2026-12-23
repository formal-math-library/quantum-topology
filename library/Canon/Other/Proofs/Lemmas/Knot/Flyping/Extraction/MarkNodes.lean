import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Ring.Periodic

/-!
# The nodes of the zeros of a height

A periodic height changes sign at each of its finitely many zeros in a period and vanishes at no
rational number. On a fine mesh of an even number of steps each zero then lies strictly inside
the two steps at just one even node, and across the
other even nodes and at them the sign does not change. A second function that does not vanish at
the zeros keeps its sign next to them.

## Main results

* `Canon.Flyping.exists_signRadius`: a distance that isolates the zeros.
* `Canon.Flyping.existsUnique_evenNode`: the even node next to a time.
* `Canon.Flyping.signChange_iff_exists_zero`, `Canon.Flyping.pos_mul_middle`: the signs at the
  even nodes.
-/

noncomputable section

namespace Canon.Flyping

open Filter Topology Set Function

variable {f g : ℝ → ℝ}

/-- **A distance that isolates the zeros** of a periodic height that changes sign at each. -/
theorem exists_signRadius (hg : Continuous g) (hper : Periodic f 1)
    (hper' : Periodic g 1) (hfin : {x | x ∈ Icc (0 : ℝ) 1 ∧ f x = 0}.Finite)
    (hchange : ∀ x, f x = 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Ico (x - δ) x, ∀ u ∈ Ioc x (x + δ),
      f s * f u < 0)
    (hg₀ : ∀ x, f x = 0 → g x ≠ 0) :
    ∃ η > (0 : ℝ), ∀ x, f x = 0 → (∀ s ∈ Icc (x - η) (x + η), 0 < g x * g s ∧ (f s = 0 → s = x)) ∧
      ∀ s ∈ Ico (x - η) x, ∀ u ∈ Ioc x (x + η), f s * f u < 0 := by
  have key : ∀ x ∈ {x | x ∈ Icc (0 : ℝ) 1 ∧ f x = 0}, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc (x - η) (x + η), 0 < g x * g s ∧ (f s = 0 → s = x)) ∧
        ∀ s ∈ Ico (x - η) x, ∀ u ∈ Ioc x (x + η), f s * f u < 0 := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((continuous_const.mul hg).continuousAt.eventually_const_lt
        (show 0 < g x * g x from mul_self_pos.2 (hg₀ x hx.2)))
    filter_upwards [hchange x hx.2, Ioo_mem_nhdsGT hδ] with η hη hηδ
    refine ⟨fun s hs => ⟨hball s ?_, fun hs0 => ?_⟩, hη⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, hηδ.2]
    · rcases lt_trichotomy s x with h | h | h
      · exact absurd (hη s ⟨hs.1, h⟩ (x + η) ⟨by linarith [hηδ.1], le_rfl⟩) (by simp [hs0])
      · exact h
      · exact absurd (hη (x - η) ⟨le_rfl, by linarith [hηδ.1]⟩ s ⟨h, hs.2⟩) (by simp [hs0])
  obtain ⟨η, hη, hη0⟩ := (((eventually_all_finite hfin).2 key).and self_mem_nhdsWithin).exists
  refine ⟨η, hη0, fun x hx => ?_⟩
  have hshift : ∀ (F : ℝ → ℝ), Periodic F 1 → ∀ t, F (t - ⌊x⌋) = F t := fun F hF t => by
    simpa using hF.sub_int_mul_eq ⌊x⌋ (x := t)
  obtain ⟨h₁, h₂⟩ := hη (Int.fract x)
    ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, (hshift f hper x).trans hx⟩
  have e : Int.fract x = x - ⌊x⌋ := rfl
  refine ⟨fun s hs => ?_, fun s hs u hu => ?_⟩
  · obtain ⟨a, b⟩ := h₁ (s - ⌊x⌋) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [e, hshift g hper', hshift g hper'] at a
    exact ⟨a, fun h => by linarith [b ((hshift f hper s).trans h)]⟩
  · have := h₂ (s - ⌊x⌋) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (u - ⌊x⌋)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [hshift f hper, hshift f hper] at this

/-- The times of the mesh are rational. -/
theorem apply_node_ne_zero (hrat : ∀ q : ℚ, f q ≠ 0) (k : ℤ) (N : ℕ) : f ((k : ℝ) / N) ≠ 0 := by
  have := hrat ((k : ℚ) / N)
  push_cast at this
  exact this

/-- **The even node next to a time** that is no node: the one with the time strictly inside its
two steps. -/
theorem existsUnique_evenNode {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : ∀ q : ℚ, (q : ℝ) ≠ x) :
    ∃! k : ℤ, Even k ∧ x ∈ Ioo (((k - 1 : ℤ) : ℝ) / N) (((k + 1 : ℤ) : ℝ) / N) := by
  have hN0 : (0 : ℝ) < N := by positivity
  simp only [mem_Ioo, div_lt_iff₀ hN0, lt_div_iff₀ hN0]
  push_cast
  set m := ⌊(x * N + 1) / 2⌋
  have h₁ : (m : ℝ) ≤ (x * N + 1) / 2 := Int.floor_le _
  have h₂ : (x * N + 1) / 2 < m + 1 := Int.lt_floor_add_one _
  have h₃ : (2 * m : ℝ) - 1 ≠ x * N := fun h => hx ((2 * (m : ℚ) - 1) / N) (by
    push_cast
    rw [h, mul_div_cancel_right₀ _ hN0.ne'])
  refine ⟨2 * m, ⟨even_two_mul m, ?_, by push_cast; linarith⟩, ?_⟩
  · push_cast
    exact lt_of_le_of_ne (by linarith) h₃
  · rintro k ⟨⟨j, rfl⟩, hk₁, hk₂⟩
    push_cast at hk₁ hk₂
    have hj₁ : j < m + 1 := by exact_mod_cast (show (j : ℝ) < m + 1 by linarith)
    have hj₂ : m < j + 1 := by exact_mod_cast (show (m : ℝ) < j + 1 by linarith)
    omega

variable {η : ℝ} {N : ℕ} {k : ℤ}

/-- The signs at two ends agree when the height does not vanish between. -/
theorem mul_pos_of_forall_ne (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, f s ≠ 0) : 0 < f a * f b := by
  rcases (h a (left_mem_Icc.2 hab)).lt_or_gt with ha | ha <;>
    rcases (h b (right_mem_Icc.2 hab)).lt_or_gt with hb | hb
  · exact mul_pos_of_neg_of_neg ha hb
  · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
    exact absurd hs0 (h s hs)
  · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb.le, ha.le⟩
    exact absurd hs0 (h s hs)
  · exact mul_pos ha hb

/-- **Sign changes across even nodes** happen where a zero is next to the node. -/
theorem signChange_iff_exists_zero (hf : Continuous f) (hrat : ∀ q : ℚ, f q ≠ 0)
    (hη : ∀ x, f x = 0 → ∀ s ∈ Ico (x - η) x, ∀ u ∈ Ioc x (x + η), f s * f u < 0)
    (hN : (2 : ℝ) / N ≤ η) :
    f (((k - 1 : ℤ) : ℝ) / N) * f (((k + 1 : ℤ) : ℝ) / N) < 0 ↔
      ∃ x ∈ Ioo (((k - 1 : ℤ) : ℝ) / N) (((k + 1 : ℤ) : ℝ) / N), f x = 0 := by
  have hd : (((k + 1 : ℤ) : ℝ) / N) - ((k - 1 : ℤ) : ℝ) / N = 2 / N := by push_cast; ring
  constructor
  · intro h
    by_contra hno
    refine h.not_gt (mul_pos_of_forall_ne hf ?_ fun s hs hs0 => ?_)
    · linarith [div_nonneg (zero_le_two (α := ℝ)) (Nat.cast_nonneg (α := ℝ) N)]
    · refine hno ⟨s, ⟨hs.1.lt_of_ne fun e => ?_, hs.2.lt_of_ne fun e => ?_⟩, hs0⟩
      · exact apply_node_ne_zero hrat (k - 1) N (e ▸ hs0)
      · exact apply_node_ne_zero hrat (k + 1) N (e ▸ hs0)
  · rintro ⟨x, hx, hx0⟩
    exact hη x hx0 _ ⟨by linarith [hx.2], hx.1⟩ _ ⟨hx.2, by linarith [hx.1]⟩

/-- **Elsewhere the node has the sign of its neighbours.** -/
theorem pos_mul_middle (hf : Continuous f) (hrat : ∀ q : ℚ, f q ≠ 0)
    (hη : ∀ x, f x = 0 → ∀ s ∈ Ico (x - η) x, ∀ u ∈ Ioc x (x + η), f s * f u < 0)
    (hN : (2 : ℝ) / N ≤ η)
    (h : 0 < f (((k - 1 : ℤ) : ℝ) / N) * f (((k + 1 : ℤ) : ℝ) / N)) :
    0 < f (((k - 1 : ℤ) : ℝ) / N) * f ((k : ℝ) / N) := by
  have hstep : ∀ a b : ℤ, a ≤ b → (a : ℝ) / N ≤ b / N := fun a b hab =>
    div_le_div_of_nonneg_right (Int.cast_le.2 hab) (Nat.cast_nonneg N)
  refine mul_pos_of_forall_ne hf (hstep _ _ (by omega)) fun s hs hs0 => ?_
  refine h.not_gt ((signChange_iff_exists_zero hf hrat hη hN).2
    ⟨s, ⟨hs.1.lt_of_ne fun e => apply_node_ne_zero hrat (k - 1) N (e ▸ hs0),
      (hs.2.lt_of_ne fun e => apply_node_ne_zero hrat k N (e.symm ▸ hs0)).trans_le
        (hstep k (k + 1) (by omega))⟩, hs0⟩)

end Canon.Flyping
