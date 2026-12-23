/-
A continuous periodic curve that is injective on a period is uniformly injective.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic

/-!
# Uniform injectivity of closed curves

A continuous curve `p : ℝ → E` of period `L > 0` into a metric space that takes the same value
only at parameters that differ by a multiple of `L` is a homeomorphism of the circle onto its
image.  In terms of distances: for every `δ > 0` there is `ε > 0` such that two parameters
whose images are closer than `ε` differ by less than `δ` from a multiple of `L`.

* `Function.Periodic.exists_pos_forall_dist_lt_imp`: this statement.
-/

/-- Let `p : ℝ → E` be continuous with period `L > 0`, and let `p s = p t` hold only if `s - t`
is an integer multiple of `L`.  Then for every `δ > 0` there is `ε > 0` such that
`dist (p s) (p t) < ε` implies `|s - t - k * L| < δ` for some integer `k`. -/
theorem Function.Periodic.exists_pos_forall_dist_lt_imp {E : Type*} [MetricSpace E] {p : ℝ → E}
    {L : ℝ} (hper : Function.Periodic p L) (hL : 0 < L) (hp : Continuous p)
    (hinj : ∀ s t, p s = p t → ∃ k : ℤ, s - t = k * L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t, dist (p s) (p t) < ε → ∃ k : ℤ, |s - t - k * L| < δ := by
  -- the compact set of the pairs of parameters of one period that are far apart on the circle
  have hCc : IsCompact ((Set.Icc 0 L ×ˢ Set.Icc 0 L) ∩
      {q : ℝ × ℝ | δ ≤ |q.1 - q.2| ∧ |q.1 - q.2| ≤ L - δ}) := by
    have hf : Continuous fun q : ℝ × ℝ => |q.1 - q.2| := by fun_prop
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const))
  -- on it the two points of the curve are distinct
  have hpos : ∀ q ∈ (Set.Icc 0 L ×ˢ Set.Icc 0 L) ∩
      {q : ℝ × ℝ | δ ≤ |q.1 - q.2| ∧ |q.1 - q.2| ≤ L - δ}, 0 < dist (p q.1) (p q.2) := by
    rintro ⟨a, b⟩ ⟨-, h1, h2⟩
    refine dist_pos.2 fun h => ?_
    obtain ⟨k, hk⟩ := hinj a b h
    simp only at h1 h2
    rw [hk, abs_mul, abs_of_pos hL] at h1 h2
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Int.cast_zero, abs_zero, zero_mul] at h1
      linarith
    · have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith
  obtain ⟨ε, hε, hmin⟩ := hCc.exists_forall_le' (f := fun q : ℝ × ℝ => dist (p q.1) (p q.2))
    (by fun_prop) hpos
  refine ⟨ε, hε, fun s t hst => ?_⟩
  -- both parameters are reduced to one period
  have hs1 : (⌊s / L⌋ : ℝ) * L ≤ s := (le_div_iff₀ hL).1 (Int.floor_le _)
  have hs2 : s < (⌊s / L⌋ + 1 : ℝ) * L := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one _)
  have ht1 : (⌊t / L⌋ : ℝ) * L ≤ t := (le_div_iff₀ hL).1 (Int.floor_le _)
  have ht2 : t < (⌊t / L⌋ + 1 : ℝ) * L := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one _)
  have hnot : ¬ (δ ≤ |(s - ⌊s / L⌋ * L) - (t - ⌊t / L⌋ * L)| ∧
      |(s - ⌊s / L⌋ * L) - (t - ⌊t / L⌋ * L)| ≤ L - δ) := by
    intro h
    have h4 := hmin (s - ⌊s / L⌋ * L, t - ⌊t / L⌋ * L)
      ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, h⟩
    simp only [hper.sub_int_mul_eq] at h4
    linarith
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with h | h
  · refine ⟨⌊s / L⌋ - ⌊t / L⌋, ?_⟩
    rw [Int.cast_sub]
    rwa [show s - t - ((⌊s / L⌋ : ℝ) - ⌊t / L⌋) * L = (s - ⌊s / L⌋ * L) - (t - ⌊t / L⌋ * L) by
      ring]
  · rcases lt_abs.1 h with h | h
    · refine ⟨⌊s / L⌋ - ⌊t / L⌋ + 1, ?_⟩
      rw [abs_lt]
      push_cast
      constructor <;> nlinarith
    · refine ⟨⌊s / L⌋ - ⌊t / L⌋ - 1, ?_⟩
      rw [abs_lt]
      push_cast
      constructor <;> nlinarith
