import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Oval
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PoincareStar.OctantGauge

/-!
# The six ovals of the link of a star

The six components of the framed link of a star with three leaves are ovals in the coordinate
planes, so the rules for six such curves give gauges on their complement.

## Main definitions

* `Canon.PoincareStar.ovalSides`: the six ovals.
-/

noncomputable section

open Set Topology Filter

namespace Canon.PoincareStar

open Clasper
open UnknotTube (V)

/-! ### The profile of an oval -/

/-- The square of half the width of an oval over a point of its axis. -/
def ovalSq (x : ℝ) : ℝ := hairpinProfile x * hairpinProfile (10 - x)

theorem ovalSq_mirror (x : ℝ) : ovalSq (10 - x) = ovalSq x := by
  rw [ovalSq, ovalSq, sub_sub_cancel, mul_comm]

theorem ovalSq_of_le {x : ℝ} (h : x ≤ 6) : ovalSq x = hairpinProfile x := by
  rw [ovalSq, profile_eq_one (a := 10 - x) (by linarith), mul_one]

theorem continuous_ovalSq : Continuous ovalSq := by
  have h : Continuous hairpinProfile := by
    unfold hairpinProfile
    have := Real.smoothTransition.continuous
    fun_prop
  exact h.mul (h.comp (continuous_const.sub continuous_id))

theorem ovalSq_le_one (x : ℝ) : ovalSq x ≤ 1 := by
  rcases le_total x 5 with h | h
  · exact (ovalSq_of_le (by linarith)).trans_le (profile_le_one _)
  · rw [← ovalSq_mirror, ovalSq_of_le (by linarith)]
    exact profile_le_one _

theorem ovalSq_zero : ovalSq 0 = 1 := by
  rw [ovalSq_of_le (by norm_num), profile_eq_one (by norm_num)]

theorem half_le_ovalSq {x : ℝ} (h₁ : -1 ≤ x) (h₂ : x ≤ 11) : 1 / 2 ≤ ovalSq x := by
  rcases le_total x 5 with h | h
  · rw [ovalSq_of_le (by linarith)]
    exact half_le_profile h₁
  · rw [← ovalSq_mirror, ovalSq_of_le (by linarith)]
    exact half_le_profile (by linarith)

theorem ovalSq_of_le_neg_one {x : ℝ} (h : x ≤ -1) : ovalSq x = x + 3 / 2 := by
  rw [ovalSq_of_le (by linarith), profile_eq_of_le h]

theorem ovalSq_of_eleven_le {x : ℝ} (h : 11 ≤ x) : ovalSq x = 23 / 2 - x := by
  rw [← ovalSq_mirror, ovalSq_of_le_neg_one (by linarith)]
  linarith

theorem mem_Icc_of_lt_ovalSq {x c : ℝ} (hc : c ≤ 0) (h : c < ovalSq x) :
    -3 / 2 + c < x ∧ x < 23 / 2 - c := by
  refine ⟨lt_of_not_ge fun hx => ?_, lt_of_not_ge fun hx => ?_⟩
  · rw [ovalSq_of_le_neg_one (by linarith)] at h
    linarith
  · rw [ovalSq_of_eleven_le (by linarith)] at h
    linarith

/-! ### Discs -/

/-- On the plane of the coordinate `k`, positive inside the oval of the node. -/
def nodeSide (k : Fin 3) (p : V) : ℝ := ovalSq (p (k + 1)) - p (k + 2) ^ 2

/-- On the plane of the coordinate `k`, positive inside the oval of the leaf. -/
def leafSide (k : Fin 3) (p : V) : ℝ := ovalSq (p (k + 2) - 10) - p (k + 1) ^ 2

theorem continuous_side (k : Fin 3) : Continuous (nodeSide k) ∧ Continuous (leafSide k) := by
  have := continuous_ovalSq
  exact ⟨(this.comp (PiLp.continuous_apply 2 _ _)).sub (by fun_prop),
    (this.comp ((PiLp.continuous_apply 2 _ _).sub continuous_const)).sub (by fun_prop)⟩

/-- On a disc and its oval all coordinates are small. -/
theorem norm_le_of_side {k : Fin 3} {p : V} (hk : p k = 0)
    (h : 0 ≤ nodeSide k p ∨ 0 ≤ leafSide k p) : ‖p‖ ≤ 50 := by
  have key : ∀ {a b : ℝ}, 0 ≤ ovalSq a - b ^ 2 → |a| ≤ 13 ∧ |b| ≤ 1 := fun {a b} h => by
    obtain ⟨h₁, h₂⟩ := mem_Icc_of_lt_ovalSq (x := a) (c := -1) (by norm_num)
      (by nlinarith [sq_nonneg b])
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le_of_sq_le_sq (by
      linarith [ovalSq_le_one a]) zero_le_one⟩
  have hco : ∀ i, |p i| ≤ 25 := fun i => by
    rcases (by decide : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2) k i with rfl | rfl | rfl
    · simp [hk]
    all_goals rcases h with h | h <;> obtain ⟨h₁, h₂⟩ := key h <;> rw [abs_le] at h₁ h₂ ⊢ <;>
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_le_sq.2 (show |p 0| ≤ |(25 : ℝ)| by simpa using hco 0),
    sq_le_sq.2 (show |p 1| ≤ |(25 : ℝ)| by simpa using hco 1),
    sq_le_sq.2 (show |p 2| ≤ |(25 : ℝ)| by simpa using hco 2)]

/-- The six ovals. -/
@[reducible] def ovalSides : Sides where
  node := nodeSide
  leaf := leafSide
  continuous_node k := (continuous_side k).1
  continuous_leaf k := (continuous_side k).2
  leaf_axis m z h₁ h₂ := by
    have e1 : ∀ m : Fin 3, m + 1 + 1 = m + 2 := by decide
    have e2 : ∀ m : Fin 3, m + 1 + 2 = m := by decide
    have e3 : ∀ m : Fin 3, m + 2 + 1 = m := by decide
    have e4 : ∀ m : Fin 3, m + 2 + 2 = m + 1 := by decide
    simp only [nodeSide, leafSide, e1, e2, e3, e4, h₁, h₂, ovalSq_zero, zero_pow two_ne_zero,
      sub_zero, zero_sub, ovalSq_of_le_neg_one (show (-10 : ℝ) ≤ -1 by norm_num)]
    refine ⟨by nlinarith [sq_nonneg (z m)], fun ht => ?_, fun hL => ?_⟩
    · have hlt : |z m| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; linarith
      obtain ⟨ha, hb⟩ := abs_lt.1 hlt
      exact ⟨by linarith [half_le_ovalSq ha.le (by linarith)],
        fun h => by linarith [(mem_Icc_of_lt_ovalSq le_rfl h).1]⟩
    · linarith [(mem_Icc_of_lt_ovalSq le_rfl hL).1]
  norm_le_of_side _ _ hk h := norm_le_of_side hk h

theorem ovalSides_node : ovalSides.node = nodeSide := rfl

theorem ovalSides_leaf : ovalSides.leaf = leafSide := rfl

end Canon.PoincareStar
