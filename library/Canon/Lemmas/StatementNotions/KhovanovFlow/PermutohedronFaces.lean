/-
The faces of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Compact
import Canon.Lemmas.StatementNotions.KhovanovFlow.Permutohedron
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The faces of a permutohedron

The facet of the permutohedron on `S` that belongs to a proper nonempty subset `T` of `S` consists
of the points at which the slack of `T` is zero.

## Main definitions

* `StatementNotions.KhovanovFlow.tangent S`: the vectors tangent to the permutohedron on `S`.
* `StatementNotions.KhovanovFlow.faceCenter S T`: the centre of the face of `T`.

## Main results

* `StatementNotions.KhovanovFlow.finrank_tangent`: the dimension of a permutohedron.
* `StatementNotions.KhovanovFlow.eventually_add_mem_permutohedron`: near each of its points a
  permutohedron is the cone of the slacks that are zero there.
* `StatementNotions.KhovanovFlow.exists_dist_face_le`: the distance of a point to a facet is at most
  a multiple of the slack.
-/

open Finset Topology Filter

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} {S T A : Finset ι} {x y : ι → ℝ}

/-- The vectors tangent to the permutohedron on `S`: their coordinates outside `S` are zero, and
their coordinates in `S` add up to zero. -/
def tangent (S : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {u | (∀ i ∉ S, u i = 0) ∧ ∑ i ∈ S, u i = 0}
  add_mem' {u v} hu hv := ⟨fun i hi => by simp [hu.1 i hi, hv.1 i hi], by
    simp [sum_add_distrib, hu.2, hv.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' c u hu := ⟨fun i hi => by simp [hu.1 i hi], by simp [← mul_sum, hu.2]⟩

/-- The difference of two points of a permutohedron is a tangent vector. -/
theorem sub_mem_tangent (hx : x ∈ permutohedron S) (hy : y ∈ permutohedron S) :
    x - y ∈ tangent S :=
  ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi], by simp [hx.2.1, hy.2.1]⟩

/-- A permutohedron on a nonempty set `S` has dimension `|S| - 1`. -/
theorem finrank_tangent (hS : S.Nonempty) : Module.finrank ℝ (tangent S) + 1 = S.card := by
  classical
  let f : Module.Dual ℝ (S → ℝ) := ∑ i : S, LinearMap.proj i
  have hf : ∀ v, f v = ∑ i : S, v i := fun v => by simp [f]
  have hf0 : f ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hS
    have h1 := hf (Pi.single ⟨i, hi⟩ 1)
    rw [h] at h1
    simp at h1
  let e : tangent S ≃ₗ[ℝ] LinearMap.ker f :=
    { toFun := fun u => ⟨fun i => u.1 i, by
        rw [LinearMap.mem_ker, hf]
        exact (sum_coe_sort S u.1).trans u.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨fun i => if h : i ∈ S then v.1 ⟨i, h⟩ else 0, fun i hi => dif_neg hi, by
        have h := LinearMap.mem_ker.1 v.2
        rw [hf] at h
        rw [← h, ← sum_coe_sort S]
        exact sum_congr rfl fun i _ => dif_pos i.2⟩
      left_inv := fun u => Subtype.ext (funext fun i => by
        by_cases hi : i ∈ S
        · exact dif_pos hi
        · exact (dif_neg hi).trans (u.2.1 i hi).symm)
      right_inv := fun v => Subtype.ext (funext fun i => dif_pos i.2) }
  rw [e.finrank_eq, Module.Dual.finrank_ker_add_one_of_ne_zero hf0,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **A permutohedron is a cone near each of its points.**  It contains all points near `x` that
differ from `x` by a tangent vector along which none of the zero slacks of `x` decreases. -/
theorem eventually_add_mem_permutohedron (hx : x ∈ permutohedron S) :
    ∀ᶠ u in 𝓝 (0 : ι → ℝ), u ∈ tangent S → (∀ T ⊆ S, slack x T = 0 → 0 ≤ ∑ i ∈ T, u i) →
      x + u ∈ permutohedron S := by
  have h : ∀ T ∈ S.powerset, ∀ᶠ u in 𝓝 (0 : ι → ℝ), 0 < slack x T → 0 < slack (x + u) T := by
    intro T hT
    by_cases hT' : 0 < slack x T
    · have hc : Continuous fun u : ι → ℝ => slack (x + u) T :=
        continuous_slack.comp (continuous_const.add continuous_id)
      have h0 : 0 < slack (x + 0) T := by rwa [add_zero]
      exact (hc.continuousAt.eventually_const_lt h0).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u h1 => absurd h1 hT'
  filter_upwards [(eventually_all_finset _).2 h] with u hu hut hu0
  refine mem_permutohedron_iff.2 ⟨fun i hi => ?_, ?_, fun T hT => ?_⟩
  · rw [Pi.add_apply, hx.1 i hi, hut.1 i hi, add_zero]
  · rw [slack_add, slack_self hx, hut.2, add_zero]
  · rcases (slack_nonneg hx hT).eq_or_lt with h0 | h0
    · rw [slack_add, ← h0, zero_add]
      exact hu0 T hT h0.symm
    · exact (hu T (mem_powerset.2 hT) h0).le

section Face

variable [DecidableEq ι]

/-- The centre of the face of the permutohedron on `S` where the coordinates in `T` are the
smallest ones.  For `T = ∅` it is the centre of the permutohedron. -/
noncomputable def faceCenter (S T : Finset ι) (i : ι) : ℝ :=
  if i ∈ T then (T.card + 1) / 2 else if i ∈ S then T.card + ((S \ T).card + 1) / 2 else 0

/-- The slacks of the centre of a face. -/
theorem slack_faceCenter (hA : A ⊆ S) : slack (faceCenter S T) A =
    ((A ∩ T).card * (T \ A).card + (A \ T).card * ((S \ T) \ A).card +
      2 * (A \ T).card * (T \ A).card) / 2 := by
  have h1 : ∑ i ∈ A, faceCenter S T i = (A ∩ T).card * ((T.card + 1) / 2) +
      (A \ T).card * (T.card + ((S \ T).card + 1) / 2) := by
    have e1 : ∀ i ∈ A ∩ T, faceCenter S T i = (T.card + 1) / 2 := fun i hi =>
      if_pos (mem_inter.1 hi).2
    have e2 : ∀ i ∈ A \ T, faceCenter S T i = T.card + ((S \ T).card + 1) / 2 := fun i hi =>
      (if_neg (mem_sdiff.1 hi).2).trans (if_pos (hA (mem_sdiff.1 hi).1))
    rw [← sum_inter_add_sum_sdiff A T, sum_congr rfl e1, sum_congr rfl e2, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
  have h2 : (A.card : ℝ) = (A ∩ T).card + (A \ T).card := by
    exact_mod_cast (card_inter_add_card_sdiff A T).symm
  have h3 : (T.card : ℝ) = (A ∩ T).card + (T \ A).card := by
    rw [inter_comm]
    exact_mod_cast (card_inter_add_card_sdiff T A).symm
  have h4 : ((S \ T).card : ℝ) = (A \ T).card + ((S \ T) \ A).card := by
    rw [← card_inter_add_card_sdiff (S \ T) A]
    have : (S \ T) ∩ A = A \ T := by
      ext i
      simp only [mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hA h.1, h.2⟩, h.1⟩⟩
    rw [this]
    push_cast
    ring
  rw [slack, h1, h2, h4, h3]
  ring

/-- The centre of a face lies in the permutohedron. -/
theorem faceCenter_mem (hT : T ⊆ S) : faceCenter S T ∈ permutohedron S := by
  refine mem_permutohedron_iff.2 ⟨fun i hi => ?_, ?_, fun A hA => ?_⟩
  · rw [faceCenter, if_neg fun h => hi (hT h), if_neg hi]
  · rw [slack_faceCenter Subset.rfl, sdiff_eq_empty_iff_subset.2 hT,
      sdiff_eq_empty_iff_subset.2 (sdiff_subset : S \ T ⊆ S)]
    simp
  · rw [slack_faceCenter hA]
    positivity

/-- At the centre of the face of `T` the slack of `T` is zero. -/
theorem slack_faceCenter_self (hT : T ⊆ S) : slack (faceCenter S T) T = 0 := by
  rw [slack_faceCenter hT]
  simp

/-- At the centre of the face of `T` all other slacks are at least one half. -/
theorem half_le_slack_faceCenter (hA : A ⊆ S) (hA0 : A ≠ ∅) (hAT : A ≠ T)
    (hAS : A ≠ S) : 1 / 2 ≤ slack (faceCenter S T) A := by
  rw [slack_faceCenter hA]
  suffices h : 1 ≤ (A ∩ T).card * (T \ A).card + (A \ T).card * ((S \ T) \ A).card +
      2 * (A \ T).card * (T \ A).card by
    have h' : (1 : ℝ) ≤ (A ∩ T).card * (T \ A).card + (A \ T).card * ((S \ T) \ A).card +
      2 * (A \ T).card * (T \ A).card := by exact_mod_cast h
    linarith
  by_cases h1 : A ⊆ T
  · have h2 : 0 < (T \ A).card := card_pos.2 (sdiff_nonempty.2 fun h => hAT (h1.antisymm h))
    have h3 : 0 < (A ∩ T).card := by
      rw [inter_eq_left.2 h1]
      exact card_pos.2 (nonempty_iff_ne_empty.2 hA0)
    have := Nat.mul_pos h3 h2
    omega
  · have h2 : 0 < (A \ T).card := card_pos.2 (sdiff_nonempty.2 h1)
    by_cases h3 : T ⊆ A
    · have h4 : 0 < ((S \ T) \ A).card := by
        refine card_pos.2 ?_
        obtain ⟨i, hi, hiA⟩ := not_subset.1 fun h : S ⊆ A => hAS (hA.antisymm h)
        exact ⟨i, mem_sdiff.2 ⟨mem_sdiff.2 ⟨hi, fun h => hiA (h3 h)⟩, hiA⟩⟩
      have := Nat.mul_pos h2 h4
      omega
    · have h4 : 0 < (T \ A).card := card_pos.2 (sdiff_nonempty.2 h3)
      have := Nat.mul_pos h2 h4
      rw [mul_assoc]
      omega

/-- **Distance to a face.**  Every point `x` of a permutohedron has a point of the face of `T`
within a distance that is bounded by a multiple of the slack of `T` at `x`. -/
theorem exists_dist_face_le [Fintype ι] (hT : T ⊆ S) (hT0 : T.Nonempty) (hTS : T ≠ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ permutohedron S, ∃ y ∈ permutohedron S, slack y T = 0 ∧
      ‖x - y‖ ≤ C * slack x T := by
  obtain ⟨M, hM⟩ := (isCompact_permutohedron S).isBounded.exists_norm_le
  obtain ⟨M', hM'⟩ := (isCompact_permutohedron S).bddAbove_image
    (f := fun x => slack x T) continuous_slack.continuousOn
  have hc := faceCenter_mem hT
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hc)
  have hm : (S \ T).Nonempty := sdiff_nonempty.2 fun h => hTS (hT.antisymm h)
  have ht1 : (1 : ℝ) ≤ T.card := by exact_mod_cast card_pos.2 hT0
  have hm1 : (1 : ℝ) ≤ (S \ T).card := by exact_mod_cast card_pos.2 hm
  refine ⟨1 + 2 * (M' + M + M), ?_, fun x hx => ?_⟩
  · have : 0 ≤ M' := (slack_nonneg hc hT).trans (hM' ⟨_, hc, rfl⟩)
    positivity
  set s := slack x T with hs
  have hs0 : 0 ≤ s := slack_nonneg hx hT
  have hsM : s ≤ M' := hM' ⟨x, hx, rfl⟩
  -- correct the sums over `T` and over the rest
  set w : ι → ℝ := fun i => if i ∈ T then -(s / T.card) else if i ∈ S then s / (S \ T).card else 0
    with hw
  have hwn : ‖w‖ ≤ s := by
    refine (pi_norm_le_iff_of_nonneg hs0).2 fun i => ?_
    simp only [hw]
    split_ifs
    · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      exact div_le_self hs0 ht1
    · rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self hs0 hm1
    · simpa using hs0
  have hwA : ∀ A ⊆ S, ∑ i ∈ A, w i = (A \ T).card * (s / (S \ T).card) -
      (A ∩ T).card * (s / T.card) := by
    intro A hA
    have e1 : ∀ i ∈ A ∩ T, w i = -(s / T.card) := fun i hi => if_pos (mem_inter.1 hi).2
    have e2 : ∀ i ∈ A \ T, w i = s / (S \ T).card := fun i hi =>
      (if_neg (Finset.mem_sdiff.1 hi).2).trans (if_pos (hA (Finset.mem_sdiff.1 hi).1))
    rw [← sum_inter_add_sum_sdiff A T, sum_congr rfl e1, sum_congr rfl e2, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hge : ∀ A ⊆ S, -s ≤ slack (x + w) A := by
    intro A hA
    rw [slack_add, hwA A hA]
    have h1 := slack_nonneg hx hA
    have h2 : (A ∩ T).card * (s / T.card) ≤ s := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card inter_subset_right) hs0
    have h3 : 0 ≤ (A \ T).card * (s / (S \ T).card) := by positivity
    linarith
  have hTw : slack (x + w) T = 0 := by
    rw [slack_add, hwA T hT, inter_self, Finset.sdiff_self, card_empty, Nat.cast_zero, zero_mul,
      zero_sub, mul_div_cancel₀ _ (by positivity), ← hs, add_neg_cancel]
  have hSw : slack (x + w) S = 0 := by
    rw [slack_add, hwA S Subset.rfl, inter_eq_right.2 hT, mul_div_cancel₀ _ (by positivity),
      mul_div_cancel₀ _ (by positivity), slack_self hx, sub_self, add_zero]
  -- move towards the centre of the face
  set μ : ℝ := 2 * s / (1 + 2 * s) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 2 * s := div_le_self (by positivity) (by linarith)
  have hμs : (1 - μ) * s = μ / 2 := by
    rw [hμ]
    field_simp
    ring
  have hμ2 : 0 ≤ 1 - μ := by
    rw [hμ, sub_nonneg, div_le_one (by positivity)]
    linarith
  have hsum : 1 - μ + μ = 1 := by ring
  refine ⟨(1 - μ) • (x + w) + μ • faceCenter S T, mem_permutohedron_iff.2 ⟨fun i hi => ?_, ?_,
    fun A hA => ?_⟩, ?_, ?_⟩
  · have hiT : i ∉ T := fun h => hi (hT h)
    simp [hx.1 i hi, hc.1 i hi, hw, hi, hiT]
  · rw [slack_combo hsum, hSw, slack_self hc, mul_zero, mul_zero, add_zero]
  · rw [slack_combo hsum]
    by_cases hA0 : A = ∅
    · rw [hA0, slack_empty, slack_empty, mul_zero, mul_zero, add_zero]
    by_cases hAT : A = T
    · rw [hAT, hTw, slack_faceCenter_self hT, mul_zero, mul_zero, add_zero]
    by_cases hAS : A = S
    · rw [hAS, hSw, slack_self hc, mul_zero, mul_zero, add_zero]
    have h1 := mul_le_mul_of_nonneg_left (hge A hA) hμ2
    have h2 := mul_le_mul_of_nonneg_left (half_le_slack_faceCenter hA hA0 hAT hAS) hμ0
    linarith
  · rw [slack_combo hsum, hTw, slack_faceCenter_self hT, mul_zero, mul_zero, add_zero]
  · have h1 : x - ((1 - μ) • (x + w) + μ • faceCenter S T) =
        μ • (x + w - faceCenter S T) - w := by
      module
    have h2 : ‖x + w - faceCenter S T‖ ≤ M' + M + M := by
      calc ‖x + w - faceCenter S T‖ ≤ ‖x + w‖ + ‖faceCenter S T‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖w‖ + ‖faceCenter S T‖ := by gcongr; exact norm_add_le _ _
        _ ≤ M + M' + M := by gcongr <;> [exact hM x hx; exact hwn.trans hsM; exact hM _ hc]
        _ = M' + M + M := by ring
    rw [h1]
    calc ‖μ • (x + w - faceCenter S T) - w‖ ≤ ‖μ • (x + w - faceCenter S T)‖ + ‖w‖ :=
          norm_sub_le _ _
      _ ≤ 2 * s * (M' + M + M) + s := by
          rw [norm_smul, Real.norm_of_nonneg hμ0]
          gcongr
      _ = (1 + 2 * (M' + M + M)) * s := by ring

end Face

end StatementNotions.KhovanovFlow
