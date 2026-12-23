/-
The boundary of a permutohedron is cofibred.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces
import Canon.Lemmas.Topology.Cofibred
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The boundary of a permutohedron is cofibred

A permutohedron is the union of the segments from its centre to its boundary, so the points near the
boundary can be moved into it along these segments.

## Main definitions

* `StatementNotions.KhovanovFlow.facets S`: the union of the facets of the permutohedron on `S`.

## Main results

* `StatementNotions.KhovanovFlow.cofibred_of_radial`: the boundary of a set that is the union of
  segments from a centre to its boundary is cofibred.
* `StatementNotions.KhovanovFlow.cofibred_facets`: the union of the facets is cofibred.
-/

open Finset Topology unitInterval

namespace StatementNotions.KhovanovFlow

/-- **Radial boundaries are cofibred.**  Let `P` be a set in a vector space, `c` a point and `m` a
continuous nonnegative function on `P` such that the ray from `c` through a point `p` of `P` leaves
`P` at the point `c + (p - c) / (1 - m p)`, where `m` is zero.  Then the set of the zeros of `m` is
cofibred in `P`. -/
theorem cofibred_of_radial {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {P : Set V} {c : V} {m : P → ℝ}
    (hm : Continuous m) (hm0 : ∀ p, 0 ≤ m p)
    (hmem : ∀ (p : P) (r : ℝ), 0 ≤ r → r * (1 - m p) ≤ 1 → c + r • ((p : V) - c) ∈ P)
    (hzero : ∀ (p q : P) (r : ℝ), 0 ≤ r → r * (1 - m p) = 1 → (q : V) = c + r • ((p : V) - c) →
      m q = 0) : Cofibred {p : P | m p = 0} := by
  -- the factor by which a point is moved away from the centre
  set r : P × I → ℝ := fun z => (1 + 2 * z.2) / max 1 ((1 + 2 * z.2) * (1 - m z.1)) with hr
  have hmax : ∀ z : P × I, 0 < max 1 ((1 + 2 * (z.2 : ℝ)) * (1 - m z.1)) := fun z =>
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hr0 : ∀ z, 0 ≤ r z := fun z =>
    div_nonneg (by have := z.2.2.1; positivity) (hmax z).le
  have hr1 : ∀ z, r z * (1 - m z.1) ≤ 1 := fun z => by
    rw [hr, div_mul_eq_mul_div, div_le_one (hmax z)]
    exact le_max_right _ _
  have hrc : Continuous r := by
    refine Continuous.div (by fun_prop) ?_ fun z => (hmax z).ne'
    have h : Continuous fun z : P × I => m z.1 := hm.comp continuous_fst
    fun_prop
  have hc := continuous_clampI
  refine ⟨⟨fun p => clampI (3 / 2 * m p), by fun_prop⟩,
    ⟨fun z => ⟨c + r z • ((z.1 : V) - c), hmem z.1 _ (hr0 z) (hr1 z)⟩, by fun_prop⟩, fun p => ?_,
    fun p hp t => ?_, fun p => ?_, fun p t ht => ?_⟩
  · have h : r (p, 0) = 1 := by
      have h1 : max 1 (1 - m p) = 1 := max_eq_left (by linarith [hm0 p])
      simp [hr, h1]
    refine Subtype.ext ?_
    change c + r (p, 0) • ((p : V) - c) = p
    rw [h, one_smul, add_sub_cancel]
  · have hp' : m p = 0 := hp
    have h : r (p, t) = 1 := by
      have ht := t.2.1
      have h1 : max 1 (1 + 2 * (t : ℝ)) = 1 + 2 * t := max_eq_right (by linarith)
      have h2 : (1 + 2 * (t : ℝ)) ≠ 0 := by positivity
      simp [hr, hp', h1, h2]
    refine Subtype.ext ?_
    change c + r (p, t) • ((p : V) - c) = p
    rw [h, one_smul, add_sub_cancel]
  · change clampI (3 / 2 * m p) = 0 ↔ m p = 0
    rw [clampI_eq_zero_iff]
    exact ⟨fun h => le_antisymm (by linarith) (hm0 p), fun h => by rw [h, mul_zero]⟩
  · have h1 : (clampI (3 / 2 * m p) : ℝ) < t := ht
    rw [coe_clampI] at h1
    have ht1 := t.2.2
    have ht0 := t.2.1
    have h2 : 3 / 2 * m p < t := by
      by_contra h
      exact absurd h1 (not_lt.2 ((le_min ht1 (not_lt.1 h)).trans (le_max_right _ _)))
    have h3 : 1 ≤ (1 + 2 * (t : ℝ)) * (1 - m p) := by nlinarith [hm0 p]
    refine hzero p _ (r (p, t)) (hr0 _) ?_ rfl
    rw [hr]
    dsimp only
    rw [max_eq_right h3, div_mul_eq_mul_div, div_self (by linarith)]

variable {ι : Type*} [DecidableEq ι]

/-- The union of the facets of the permutohedron on `S`. -/
def facets (S : Finset ι) : Set (permutohedron S) :=
  {p | ∃ T ⊂ S, T.Nonempty ∧ slack (p : ι → ℝ) T = 0}

/-- **The boundary of a permutohedron is cofibred.** -/
theorem cofibred_facets (S : Finset ι) : Cofibred (facets S) := by
  by_cases hJ : {T ∈ S.ssubsets | T.Nonempty}.Nonempty
  swap
  · have h : facets S = ∅ := Set.eq_empty_of_forall_notMem fun p ⟨T, hT, hT0, _⟩ =>
      hJ ⟨T, mem_filter.2 ⟨mem_ssubsets.2 hT, hT0⟩⟩
    rw [h]
    exact cofibred_empty
  set c : ι → ℝ := faceCenter S ∅ with hc
  have hcS : c ∈ permutohedron S := faceCenter_mem (empty_subset S)
  have hcT : ∀ T ∈ {T ∈ S.ssubsets | T.Nonempty}, 0 < slack c T := fun T hT => by
    obtain ⟨hTS, hT0⟩ := mem_filter.1 hT
    have hTS' := mem_ssubsets.1 hTS
    have h := half_le_slack_faceCenter hTS'.subset hT0.ne_empty hT0.ne_empty hTS'.ne
    linarith
  set m : permutohedron S → ℝ := fun p =>
    {T ∈ S.ssubsets | T.Nonempty}.inf' hJ fun T => slack (p : ι → ℝ) T / slack c T with hm
  have hmT : ∀ p, ∀ T ∈ {T ∈ S.ssubsets | T.Nonempty}, m p ≤ slack (p : ι → ℝ) T / slack c T :=
    fun p T hT => inf'_le _ hT
  have hm0 : ∀ p, 0 ≤ m p := fun p => le_inf' _ _ fun T hT =>
    div_nonneg (slack_nonneg p.2 (mem_ssubsets.1 (mem_filter.1 hT).1).subset) (hcT T hT).le
  have hslack : ∀ (p : permutohedron S) (r : ℝ) (T : Finset ι),
      slack (c + r • ((p : ι → ℝ) - c)) T = slack c T - r * (slack c T - slack (p : ι → ℝ) T) := by
    intro p r T
    have h : c + r • ((p : ι → ℝ) - c) = (1 - r) • c + r • (p : ι → ℝ) := by module
    rw [h, slack_combo (by ring)]
    ring
  have hB : facets S = {p | m p = 0} := by
    ext p
    constructor
    · rintro ⟨T, hT, hT0, hpT⟩
      have h := hmT p T (mem_filter.2 ⟨mem_ssubsets.2 hT, hT0⟩)
      rw [hpT, zero_div] at h
      exact le_antisymm h (hm0 p)
    · intro hp
      obtain ⟨T, hT, h⟩ := exists_mem_eq_inf' hJ fun T => slack (p : ι → ℝ) T / slack c T
      have h1 : slack (p : ι → ℝ) T / slack c T = 0 := h.symm.trans hp
      exact ⟨T, mem_ssubsets.1 (mem_filter.1 hT).1, (mem_filter.1 hT).2,
        (div_eq_zero_iff.1 h1).resolve_right (hcT T hT).ne'⟩
  rw [hB]
  refine cofibred_of_radial (c := c) ?_ hm0 (fun p r hr h => ?_) fun p q r hr h hq => ?_
  · refine Continuous.finset_inf'_apply hJ fun T _ => ?_
    exact (continuous_slack.comp continuous_subtype_val).div_const _
  · refine mem_permutohedron_iff.2 ⟨fun i hi => ?_, ?_, fun T hT => ?_⟩
    · simp [hcS.1 i hi, p.2.1 i hi]
    · rw [hslack, slack_self hcS, slack_self p.2, sub_self, mul_zero, sub_zero]
    · rw [hslack]
      by_cases h0 : T = ∅
      · simp [h0, slack_empty]
      by_cases h1 : T = S
      · rw [h1, slack_self hcS, slack_self p.2, sub_self, mul_zero, sub_zero]
      have hTJ : T ∈ {T ∈ S.ssubsets | T.Nonempty} :=
        mem_filter.2 ⟨mem_ssubsets.2 (hT.ssubset_of_ne h1), nonempty_iff_ne_empty.2 h0⟩
      have h2 := (le_div_iff₀ (hcT T hTJ)).1 (hmT p T hTJ)
      nlinarith [hcT T hTJ, mul_le_mul_of_nonneg_left h2 hr]
  · obtain ⟨T, hT, h1⟩ := exists_mem_eq_inf' hJ fun T => slack (p : ι → ℝ) T / slack c T
    have h2 : m p * slack c T = slack (p : ι → ℝ) T := by
      rw [hm]
      dsimp only
      rw [h1, div_mul_cancel₀ _ (hcT T hT).ne']
    have h3 := hmT q T hT
    rw [hq, hslack, ← h2] at h3
    have h4 : slack c T - r * (slack c T - m p * slack c T) = 0 := by
      linear_combination -slack c T * h
    rw [h4, zero_div] at h3
    exact le_antisymm h3 (hm0 q)

end StatementNotions.KhovanovFlow
