/-
Parameters for which all Young diagrams form a walk rule.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Generic
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Rule

/-!
# Generic parameters

* `StatementNotions.IsGeneric`: different integers have different contents, and the step back along
  a content is never a content.
* `StatementNotions.isGeneric_iff_of_eta_ne_zero`: for `q ≠ ±1` this says that `q` is not a root of
  unity and `r` is not, up to sign, a power of `q`.
* `StatementNotions.isGeneric_iff_of_eta_eq_zero`: for `q = ±1` it says that the loop value is not
  an integer.
* `StatementNotions.IsGeneric.isRegular_univ`: then the set of all diagrams is regular.
-/

namespace StatementNotions

open TubaWenzl Finset

universe u

/-- The parameters of the categories whose labels are all Young diagrams: different integers have
different contents, and the step back along a content is never a content. -/
structure IsGeneric {k : Type u} [Field k] (P : Param k) : Prop where
  content_injective : Function.Injective P.content
  conj_content_ne : ∀ a b : ℤ, P.conj (P.content a) ≠ P.content b

variable {k : Type u} [Field k] {P : Param k}

/-- For `q - q⁻¹ ≠ 0` the step back along the content `a` is the content `b` exactly when `r` is
`± q ^ (-a - b)`. -/
theorem conj_content_eq_iff (hη : P.eta ≠ 0) (a b : ℤ) :
    P.conj (P.content a) = P.content b ↔
      (P.r : k) = (P.q : k) ^ (-a - b) ∨ (P.r : k) = -(P.q : k) ^ (-a - b) := by
  have hq := P.q.ne_zero
  have hr := P.r.ne_zero
  have hinj : P.conj (P.content a) = P.content b ↔
      P.scale (P.conj (P.content a)) = P.scale (P.content b) := by
    simp only [Param.scale, add_right_inj, mul_right_inj' hη]
  have e : ((P.q : k) ^ (-a - b)) ^ 2 * ((P.q : k) ^ (2 * a) * (P.q : k) ^ (2 * b)) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq, ← zpow_add₀ hq,
      show (-a - b) * (2 : ℕ) + (2 * a + 2 * b) = 0 by push_cast; ring, zpow_zero]
  rw [hinj, P.scale_conj (P.scale_content_ne_zero a), P.scale_content, P.scale_content,
    ← sq_eq_sq_iff_eq_or_eq_neg, eq_inv_of_mul_eq_one_left e, inv_pow, mul_inv,
    div_eq_iff (zpow_ne_zero _ hq), ← mul_inv, mul_comm, inv_eq_iff_eq_inv]

/-- For `q - q⁻¹ ≠ 0` parameters are generic exactly when `q` is not of finite order and `r` is
not `± q ^ n`. -/
theorem isGeneric_iff_of_eta_ne_zero [CharZero k] (hη : P.eta ≠ 0) :
    IsGeneric P ↔ ¬IsOfFinOrder (P.q : k) ∧
      ∀ n : ℤ, (P.r : k) ≠ (P.q : k) ^ n ∧ (P.r : k) ≠ -(P.q : k) ^ n := by
  refine ⟨fun h => ⟨fun hfin => ?_, fun n => ?_⟩, fun h => ⟨?_, fun a b => ?_⟩⟩
  · obtain ⟨n, hn, hqn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    refine absurd (@h.content_injective n 0 ?_) (by exact_mod_cast hn.ne')
    refine mul_left_cancel₀ hη (add_left_cancel (a := 1) ?_)
    change P.scale _ = P.scale _
    rw [P.scale_content, P.scale_content, mul_zero, zpow_zero, mul_comm, zpow_mul, zpow_natCast,
      hqn, one_zpow]
  · have := h.conj_content_ne (-n) 0
    rw [Ne, conj_content_eq_iff hη, not_or, neg_neg, sub_zero] at this
    exact this
  · exact P.content_injective (Or.inr (Or.inr h.1))
  · rw [Ne, conj_content_eq_iff hη, not_or]
    exact h.2 _

/-- For `q - q⁻¹ = 0` parameters are generic exactly when the loop value is not an integer. -/
theorem isGeneric_iff_of_eta_eq_zero [CharZero k] (hη : P.eta = 0) :
    IsGeneric P ↔ ∀ n : ℤ, P.d ≠ n := by
  have hq : (P.q : k) * P.q = 1 := by
    have h := sub_eq_zero.1 hη
    nth_rw 2 [h]
    exact mul_inv_cancel₀ P.q.ne_zero
  have hr : (P.r : k) * P.r = 1 := by
    have h := P.skein
    rw [← Param.eta, hη, zero_mul, sub_eq_zero] at h
    nth_rw 2 [h]
    exact mul_inv_cancel₀ P.r.ne_zero
  have hconj : ∀ a b : ℤ, P.conj (P.content a) = P.content b ↔
      P.d = 1 - (a + b) * ((P.q : k) * P.r) := fun a b => by
    rw [P.content_of_eta_eq_zero hη, P.content_of_eta_eq_zero hη, Param.conj, hη, zero_mul,
      add_zero, div_one, ← eq_inv_of_mul_eq_one_left hr]
    constructor <;> intro e
    · linear_combination -(P.r : k) * e - (P.d - 1) * hr
    · linear_combination -(P.r : k) * e + (a + b) * (P.q : k) * hr
  have hqr : (P.q : k) * P.r = 1 ∨ (P.q : k) * P.r = -1 :=
    mul_self_eq_one_iff.1 (by linear_combination (P.r : k) * P.r * hq + hr)
  refine ⟨fun h n hn => ?_, fun h => ⟨fun a b e => ?_, fun a b e => ?_⟩⟩
  · rcases hqr with e | e
    · exact h.conj_content_ne (1 - n) 0 ((hconj _ _).2 (by rw [e, hn]; push_cast; ring))
    · exact h.conj_content_ne (n - 1) 0 ((hconj _ _).2 (by rw [e, hn]; push_cast; ring))
  · rw [P.content_of_eta_eq_zero hη, P.content_of_eta_eq_zero hη] at e
    exact Int.cast_injective (mul_right_cancel₀ P.q.ne_zero e)
  · rw [hconj] at e
    rcases hqr with e' | e'
    · exact h (1 - (a + b)) (by rw [e, e']; push_cast; ring)
    · exact h (1 + (a + b)) (by rw [e, e']; push_cast; ring)

namespace IsGeneric

variable (h : IsGeneric P)
include h

/-- The steps from a diagram have different eigenvalues. -/
theorem injOn_node (μ : YoungDiagram) : Set.InjOn (P.node μ) (steps μ) := by
  rintro (i | i) hi (j | j) hj e <;>
    simp only [mem_coe, steps, inl_mem_disjSum, inr_mem_disjSum] at hi hj <;>
    simp only [Param.node, Sum.elim_inl, Sum.elim_inr] at e
  · exact congrArg _ (addContent_injective μ (h.content_injective e))
  · exact (h.conj_content_ne _ _ e.symm).elim
  · exact (h.conj_content_ne _ _ e).elim
  · have e' := congrArg P.conj e
    rw [P.conj_conj (P.scale_content_ne_zero _), P.conj_conj (P.scale_content_ne_zero _)] at e'
    exact congrArg _ (remContent_injective μ (h.content_injective e'))

/-- **All diagrams.** For generic parameters the set of all Young diagrams is regular. -/
theorem isRegular_univ : P.IsRegular Set.univ := by
  refine .of_injOn (Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _) (fun μ _ => h.injOn_node μ)
    (fun _ _ _ _ hi => (hi (Set.mem_univ _)).elim) (fun μ _ i hi _ => Or.inr ⟨?_, ?_, ?_⟩)
    fun _ _ _ _ _ _ _ _ e => h.content_injective e
  · rintro (j | j) hj e <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hj <;>
      simp only [Param.node, Sum.elim_inl, Sum.elim_inr] at e
    · exact h.conj_content_ne _ _ e.symm
    · have e' := congrArg P.conj e
      rw [P.conj_conj (P.scale_content_ne_zero _), P.conj_conj (P.scale_content_ne_zero _)] at e'
      exact addContent_ne_remContent hi hj (h.content_injective e').symm
  · rw [← P.content_add_one]
    exact h.conj_content_ne _ _
  · rw [← P.content_sub_one]
    exact h.conj_content_ne _ _

end IsGeneric

end StatementNotions
