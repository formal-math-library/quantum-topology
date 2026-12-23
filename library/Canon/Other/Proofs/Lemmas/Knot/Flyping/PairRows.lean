import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rows that are differences of two coordinate vectors

Integer rows of sum zero whose Gram matrix is the Laplacian of a multigraph are, up to sign, the
edges of the graph once their number is bounded by a matrix that they meet with short rows. This
is the linear algebra of the rigidity step in the proof of the flyping theorem.
-/

namespace Canon.Flyping

open Finset

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- An integer vector of sum zero that is not zero has square length at least two. -/
theorem two_le_sum_sq {f : β → ℤ} (h : ∑ x, f x = 0) (hf : f ≠ 0) : 2 ≤ ∑ x, f x ^ 2 := by
  obtain ⟨r, hr : f r ≠ 0⟩ := Function.ne_iff.1 hf
  obtain ⟨r', hr', hne⟩ : ∃ r', f r' ≠ 0 ∧ r' ≠ r := by
    by_contra hc
    push Not at hc
    exact hr (by rw [← h, Fintype.sum_eq_single r fun x hx => by_contra fun h' => hx (hc x h')])
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ {r, r'})
    (f := fun x => f x ^ 2) fun _ _ _ => sq_nonneg _
  rw [sum_pair (Ne.symm hne)] at hle
  have h1 : 0 < f r ^ 2 := pow_two_pos_of_ne_zero hr
  have h2 : 0 < f r' ^ 2 := pow_two_pos_of_ne_zero hr'
  linarith

/-- The difference of two different coordinate vectors. -/
def IsPair (f : β → ℤ) : Prop :=
  ∃ r r', r ≠ r' ∧ f = Pi.single r 1 - Pi.single r' 1

/-- An integer vector of sum zero and square length two is a difference of two coordinate
vectors. -/
theorem isPair_of_sum_sq_eq_two {f : β → ℤ} (h : ∑ x, f x = 0) (h2 : ∑ x, f x ^ 2 = 2) :
    IsPair f := by
  obtain ⟨r, -, hr⟩ : ∃ r ∈ univ, 0 < f r := by
    refine exists_pos_of_sum_zero_of_exists_nonzero _ h ?_
    by_contra hc
    push Not at hc
    simp [hc] at h2
  have hone : f r = 1 := by
    have hle := single_le_sum (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
    simp only [h2] at hle
    nlinarith
  have hrest : ∑ x ∈ univ.erase r, f x = -1 ∧ ∑ x ∈ univ.erase r, f x ^ 2 = 1 := by
    have e1 := add_sum_erase univ f (mem_univ r)
    have e2 := add_sum_erase univ (fun x => f x ^ 2) (mem_univ r)
    simp only [hone, h, h2, one_pow] at e1 e2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r', hr', hneg⟩ : ∃ r' ∈ univ.erase r, f r' < 0 := by
    by_contra hc
    push Not at hc
    have := sum_nonneg hc
    omega
  have hsq : f r' = -1 ∧ ∀ x ∈ (univ.erase r).erase r', f x = 0 := by
    have e := add_sum_erase (univ.erase r) (fun x => f x ^ 2) hr'
    have hnn : 0 ≤ ∑ x ∈ (univ.erase r).erase r', f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [hrest.2] at e
    have he : f r' = -1 := by nlinarith
    refine ⟨he, fun x hx => pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_⟩
    exact (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (by simp [he] at e; simpa) x hx
  have hne : r ≠ r' := fun e => (Finset.mem_erase.1 hr').1 e.symm
  refine ⟨r, r', hne, funext fun x => ?_⟩
  rcases eq_or_ne x r with rfl | hx
  · simp [hone, hne]
  rcases eq_or_ne x r' with rfl | hx'
  · simp [hsq.1, hx]
  · simp [hsq.2 x (by simp [hx, hx']), hx, hx']

omit [Fintype β] in
/-- Of two different entries of a difference of coordinate vectors the product is `-1` when both
are entries that do not vanish. -/
theorem IsPair.mul_eq {f : β → ℤ} (hf : f = 0 ∨ IsPair f) {s s' : β} (hs : s ≠ s') :
    f s * f s' = if f s * f s' = 0 then 0 else -1 := by
  rcases hf with rfl | ⟨r, r', hr, rfl⟩
  · simp
  · simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp_all

omit [Fintype β] in
/-- The residue vector modulo two of a difference of coordinate vectors determines its two
places. -/
theorem IsPair.cast_eq_iff {f : β → ℤ} (hf : f = 0 ∨ IsPair f) {s s' : β} (hs : s ≠ s') :
    (fun x => (f x : ZMod 2)) = Pi.single s 1 + Pi.single s' 1 ↔ f s * f s' ≠ 0 := by
  constructor
  · intro h
    have h1 := congrFun h s
    have h2 := congrFun h s'
    simp [hs, Ne.symm hs] at h1 h2
    exact mul_ne_zero (fun e => by simp [e] at h1) fun e => by simp [e] at h2
  · rcases hf with rfl | ⟨r, r', hr, rfl⟩
    · simp
    intro h
    have hcase : (s = r ∧ s' = r') ∨ (s = r' ∧ s' = r) := by
      simp only [Pi.sub_apply, Pi.single_apply] at h
      split_ifs at h <;> simp_all
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Pi.single_apply]
      split_ifs <;> simp_all
    · simp only [Pi.single_apply]
      split_ifs <;> simp_all

section Rigidity

variable {α γ π : Type*} [Fintype α] [Fintype γ] {M : α → β → ℤ} {I : α → π → ℤ} {X : π → β → ℤ}
  {u w : γ → β}

/-- The difference of the coordinate vectors at the two ends of an edge has sum zero. -/
theorem sum_single_sub_single (x y : β) :
    ∑ z, (Pi.single x 1 - Pi.single y 1 : β → ℤ) z = 0 := by
  simp [Finset.sum_sub_distrib]

/-- The product of the difference of two coordinate vectors with a row. -/
theorem sum_single_sub_single_mul (f : β → ℤ) (x y : β) :
    ∑ z, (Pi.single x 1 - Pi.single y 1 : β → ℤ) z * f z = f x - f y := by
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

/-- The difference of two different coordinate vectors has square length two. -/
theorem sum_sq_single_sub_single {x y : β} (h : x ≠ y) :
    ∑ z, (Pi.single x 1 - Pi.single y 1 : β → ℤ) z ^ 2 = 2 := by
  simp only [sq]
  rw [sum_single_sub_single_mul]
  simp [h, h.symm]

/-- Rows of sum zero that have, against a separating matrix, the products of the edges of a
graph have the Laplacian of the graph as Gram matrix. -/
theorem gram_eq (hM : ∀ a, ∑ x, M a x = 0) (hMX : ∀ a i, ∑ x, M a x * X i x = I a i)
    (hIM : ∀ i x, ∑ a, I a i * M a x =
      ∑ c, (X i (u c) - X i (w c)) * ((Pi.single (u c) 1 - Pi.single (w c) 1 : β → ℤ) x))
    (hsep : ∀ v : β → ℤ, ∑ x, v x = 0 → (∀ i, ∑ x, v x * X i x = 0) → v = 0) (y x : β) :
    ∑ a, M a x * M a y = ∑ c, (Pi.single (u c) 1 - Pi.single (w c) 1 : β → ℤ) x *
      (Pi.single (u c) 1 - Pi.single (w c) 1 : β → ℤ) y := by
  set d : γ → β → ℤ := fun c => Pi.single (u c) 1 - Pi.single (w c) 1
  have hd0 : ∀ c, ∑ x, d c x = 0 := fun c => sum_single_sub_single _ _
  have hdX : ∀ c i, ∑ x, d c x * X i x = X i (u c) - X i (w c) := fun c i =>
    sum_single_sub_single_mul _ _ _
  refine sub_eq_zero.1 (congrFun (hsep (fun x => ∑ a, M a x * M a y - ∑ c, d c x * d c y)
    ?_ fun i => ?_) x)
  · rw [Finset.sum_sub_distrib]
    have eA : ∑ x, ∑ a, M a x * M a y = 0 := by
      rw [Finset.sum_comm]; simp [← Finset.sum_mul, hM]
    have eC : ∑ x, ∑ c, d c x * d c y = 0 := by
      rw [Finset.sum_comm]; simp [← Finset.sum_mul, hd0]
    rw [eA, eC, sub_zero]
  · simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have eA : ∑ x, ∑ a, M a x * M a y * X i x = ∑ a, I a i * M a y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hMX a i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    have eC : ∑ x, ∑ c, d c x * d c y * X i x = ∑ c, (X i (u c) - X i (w c)) * d c y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hdX c i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [eA, eC, sub_eq_zero]
    exact hIM i y

/-- Under the hypotheses of `gram_eq`, with the rows of `I` of square length at most two and no
loops, every row that is not zero is a difference of two coordinate vectors. -/
theorem eq_zero_or_isPair [Fintype π] (hM : ∀ a, ∑ x, M a x = 0)
    (hMX : ∀ a i, ∑ x, M a x * X i x = I a i)
    (hIM : ∀ i x, ∑ a, I a i * M a x =
      ∑ c, (X i (u c) - X i (w c)) * ((Pi.single (u c) 1 - Pi.single (w c) 1 : β → ℤ) x))
    (hI : ∀ a, ∑ i, I a i ^ 2 ≤ 2) (hne : ∀ c, u c ≠ w c)
    (hX : ∀ x y, ∑ i, X i x = ∑ i, X i y)
    (hsep : ∀ v : β → ℤ, ∑ x, v x = 0 → (∀ i, ∑ x, v x * X i x = 0) → v = 0) (a₀ : α) :
    M a₀ = 0 ∨ IsPair (M a₀) := by
  classical
  set d : γ → β → ℤ := fun c => Pi.single (u c) 1 - Pi.single (w c) 1 with hd
  have hd0 : ∀ c, ∑ x, d c x = 0 := fun c => sum_single_sub_single _ _
  have hdX : ∀ c i, ∑ x, d c x * X i x = X i (u c) - X i (w c) := fun c i =>
    sum_single_sub_single_mul _ _ _
  have gram : ∀ y x, ∑ a, M a x * M a y = ∑ c, d c x * d c y := gram_eq hM hMX hIM hsep
  have hd2 : ∀ c, ∑ x, d c x ^ 2 = 2 := fun c => sum_sq_single_sub_single (hne c)
  have hdiag : ∑ a, ∑ x, M a x ^ 2 = 2 * (Fintype.card γ : ℤ) := by
    rw [Finset.sum_comm]
    simp only [sq, gram]
    rw [Finset.sum_comm]
    simp [← sq, hd2, mul_comm]
  set T := univ.filter fun a => M a ≠ 0 with hT
  have upper : (2 : ℤ) * T.card ≤ ∑ a ∈ T, ∑ x, M a x ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun a ha => two_le_sum_sq (hM a) (mem_filter.1 ha).2)
    simp [mul_comm]
  have hTall : ∑ a ∈ T, ∑ x, M a x ^ 2 = 2 * (Fintype.card γ : ℤ) := by
    rw [← hdiag]
    refine sum_subset (subset_univ _) fun a _ ha => ?_
    simp [show M a = 0 by simpa [hT] using ha]
  have lower : (2 : ℤ) * Fintype.card γ ≤ 2 * T.card := by
    have e : ∑ a, ∑ i, I a i ^ 2 = ∑ c, ∑ i, (X i (u c) - X i (w c)) ^ 2 := by
      rw [Finset.sum_comm, Finset.sum_comm (γ := γ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ a, I a i ^ 2 = ∑ x, X i x * ∑ a, I a i * M a x := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [sq]
            nth_rewrite 2 [← hMX a i]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ c, (X i (u c) - X i (w c)) ^ 2 := by
            simp only [hIM, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [sq]
            nth_rewrite 3 [← hdX c i]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by simp only [hd]; ring
    have l1 : (2 : ℤ) * Fintype.card γ ≤ ∑ a, ∑ i, I a i ^ 2 := by
      rw [e]
      refine le_trans (le_of_eq ?_) (sum_le_sum fun c _ => two_le_sum_sq ?_ fun h0 => ?_)
      · simp [mul_comm]
      · simp [Finset.sum_sub_distrib, hX (u c) (w c)]
      · have := congrFun (hsep (d c) (hd0 c) fun i => by rw [hdX]; exact congrFun h0 i) (u c)
        simp [hd, hne c] at this
    refine l1.trans ?_
    rw [← sum_subset (subset_univ T) (f := fun a => ∑ i, I a i ^ 2) fun a _ ha => ?_]
    · refine (sum_le_sum fun a _ => hI a).trans_eq ?_
      simp [mul_comm]
    · have h0 : M a = 0 := by simpa [hT] using ha
      simp [← hMX a, h0]
  refine or_iff_not_imp_left.2 fun ha => isPair_of_sum_sq_eq_two (hM a₀) ?_
  have hmem : a₀ ∈ T := mem_filter.2 ⟨mem_univ a₀, ha⟩
  have hall := (Finset.sum_eq_sum_iff_of_le (s := T) (f := fun _ => (2 : ℤ))
    (g := fun a => ∑ x, M a x ^ 2) fun a ha => two_le_sum_sq (hM a) (mem_filter.1 ha).2).1 (by
      simp only [sum_const, nsmul_eq_mul]
      linarith)
  exact (hall a₀ hmem).symm

/-- **Rigidity of rows.** Integer rows `M` of sum zero with `M X = I`, whose product with `I` is
that of the edges `u - w` of a graph without loops with `X`, where the rows of `I` have square
length at most two and `X` separates the vectors of sum zero: then the rows of `M` that are not
zero modulo two are, each with its multiplicity, the edges of the graph. -/
theorem card_cast_row_eq [Fintype π] (hM : ∀ a, ∑ x, M a x = 0)
    (hMX : ∀ a i, ∑ x, M a x * X i x = I a i)
    (hIM : ∀ i x, ∑ a, I a i * M a x =
      ∑ c, (X i (u c) - X i (w c)) * ((Pi.single (u c) 1 - Pi.single (w c) 1 : β → ℤ) x))
    (hI : ∀ a, ∑ i, I a i ^ 2 ≤ 2) (hne : ∀ c, u c ≠ w c)
    (hX : ∀ x y, ∑ i, X i x = ∑ i, X i y)
    (hsep : ∀ v : β → ℤ, ∑ x, v x = 0 → (∀ i, ∑ x, v x * X i x = 0) → v = 0)
    (r : β → ZMod 2) (hr : r ≠ 0) :
    Nat.card {a // (fun x => (M a x : ZMod 2)) = r} =
      Nat.card {c // (Pi.single (u c) 1 + Pi.single (w c) 1 : β → ZMod 2) = r} := by
  classical
  set d : γ → β → ℤ := fun c => Pi.single (u c) 1 - Pi.single (w c) 1
  have gram : ∀ y x, ∑ a, M a x * M a y = ∑ c, d c x * d c y := gram_eq hM hMX hIM hsep
  have pairs := eq_zero_or_isPair hM hMX hIM hI hne hX hsep
  have hdp : ∀ c, d c = 0 ∨ IsPair (d c) := fun c => .inr ⟨_, _, hne c, rfl⟩
  have hdc : ∀ c, (fun x => (d c x : ZMod 2)) = Pi.single (u c) 1 + Pi.single (w c) 1 := fun c =>
    (IsPair.cast_eq_iff (hdp c) (hne c)).2 (by simp [d, hne c, (hne c).symm])
  simp only [← hdc]
  -- compare the two counts at the places of `r`
  by_cases hex : ∃ s s', s ≠ s' ∧ r = Pi.single s 1 + Pi.single s' 1
  · obtain ⟨s, s', hs, rfl⟩ := hex
    simp only [IsPair.cast_eq_iff (pairs _) hs, IsPair.cast_eq_iff (hdp _) hs,
      Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have g := gram s' s
    rw [Finset.sum_congr rfl fun a _ => IsPair.mul_eq (pairs a) hs,
      Finset.sum_congr rfl fun c _ => IsPair.mul_eq (hdp c) hs] at g
    simp only [Finset.sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_neg_one,
      neg_inj] at g
    exact_mod_cast g
  · have no : ∀ f : β → ℤ, f = 0 ∨ IsPair f → (fun x => (f x : ZMod 2)) ≠ r := by
      rintro f (rfl | ⟨s, s', hs, rfl⟩) e
      · exact hr (by rw [← e]; funext x; simp)
      · refine hex ⟨s, s', hs, ?_⟩
        rw [← e]
        exact (IsPair.cast_eq_iff (.inr ⟨s, s', hs, rfl⟩) hs).2 (by simp [hs, hs.symm])
    simp [no _ (pairs _), no _ (hdp _)]

end Rigidity

end Canon.Flyping
