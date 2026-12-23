/-
Wick's rule for odd coordinates and the Berezin integral.
-/
import Canon.Lemmas.Checks.CharacterVariety.TwoFormPower
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward
import Canon.Lemmas.FurtherNotions.BVBFV.WickParts
import Canon.Published3.LinearAlgebra.Pfaffian

/-!
# The Berezin integral

The integral of a function of finitely many odd coordinates is the coefficient of their product.
For the weight `exp (i Q / ħ)` of an invertible quadratic form `Q` it gives Wick's rule: up to a
sign that depends on `Q` alone the integral of `exp (i Q / ħ) g` is the Gaussian integral times the
expectation value of `g`.

The integral of a derivative is zero, as a function of odd coordinates vanishes when an argument
occurs twice.  So the integral of a function of order `k` is that of its contraction times `iħ / k`,
by Euler's identity.  For the product of all coordinates this is the Pfaffian of the inverse matrix
times the integral of the weight, which is thus known.

## Main results

* `Supplements.BerezinIntegral.weighted_one`: the integral of the weight.
* `Supplements.BerezinIntegral.exists_sign`: the integral is Wick's rule.
-/

open BVBFV FurtherNotions.WickParts Equiv

universe u

noncomputable section

namespace Supplements.BerezinIntegral

/-- Exchanging two neighbouring members of a family exchanges two neighbouring entries of its
list. -/
theorem ofFn_comp_swap {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) (i : Fin n) :
    ∃ pre post, List.ofFn x = pre ++ x i.castSucc :: x i.succ :: post ∧
      List.ofFn (x ∘ swap i.castSucc i.succ) = pre ++ x i.succ :: x i.castSucc :: post := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · refine ⟨[], List.ofFn fun k : Fin n => x k.succ.succ, ?_, ?_⟩
      · rw [List.ofFn_succ, List.ofFn_succ]
        rfl
      · rw [List.ofFn_succ, List.ofFn_succ]
        have h (k : Fin n) : swap (0 : Fin (n + 2)) 1 k.succ.succ = k.succ.succ :=
          swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h =>
            Fin.succ_ne_zero k (Fin.succ_injective _ h)
        simp [h]
    · obtain ⟨pre, post, h, h'⟩ := ih (x ∘ Fin.succ) i
      refine ⟨x 0 :: pre, post, ?_, ?_⟩
      · rw [List.ofFn_succ]
        exact congrArg (x 0 :: ·) h
      · have h0 : swap i.succ.castSucc i.succ.succ 0 = 0 :=
          swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.succ_ne_zero _).symm
        have h1 : (x ∘ swap i.succ.castSucc i.succ.succ) ∘ Fin.succ =
            (x ∘ Fin.succ) ∘ swap i.castSucc i.succ := by
          funext k
          exact congrArg x (congrFun ((Fin.succ_injective _).swap_comp i.castSucc i.succ) k)
        rw [List.ofFn_succ]
        show (x (swap i.succ.castSucc i.succ.succ 0)) ::
          List.ofFn ((x ∘ swap i.succ.castSucc i.succ.succ) ∘ Fin.succ) = _
        rw [h0, h1, h']
        rfl

/-- A sum over families by their first two members. -/
theorem sum_cons_cons {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ}
    (F : (Fin (n + 2) → α) → M) :
    ∑ x, F x = ∑ x : Fin n → α, ∑ a, ∑ b, F (Fin.cons a (Fin.cons b x)) := by
  have h {k : ℕ} (G : (Fin (k + 1) → α) → M) :
      ∑ x, G x = ∑ x : Fin k → α, ∑ a, G (Fin.cons a x) :=
    ((Fin.consEquiv fun _ => α).sum_comp G).symm.trans (Fintype.sum_prod_type_right _)
  rw [h, h]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-! ### Functions of odd coordinates -/

section Odd

variable {W : GradedSpace.{u}} {f : List W.Point → ℂ} (hW : ∀ i, Odd (W.degree i))
  (hf : f ∈ formalFunctions W ℂ)

include hW hf

/-- A function of odd coordinates changes its sign when two neighbours are exchanged. -/
theorem apply_swap (pre post : List W.Point) (x y : W.Point) :
    f (pre ++ x :: y :: post) = -f (pre ++ y :: x :: post) := by
  rw [hf.2.2, koszulSign, Int.negOnePow_odd _ ((hW _).mul (hW _))]
  simp

/-- A function of odd coordinates changes its sign by that of a permutation of its arguments. -/
theorem apply_ofFn_comp {n : ℕ} (x : Fin n → W.Point) (σ : Perm (Fin n)) :
    f (List.ofFn (x ∘ σ)) = ((Perm.sign σ : ℤ) : ℂ) * f (List.ofFn x) := by
  obtain _ | n := n
  · rw [Subsingleton.elim σ 1]
    simp
  · have h : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      trivial
    induction h using Submonoid.closure_induction generalizing x with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      obtain ⟨pre, post, h, h'⟩ := ofFn_comp_swap x i
      rw [h, h', apply_swap hW hf, Perm.sign_swap i.castSucc_lt_succ.ne]
      simp
    | one => simp
    | mul σ τ _ _ ihσ ihτ =>
      have := ihτ (x ∘ σ)
      rw [Perm.coe_mul, ← Function.comp_assoc, this, ihσ, Perm.sign_mul]
      push_cast
      ring

/-- A function of odd coordinates vanishes when an argument occurs twice. -/
theorem apply_ofFn_eq_zero {n : ℕ} {x : Fin n → W.Point} (hx : ¬Function.Injective x) :
    f (List.ofFn x) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, x a = x b ∧ a ≠ b := by
    simpa [Function.Injective] using hx
  have h := apply_ofFn_comp hW hf x (swap a b)
  have h' : x ∘ swap a b = x := by
    funext k
    rcases eq_or_ne k a with rfl | ha
    · simp [hab]
    rcases eq_or_ne k b with rfl | hb
    · simp [hab]
    simp [swap_apply_of_ne_of_ne ha hb]
  rw [h', Perm.sign_swap hne] at h
  exact self_eq_neg.1 (h.trans (by simp))

end Odd

/-! ### The weight -/

section Lines

variable {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}} {q : Matrix (Fin m) (Fin m) ℝ} {c : ℂ}
  {g : List (W.prod (lineSpace deg)).Point → ℂ}

/-- The coefficient of the product of all coordinates in `exp (c Q) g`. -/
def weighted (q : Matrix (Fin m) (Fin m) ℝ) (c : ℂ) :
    (List (W.prod (lineSpace deg)).Point → ℂ) →ₗ[ℂ] ℂ where
  toFun g := mul (exp (lineQuadratic deg q c W)) g (List.ofFn (linePoint deg W))
  map_add' g h := congrFun (mul_add' _ g h) _
  map_smul' a g := congrFun (mul_smul' a _ g) _

/-- The entries of the inverse matrix times the matrix. -/
theorem sum_inv_mul (hdet : q.det ≠ 0) (r s : Fin m) :
    ∑ t, (q⁻¹ r t : ℂ) * (q t s : ℂ) = if r = s then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul q (Ne.isUnit hdet)) r) s
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

variable [IsEmpty W.Index] (hdeg : ∀ r, Odd (deg r)) (hq : ∀ r s, q r s = -q s r)

include hdeg in
/-- Without parameters all coordinates are odd. -/
theorem odd_degree (i : (W.prod (lineSpace deg)).Index) : Odd ((W.prod (lineSpace deg)).degree i) :=
  match i with
  | Sum.inl i => isEmptyElim i
  | Sum.inr r => hdeg r

omit [IsEmpty W.Index] in
include hdeg hq in
/-- The quadratic form is a formal function. -/
theorem lineQuadratic_mem' :
    lineQuadratic deg q c W ∈ formalFunctions (W.prod (lineSpace deg)) ℂ :=
  lineQuadratic_mem (fun r s => by
    rw [koszulSign, Int.negOnePow_odd _ ((hdeg r).mul (hdeg s)), hq r s]
    simp) c

omit [IsEmpty W.Index] in
include hdeg in
/-- The quadratic form is even. -/
theorem twist_lineQuadratic' (b : ℤ) :
    twist b (lineQuadratic deg q c W) = lineQuadratic deg q c W :=
  twist_lineQuadratic (fun r s _ => (hdeg r).add_odd (hdeg s)) c b

include hdeg hq in
/-- **Integration by parts**: the integral of a derivative is zero. -/
theorem weighted_source_mul (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) (t : Fin m) :
    weighted q c (mul (source q c W t) g) = -weighted q c (insertion (linePoint deg W t) g) := by
  have heven := twist_lineQuadratic' (q := q) (c := c) (W := W) hdeg
  have h0 : mul (exp (lineQuadratic deg q c W)) g
      (linePoint deg W t :: List.ofFn (linePoint deg W)) = 0 := by
    have h := apply_ofFn_eq_zero (odd_degree (W := W) hdeg)
      (mul_mem (exp_mem (lineQuadratic_mem' (c := c) hdeg hq)) hg)
      (x := Fin.cons (linePoint deg W t) (linePoint deg W)) fun h =>
        (Fin.succ_ne_zero t).symm (h (by rw [Fin.cons_zero, Fin.cons_succ]))
    rwa [List.ofFn_cons] at h
  have h1 : insertion (linePoint deg W t) (exp (lineQuadratic deg q c W)) =
      mul (exp (lineQuadratic deg q c W)) (source q c W t) := funext fun l =>
    (exp_cons heven _ l).trans (congrFun (mul_comm_of_even (twist_exp heven) _).symm l)
  rw [mul_cons, twist_exp heven, h1, mul_assoc'] at h0
  exact eq_neg_of_add_eq_zero_left h0

include hdeg in
/-- The product rule for a derivative of the weight times one of a function. -/
theorem source_mul_cons (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) (r t s : Fin m)
    (a : ℝ) (l : List (W.prod (lineSpace deg)).Point) :
    mul (source q c W t) (insertion (linePoint deg W r) g) (⟨Sum.inr s, a⟩ :: l) =
      c * (a * q t s) * g (linePoint deg W r :: l) +
        mul (source q c W t) (insertion (linePoint deg W r) (insertion ⟨Sum.inr s, a⟩ g)) l := by
  have h1 : insertion (⟨Sum.inr s, a⟩ : (W.prod (lineSpace deg)).Point) (source q c W t) =
      (c * (a * q t s : ℂ)) • one := by
    funext k
    obtain _ | ⟨x, k⟩ := k
    · show c * (((1 : ℝ) * a * q t s : ℝ) : ℂ) = _
      simp [one]
    · exact (mul_zero _).symm
  have h2 : twist (deg s) (source (deg := deg) q c W t) = -source q c W t := by
    refine (twist_insertion_of_twist (m := 0) (fun b => by
      rw [twist_lineQuadratic' hdeg, koszulSign_zero_right, one_smul]) (linePoint deg W t)
      (deg s)).trans ?_
    rw [add_zero, koszulSign, show (W.prod (lineSpace deg)).degree (linePoint deg W t).1 = deg t
      from rfl, Int.negOnePow_odd _ ((hdeg s).mul (hdeg t))]
    simp
  have h3 : insertion (⟨Sum.inr s, a⟩ : (W.prod (lineSpace deg)).Point)
      (insertion (linePoint deg W r) g) =
        -insertion (linePoint deg W r) (insertion ⟨Sum.inr s, a⟩ g) :=
    funext fun k => apply_swap (odd_degree (W := W) hdeg) hg [] k _ _
  rw [mul_cons, h1, BVBFV.smul_mul', one_mul', show (W.prod (lineSpace deg)).degree
    (⟨Sum.inr s, a⟩ : (W.prod (lineSpace deg)).Point).1 = deg s from rfl, h2, h3,
    ← neg_one_smul ℂ, ← neg_one_smul ℂ (insertion _ _), BVBFV.smul_mul', mul_smul', smul_smul]
  simp [insertion]

include hdeg in
/-- **Euler's identity**: the sum of the coordinates times the derivatives counts the arguments. -/
theorem sum_source_mul (hdet : q.det ≠ 0)
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    (l : List (W.prod (lineSpace deg)).Point) :
    ∑ r, ∑ t, (q⁻¹ r t : ℂ) * mul (source q c W t) (insertion (linePoint deg W r) g) l =
      c * l.length * g l := by
  induction l generalizing g with
  | nil => simp [source, insertion, lineQuadratic]
  | cons x l ih =>
    match x with
    | ⟨Sum.inl i, _⟩ => exact (IsEmpty.false (α := W.Index) i).elim
    | ⟨Sum.inr s, a⟩ =>
      have key (s : Fin m) (a : ℝ) : ∑ r, ∑ t, (q⁻¹ r t : ℂ) *
          mul (source q c W t) (insertion (linePoint deg W r) g) (⟨Sum.inr s, a⟩ :: l) =
          c * (l.length + 1) * g (⟨Sum.inr s, a⟩ :: l) := by
        have h1 (r : Fin m) : ∑ t, (q⁻¹ r t : ℂ) * (c * (a * q t s) * g (linePoint deg W r :: l)) =
            if r = s then c * (a * g (linePoint deg W r :: l)) else 0 := by
          have := congrArg (· * (c * (a * g (linePoint deg W r :: l)))) (sum_inv_mul hdet r s)
          simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul] at this
          rw [← this]
          exact Finset.sum_congr rfl fun t _ => by ring
        have h2 : g (⟨Sum.inr s, a⟩ :: l) = a * g (linePoint deg W s :: l) :=
          congrFun (insertion_line_smul hg s a) l
        simp only [source_mul_cons hdeg hg, mul_add, Finset.sum_add_distrib,
          ih (insertion_mem hg _), h1]
        rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s), ← h2, insertion]
        ring
      rw [List.length_cons]
      push_cast
      exact key s a

include hdeg hq in
/-- The integral of a function of order `k` and that of its contraction. -/
theorem weighted_eq (hdet : q.det ≠ 0) (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    {k : ℕ} (hk : ∀ l, l.length ≠ k → g l = 0) :
    c * k * weighted q c g = -weighted q c (contraction deg q W g) := by
  have h : ∑ r, ∑ t, (q⁻¹ r t : ℂ) • mul (source q c W t) (insertion (linePoint deg W r) g) =
      (c * k) • g := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_source_mul hdeg hdet hg]
    by_cases hl : l.length = k
    · rw [hl]
    · simp [hk l hl]
  rw [← smul_eq_mul, ← map_smul, ← h, contraction_eq_sum]
  simp only [map_sum, map_smul, weighted_source_mul hdeg hq (insertion_mem hg _), smul_neg,
    Finset.sum_neg_distrib]

omit [IsEmpty W.Index] in
/-- A contraction lowers the order by two. -/
theorem contraction_of_length {k : ℕ} (hk : ∀ l, l.length ≠ k + 2 → g l = 0)
    (l : List (W.prod (lineSpace deg)).Point) (hl : l.length ≠ k) :
    contraction deg q W g l = 0 :=
  Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
    mul_eq_zero_of_right _ (hk _ (by simpa using hl))

include hdeg hq in
/-- **Wick's rule** for a function of even order. -/
theorem weighted_even (hdet : q.det ≠ 0) (hc : c ≠ 0) (j : ℕ)
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    (hj : ∀ l, l.length ≠ 2 * j → g l = 0) :
    weighted q c g = (-1 / (2 * c)) ^ j / (j.factorial : ℂ) * (contraction deg q W)^[j] g [] *
      weighted (deg := deg) (W := W) q c one := by
  induction j generalizing g with
  | zero =>
    have h : g = g [] • one := by
      funext l
      obtain _ | ⟨x, l⟩ := l
      · simp [one]
      · simp [one, hj (x :: l) (by simp)]
    rw [h, map_smul]
    simp [one]
  | succ j ih =>
    have h := weighted_eq (c := c) hdeg hq hdet hg hj
    rw [ih (contraction_mem hg) (contraction_of_length hj), ← Function.iterate_succ_apply] at h
    have hj' : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
    have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [Nat.factorial_succ, pow_succ]
    generalize (-1 / (2 * c)) ^ j = a at h ⊢
    push_cast at h ⊢
    field_simp at h ⊢
    linear_combination h

include hdeg hq in
/-- The integral of a function of odd order is zero. -/
theorem weighted_odd (hdet : q.det ≠ 0) (hc : c ≠ 0) (j : ℕ)
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ)
    (hj : ∀ l, l.length ≠ 2 * j + 1 → g l = 0) : weighted q c g = 0 := by
  have key {g : List (W.prod (lineSpace deg)).Point → ℂ}
      (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) {k : ℕ}
      (hk : ∀ l, l.length ≠ k + 1 → g l = 0) (h : weighted q c (contraction deg q W g) = 0) :
      weighted q c g = 0 := by
    have h' := weighted_eq (c := c) hdeg hq hdet hg hk
    rw [h, neg_zero] at h'
    exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero hc (by exact_mod_cast k.succ_ne_zero))
  induction j generalizing g with
  | zero =>
    have h : contraction deg q W g = 0 := funext fun l =>
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
        mul_eq_zero_of_right _ (hj _ (by simp))
    exact key hg hj (by rw [h, map_zero])
  | succ j ih => exact key hg hj (ih (contraction_mem hg) (contraction_of_length hj))

/-! ### The value on one -/

omit [IsEmpty W.Index] in
/-- Several contractions at the origin. -/
theorem iterate_contraction_nil (k : ℕ) (g : List (W.prod (lineSpace deg)).Point → ℂ) :
    (contraction deg q W)^[k] g [] = ∑ j : Fin (2 * k) → Fin m,
      (∏ i : Fin k, (q⁻¹ (j ⟨2 * i, by omega⟩) (j ⟨2 * i + 1, by omega⟩) : ℂ)) *
        g (List.ofFn (linePoint deg W ∘ j)) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    refine Eq.trans ?_ (sum_cons_cons (n := 2 * k) fun j : Fin (2 * k + 2) → Fin m =>
      (∏ i : Fin (k + 1), (q⁻¹ (j ⟨2 * i, by omega⟩) (j ⟨2 * i + 1, by omega⟩) : ℂ)) *
        g (List.ofFn (linePoint deg W ∘ j))).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [contraction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.ofFn_succ, ← mul_assoc, mul_comm (∏ i, _)]
    rfl

include hdeg in
/-- Of the contractions with more coordinates than there are lines nothing remains. -/
theorem iterate_contraction_eq_zero (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) {k : ℕ}
    (hk : m < 2 * k) : (contraction deg q W)^[k] g [] = 0 := by
  rw [iterate_contraction_nil]
  refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
  refine apply_ofFn_eq_zero (odd_degree (W := W) hdeg) hg fun h => ?_
  have := Fintype.card_le_of_injective _ h.of_comp
  simp only [Fintype.card_fin] at this
  omega

omit [IsEmpty W.Index] in
/-- The part of order `k` of a formal function. -/
theorem part_mem {W : GradedSpace.{u}} {f : List W.Point → ℂ} (hf : f ∈ formalFunctions W ℂ)
    (k : ℕ) : (fun l => if l.length = k then f l else 0) ∈ formalFunctions W ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩ <;>
    simp only [List.length_append, List.length_cons] <;> split_ifs
  · exact hf.1 _ _ _ _ _
  · simp
  · exact hf.2.1 _ _ _ _ _
  · simp
  · exact hf.2.2 _ _ _ _
  · simp

/-- A product with a function that vanishes on shorter lists. -/
theorem mul_of_length {W : GradedSpace.{u}} (f h : List W.Point → ℂ) (l : List W.Point)
    (hl : ∀ k, k.length < l.length → h k = 0) : mul f h l = f [] * h l := by
  induction l generalizing f h with
  | nil => exact mul_nil f h
  | cons x l ih =>
    rw [mul_cons, mul_congr_right (g' := 0) _ l fun k hk => hl k (Nat.lt_succ_of_le hk), mul_zero',
      ih _ (insertion x h) fun k hk => hl (x :: k) (Nat.succ_lt_succ hk)]
    simp [twist, GradedSpace.listDegree, insertion]

include hdeg hq in
omit [IsEmpty W.Index] in
/-- The product of the coordinates of given lines. -/
theorem exists_monomial (hdet : q.det ≠ 0) {L : List (Fin m)} (hL : L.Nodup) :
    ∃ g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ, g (L.map (linePoint deg W)) = 1 ∧
      ∀ s ∉ L, insertion (linePoint deg W s) g = 0 := by
  induction L with
  | nil => exact ⟨one, one_mem, by simp [one], fun s _ => funext fun l => by simp [insertion, one]⟩
  | cons r L ih =>
    obtain ⟨g, hg, h1, h0⟩ := ih hL.of_cons
    have key (s : Fin m) (hs : s ∉ L) : insertion (linePoint deg W s)
        (∑ t, (q⁻¹ r t : ℂ) • mul (source q 1 W t) g) = (if r = s then (1 : ℂ) else 0) • g := by
      have h (t : Fin m) : insertion (linePoint deg W s) (mul (source q 1 W t) g) =
          (q t s : ℂ) • g := by
        rw [insertion_source_mul fun r s _ => (hdeg r).add_odd (hdeg s), h0 s hs, mul_zero',
          smul_zero, add_zero, one_mul]
      rw [← sum_inv_mul hdet, Finset.sum_smul]
      funext l
      simp only [insertion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun t _ => by
        rw [mul_assoc]; exact congrArg _ (congrFun (h t) l)
    refine ⟨∑ t, (q⁻¹ r t : ℂ) • mul (source q 1 W t) g, Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (mul_mem (insertion_mem (lineQuadratic_mem' hdeg hq) _) hg), ?_,
      fun s hs => ?_⟩
    · have h := congrFun (key r (List.nodup_cons.1 hL).1) (L.map (linePoint deg W))
      rw [if_pos rfl, one_smul, h1] at h
      exact h
    · rw [List.mem_cons, not_or] at hs
      rw [key s hs.2, if_neg (Ne.symm hs.1), zero_smul]

end Lines

/-! ### The integral -/

/-- The Pfaffian as a sum over permutations. -/
theorem mul_pfaffian {N : ℕ} (A : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    2 ^ N * N.factorial * Published3.pfaffian A = ∑ τ : Perm (Fin (2 * N)),
      ((Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin N, A (τ ⟨2 * k, by omega⟩) (τ ⟨2 * k + 1, by omega⟩) := by
  have h : (2 ^ N * N.factorial : ℝ) ≠ 0 := by positivity
  rw [Published3.pfaffian]
  simp only [Rat.smul_def, Units.smul_def, zsmul_eq_mul]
  push_cast
  rw [mul_inv_cancel_left₀ h]

section Even

variable {N : ℕ} {deg : Fin (2 * N) → ℤ} {W : GradedSpace.{0}} [IsEmpty W.Index]
  {q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {c : ℂ}
  {g : List (W.prod (lineSpace deg)).Point → ℂ} (hdeg : ∀ r, Odd (deg r))

include hdeg in
/-- The contraction of all coordinates is the Pfaffian of the inverse matrix. -/
theorem iterate_contraction_top (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) :
    (contraction deg q W)^[N] g [] = (2 ^ N * N.factorial * Published3.pfaffian q⁻¹ : ℝ) *
      g (List.ofFn (linePoint deg W)) := by
  rw [iterate_contraction_nil, mul_pfaffian, ← Fintype.sum_of_injective
    (fun σ : Perm (Fin (2 * N)) => (σ : Fin (2 * N) → Fin (2 * N))) DFunLike.coe_injective _ _
    (fun j hj => mul_eq_zero_of_right _ (apply_ofFn_eq_zero (odd_degree (W := W) hdeg) hg fun h =>
      hj ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.1 h.of_comp), rfl⟩)) fun σ => rfl]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [apply_ofFn_comp (odd_degree (W := W) hdeg) hg]
  ring

variable (hq : ∀ r s, q r s = -q s r)

include hdeg hq in
/-- **The integral of the weight**: its value is the inverse of the Pfaffian of the inverse
matrix. -/
theorem weighted_one (hdet : q.det ≠ 0) (hc : c ≠ 0) :
    (-1 / c) ^ N * Published3.pfaffian q⁻¹ * weighted (deg := deg) (W := W) q c one = 1 := by
  obtain ⟨g, hg, h1, -⟩ := exists_monomial (W := W) hdeg hq hdet (List.nodup_finRange (2 * N))
  rw [← List.ofFn_eq_map] at h1
  have hp := part_mem hg (2 * N)
  have h0 : weighted q c (fun l => if l.length = 2 * N then g l else 0) = 1 := by
    rw [weighted, LinearMap.coe_mk, AddHom.coe_mk, mul_of_length _ _ _ fun k hk =>
      if_neg (by simpa using hk.ne), exp_nil, if_pos List.length_ofFn, h1, one_mul]
  have hf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  rw [weighted_even hdeg hq hdet hc N hp fun l hl => if_neg hl, iterate_contraction_top hdeg hp,
    if_pos List.length_ofFn, h1] at h0
  refine Eq.trans ?_ h0
  rw [show -1 / c = -1 / (2 * c) * 2 by field_simp, mul_pow]
  push_cast
  generalize (-1 / (2 * c)) ^ N = a
  generalize weighted (deg := deg) (W := W) q c one = w
  field_simp

include hdeg hq in
/-- **Wick's rule** for all functions. -/
theorem weighted_eq_sum (hdet : q.det ≠ 0) (hc : c ≠ 0)
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) :
    weighted q c g = (∑ j ∈ Finset.range (N + 1), (-1 / (2 * c)) ^ j / (j.factorial : ℂ) *
      (contraction deg q W)^[j] g []) * weighted (deg := deg) (W := W) q c one := by
  have h : weighted q c g = weighted q c
      ((∑ j ∈ Finset.range (N + 1), fun l => if l.length = 2 * j then g l else 0) +
        ∑ j ∈ Finset.range N, fun l => if l.length = 2 * j + 1 then g l else 0) := by
    refine mul_congr_right _ _ fun l hl => ?_
    rw [List.length_ofFn] at hl
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' l.length
    · rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => if_neg (by omega), if_pos hj,
        Finset.sum_eq_zero fun i _ => if_neg (by omega), add_zero]
    · rw [Finset.sum_eq_zero fun i _ => if_neg (by omega),
        Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => if_neg (by omega), if_pos hj,
        zero_add]
  rw [h, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.range N) fun j _ =>
    weighted_odd hdeg hq hdet hc j (part_mem hg _) fun l hl => if_neg hl, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weighted_even hdeg hq hdet hc j (part_mem hg _) fun l hl => if_neg hl,
    iterate_contraction_nil, iterate_contraction_nil]
  simp

end Even

/-- The square of the Pfaffian of a skew-symmetric matrix is its determinant. -/
theorem sq_pfaffian {N : ℕ} {A : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hA : A.transpose = -A) :
    Published3.pfaffian A ^ 2 = A.det := by
  have h := Checks.TwoFormPower.pairSum_sq hA
  have h' : A.pairSum = 2 ^ N * N.factorial * Published3.pfaffian A := by
    rw [mul_pfaffian, Matrix.pairSum]
    exact Finset.sum_congr rfl fun τ _ => congrArg _ (Fintype.prod_equiv
      (finCongr (Nat.mul_div_cancel_left N two_pos)) _ _ fun _ => rfl)
  rw [h', mul_pow] at h
  exact mul_left_cancel₀ (by positivity) h

/-- The Gaussian integral over odd coordinates. -/
theorem gaussianIntegral_odd {N : ℕ} {deg : Fin (2 * N) → ℤ} (hdeg : ∀ r, Odd (deg r))
    (q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) {ħ : ℝ} (hħ : 0 < ħ) :
    gaussianIntegral deg q ħ = (Complex.I / ħ) ^ N * (√|q.det| : ℝ) := by
  have : IsEmpty {r // Even (deg r)} := ⟨fun r => Int.not_even_iff_odd.2 (hdeg r.1) r.2⟩
  set σ : {r // Odd (deg r)} ≃ Fin (2 * N) := Equiv.subtypeUnivEquiv hdeg
  rw [gaussianIntegral_eq hħ (Subsingleton.elim _ _) (by simp), gaussianNormalisation,
    show (fun r : {r // Odd (deg r)} => r.1) = σ from rfl, Matrix.det_submatrix_equiv_self,
    Fintype.card_congr σ]
  simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia]

/-- **The Berezin integral**: over odd coordinates the integral of `exp (i Q / ħ) g`, which is the
coefficient of the product of all coordinates, is up to a sign the Gaussian integral times the
expectation value of `g`, a polynomial in `ħ`. -/
theorem exists_sign {m : ℕ} {deg : Fin m → ℤ} (hdeg : ∀ r, Odd (deg r)) (q : GL (Fin m) ℝ)
    (hq : ∀ r s, q r s = -q s r) : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ g ∈ formalFunctions ((lineSpace (Empty.elim : Empty → ℤ)).prod (lineSpace deg)) ℂ,
        ∃ f : Polynomial ℂ, (f : PowerSeries ℂ) = expectationValue deg q _ g [] ∧
          ∀ ħ : ℝ, 0 < ħ → mul (exponential (lineQuadratic deg q (Complex.I / ħ) _)
            (lineQuadratic_nil _ _ _ _)) g (List.ofFn fun r => ⟨Sum.inr r, (1 : ℝ)⟩) =
              ε * gaussianIntegral deg q ħ * f.eval (ħ : ℂ) := by
  have hpar (r s : Fin m) (_ : q r s ≠ 0) : Even (deg r + deg s) := (hdeg r).add_odd (hdeg s)
  have hsign (r s : Fin m) : koszulSign ℝ (deg r) (deg s) = -1 := by
    rw [koszulSign, Int.negOnePow_odd _ ((hdeg r).mul (hdeg s))]
    simp
  have hsymm (r s : Fin m) : q r s = koszulSign ℝ (deg r) (deg s) * q s r := by
    rw [hsign, neg_one_mul, hq]
  have hdet := q.det_ne_zero
  obtain ⟨N, rfl⟩ : 2 ∣ m := by
    have h := even_card_odd_of_det_ne_zero hpar hsymm hdet
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hdeg), Fintype.card_fin] at h
    exact h.two_dvd
  have : IsEmpty (lineSpace (Empty.elim : Empty → ℤ)).Index := inferInstanceAs (IsEmpty Empty)
  set A := (q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
  set p := Published3.pfaffian A⁻¹ with hp
  have hp2 : p ^ 2 * A.det = 1 := by
    rw [hp, sq_pfaffian, Matrix.det_nonsing_inv_mul_det _ (Ne.isUnit hdet)]
    ext r s
    rw [Matrix.transpose_apply, inv_apply_symm hdet hpar hsymm, hsign, neg_one_mul,
      Matrix.neg_apply]
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp2
  have habs : |p| * √|A.det| = 1 := by
    refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _), ← abs_of_nonneg (sq_nonneg p), ← abs_mul, hp2,
      abs_one]
  have hone (ħ : ℝ) (hħ : 0 < ħ) : weighted (deg := deg) (W := lineSpace (Empty.elim : Empty → ℤ)) A
      (Complex.I / ħ) one = (-1) ^ N * (|p| / p : ℝ) * gaussianIntegral deg A ħ := by
    have hc : Complex.I / (ħ : ℂ) ≠ 0 :=
      div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ.ne')
    have h := weighted_one (W := lineSpace (Empty.elim : Empty → ℤ)) hdeg hq hdet hc
    refine mul_left_cancel₀ (left_ne_zero_of_mul (h.trans_ne one_ne_zero)) (h.trans ?_)
    have h1 : (-1 / (Complex.I / ħ)) ^ N * ((-1) ^ N * (Complex.I / ħ) ^ N) = 1 := by
      rw [← mul_pow, ← mul_pow, neg_one_mul, mul_neg, div_mul_cancel₀ _ hc, neg_neg, one_pow]
    have h2 : (p * (|p| / p * √|A.det|) : ℂ) = 1 := by
      rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hp0)]
      exact_mod_cast habs
    rw [gaussianIntegral_odd hdeg A hħ, Complex.ofReal_div]
    linear_combination -(p * (|p| / p * √|A.det|) : ℂ) * h1 - h2
  refine ⟨(-1) ^ N * (|p| / p : ℝ), ?_, fun g hg => ⟨∑ j ∈ Finset.range (N + 1),
    Polynomial.monomial j ((Complex.I / 2) ^ j / (j.factorial : ℂ) *
      (contraction deg A _)^[j] g []), ?_, fun ħ hħ => ?_⟩⟩
  · rcases neg_one_pow_eq_or ℂ N with h | h <;> rcases lt_or_gt_of_ne hp0 with h' | h' <;>
      simp [h, abs_of_neg, abs_of_pos, h', hp0]
  · ext k
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, coeff_expectationValue]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · rw [Finset.mem_range] at hk
      exact (mul_eq_zero_of_right _ (iterate_contraction_eq_zero hdeg hg (by omega))).symm
  · have hc : Complex.I / (ħ : ℂ) ≠ 0 :=
      div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ.ne')
    rw [exponential_eq_exp, ← hone ħ hħ]
    refine (weighted_eq_sum hdeg hq hdet hc hg).trans ((mul_comm _ _).trans (congrArg _ ?_))
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : -1 / (2 * (Complex.I / ħ)) = Complex.I / 2 * ħ := by
      have := Complex.I_mul_I
      have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
      field_simp
      linear_combination -this
    rw [Polynomial.eval_monomial, h, mul_pow]
    ring

end Supplements.BerezinIntegral
