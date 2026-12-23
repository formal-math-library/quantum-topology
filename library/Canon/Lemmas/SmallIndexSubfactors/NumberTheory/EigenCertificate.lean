import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Closed
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.DNumberCheck

/-!
# Certificates for the modulus and the weights of a finite graph

For a finite weighted graded graph with eigenvalue `d` and edge counts `A`, a list `y` of
integer polynomials in `t` with `y (t - A) = p(t)` at the base and `0` elsewhere shows that
`p(d) = 0` and that `y(d)` is the multiple `y_b(d)` of the vector of weights. When
`p = t ^ a * c(t ^ 2) * f(t ^ 2)` and `c` has no root between `4` and `5`, the squared modulus is
a root of `f`; a further identity modulo `f(t ^ 2)` then gives the value of a sum of squared
weights as a rational multiple of a polynomial in it.

## Main definitions

* `SmallIndexSubfactors.modulusCheck`: the check of `y`, `a`, `c`, `f`.
* `SmallIndexSubfactors.weightSumCheck`: the check of the value of a sum of squared weights.

## Main results

* `SmallIndexSubfactors.mul_wt_eq_of_eigen`: a signed eigenvector is a multiple of the weights.
* `SmallIndexSubfactors.aeval_sq_eq_zero_of_modulusCheck`.
* `SmallIndexSubfactors.mul_sum_sq_wt_eq_of_weightSumCheck`.
-/

open Polynomial Finset Subfactor.Gap

namespace SmallIndexSubfactors

variable {V ι : Type*} {G : WGraph V} {d : ℝ}

/-- **A signed eigenvector is a multiple of the weights.** -/
theorem mul_wt_eq_of_eigen [Fintype ι] (hG : G.IsGraded d) (f : ι ≃ V) {z : ι → ℝ}
    (heig : ∀ i, ∑ j, (nearAdj G (f i) (f j) : ℝ) * z j = d * z i) (i : ι) :
    z (f.symm G.base) * G.wt (f i) = z i := by
  set S := ∑ j, |z j| / G.wt (f j) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hG.wt_pos _).le
  set ε := 1 / (1 + S)
  have hε : 0 < ε := by positivity
  have hpos : ∀ j, 0 < G.wt (f j) + ε * z j := fun j => by
    have hw := hG.wt_pos (f j)
    have h1 : |z j| / G.wt (f j) < 1 + S :=
      lt_of_le_of_lt (single_le_sum (f := fun j => |z j| / G.wt (f j))
        (fun k _ => div_nonneg (abs_nonneg _) (hG.wt_pos _).le) (mem_univ j)) (by linarith)
    rw [div_lt_iff₀ hw] at h1
    have h2 : ε * |z j| < G.wt (f j) := by
      rw [one_div_mul_eq_div, div_lt_iff₀ (by linarith)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (z j)) hε.le]
  have h := wt_mul_eq_of_eigen hG f hpos (fun a => by
    simp only [mul_add, sum_add_distrib, sum_nearAdj_mul_wt_eq hG f a]
    rw [show ∑ j, (nearAdj G (f a) (f j) : ℝ) * (ε * z j) = ε * (d * z a) by
      rw [← heig a, mul_sum]; exact sum_congr rfl fun j _ => by ring]
    ring) i
  rw [f.apply_symm_apply, hG.wt_base] at h
  refine mul_left_cancel₀ hε.ne' ?_
  linear_combination h

/-- The check that two coefficient lists give the same polynomial. -/
def polyEq (a b : List ℤ) : Bool :=
  (addCoeffs a (b.map Neg.neg)).all (· == 0)

/-- The coefficient list of `l(t ^ 2)`. -/
def expandSq : List ℤ → List ℤ
  | [] => []
  | c :: l => c :: 0 :: expandSq l

/-- The coefficient list of a sum of several. -/
def sumCoeffs : List (List ℤ) → List ℤ
  | [] => []
  | a :: l => addCoeffs a (sumCoeffs l)

/-- The coefficient list of the numerator of `l` at `(a + b * s) / (1 + s)`. -/
def homogCoeffs (a b : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => addCoeffs ((List.replicate l.length [1, 1]).foldr mulCoeffs [c])
      (mulCoeffs [a, b] (homogCoeffs a b l))

/-- The check that the coefficients are non-negative and not all zero. -/
def positiveCoeffs (l : List ℤ) : Bool :=
  l.all (fun c => decide (0 ≤ c)) && l.any (fun c => decide (0 < c))

/-- The check that `c` has constant sign between `a` and `b`. -/
def signCheck (a b : ℤ) (c : List ℤ) : Bool :=
  positiveCoeffs (homogCoeffs a b c) || positiveCoeffs ((homogCoeffs a b c).map Neg.neg)

/-- The check that `y (t - A)` is `t ^ e * c(t ^ 2) * f(t ^ 2)` at `b` and `0` elsewhere, and
that `c` has constant sign between `4` and `5`. -/
def modulusCheck (A : List (List ℕ)) (y : List (List ℤ)) (b e : ℕ) (c f : List ℤ) : Bool :=
  signCheck 4 5 c && decide (b < A.length) &&
    (List.range A.length).all fun j =>
      polyEq (addCoeffs (0 :: y.getD j [])
          ((sumCoeffs ((List.range A.length).map fun i =>
            (y.getD i []).map (((A.getD i []).getD j 0 : ℕ) * ·))).map Neg.neg))
        (if j = b then List.replicate e 0 ++ mulCoeffs (expandSq c) (expandSq f) else [])

/-- The check that `D * ∑ y_v ^ 2 = y_b ^ 2 * g(t ^ 2)` over the indices in `S` and that `y_b`
has an inverse, both modulo `f(t ^ 2)`. -/
def weightSumCheck (y : List (List ℤ)) (b : ℕ) (f : List ℤ) (S : List ℕ) (D : ℤ) (g q : List ℤ)
    (u v : List ℤ) (r : ℤ) : Bool :=
  r != 0 &&
    polyEq (addCoeffs (mulCoeffs u (y.getD b [])) (mulCoeffs v (expandSq f))) [r] &&
    polyEq (addCoeffs (mulCoeffs [D] (sumCoeffs (S.map fun i => mulCoeffs (y.getD i [])
          (y.getD i []))))
        ((mulCoeffs (mulCoeffs (y.getD b []) (y.getD b [])) (expandSq g)).map Neg.neg))
      (mulCoeffs q (expandSq f))

/-- Equal polynomials of checked lists. -/
theorem coeffPoly_eq_of_polyEq {a b : List ℤ} (h : polyEq a b = true) :
    coeffPoly a = coeffPoly b := by
  have := coeffPoly_eq_zero_of_all h
  rwa [coeffPoly_addCoeffs, coeffPoly_map_neg, ← sub_eq_add_neg, sub_eq_zero] at this

/-- The value of the substitution of the square. -/
theorem aeval_coeffPoly_expandSq (x : ℝ) :
    ∀ l, aeval x (coeffPoly (expandSq l)) = aeval (x ^ 2) (coeffPoly l)
  | [] => by simp [expandSq, coeffPoly]
  | c :: l => by
    simp [expandSq, coeffPoly, aeval_coeffPoly_expandSq x l]
    ring

/-- The value of a sum. -/
theorem aeval_coeffPoly_sumCoeffs (x : ℝ) : ∀ l : List (List ℤ),
    aeval x (coeffPoly (sumCoeffs l)) = (l.map fun a => aeval x (coeffPoly a)).sum
  | [] => by simp [sumCoeffs, coeffPoly]
  | a :: l => by simp [sumCoeffs, coeffPoly_addCoeffs, aeval_coeffPoly_sumCoeffs x l]

/-- The value of the numerator. -/
theorem mul_aeval_coeffPoly_homogCoeffs (a b : ℤ) {s x : ℝ} (hx : (1 + s) * x = a + b * s) :
    ∀ l, (1 + s) * aeval s (coeffPoly (homogCoeffs a b l)) =
      (1 + s) ^ l.length * aeval x (coeffPoly l)
  | [] => by simp [homogCoeffs, coeffPoly]
  | c :: l => by
    have h := mul_aeval_coeffPoly_homogCoeffs a b hx l
    have hp : ∀ n, aeval s (coeffPoly ((List.replicate n [1, 1]).foldr mulCoeffs [c])) =
        (1 + s) ^ n * c := fun n => by
      induction n with
      | zero => simp [coeffPoly]
      | succ n ih =>
        simp [List.replicate_succ, coeffPoly_mulCoeffs, coeffPoly, ih, pow_succ]
        ring
    simp [homogCoeffs, coeffPoly_addCoeffs, coeffPoly_mulCoeffs, coeffPoly, hp, pow_succ]
    linear_combination (a + b * s) * h -
      (1 + s) ^ l.length * aeval x (coeffPoly l) * hx

/-- A polynomial with positive coefficients is positive at a positive point. -/
theorem aeval_pos_of_positiveCoeffs {s : ℝ} (hs : 0 < s) {l : List ℤ}
    (h : positiveCoeffs l = true) : 0 < aeval s (coeffPoly l) := by
  induction l with
  | nil => simp [positiveCoeffs] at h
  | cons c l ih =>
    simp only [positiveCoeffs, List.all_cons, List.any_cons, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hc, hall⟩, hany⟩ := h
    have hnn : ∀ m : List ℤ, m.all (fun c => decide (0 ≤ c)) = true →
        0 ≤ aeval s (coeffPoly m) := fun m hm => by
      induction m with
      | nil => simp [coeffPoly]
      | cons a m ihm =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm
        have ha : (0 : ℝ) ≤ a := Int.cast_nonneg hm.1
        simpa [coeffPoly] using add_nonneg ha (mul_nonneg hs.le (ihm hm.2))
    simp only [coeffPoly, map_add, map_mul, aeval_X, eq_intCast, map_intCast]
    rcases hany with hany | hany
    · exact add_pos_of_pos_of_nonneg (Int.cast_pos.2 hany) (mul_nonneg hs.le (hnn l hall))
    · exact add_pos_of_nonneg_of_pos (Int.cast_nonneg hc)
        (mul_pos hs (ih (by simp [positiveCoeffs, hall, hany])))

/-- A checked polynomial has no root between the two points. -/
theorem aeval_ne_zero_of_signCheck {a b : ℤ} {c : List ℤ} (h : signCheck a b c = true) {x : ℝ}
    (hax : (a : ℝ) < x) (hxb : x < b) : aeval x (coeffPoly c) ≠ 0 := by
  set s := (x - a) / (b - x) with hs
  have hb : (0 : ℝ) < b - x := sub_pos.2 hxb
  have hs0 : 0 < s := div_pos (sub_pos.2 hax) hb
  have hx : (1 + s) * x = a + b * s := by
    rw [hs]
    field_simp
    ring
  intro h0
  have h1 := mul_aeval_coeffPoly_homogCoeffs a b hx c
  rw [h0, mul_zero, mul_eq_zero] at h1
  have h2 := h1.resolve_left (by linarith)
  rcases Bool.or_eq_true _ _ ▸ h with h | h <;> have h3 := aeval_pos_of_positiveCoeffs hs0 h
  · exact h3.ne' h2
  · rw [coeffPoly_map_neg, map_neg, h2, neg_zero] at h3
    exact lt_irrefl 0 h3

variable {A : List (List ℕ)} {y : List (List ℤ)} {b e : ℕ} {c f : List ℤ}

/-- The values of `y` at the eigenvalue. -/
noncomputable def certVector (y : List (List ℤ)) (d : ℝ) (i : ℕ) : ℝ :=
  aeval d (coeffPoly (y.getD i []))

/-- **The certified modulus and vector.** The squared modulus is a root of `f` and the values of
`y` are a multiple of the weights. -/
theorem aeval_sq_eq_zero_of_modulusCheck (hG : G.IsGraded d) (φ : Fin A.length ≃ V)
    (hA : ∀ i j : Fin A.length, nearAdj G (φ i) (φ j) = (A.getD i []).getD j 0)
    (h4 : 4 < d ^ 2) (h5 : d ^ 2 < 5) (hb : (φ.symm G.base : ℕ) = b)
    (hc : modulusCheck A y b e c f = true) :
    aeval (d ^ 2) (coeffPoly f) = 0 ∧
      ∀ i : Fin A.length, certVector y d b * G.wt (φ i) = certVector y d i := by
  simp only [modulusCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨hsign, -⟩, hall⟩ := hc
  set P := aeval d (coeffPoly (List.replicate e 0 ++ mulCoeffs (expandSq c) (expandSq f)))
  let z : Fin A.length → ℝ := fun i => certVector y d i
  have hz : ∀ j : Fin A.length,
      d * z j - ∑ i, (nearAdj G (φ i) (φ j) : ℝ) * z i = if (j : ℕ) = b then P else 0 := fun j => by
    have h := congrArg (aeval d) (coeffPoly_eq_of_polyEq (hall j j.isLt))
    rw [coeffPoly_addCoeffs, coeffPoly_map_neg, map_add, map_neg, aeval_coeffPoly_sumCoeffs,
      List.map_map, show ∀ F : ℕ → ℝ, ((List.range A.length).map F).sum = ∑ i : Fin A.length, F i
        from fun F => (Fin.sum_univ_eq_sum_range F A.length).symm] at h
    rw [apply_ite (fun l => aeval d (coeffPoly l)) ((j : ℕ) = b)] at h
    simp only [coeffPoly, map_zero, map_mul, aeval_X, zero_add, Function.comp_apply,
      coeffPoly_map_mul, map_natCast] at h
    rw [← sub_eq_add_neg] at h
    rw [← h]
    exact congrArg₂ (· - ·) rfl (sum_congr rfl fun i _ => by rw [hA]; simp [z, certVector])
  have hP : P = 0 := by
    have hbase : φ.symm G.base = ⟨b, hb ▸ (φ.symm G.base).isLt⟩ := Fin.ext hb
    have h1 : ∑ j, G.wt (φ j) * (d * z j - ∑ i, (nearAdj G (φ i) (φ j) : ℝ) * z i) = P := by
      simp only [hz, mul_ite, mul_zero]
      rw [sum_eq_single (φ.symm G.base)
        (fun j _ hj => if_neg fun e => hj (Fin.ext (e.trans hb.symm)))
        (fun h => absurd (mem_univ _) h), if_pos hb, φ.apply_symm_apply, hG.wt_base, one_mul]
    rw [← h1]
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm, sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    calc G.wt (φ i) * (d * z i) = (d * G.wt (φ i)) * z i := by ring
      _ = (∑ j, (nearAdj G (φ i) (φ j) : ℝ) * G.wt (φ j)) * z i := by
          rw [sum_nearAdj_mul_wt_eq hG φ i]
      _ = _ := by
          rw [sum_mul]
          exact sum_congr rfl fun j _ => by ring
  refine ⟨?_, fun i => ?_⟩
  · have h : aeval d (coeffPoly (List.replicate e 0 ++ mulCoeffs (expandSq c) (expandSq f))) =
        d ^ e * (aeval (d ^ 2) (coeffPoly c) * aeval (d ^ 2) (coeffPoly f)) := by
      clear * -
      induction e with
      | zero => simp [coeffPoly_mulCoeffs, aeval_coeffPoly_expandSq]
      | succ e ih => simp [List.replicate_succ, coeffPoly, ih]; ring
    rw [show P = _ from h] at hP
    rcases mul_eq_zero.1 hP with h | h
    · exact absurd h (pow_ne_zero _ fun e => by rw [e] at h4; norm_num at h4)
    · exact (mul_eq_zero.1 h).resolve_left
        (aeval_ne_zero_of_signCheck hsign (by exact_mod_cast h4) (by exact_mod_cast h5))
  · have heig : ∀ i, ∑ j, (nearAdj G (φ i) (φ j) : ℝ) * z j = d * z i := fun i => by
      have h := hz i
      rw [hP, ite_self, sub_eq_zero] at h
      rw [h]
      exact sum_congr rfl fun j _ => by rw [nearAdj_comm hG]
    have := mul_wt_eq_of_eigen hG φ heig i
    rwa [show z (φ.symm G.base) = certVector y d b by rw [← hb]] at this

/-- **The certified sum of squared weights.** -/
theorem mul_sum_sq_wt_eq_of_weightSumCheck {ι : Type*} (s : Finset ι) (w : ι → ℝ) (idx : ι → ℕ)
    (hf : aeval (d ^ 2) (coeffPoly f) = 0)
    (hw : ∀ i ∈ s, certVector y d b * w i = certVector y d (idx i))
    {S : List ℕ} (hS : (s.val.map idx) = (S : Multiset ℕ)) {D r : ℤ} {g q u v : List ℤ}
    (hc : weightSumCheck y b f S D g q u v r = true) :
    (D : ℝ) * ∑ i ∈ s, w i ^ 2 = aeval (d ^ 2) (coeffPoly g) := by
  simp only [weightSumCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hr, hinv⟩, hval⟩ := hc
  have h1 := congrArg (aeval d) (coeffPoly_eq_of_polyEq hinv)
  simp only [List.getD_eq_getElem?_getD, coeffPoly_addCoeffs, coeffPoly_mulCoeffs, map_add,
    map_mul, aeval_coeffPoly_expandSq, hf, mul_zero, add_zero, coeffPoly, eq_intCast, map_intCast]
    at h1
  have hb : certVector y d b ≠ 0 := fun h0 => by
    rw [certVector] at h0
    rw [List.getD_eq_getElem?_getD] at h0
    simp [h0] at h1
    exact hr (by exact_mod_cast h1.symm)
  have h2 := congrArg (aeval d) (coeffPoly_eq_of_polyEq hval)
  simp only [coeffPoly_addCoeffs, coeffPoly_map_neg, coeffPoly_mulCoeffs, map_add, map_neg,
    map_mul, aeval_coeffPoly_expandSq, hf, mul_zero, aeval_coeffPoly_sumCoeffs,
    List.map_map] at h2
  have h3 : (S.map ((fun a => aeval d (coeffPoly a)) ∘ fun i =>
      mulCoeffs (y.getD i []) (y.getD i []))).sum = ∑ i ∈ s, certVector y d (idx i) ^ 2 := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, ← hS, Multiset.map_map, Finset.sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
    simp [coeffPoly_mulCoeffs, certVector, sq]
  rw [h3] at h2
  refine mul_left_cancel₀ (pow_ne_zero 2 hb) ?_
  rw [mul_left_comm, mul_sum, sum_congr rfl fun i hi => (by rw [← mul_pow, hw i hi] :
    certVector y d b ^ 2 * w i ^ 2 = certVector y d (idx i) ^ 2)]
  simp only [coeffPoly, eq_intCast, map_intCast, mul_zero, add_zero] at h2
  simp only [certVector] at h2 ⊢
  linear_combination h2

end SmallIndexSubfactors
