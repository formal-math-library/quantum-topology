/-
The degrees of the entries of the Gram matrix of the two-coloured Fuss–Catalan diagrams.
-/
import Canon.Lemmas.TemperleyLieb.CompatCount
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourTrace
import Canon.Lemmas.TemperleyLieb.FussCatalan.PartMatrix

/-!
# The exponents of the Gram matrix

In the colour `i` two diagrams on `n` blocks glue to curves whose number `e` is given by the
colourings compatible with both: there are `2 ^ e` of them.  Each diagram alone has `2 ^ n`, so
`e ≤ n`, and equality in both colours only holds for a diagram with itself.

## Main results

* `TemperleyLiebB.FussCatalan.gram_apply`: the entries as monomials.
* `TemperleyLiebB.FussCatalan.gramExponent_self`, `gramExponent_le`,
  `eq_of_forall_gramExponent_eq`: their degrees.
-/

namespace TemperleyLiebB.FussCatalan

open Sum ColourModel

variable {n : ℕ}

/-- The exponent of the loop value of colour `i` in the Gram entry at `x` and `y`. -/
def gramExponent (i : Fin 2) (x y : ColouredDiagram (colour 2) (n * 2) (n * 2)) : ℕ :=
  y.1.colouredLoops (colour 2) i (ColouredDiagram.flip x).1 +
    (y.comp (ColouredDiagram.flip x)).1.colouredClosureLoops (colour 2) i

/-- The entries of the Gram matrix are monomials. -/
theorem gram_apply {K : Type*} [CommRing K] (a : Fin 2 → K) (x y : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    gram a n x y = a 0 ^ gramExponent 0 x y * a 1 ^ gramExponent 1 x y := by
  show markovTrace a n
    (basis K a n (ColouredDiagram.flip x) * basis K a n y) = _
  rw [basis_mul_basis, map_smul, markovTrace_basis_apply, smul_eq_mul, ← Finset.prod_mul_distrib,
    Fin.prod_univ_two, ← pow_add, ← pow_add]
  rfl

/-- The colourings compatible with both diagrams count the glued curves. -/
theorem two_pow_gramExponent (i : Fin 2) (x y : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    (2 : ℤ) ^ gramExponent i x y =
      ∑ α, ∑ β, mat i n n x.1 α β * mat i n n y.1 α β := by
  have h := congrArg Matrix.trace (mat_comp i y.2 (ColouredDiagram.flip x).2)
  rw [Matrix.trace_smul, trace_mat i (y.2.comp (ColouredDiagram.flip x).2), smul_eq_mul, ← pow_add,
    show (ColouredDiagram.flip x).1 = x.1.flip from rfl, mat_flip_eq_transpose] at h
  refine h.symm.trans ?_
  rw [Matrix.trace, Finset.sum_comm]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- The entries of a colour matrix are `0` and `1`. -/
theorem mat_eq_zero_or_one (i : Fin 2) {m l : ℕ} (D : Diagram m l) (α β : Fin n → Bool) :
    mat i n n D α β = 0 ∨ mat i n n D α β = 1 := by
  unfold mat
  split_ifs <;> simp

/-- A diagram has `2 ^ n` compatible colourings of one colour. -/
theorem sum_mat (i : Fin 2) (x : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    ∑ α, ∑ β, mat i n n x.1 α β = (2 : ℤ) ^ n := by
  classical
  have key : ∑ c : Fin n ⊕ Fin n → Bool, wt (part i x).1 c = 2 ^ n := by
    simp only [wt]
    rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_compat_bool (N := n) (part i x).isPairing (by simp [two_mul])]
  simp only [mat_eq_colMatrix_part]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  rw [← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm.sum_comp] at key
  exact_mod_cast key

/-- The diagonal entries have degree `n` in each colour. -/
theorem gramExponent_self (i : Fin 2) (x : ColouredDiagram (colour 2) (n * 2) (n * 2)) : gramExponent i x x = n := by
  have h := two_pow_gramExponent i x x
  rw [Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => show
    mat i n n x.1 α β * mat i n n x.1 α β = mat i n n x.1 α β by
      rcases mat_eq_zero_or_one i x.1 α β with e | e <;> rw [e] <;> rfl, sum_mat] at h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)

/-- No entry has a degree above `n` in one colour. -/
theorem gramExponent_le (i : Fin 2) (x y : ColouredDiagram (colour 2) (n * 2) (n * 2)) : gramExponent i x y ≤ n := by
  have h : (2 : ℤ) ^ gramExponent i x y ≤ 2 ^ n := by
    rw [two_pow_gramExponent, ← sum_mat i x]
    refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
    rcases mat_eq_zero_or_one i x.1 α β with e | e <;>
      rcases mat_eq_zero_or_one i y.1 α β with e' | e' <;> rw [e, e'] <;> norm_num
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (by exact_mod_cast h)

/-- Two diagrams with an entry of full degree in both colours are equal. -/
theorem eq_of_forall_gramExponent_eq {x y : ColouredDiagram (colour 2) (n * 2) (n * 2)}
    (h : ∀ i, gramExponent i x y = n) : x = y := by
  refine (eq_of_forall_mat (e := 0) (e' := 0) fun i => ?_).1
  have hx := sum_mat i x
  have hy := sum_mat i y
  have hxy := two_pow_gramExponent i x y
  rw [h i] at hxy
  simp only [Pi.zero_apply, pow_zero, one_smul]
  ext α β
  -- the common colourings are all those of either diagram
  have key : ∀ z : ColouredDiagram (colour 2) (n * 2) (n * 2), ∑ α, ∑ β, mat i n n z.1 α β = (2 : ℤ) ^ n →
      (∀ α β, mat i n n x.1 α β * mat i n n y.1 α β ≤ mat i n n z.1 α β) →
      mat i n n x.1 α β * mat i n n y.1 α β = mat i n n z.1 α β := by
    intro z hz hle
    have h1 := (Finset.sum_eq_sum_iff_of_le fun α _ => Finset.sum_le_sum fun β _ => hle α β).1
      (hxy.symm.trans hz.symm) α (Finset.mem_univ _)
    exact (Finset.sum_eq_sum_iff_of_le fun β _ => hle α β).1 h1 β (Finset.mem_univ _)
  rw [← key x hx fun α β => ?_, key y hy fun α β => ?_] <;>
    rcases mat_eq_zero_or_one i x.1 α β with e | e <;>
      rcases mat_eq_zero_or_one i y.1 α β with e' | e' <;> rw [e, e'] <;> norm_num

end TemperleyLiebB.FussCatalan
