/-
The trace of an alternating product, bent along a torus.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Bending along a torus

For two indices `i ≠ j` let `T t` be the diagonal matrix with entries `t` at `i`, `conj t` at `j`
and `1` elsewhere.  For `t` on the unit circle the trace of `∏ A (T B T⁻¹)` over a list of `L`
pairs, times `t ^ (2 L)`, is a polynomial in `t` of degree at most `4 L`, and its coefficient in
degree `4 L` is the product of the entries `A j i` and `B i j`.

## Main results

* `LowDimensionalTopology.SUnKernel.coeff_trace_bendWord`: the top coefficient.
* `LowDimensionalTopology.SUnKernel.le_of_bendTrace_eq`: the number of pairs is bounded by the degree.
-/

open Matrix Polynomial

noncomputable section

namespace LowDimensionalTopology.SUnKernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ)

/-- The exponents of the bending. -/
def bendWeight (a : κ) : ℕ :=
  if a = i then 2 else if a = j then 0 else 1

/-- The entries of the torus element. -/
def bendDiag (t : ℂ) (a : κ) : ℂ :=
  if a = i then t else if a = j then star t else 1

/-- A conjugate by the torus, cleared of negative powers. -/
def bendPoly (B : Matrix κ κ ℂ) : Matrix κ κ ℂ[X] :=
  Matrix.of fun a b => C (B a b) * X ^ (2 + bendWeight i j a - bendWeight i j b)

/-- The bent alternating product. -/
def bentProd (t : ℂ) (l : List (Matrix κ κ ℂ × Matrix κ κ ℂ)) : Matrix κ κ ℂ :=
  (l.map fun p =>
    p.1 * (diagonal (bendDiag i j t) * p.2 * star (diagonal (bendDiag i j t)))).prod

/-- The bent alternating product as a matrix of polynomials. -/
def bendWord (l : List (Matrix κ κ ℂ × Matrix κ κ ℂ)) : Matrix κ κ ℂ[X] :=
  (l.map fun p => p.1.map C * bendPoly i j p.2).prod

omit [Fintype κ] in
/-- The weights are at most two. -/
theorem bendWeight_le (a : κ) : bendWeight i j a ≤ 2 := by
  unfold bendWeight; split_ifs <;> omega

omit [Fintype κ] in
/-- The torus entries are the powers of the parameter. -/
theorem bendDiag_eq {t : ℂ} (ht : ‖t‖ = 1) (a : κ) :
    bendDiag i j t a = star t * t ^ bendWeight i j a := by
  have h : star t * t = 1 := by simp [← starRingEnd_apply, Complex.conj_mul', ht]
  unfold bendDiag bendWeight
  split_ifs
  · rw [pow_two, ← mul_assoc, h, one_mul]
  · simp
  · simpa [← starRingEnd_apply] using h.symm

/-- A value of the bending polynomial. -/
theorem eval_bendPoly {t : ℂ} (ht : ‖t‖ = 1) (B : Matrix κ κ ℂ) :
    (bendPoly i j B).map (Polynomial.eval t) =
      t ^ 2 • (diagonal (bendDiag i j t) * B * star (diagonal (bendDiag i j t))) := by
  ext a b
  rw [Matrix.map_apply, bendPoly, of_apply, star_eq_conjTranspose, diagonal_conjTranspose,
    Matrix.smul_apply, mul_diagonal, diagonal_mul, Pi.star_apply, bendDiag_eq i j ht,
    bendDiag_eq i j ht]
  simp only [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, star_mul', star_star, star_pow]
  have hb := bendWeight_le i j b
  have h : t * star t = 1 := by simp [← starRingEnd_apply, Complex.mul_conj', ht]
  calc B a b * t ^ (2 + bendWeight i j a - bendWeight i j b)
      = B a b * t ^ (2 + bendWeight i j a - bendWeight i j b) *
          (t * star t) ^ (bendWeight i j b) * (t * star t) := by rw [h, one_pow, mul_one, mul_one]
    _ = B a b * t ^ (2 + bendWeight i j a - bendWeight i j b + bendWeight i j b) *
          star t ^ (bendWeight i j b) * (t * star t) := by rw [mul_pow, pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega), pow_add]; ring

/-- A value of the bent word. -/
theorem eval_bendWord {t : ℂ} (ht : ‖t‖ = 1) (l : List (Matrix κ κ ℂ × Matrix κ κ ℂ)) :
    (bendWord i j l).map (Polynomial.eval t) = t ^ (2 * l.length) • bentProd i j t l := by
  induction l with
  | nil => simp [bendWord, bentProd]
  | cons p l ih =>
    have hC : (p.1.map C).map (Polynomial.eval t) = p.1 := by ext; simp
    have e : bendWord i j (p :: l) = p.1.map C * bendPoly i j p.2 * bendWord i j l := by
      simp [bendWord]
    rw [e]
    show (Polynomial.evalRingHom t).mapMatrix _ = _
    rw [map_mul, map_mul]
    simp only [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, hC, eval_bendPoly i j ht, ih,
      bentProd, List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← pow_add]
    rw [show 2 * (l.length + 1) = 2 * l.length + 2 by ring]

omit [DecidableEq κ] in
/-- Degrees add and coefficients in the top degree multiply. -/
theorem coeff_mul_matrix {R : Type*} [CommRing R] {M N : Matrix κ κ R[X]} {dM dN : ℕ}
    (hM : ∀ a b, (M a b).natDegree ≤ dM) (hN : ∀ a b, (N a b).natDegree ≤ dN) :
    (∀ a b, ((M * N) a b).natDegree ≤ dM + dN) ∧
      (M * N).map (fun f => f.coeff (dM + dN)) =
        M.map (fun f => f.coeff dM) * N.map (fun f => f.coeff dN) := by
  refine ⟨fun a b => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact natDegree_sum_le_of_forall_le _ _ fun c _ =>
      natDegree_mul_le.trans (add_le_add (hM a c) (hN c b))
  · ext a b
    simp [Matrix.mul_apply, coeff_mul_add_eq_of_natDegree_le (hM _ _) (hN _ _)]

omit [Fintype κ] in
/-- The bending polynomial has degree four, reached only at `(i, j)`. -/
theorem coeff_bendPoly (hij : i ≠ j) (B : Matrix κ κ ℂ) :
    (∀ a b, (bendPoly i j B a b).natDegree ≤ 4) ∧
      (bendPoly i j B).map (fun f => f.coeff 4) = Matrix.single i j (B i j) := by
  have hw : ∀ a b, 2 + bendWeight i j a - bendWeight i j b = 4 ↔ i = a ∧ j = b := by
    intro a b
    unfold bendWeight
    split_ifs <;> subst_vars <;> simp_all [eq_comm]
  refine ⟨fun a b => (natDegree_C_mul_X_pow_le _ _).trans ?_, ?_⟩
  · have := bendWeight_le i j a
    omega
  · ext a b
    simp only [Matrix.map_apply, bendPoly, of_apply, coeff_C_mul, coeff_X_pow, Matrix.single,
      mul_ite, mul_one, mul_zero]
    by_cases h : i = a ∧ j = b
    · rw [if_pos h, if_pos ((hw a b).2 h).symm, h.1, h.2]
    · rw [if_neg h, if_neg fun e => h ((hw a b).1 e.symm)]

/-- The degree and the top coefficients of the bent word. -/
theorem coeff_bendWord (hij : i ≠ j) (l : List (Matrix κ κ ℂ × Matrix κ κ ℂ)) :
    (∀ a b, (bendWord i j l a b).natDegree ≤ 4 * l.length) ∧
      (bendWord i j l).map (fun f => f.coeff (4 * l.length)) =
        (l.map fun p => p.1 * Matrix.single i j (p.2 i j)).prod := by
  induction l with
  | nil =>
    refine ⟨fun a b => ?_, ?_⟩ <;> [rw [bendWord]; rw [bendWord]]
    · rw [List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs <;> simp
    · ext a b
      simp [Matrix.one_apply, apply_ite (fun f : ℂ[X] => f.coeff 0)]
  | cons p l ih =>
    have hA : (∀ a b, ((p.1.map C) a b).natDegree ≤ 0) ∧
        (p.1.map C).map (fun f : ℂ[X] => f.coeff 0) = p.1 :=
      ⟨fun a b => by simp, by ext; simp⟩
    obtain ⟨hB, hB'⟩ := coeff_bendPoly i j hij p.2
    obtain ⟨h1, h1'⟩ := coeff_mul_matrix hA.1 hB
    obtain ⟨h2, h2'⟩ := coeff_mul_matrix h1 ih.1
    rw [show bendWord i j (p :: l) = p.1.map C * bendPoly i j p.2 * bendWord i j l by
      simp [bendWord], show 4 * (p :: l).length = 0 + 4 + 4 * l.length by simp; ring]
    exact ⟨h2, by rw [h2', h1', hA.2, hB', ih.2]; simp⟩

/-- The trace of a product of matrices each followed by a matrix unit. -/
theorem trace_prod_mul_single {R : Type*} [CommRing R] (p : Matrix κ κ R × Matrix κ κ R)
    (l : List (Matrix κ κ R × Matrix κ κ R)) :
    Matrix.trace ((p :: l).map fun q => q.1 * Matrix.single i j (q.2 i j)).prod =
      ((p :: l).map fun q => q.1 j i * q.2 i j).prod := by
  have key : ∀ l : List (Matrix κ κ R × Matrix κ κ R),
      Matrix.single i j 1 * (l.map fun q => q.1 * Matrix.single i j (q.2 i j)).prod =
        Matrix.single i j ((l.map fun q => q.1 j i * q.2 i j).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, ← mul_assoc,
        show Matrix.single i j (1 : R) * q.1 * Matrix.single i j (q.2 i j) =
          (q.1 j i * q.2 i j) • Matrix.single i j (1 : R) by
            rw [Matrix.single_mul_mul_single, Matrix.smul_single]; simp,
        Matrix.smul_mul, ih, Matrix.smul_single, smul_eq_mul]
  rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc,
    show Matrix.single i j (p.2 i j) = p.2 i j • Matrix.single i j (1 : R) by simp,
    Matrix.smul_mul, key, Matrix.smul_single, Matrix.trace_mul_single]
  simp [mul_assoc]

/-- The top coefficient of the trace of the bent word. -/
theorem coeff_trace_bendWord (hij : i ≠ j) (p : Matrix κ κ ℂ × Matrix κ κ ℂ)
    (l : List (Matrix κ κ ℂ × Matrix κ κ ℂ)) :
    (Matrix.trace (bendWord i j (p :: l))).coeff (4 * (p :: l).length) =
      ((p :: l).map fun q => q.1 j i * q.2 i j).prod := by
  rw [← trace_prod_mul_single i j p l, ← (coeff_bendWord i j hij (p :: l)).2]
  simp [Matrix.trace, finsetSum_coeff]

/-- A bent word of at most `d` pairs has trace of degree at most `4 d` after clearing. -/
theorem exists_bendTrace (hij : i ≠ j) {d : ℕ} {l : List (Matrix κ κ ℂ × Matrix κ κ ℂ)}
    (hd : l.length ≤ d) :
    ∃ P : ℂ[X], P.natDegree ≤ 4 * d ∧
      ∀ t : ℂ, ‖t‖ = 1 → P.eval t = t ^ (2 * d) * Matrix.trace (bentProd i j t l) := by
  refine ⟨X ^ (2 * (d - l.length)) * Matrix.trace (bendWord i j l), ?_, fun t ht => ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have : (Matrix.trace (bendWord i j l)).natDegree ≤ 4 * l.length :=
      natDegree_sum_le_of_forall_le _ _ fun a _ => (coeff_bendWord i j hij l).1 a a
    omega
  · have h : (Matrix.trace (bendWord i j l)).eval t =
        Matrix.trace ((bendWord i j l).map (Polynomial.eval t)) :=
      AddMonoidHom.map_trace (Polynomial.evalRingHom t) _
    rw [eval_mul, eval_pow, eval_X, h, eval_bendWord i j ht, trace_smul, smul_eq_mul, ← mul_assoc,
      ← pow_add, show 2 * (d - l.length) + 2 * l.length = 2 * d by omega]

/-- A list of pairs with non-zero entries at `(j, i)` and `(i, j)` whose bent trace is, up to a
factor, of degree `d` has at most `d` pairs. -/
theorem le_of_bendTrace_eq (hij : i ≠ j) {d : ℕ} {l : List (Matrix κ κ ℂ × Matrix κ κ ℂ)}
    (hl : ∀ p ∈ l, p.1 j i ≠ 0 ∧ p.2 i j ≠ 0) {P : ℂ[X]} (hP : P.natDegree ≤ 4 * d) (c : ℂ)
    (h : ∀ t : ℂ, ‖t‖ = 1 → c * P.eval t = t ^ (2 * d) * Matrix.trace (bentProd i j t l)) :
    l.length ≤ d := by
  by_contra hlt
  obtain ⟨p, l', rfl⟩ := List.exists_cons_of_ne_nil (l := l) (fun e => by simp [e] at hlt)
  set L := (p :: l').length
  have hev : ∀ t : ℂ, ‖t‖ = 1 → (Matrix.trace (bendWord i j (p :: l'))).eval t =
      (X ^ (2 * (L - d)) * C c * P).eval t := fun t ht => by
    rw [show (Matrix.trace (bendWord i j (p :: l'))).eval t =
        Matrix.trace ((bendWord i j (p :: l')).map (Polynomial.eval t)) from
      AddMonoidHom.map_trace (Polynomial.evalRingHom t) _, eval_bendWord i j ht, trace_smul,
      smul_eq_mul, eval_mul, eval_mul, eval_pow, eval_X, eval_C, mul_assoc, h t ht, ← mul_assoc,
      ← pow_add, show 2 * (L - d) + 2 * d = 2 * L by omega]
  have hinf : ((fun s : ℝ => Complex.exp (s * Complex.I)) '' Set.Ioo 0 1).Infinite := by
    refine (Set.Ioo_infinite zero_lt_one).image fun s hs u hu hsu => ?_
    have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := s * Complex.I) (y := u * Complex.I)
      (by simp; linarith [Real.pi_pos, hs.1]) (by simp; linarith [Real.two_le_pi, hs.2])
      (by simp; linarith [Real.pi_pos, hu.1]) (by simp; linarith [Real.two_le_pi, hu.2]) hsu
    simpa using h
  have heq : Matrix.trace (bendWord i j (p :: l')) = X ^ (2 * (L - d)) * C c * P := by
    refine eq_of_infinite_eval_eq _ _ (hinf.mono ?_)
    rintro _ ⟨s, -, rfl⟩
    exact hev _ (Complex.norm_exp_ofReal_mul_I s)
  have h0 : (Matrix.trace (bendWord i j (p :: l'))).coeff (4 * L) = 0 := by
    rw [heq]
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le ?_)
    have h1 : (X ^ (2 * (L - d)) * C c : ℂ[X]).natDegree ≤ 2 * (L - d) :=
      (natDegree_mul_C_le _ _).trans (by simp)
    omega
  rw [coeff_trace_bendWord i j hij] at h0
  obtain ⟨q, hq, hq0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  exact mul_ne_zero (hl q hq).1 (hl q hq).2 hq0

end LowDimensionalTopology.SUnKernel
