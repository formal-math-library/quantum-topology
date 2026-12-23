import Canon.Lemmas.SUnitEquation.Abv
import Canon.Lemmas.SUnitEquation.Gauge
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.RingTheory.Localization.Integer

/-!
# The low-height lemma

Let `L` be a system of linear forms with integer coefficients, one square system for each place
in `S` or infinite, and let `c` be exponents with sum at most `δ / 4`. A hyperplane `T` of `K ^ ι`
spanned by `S`-integral points of the box `Q ^ c` shrunk by `Q ^ (-δ)` either belongs to a finite
set that does not depend on `Q`, or has a normal vector of height at least `Q ^ κ`
(`SUnitEquation.exists_finset_or_height_ge`).

The normal vector `b` of `T` is taken to be the vector of maximal minors of the spanning points
(`SUnitEquation.LowHeight.normal`), so that its coordinates are `S`-integers. At each place `v`
the form `b` is a combination of the rows of `L v`; its coefficients, multiplied by the
determinant of `L v`, are `SUnitEquation.LowHeight.coef L v b`.

* A coefficient is a determinant of values of the rows of `L v` at the spanning points, so it is
  small (`SUnitEquation.LowHeight.abv_coef_normal_le`).
* A non-zero coefficient is an integer combination of the coordinates of `b`, so by the product
  formula it is not small compared to these coordinates and to the height of `b`
  (`SUnitEquation.LowHeight.abv_le_liouvilleConst_mul`).
* Multiplying over the places, for a non-zero coordinate of `b`
  (`SUnitEquation.LowHeight.one_le_prod_bound`): either the height of `b` is large, or the rows
  that occur in `b` at the various places have exponents of very negative sum. In the second case
  an integer form with the same rows at every place (`SUnitEquation.LowHeight.intVec`) vanishes
  at the spanning points (`SUnitEquation.LowHeight.sum_eq_zero_of_small`), so that `T` is its
  kernel, and there is one such form for each choice of rows.
-/

open NumberField Matrix

namespace SUnitEquation

namespace LowHeight

/-! ### The hyperplane spanned by `r` points and its normal vector -/

section Rows

variable {F ι : Type*} {r : ℕ}

/-- The square matrix whose rows are the points `y a` and, in the last place, `x`; the rows are
numbered by `ι` through the bijection `e`. -/
def rowMat (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) (x : ι → F) : Matrix ι ι F :=
  Matrix.of fun k => (Fin.snoc y x : Fin (r + 1) → ι → F) (e k)

/-- The last row of `rowMat e y x` is `x`. -/
lemma rowMat_last (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) (x : ι → F) :
    rowMat e y x (e.symm (Fin.last r)) = x := by
  change (Fin.snoc y x : Fin (r + 1) → ι → F) (e (e.symm (Fin.last r))) = x
  rw [Equiv.apply_symm_apply, Fin.snoc_last]

/-- The row of index `a` of `rowMat e y x` is `y a`. -/
lemma rowMat_castSucc (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) (x : ι → F) (a : Fin r) :
    rowMat e y x (e.symm a.castSucc) = y a := by
  change (Fin.snoc y x : Fin (r + 1) → ι → F) (e (e.symm a.castSucc)) = y a
  rw [Equiv.apply_symm_apply, Fin.snoc_castSucc]

/-- Every row of `rowMat e y x` is `x` or one of the `y a`. -/
lemma rowMat_cases (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) (x : ι → F) (k : ι) :
    (k = e.symm (Fin.last r) ∧ rowMat e y x k = x) ∨
      ∃ a : Fin r, k = e.symm a.castSucc ∧ rowMat e y x k = y a := by
  obtain ⟨i, rfl⟩ := e.symm.surjective k
  induction i using Fin.lastCases with
  | last => exact Or.inl ⟨rfl, rowMat_last e y x⟩
  | cast a => exact Or.inr ⟨a, rfl, rowMat_castSucc e y x a⟩

end Rows

section Normal

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

omit [Fintype ι] in
/-- The matrix `rowMat e y x` is `rowMat e y 0` with its last row replaced by `x`. -/
lemma rowMat_eq_updateRow (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) (x : ι → F) :
    rowMat e y x = (rowMat e y 0).updateRow (e.symm (Fin.last r)) x := by
  ext k j
  rcases rowMat_cases e y x k with ⟨rfl, h⟩ | ⟨a, rfl, h⟩
  · rw [h, Matrix.updateRow_self]
  · have hne : e.symm a.castSucc ≠ e.symm (Fin.last r) :=
      fun h' => (Fin.castSucc_lt_last a).ne (e.symm.injective h')
    rw [h, Matrix.updateRow_ne hne, rowMat_castSucc]

/-- The normal vector of the hyperplane spanned by the `y a`: the cofactors of the last row of
`rowMat e y x`. -/
def normal (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) : ι → F :=
  fun j => (rowMat e y 0).adjugate j (e.symm (Fin.last r))

/-- The determinant of a matrix with the row `i₀` replaced by `x` is the sum of the coordinates of
`x` times the cofactors of that row. -/
lemma det_updateRow_eq_sum (A : Matrix ι ι F) (i₀ : ι) (x : ι → F) :
    (A.updateRow i₀ x).det = ∑ j, A.adjugate j i₀ * x j := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  rfl

/-- The sum of the `normal e y j * x j` is the determinant of `rowMat e y x`. -/
lemma sum_normal_mul (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) (x : ι → F) :
    ∑ j, normal e y j * x j = (rowMat e y x).det := by
  rw [rowMat_eq_updateRow, det_updateRow_eq_sum]
  rfl

/-- The coordinate `j` of the normal vector is the determinant of `rowMat e y x` with `x` the basis
vector of `j`. -/
lemma normal_apply (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) (j : ι) :
    normal e y j = (rowMat e y (Pi.single j 1)).det := by
  rw [rowMat_eq_updateRow, ← Matrix.adjugate_apply]
  rfl

/-- The normal vector is orthogonal to every point `y a`: the sum of the `normal e y j * y a j` is
zero. -/
lemma sum_normal_mul_self (e : ι ≃ Fin (r + 1)) (y : Fin r → ι → F) (a : Fin r) :
    ∑ j, normal e y j * y a j = 0 := by
  rw [sum_normal_mul]
  have hne : e.symm a.castSucc ≠ e.symm (Fin.last r) :=
    fun h' => (Fin.castSucc_lt_last a).ne (e.symm.injective h')
  refine Matrix.det_zero_of_row_eq hne ?_
  rw [rowMat_castSucc, rowMat_last]

/-- If the points `y a` are linearly independent and one fewer than the coordinates, then the matrix
`rowMat e y x₀` has a nonzero determinant for some point `x₀`. -/
lemma exists_det_rowMat_ne_zero (hr : r + 1 = Fintype.card ι) (e : ι ≃ Fin (r + 1))
    {y : Fin r → ι → F} (hy : LinearIndependent F y) :
    ∃ x₀ : ι → F, (rowMat e y x₀).det ≠ 0 := by
  have hlt : Submodule.span F (Set.range y) ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_eq_card hy
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ Submodule.span F (Set.range y) := by
    by_contra h
    exact hlt (Submodule.eq_top_iff'.2 fun x => by_contra fun hx => h ⟨x, hx⟩)
  refine ⟨x₀, ?_⟩
  have hli : LinearIndependent F (Fin.snoc y x₀ : Fin (r + 1) → ι → F) :=
    linearIndependent_finSnoc.2 ⟨hy, hx₀⟩
  have hrows : LinearIndependent F (rowMat e y x₀).row := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)).ne_zero

/-- If the points `y a` are linearly independent and one fewer than the coordinates, their normal
vector is not zero. -/
lemma normal_ne_zero (hr : r + 1 = Fintype.card ι) (e : ι ≃ Fin (r + 1))
    {y : Fin r → ι → F} (hy : LinearIndependent F y) : normal e y ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_det_rowMat_ne_zero hr e hy
  intro h0
  apply hx₀
  rw [← sum_normal_mul, h0]
  simp

/-- Every non-zero vector orthogonal to the `y a` is a non-zero multiple of `normal e y`. -/
lemma exists_smul_normal (hr : r + 1 = Fintype.card ι) (e : ι ≃ Fin (r + 1))
    {y : Fin r → ι → F} (hy : LinearIndependent F y) {b : ι → F} (hb : b ≠ 0)
    (hby : ∀ a, ∑ j, b j * y a j = 0) : ∃ t : F, t ≠ 0 ∧ b = t • normal e y := by
  obtain ⟨x₀, hx₀⟩ := exists_det_rowMat_ne_zero hr e hy
  set t : F := (∑ j, b j * x₀ j) / (rowMat e y x₀).det with ht
  have hd : b - t • normal e y = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hx₀ ?_
    funext k
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rcases rowMat_cases e y x₀ k with ⟨-, h⟩ | ⟨a, -, h⟩
    · rw [h]
      have h1 : ∑ j, x₀ j * (b j - t * normal e y j)
          = ∑ j, b j * x₀ j - t * ∑ j, normal e y j * x₀ j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, sum_normal_mul, ht, div_mul_cancel₀ _ hx₀, sub_self]
    · rw [h]
      have h1 : ∑ j, y a j * (b j - t * normal e y j)
          = ∑ j, b j * y a j - t * ∑ j, normal e y j * y a j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hby a, sum_normal_mul_self, mul_zero, sub_zero]
  have hbt : b = t • normal e y := sub_eq_zero.1 hd
  refine ⟨t, ?_, hbt⟩
  intro ht0
  exact hb (by rw [hbt, ht0, zero_smul])

/-- The linear form with coefficients `a`. -/
def formK (a : ι → F) : (ι → F) →ₗ[F] F where
  toFun x := ∑ j, a j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum, mul_left_comm]

/-- A hyperplane spanned by independent points is the kernel of every non-zero form that
vanishes at these points. -/
lemma span_eq_ker_formK (hr : r + 1 = Fintype.card ι) {y : Fin r → ι → F}
    (hy : LinearIndependent F y) {a : ι → F} (ha : a ≠ 0)
    (h : ∀ k, ∑ j, a j * y k j = 0) :
    Submodule.span F (Set.range y) = LinearMap.ker (formK a) := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact h k)) ?_
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, a j₀ ≠ 0 := Function.ne_iff.1 ha
  have hsurj : Function.Surjective (formK a) := by
    intro t
    refine ⟨Pi.single j₀ (t / a j₀), ?_⟩
    change ∑ j, a j * (Pi.single j₀ (t / a j₀) : ι → F) j = t
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_div_cancel₀ _ hj₀]
  have h1 := LinearMap.finrank_range_add_finrank_ker (formK a)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  rw [finrank_span_eq_card hy, Fintype.card_fin]
  omega

end Normal

/-! ### A real inequality -/

/-- The computation behind the height alternative: if a product over the places of terms
`C * H * (Q ^ (-δ)) ^ (n - 1) * Q ^ u v` is at least one and the exponents `u v` have sum at most
`δ / 2`, then `H` is at least a power of `Q`. -/
lemma rpow_le_of_one_le_prod {P : Type*} [Fintype P] [Nonempty P] {n : ℕ} (hn : 2 ≤ n)
    {C H Q δ : ℝ} (hC : 1 ≤ C) (hH : 0 < H) (hδ : 0 < δ) (hQ : 1 ≤ Q)
    (hQC : C ≤ Q ^ (δ / (4 * Fintype.card P))) (u : P → ℝ) (hu : ∑ v, u v ≤ δ / 2)
    (h : 1 ≤ ∏ v : P, (C * H * ((Q ^ (-δ)) ^ (n - 1) * Q ^ u v))) :
    Q ^ (δ / (4 * Fintype.card P)) ≤ H := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hs : 0 < Fintype.card P := Fintype.card_pos
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set s := Fintype.card P with hsdef
  set q := Q ^ (δ / (4 * s)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hQ0 _
  have h1 : ∏ v : P, (C * H * ((Q ^ (-δ)) ^ (n - 1) * Q ^ u v))
      = (C * H) ^ s * (((Q ^ (-δ)) ^ (n - 1)) ^ s * Q ^ (∑ v, u v)) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [Real.rpow_sum_of_pos hQ0, mul_pow]
  have h2 : ((Q ^ (-δ)) ^ (n - 1)) ^ s ≤ Q ^ (-δ) := by
    rw [← pow_mul]
    refine pow_le_of_le_one (Real.rpow_nonneg hQ0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith)) ?_
    have : 0 < n - 1 := by omega
    positivity
  have h3 : Q ^ (∑ v, u v) ≤ Q ^ (δ / 2) := Real.rpow_le_rpow_of_exponent_le hQ hu
  have h4 : 1 ≤ (C * H) ^ s * Q ^ (-(δ / 2)) := by
    rw [h1] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ((Q ^ (-δ)) ^ (n - 1)) ^ s * Q ^ (∑ v, u v) ≤ Q ^ (-δ) * Q ^ (δ / 2) :=
          mul_le_mul h2 h3 (Real.rpow_nonneg hQ0.le _) (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ (-(δ / 2)) := by rw [← Real.rpow_add hQ0]; congr 1; ring
  have h5 : Q ^ (δ / 2) ≤ (C * H) ^ s := by
    have h6 : Q ^ (-(δ / 2)) * Q ^ (δ / 2) = 1 := by
      rw [← Real.rpow_add hQ0]; simp
    calc Q ^ (δ / 2) = 1 * Q ^ (δ / 2) := (one_mul _).symm
      _ ≤ (C * H) ^ s * Q ^ (-(δ / 2)) * Q ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hQ0.le _)
      _ = (C * H) ^ s := by rw [mul_assoc, h6, mul_one]
  have h7 : (q ^ 2) ^ s = Q ^ (δ / 2) := by
    rw [← pow_mul, hq, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
    congr 1
    have : (s : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have h8 : q ^ 2 ≤ C * H := by
    rw [← h7] at h5
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hs.ne').1 h5
  have h9 : C * q ≤ C * H := by nlinarith
  exact le_of_mul_le_mul_left h9 hC0

end LowHeight

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

/-- The absolute value at a place is at most the multiplicative height. -/
theorem abv_le_mulHeight₁ (v : Place K S) (x : K) : abv v x ≤ Height.mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have hinf : 1 ≤ ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult :=
    Finset.one_le_prod fun w _ => one_le_pow₀ (le_max_right _ _)
  have hfin : 1 ≤ ∏ᶠ w : FinitePlace K, max (w x) 1 := one_le_finprod fun _ => le_max_right _ _
  rcases v with w | w
  · have h1 : w x ^ w.mult ≤ max (w x) 1 ^ w.mult :=
      pow_le_pow_left₀ (apply_nonneg w x) (le_max_left _ _) _
    have h2 : max (w x) 1 ^ w.mult ≤ ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := by
      have := Finset.le_prod_max_one (Finset.mem_univ w)
        (fun w : InfinitePlace K => max (w x) 1 ^ w.mult)
      refine this.trans (le_of_eq (Finset.prod_congr rfl fun w' _ => ?_))
      exact max_eq_left (one_le_pow₀ (le_max_right _ _))
    calc abv (Sum.inl w) x = w x ^ w.mult := rfl
      _ ≤ ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := h1.trans h2
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hinf) hfin
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [abv_zero]
      exact mul_nonneg (zero_le_one.trans hinf) (zero_le_one.trans hfin)
    have hfs : (Function.mulSupport fun w : FinitePlace K => max (w x) 1).Finite := by
      have hfs' : (Function.mulSupport fun w : FinitePlace K => w x).Finite :=
        FinitePlace.hasFiniteMulSupport hx
      refine hfs'.subset fun w hw => ?_
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h
      exact hw (by simp [h])
    set F : Finset (FinitePlace K) := hfs.toFinset ∪ {(w : FinitePlace K)} with hF
    have h1 : ∏ᶠ w : FinitePlace K, max (w x) 1 = ∏ w ∈ F, max (w x) 1 :=
      finprod_eq_prod_of_mulSupport_subset _ (by
        intro w' hw'
        rw [hF, Finset.coe_union, Set.Finite.coe_toFinset]
        exact Or.inl hw')
    have h2 : (w : FinitePlace K) x ≤ ∏ w ∈ F, max (w x) 1 :=
      Finset.le_prod_max_one (by simp [hF]) fun w : FinitePlace K => w x
    calc abv (Sum.inr w) x = (w : FinitePlace K) x := rfl
      _ ≤ ∏ᶠ w : FinitePlace K, max (w x) 1 := by rw [h1]; exact h2
      _ ≤ _ := le_mul_of_one_le_left (zero_le_one.trans hfin) hinf

namespace LowHeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-! ### The coefficients of a form in the rows of `L v` -/

/-- The coefficients, multiplied by the determinant of `L v`, of the form `b` in the rows of
`L v`. -/
def coef (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (b : ι → K) (i : ι) : K :=
  ∑ j, b j * (((L v).adjugate j i : ℤ) : K)

/-- The determinant of `L v` times the value of the form `b` at `x` is the combination of the values
at `x` of the rows of `L v` with the coefficients `coef L v b i`. -/
lemma det_mul_sum_eq (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (b x : ι → K) :
    (((L v).det : ℤ) : K) * ∑ j, b j * x j
      = ∑ i, coef L v b i * ∑ j, ((L v i j : ℤ) : K) * x j := by
  have hadj : ((L v).adjugate.map (Int.castRingHom K)) * ((L v).map (Int.castRingHom K))
      = (((L v).det : ℤ) : K) • (1 : Matrix ι ι K) := by
    rw [← Matrix.map_mul, Matrix.adjugate_mul]
    ext l j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  have h1 : ∑ i, coef L v b i * ∑ j, ((L v i j : ℤ) : K) * x j
      = (b ᵥ* ((L v).adjugate.map (Int.castRingHom K))) ⬝ᵥ
          (((L v).map (Int.castRingHom K)) *ᵥ x) := rfl
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hadj, Matrix.vecMul_smul,
    Matrix.vecMul_one, smul_dotProduct]
  rfl

/-- If `L v` has a nonzero determinant, a nonzero form `b` has a nonzero coefficient in the rows of
`L v`. -/
lemma exists_coef_ne_zero (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    (v : Place K S) {b : ι → K} (hb : b ≠ 0) : ∃ i, coef L v b i ≠ 0 := by
  by_contra h
  have h' : ∀ i, coef L v b i = 0 := fun i => by_contra fun hi => h ⟨i, hi⟩
  apply hb
  funext j
  have h1 := det_mul_sum_eq L v b (Pi.single j 1)
  have h2 : ∑ l, b l * (Pi.single j (1 : K) : ι → K) l = b j := by
    simp [Pi.single_apply]
  rw [h2, Finset.sum_eq_zero (fun i _ => by rw [h' i, zero_mul])] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 (hL v))

/-- The coefficient `i` of the normal vector in the rows of `L v` is the determinant of the product
of `rowMat e y 0` and the transpose of `L v` with its last row replaced by the basis vector of `i`.
-/
lemma coef_normal_eq (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (e : ι ≃ Fin (r + 1))
    (y : Fin r → ι → K) (i : ι) :
    coef L v (normal e y) i
      = ((rowMat e y 0 * ((L v).map (Int.castRingHom K)).transpose).updateRow
          (e.symm (Fin.last r)) (Pi.single i 1)).det := by
  rw [← Matrix.adjugate_apply, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, mul_comm]
  rfl

/-- The normal vector of points with `S`-integral coordinates has `S`-integral coordinates. -/
lemma isSInteger_normal (e : ι ≃ Fin (r + 1)) {y : Fin r → ι → K}
    (hy : ∀ a i, IsSInteger K S (y a i)) (j : ι) : IsSInteger K S (normal e y j) := by
  rw [normal_apply]
  refine IsSInteger.det fun k l => ?_
  rcases rowMat_cases e y (Pi.single j 1) k with ⟨-, h⟩ | ⟨a, -, h⟩
  · rw [h]
    by_cases hl : l = j
    · rw [hl, Pi.single_eq_same]
      exact IsSInteger.one
    · rw [Pi.single_eq_of_ne hl]
      exact IsSInteger.zero
  · rw [h]
    exact hy a l

/-- The coefficients of the normal vector in the rows of `L v` are small when the points `y a`
lie in a small box. -/
lemma abv_coef_normal_le (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (e : ι ≃ Fin (r + 1))
    {y : Fin r → ι → K} (c : Place K S → ι → ℝ) {Q δ : ℝ} (hQ : 0 < Q)
    (hy : ∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) (i : ι) :
    abv v (coef L v (normal e y) i)
      ≤ ((Fintype.card ι).factorial : ℝ) ^ 2 *
          ((Q ^ (-δ)) ^ (Fintype.card ι - 1) * Q ^ (∑ j, c v j - c v i)) := by
  rw [coef_normal_eq]
  have h := abv_det_le v
    ((rowMat e y 0 * ((L v).map (Int.castRingHom K)).transpose).updateRow
      (e.symm (Fin.last r)) (Pi.single i 1))
    (a := fun k => if k = e.symm (Fin.last r) then Q ^ (-(c v i)) else Q ^ (-δ))
    (b := fun j => Q ^ c v j)
    (fun k => by split_ifs <;> exact (Real.rpow_pos_of_pos hQ _).le)
    (fun j => (Real.rpow_pos_of_pos hQ _).le) ?_
  · have hprod : (∏ k, if k = e.symm (Fin.last r) then Q ^ (-(c v i)) else Q ^ (-δ)) *
        ∏ j, Q ^ c v j = (Q ^ (-δ)) ^ (Fintype.card ι - 1) * Q ^ (∑ j, c v j - c v i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (e.symm (Fin.last r))),
        if_pos rfl, Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Real.rpow_sum_of_pos hQ, sub_eq_add_neg, Real.rpow_add hQ]
      ring
    rw [hprod] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos _) (Place.mult_le_two v)
  · intro k j
    by_cases hk : k = e.symm (Fin.last r)
    · rw [hk, Matrix.updateRow_self, if_pos rfl]
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same, abv_one, ← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero]
      · rw [Pi.single_eq_of_ne hj, abv_zero]
        exact mul_nonneg (Real.rpow_pos_of_pos hQ _).le (Real.rpow_pos_of_pos hQ _).le
    · rw [Matrix.updateRow_ne hk, if_neg hk]
      rcases rowMat_cases e y 0 k with ⟨h, -⟩ | ⟨a, -, h⟩
      · exact absurd h hk
      · have h1 : (rowMat e y 0 * ((L v).map (Int.castRingHom K)).transpose) k j
            = ∑ l, ((L v j l : ℤ) : K) * y a l := by
          rw [Matrix.mul_apply, h]
          exact Finset.sum_congr rfl fun l _ => by
            rw [Matrix.transpose_apply, Matrix.map_apply, mul_comm]; rfl
        rw [h1]
        exact (hy a).2 v j

/-! ### The Liouville inequality -/

/-- The matrix of the linear map `b ↦ (b j, coef L v b i)`. -/
def liouvilleMat (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (i j : ι) : Fin 2 × ι → K :=
  fun p => ![Pi.single j (1 : K), fun l => (((L v).adjugate l i : ℤ) : K)] p.1 p.2

/-- The constant of the Liouville inequality. -/
noncomputable def liouvilleConst (L : Place K S → Matrix ι ι ℤ) : ℝ :=
  1 + ∑ v, ∑ i, ∑ j,
    (Nat.card ι : ℝ) ^ Height.totalWeight K * Height.mulHeight (liouvilleMat L v i j)

/-- The constant of the Liouville inequality is at least `1`. -/
lemma one_le_liouvilleConst (L : Place K S → Matrix ι ι ℤ) : 1 ≤ liouvilleConst L := by
  refine le_add_of_nonneg_right ?_
  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (by positivity) (Height.mulHeight_pos _).le

/-- **Liouville inequality**: a non-zero coefficient of `b` in the rows of `L v` is not small
compared to the coordinates of `b`, up to the height of `b`. -/
lemma abv_le_liouvilleConst_mul (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (b : ι → K)
    {i : ι} (hi : coef L v b i ≠ 0) (j : ι) :
    abv v (b j) ≤ liouvilleConst L * Height.mulHeight b * abv v (coef L v b i) := by
  have : Nonempty ι := ⟨i⟩
  have h1 : abv v (b j) = abv v (b j / coef L v b i) * abv v (coef L v b i) := by
    rw [← abv_mul, div_mul_cancel₀ _ hi]
  have h2 : abv v (b j / coef L v b i) ≤ liouvilleConst L * Height.mulHeight b := by
    refine (abv_le_mulHeight₁ v _).trans ?_
    rw [Height.mulHeight₁_div_eq_mulHeight]
    have h3 : (![b j, coef L v b i] : Fin 2 → K)
        = fun p => ∑ l, liouvilleMat L v i j (p, l) * b l := by
      funext p
      fin_cases p
      · simp [liouvilleMat, Pi.single_apply]
      · simp [liouvilleMat, coef, mul_comm]
    rw [h3]
    refine (Height.mulHeight_linearMap_apply_le (liouvilleMat L v i j) b).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Height.mulHeight_pos _).le
    have h4 : ∀ v' i' j', 0 ≤ (Nat.card ι : ℝ) ^ Height.totalWeight K *
        Height.mulHeight (liouvilleMat L v' i' j') :=
      fun v' i' j' => mul_nonneg (by positivity) (Height.mulHeight_pos _).le
    calc (Nat.card ι : ℝ) ^ Height.totalWeight K * Height.mulHeight (liouvilleMat L v i j)
        ≤ ∑ j', (Nat.card ι : ℝ) ^ Height.totalWeight K *
            Height.mulHeight (liouvilleMat L v i j') :=
          Finset.single_le_sum (f := fun j' => (Nat.card ι : ℝ) ^ Height.totalWeight K *
            Height.mulHeight (liouvilleMat L v i j')) (fun j' _ => h4 v i j') (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', (Nat.card ι : ℝ) ^ Height.totalWeight K *
            Height.mulHeight (liouvilleMat L v i' j') :=
          Finset.single_le_sum (f := fun i' => ∑ j', (Nat.card ι : ℝ) ^ Height.totalWeight K *
            Height.mulHeight (liouvilleMat L v i' j'))
            (fun i' _ => Finset.sum_nonneg fun j' _ => h4 v i' j') (Finset.mem_univ i)
      _ ≤ ∑ v', ∑ i', ∑ j', (Nat.card ι : ℝ) ^ Height.totalWeight K *
            Height.mulHeight (liouvilleMat L v' i' j') :=
          Finset.single_le_sum (f := fun v' => ∑ i', ∑ j',
            (Nat.card ι : ℝ) ^ Height.totalWeight K * Height.mulHeight (liouvilleMat L v' i' j'))
            (fun v' _ => Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => h4 v' i' j')
            (Finset.mem_univ v)
      _ ≤ liouvilleConst L := le_add_of_nonneg_left zero_le_one
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 (abv_nonneg v _)

/-- The main inequality: the product formula for a coordinate of the normal vector, the
Liouville inequality and the bound for the coefficients of the normal vector. -/
lemma one_le_prod_bound (L : Place K S → Matrix ι ι ℤ) (hr : r + 1 = Fintype.card ι)
    (e : ι ≃ Fin (r + 1)) {y : Fin r → ι → K} (hyli : LinearIndependent K y)
    (c : Place K S → ι → ℝ) {Q δ : ℝ} (hQ : 0 < Q)
    (hy : ∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) (iv : Place K S → ι)
    (hiv : ∀ v, coef L v (normal e y) (iv v) ≠ 0) :
    1 ≤ ∏ v : Place K S, (liouvilleConst L * Height.mulHeight (normal e y) *
        (((Fintype.card ι).factorial : ℝ) ^ 2 *
          ((Q ^ (-δ)) ^ (Fintype.card ι - 1) * Q ^ (∑ j, c v j - c v (iv v))))) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, normal e y j₀ ≠ 0 := Function.ne_iff.1 (normal_ne_zero hr e hyli)
  refine (one_le_prod_abv hj₀ (isSInteger_normal e (fun a i => (hy a).1 i) j₀)).trans ?_
  refine Finset.prod_le_prod (fun v _ => abv_nonneg v _) fun v _ => ?_
  refine (abv_le_liouvilleConst_mul L v _ (hiv v) j₀).trans ?_
  exact mul_le_mul_of_nonneg_left (abv_coef_normal_le L v e c hQ hy (iv v))
    (mul_nonneg (zero_le_one.trans (one_le_liouvilleConst L)) (Height.mulHeight_pos _).le)

/-! ### Integer forms with prescribed rows -/

omit [DecidableEq ι] in
/-- A system of homogeneous linear equations with integer coefficients that has a non-zero
solution in `K` has a non-zero solution in integers. -/
lemma exists_int_solution {b : ι → K} (hb : b ≠ 0) (E : Set (ι → ℤ))
    (hE : ∀ m ∈ E, ∑ j, b j * ((m j : ℤ) : K) = 0) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ ∀ m ∈ E, ∑ j, a j * m j = 0 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, b j₀ ≠ 0 := Function.ne_iff.1 hb
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ K, φ (b j₀) ≠ 0 := by
    by_contra h
    exact hj₀ ((Module.forall_dual_apply_eq_zero_iff ℚ (b j₀)).1
      fun φ => by_contra fun hφ => h ⟨φ, hφ⟩)
  have hsol : ∀ m ∈ E, ∑ j, φ (b j) * ((m j : ℤ) : ℚ) = 0 := by
    intro m hm
    have h1 : ∀ j, φ (b j) * ((m j : ℤ) : ℚ) = φ (b j * ((m j : ℤ) : K)) := by
      intro j
      have h2 : b j * ((m j : ℤ) : K) = ((m j : ℤ) : ℚ) • b j := by
        rw [Rat.smul_def, Rat.cast_intCast, mul_comm]
      rw [h2, map_smul, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum, hE m hm, map_zero]
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun j => φ (b j))
  choose a ha using hN
  have hN0 : ((N : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero N)
  have ha' : ∀ j, ((a j : ℤ) : ℚ) = ((N : ℤ) : ℚ) * φ (b j) := by
    intro j
    have := ha j
    rw [zsmul_eq_mul] at this
    rw [← this]
    rfl
  refine ⟨a, ?_, fun m hm => ?_⟩
  · intro h0
    have := ha' j₀
    rw [h0, Pi.zero_apply, Int.cast_zero] at this
    exact (mul_ne_zero hN0 hφ) this.symm
  · have h3 : ((∑ j, a j * m j : ℤ) : ℚ) = 0 := by
      push_cast
      rw [Finset.sum_congr rfl fun j _ => by rw [ha' j, mul_assoc], ← Finset.mul_sum, hsol m hm,
        mul_zero]
    exact_mod_cast h3

open Classical in
/-- A non-zero integer vector, if there is one, all of whose coefficients in the rows of `L v`
outside of `I v` vanish, for every place `v`; zero otherwise. -/
noncomputable def intVec (L : Place K S → Matrix ι ι ℤ) (I : Place K S → Finset ι) : ι → ℤ :=
  if h : ∃ a : ι → ℤ, a ≠ 0 ∧ ∀ v, ∀ i ∉ I v, ∑ j, a j * (L v).adjugate j i = 0 then
    h.choose
  else 0

/-- The constant in the bound for the value of an integer form in terms of the rows of `L v`. -/
noncomputable def formConst (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (a : ι → ℤ) : ℝ :=
  (Fintype.card ι : ℝ) ^ v.mult * ∑ i, abv v (coef L v (fun j => ((a j : ℤ) : K)) i)

/-- The constant `formConst L v a` is nonnegative. -/
lemma formConst_nonneg (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (a : ι → ℤ) :
    0 ≤ formConst L v a :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abv_nonneg v _)

/-- If the coefficients of the integer form `a` in the rows of `L v` outside `I v` vanish and the
rows of `L v` in `I v` have absolute value at most `w v` at `x`, then the absolute value at `v` of
the determinant of `L v` times that of the value of `a` at `x` is at most `formConst L v a * w v`.
-/
lemma abv_det_mul_abv_le (L : Place K S → Matrix ι ι ℤ) {a : ι → ℤ}
    {I : Place K S → Finset ι}
    (ha : ∀ v, ∀ i ∉ I v, ∑ j, a j * (L v).adjugate j i = 0) (x : ι → K)
    (w : Place K S → ℝ) (hw : ∀ v, 0 ≤ w v) (hx : ∀ v, ∀ i ∈ I v, formAbv L v i x ≤ w v)
    (v : Place K S) :
    abv v (((L v).det : ℤ) : K) * abv v (∑ j, ((a j : ℤ) : K) * x j)
      ≤ formConst L v a * w v := by
  rw [← abv_mul, det_mul_sum_eq L v (fun j => ((a j : ℤ) : K)) x, formConst, mul_assoc]
  have hB : 0 ≤ (∑ i, abv v (coef L v (fun j => ((a j : ℤ) : K)) i)) * w v :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abv_nonneg v _) (hw v)
  have h := abv_sum_le v Finset.univ
    (fun i => coef L v (fun j => ((a j : ℤ) : K)) i * ∑ j, ((L v i j : ℤ) : K) * x j) hB ?_
  · rwa [Finset.card_univ] at h
  · intro i _
    rw [abv_mul]
    by_cases hi : i ∈ I v
    · refine (mul_le_mul_of_nonneg_left (hx v i hi) (abv_nonneg v _)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => abv v (coef L v (fun j => ((a j : ℤ) : K)) i))
          (fun _ _ => abv_nonneg v _) (Finset.mem_univ i)) (hw v)
    · have h0 : coef L v (fun j => ((a j : ℤ) : K)) i = 0 := by
        rw [coef]
        exact_mod_cast congrArg (Int.cast : ℤ → K) (ha v i hi)
      rw [h0, abv_zero, zero_mul]
      exact hB

/-- An integer form whose coefficients in the rows of `L v` are supported in `I v` vanishes at
the `S`-integral points at which the rows of `I v` are small. -/
lemma sum_eq_zero_of_small (L : Place K S → Matrix ι ι ℤ) {a : ι → ℤ}
    {I : Place K S → Finset ι}
    (ha : ∀ v, ∀ i ∉ I v, ∑ j, a j * (L v).adjugate j i = 0) {x : ι → K}
    (hxS : ∀ i, IsSInteger K S (x i)) (w : Place K S → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hx : ∀ v, ∀ i ∈ I v, formAbv L v i x ≤ w v)
    (hsmall : (∏ v, formConst L v a) * ∏ v, w v < ∏ v, abv v (((L v).det : ℤ) : K)) :
    ∑ j, ((a j : ℤ) : K) * x j = 0 := by
  by_contra hne
  have hS : IsSInteger K S (∑ j, ((a j : ℤ) : K) * x j) :=
    IsSInteger.sum fun j _ => (isSInteger_intCast _).mul (hxS j)
  have h1 : 1 ≤ ∏ v : Place K S, abv v (∑ j, ((a j : ℤ) : K) * x j) := one_le_prod_abv hne hS
  have h2 : (∏ v, abv v (((L v).det : ℤ) : K)) *
      ∏ v : Place K S, abv v (∑ j, ((a j : ℤ) : K) * x j)
      ≤ (∏ v, formConst L v a) * ∏ v, w v := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun v _ => mul_nonneg (abv_nonneg v _) (abv_nonneg v _))
      fun v _ => abv_det_mul_abv_le L ha x w hw hx v
  have h3 : ∏ v, abv v (((L v).det : ℤ) : K)
      ≤ (∏ v, abv v (((L v).det : ℤ) : K)) *
        ∏ v : Place K S, abv v (∑ j, ((a j : ℤ) : K) * x j) :=
    le_mul_of_one_le_right (Finset.prod_nonneg fun v _ => abv_nonneg v _) h1
  linarith

/-! ### The two alternatives -/

/-- The first alternative: if the rows that occur in the normal vector have exponents of very
negative sum, the hyperplane is the kernel of one of finitely many integer forms. -/
lemma exists_span_eq_ker (L : Place K S → Matrix ι ι ℤ) (c : Place K S → ι → ℝ)
    {δ G Q : ℝ} (hδ : 0 < δ) (hQ1 : 1 ≤ Q)
    (hG : ∀ I : Place K S → Finset ι, ∏ v, formConst L v (intVec L I) ≤ G)
    (hQG : G < (∏ v : Place K S, abv v (((L v).det : ℤ) : K)) * Q ^ (δ / 4))
    (hr : r + 1 = Fintype.card ι) (e : ι ≃ Fin (r + 1)) {y : Fin r → ι → K}
    (hyli : LinearIndependent K y)
    (hybox : ∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) (iv : Place K S → ι)
    (hivmax : ∀ v i, coef L v (normal e y) i ≠ 0 → c v i ≤ c v (iv v))
    (hcase : ∑ v, c v (iv v) ≤ -(δ / 4)) :
    ∃ I : Place K S → Finset ι, Submodule.span K (Set.range y)
      = LinearMap.ker (formK fun j => ((intVec L I j : ℤ) : K)) := by
  classical
  have hQ0 : (0 : ℝ) < Q := zero_lt_one.trans_le hQ1
  have hb0 : normal e y ≠ 0 := normal_ne_zero hr e hyli
  let I : Place K S → Finset ι := fun v =>
    Finset.univ.filter fun i => coef L v (normal e y) i ≠ 0
  have hex : ∃ a : ι → ℤ, a ≠ 0 ∧ ∀ v, ∀ i ∉ I v, ∑ j, a j * (L v).adjugate j i = 0 := by
    obtain ⟨a, ha0, ha⟩ := exists_int_solution hb0
      {m | ∃ v i, i ∉ I v ∧ m = fun j => (L v).adjugate j i} (by
        rintro m ⟨v, i, hi, rfl⟩
        by_contra h
        exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    exact ⟨a, ha0, fun v i hi => ha _ ⟨v, i, hi, rfl⟩⟩
  have hvec : intVec L I ≠ 0 ∧
      ∀ v, ∀ i ∉ I v, ∑ j, intVec L I j * (L v).adjugate j i = 0 := by
    rw [intVec, dif_pos hex]
    exact hex.choose_spec
  have hsmall : (∏ v, formConst L v (intVec L I)) * ∏ v : Place K S, Q ^ c v (iv v)
      < ∏ v : Place K S, abv v (((L v).det : ℤ) : K) := by
    have h1 : ∏ v : Place K S, Q ^ c v (iv v) = Q ^ ∑ v, c v (iv v) :=
      (Real.rpow_sum_of_pos hQ0 _ _).symm
    have h2 : Q ^ ∑ v, c v (iv v) ≤ Q ^ (-(δ / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 hcase
    have h3 : 0 ≤ ∏ v, formConst L v (intVec L I) :=
      Finset.prod_nonneg fun v _ => formConst_nonneg L v _
    have h5 : Q ^ (-(δ / 4)) = (Q ^ (δ / 4))⁻¹ := Real.rpow_neg hQ0.le _
    have h6 : 0 < Q ^ (δ / 4) := Real.rpow_pos_of_pos hQ0 _
    rw [h1]
    calc (∏ v, formConst L v (intVec L I)) * Q ^ ∑ v, c v (iv v)
        ≤ G * (Q ^ (δ / 4))⁻¹ := by
          rw [← h5]
          exact mul_le_mul (hG I) h2 (Real.rpow_nonneg hQ0.le _) (h3.trans (hG I))
      _ < ∏ v : Place K S, abv v (((L v).det : ℤ) : K) := by
          rw [← div_eq_mul_inv, div_lt_iff₀ h6]
          exact hQG
  have hzero : ∀ k, ∑ j, ((intVec L I j : ℤ) : K) * y k j = 0 := fun k =>
    sum_eq_zero_of_small L hvec.2 (hybox k).1 (fun v => Q ^ c v (iv v))
      (fun v => (Real.rpow_pos_of_pos hQ0 _).le) (fun v i hi => by
        refine ((hybox k).2 v i).trans ?_
        calc Q ^ (-δ) * Q ^ c v i ≤ 1 * Q ^ c v (iv v) :=
              mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))
                (Real.rpow_le_rpow_of_exponent_le hQ1
                  (hivmax v i (Finset.mem_filter.1 hi).2))
                (Real.rpow_nonneg hQ0.le _) zero_le_one
          _ = Q ^ c v (iv v) := one_mul _) hsmall
  refine ⟨I, span_eq_ker_formK hr hyli ?_ hzero⟩
  intro h0
  apply hvec.1
  funext j
  exact Int.cast_eq_zero.1 (congrFun h0 j)

/-- The second alternative: if the rows that occur in the normal vector do not have exponents
of very negative sum, the height of the normal vector is large. -/
lemma rpow_le_mulHeight_normal (L : Place K S → Matrix ι ι ℤ) (c : Place K S → ι → ℝ)
    {δ Q : ℝ} (hδ : 0 < δ) (hc : ∑ v, ∑ i, c v i ≤ δ / 4) (hι : 2 ≤ Fintype.card ι)
    (hQ1 : 1 ≤ Q)
    (hQC : liouvilleConst L * ((Fintype.card ι).factorial : ℝ) ^ 2
      ≤ Q ^ (δ / (4 * Fintype.card (Place K S))))
    (hr : r + 1 = Fintype.card ι) (e : ι ≃ Fin (r + 1)) {y : Fin r → ι → K}
    (hyli : LinearIndependent K y)
    (hybox : ∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) (iv : Place K S → ι)
    (hiv : ∀ v, coef L v (normal e y) (iv v) ≠ 0)
    (hcase : -(δ / 4) < ∑ v, c v (iv v)) :
    Q ^ (δ / (4 * Fintype.card (Place K S))) ≤ Height.mulHeight (normal e y) := by
  have hne : Nonempty (Place K S) := ⟨Sum.inl (Classical.arbitrary (InfinitePlace K))⟩
  have hQ0 : (0 : ℝ) < Q := zero_lt_one.trans_le hQ1
  have hC1 : 1 ≤ liouvilleConst L * ((Fintype.card ι).factorial : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_liouvilleConst L)
      (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _))
  have hmain := one_le_prod_bound L hr e hyli c hQ0 hybox iv hiv
  have hmain' : 1 ≤ ∏ v : Place K S,
      (liouvilleConst L * ((Fintype.card ι).factorial : ℝ) ^ 2 *
        Height.mulHeight (normal e y) *
        ((Q ^ (-δ)) ^ (Fintype.card ι - 1) * Q ^ (∑ j, c v j - c v (iv v)))) := by
    refine hmain.trans (le_of_eq (Finset.prod_congr rfl fun v _ => ?_))
    ring
  refine rpow_le_of_one_le_prod hι hC1 (Height.mulHeight_pos _) hδ hQ1 hQC
    (fun v => ∑ j, c v j - c v (iv v)) ?_ hmain'
  rw [Finset.sum_sub_distrib]
  linarith

end LowHeight

open LowHeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (NLM-L2) **Low-height lemma.** For `Q` large, a hyperplane spanned by `S`-integral points
of the box `Q ^ c` shrunk by `Q ^ (-δ)` either belongs to a finite set, or has height at least
`Q ^ κ`. -/
theorem exists_finset_or_height_ge (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0)
    (c : Place K S → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hc : ∑ v, ∑ i, c v i ≤ δ / 4)
    (hι : 2 ≤ Fintype.card ι) :
    ∃ Q₀ : ℝ, 1 < Q₀ ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ 𝒯 : Finset (Submodule K (ι → K)),
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ (r : ℕ) (_ : r + 1 = Fintype.card ι) (y : Fin r → ι → K),
        LinearIndependent K y → (∀ a, InBox L (fun v i => Q ^ c v i) (Q ^ (-δ)) (y a)) →
        ∀ b : ι → K, b ≠ 0 → (∀ a, ∑ j, b j * y a j = 0) →
        Submodule.span K (Set.range y) ∈ 𝒯 ∨ Q ^ κ ≤ Height.mulHeight b := by
  classical
  have hne : Nonempty (Place K S) := ⟨Sum.inl (Classical.arbitrary (InfinitePlace K))⟩
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s = Fintype.card (Place K S) ∧ 0 < s :=
    ⟨_, rfl, by exact_mod_cast Fintype.card_pos⟩
  obtain ⟨C₁, hC₁, hC₁1⟩ : ∃ C₁ : ℝ,
      C₁ = liouvilleConst L * ((Fintype.card ι).factorial : ℝ) ^ 2 ∧ 1 ≤ C₁ :=
    ⟨_, rfl, one_le_mul_of_one_le_of_one_le (one_le_liouvilleConst L)
      (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _))⟩
  obtain ⟨D₀, hD₀, hD₀pos⟩ : ∃ D₀ : ℝ,
      D₀ = ∏ v : Place K S, abv v (((L v).det : ℤ) : K) ∧ 0 < D₀ :=
    ⟨_, rfl, Finset.prod_pos fun v _ => abv_pos (Int.cast_ne_zero.2 (hL v))⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ,
      ∀ I : Place K S → Finset ι, ∏ v, formConst L v (intVec L I) ≤ G :=
    ⟨∑ I : Place K S → Finset ι, ∏ v, formConst L v (intVec L I), fun I =>
      Finset.single_le_sum (f := fun I => ∏ v, formConst L v (intVec L I))
        (fun I _ => Finset.prod_nonneg fun v _ => formConst_nonneg L v _) (Finset.mem_univ I)⟩
  have hG0 : 0 ≤ G :=
    (Finset.prod_nonneg fun v _ => formConst_nonneg L v _).trans (hG fun _ => ∅)
  refine ⟨max 2 (max (C₁ ^ (4 * s / δ)) ((G / D₀ + 1) ^ (4 / δ))),
    lt_of_lt_of_le one_lt_two (le_max_left _ _), δ / (4 * s), by positivity,
    Finset.univ.image fun I : Place K S → Finset ι =>
      LinearMap.ker (formK fun j => ((intVec L I j : ℤ) : K)), ?_⟩
  intro Q hQ r hr y hyli hybox b hb hby
  have hQ1 : (1 : ℝ) ≤ Q := (one_le_two.trans (le_max_left _ _)).trans hQ
  have hQ0 : (0 : ℝ) < Q := zero_lt_one.trans_le hQ1
  have hQQ₁ : C₁ ^ (4 * s / δ) ≤ Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQQ₂ : (G / D₀ + 1) ^ (4 / δ) ≤ Q :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  let e : ι ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hr.symm
  obtain ⟨t, ht, hbt⟩ := exists_smul_normal hr e hyli hb hby
  have hH : Height.mulHeight b = Height.mulHeight (normal e y) := by
    rw [hbt, Height.mulHeight_smul_eq_mulHeight _ ht]
  have hb0 : normal e y ≠ 0 := normal_ne_zero hr e hyli
  have hI : ∀ v, (Finset.univ.filter fun i => coef L v (normal e y) i ≠ 0).Nonempty :=
    fun v => by
      obtain ⟨i, hi⟩ := exists_coef_ne_zero L hL v hb0
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  choose iv hivI hivmax using fun v => Finset.exists_max_image _ (c v) (hI v)
  have hiv : ∀ v, coef L v (normal e y) (iv v) ≠ 0 := fun v => (Finset.mem_filter.1 (hivI v)).2
  by_cases hcase : ∑ v, c v (iv v) ≤ -(δ / 4)
  · left
    have hQG : G < D₀ * Q ^ (δ / 4) := by
      have h40 : 0 ≤ G / D₀ + 1 := by positivity
      have h41 : G / D₀ + 1 = ((G / D₀ + 1) ^ (4 / δ)) ^ (δ / 4) := by
        rw [← Real.rpow_mul h40]
        have : 4 / δ * (δ / 4) = 1 := by field_simp
        rw [this, Real.rpow_one]
      have h42 : G / D₀ + 1 ≤ Q ^ (δ / 4) := by
        rw [h41]
        exact Real.rpow_le_rpow (Real.rpow_nonneg h40 _) hQQ₂ (by positivity)
      have h43 : G / D₀ < Q ^ (δ / 4) := by linarith
      rw [div_lt_iff₀ hD₀pos] at h43
      linarith
    rw [hD₀] at hQG
    obtain ⟨I, hI'⟩ := exists_span_eq_ker L c hδ hQ1 hG hQG hr e hyli hybox iv
      (fun v i hi => hivmax v i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) hcase
    exact Finset.mem_image.2 ⟨I, Finset.mem_univ _, hI'.symm⟩
  · right
    rw [hH, hs]
    refine rpow_le_mulHeight_normal L c hδ hc hι hQ1 ?_ hr e hyli hybox iv hiv (not_le.1 hcase)
    rw [← hC₁, ← hs]
    have h1 : C₁ = (C₁ ^ (4 * s / δ)) ^ (δ / (4 * s)) := by
      rw [← Real.rpow_mul (zero_le_one.trans hC₁1)]
      have h2 : 4 * s / δ * (δ / (4 * s)) = 1 := by field_simp
      rw [h2, Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hC₁1) _) hQQ₁ (by positivity)

end SUnitEquation
