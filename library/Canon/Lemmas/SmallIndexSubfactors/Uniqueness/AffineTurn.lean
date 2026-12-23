import Canon.Lemmas.SmallIndexSubfactors.Duality.Classes
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineCorner
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineRotation

/-!
# Standardness forces the turn condition on the corner

In a standard λ-lattice of index five let three orthogonal projections of trace `1 / 5` in `A 0 3`
and three in `A 1 4` have the traces `tr (q i p j e 3 e 2 e 1) = conj (k i j) / 500` with `k` the
corner of the square of `ℤ/4 < AGL(1,5)`. Then the click of `Σ a j p j` is `Σ (k a) i q i / 4`, up
to conjugation, so by two clicks more the half turn is given by `k kᵀ k / 64`. It reverses
products, so it keeps the cube of a difference of two projections, and the entries of `k kᵀ k`
differ by multiples of `64`.

## Main results

* `SmallIndexSubfactors.AffineTurnData.turn`: the condition.
-/

open LambdaLattice
open scoped ComplexConjugate

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- Orthogonal projections of one algebra with the trace `1 / 5`. -/
structure IsFifthFamily (L : LambdaLattice 𝔄) (A : StarSubalgebra ℂ 𝔄) (p : Fin 3 → 𝔄) :
    Prop where
  /-- The elements lie in the algebra. -/
  mem : ∀ j, p j ∈ A
  /-- The elements are self-adjoint. -/
  star_eq : ∀ j, star (p j) = p j
  /-- The elements are orthogonal idempotents. -/
  mul_eq : ∀ i j, p i * p j = if i = j then p i else 0
  /-- Each has the trace `1 / 5`. -/
  tr_eq : ∀ j, L.tr (p j) = 1 / 5

/-- The products of two combinations of the projections. -/
theorem IsFifthFamily.sum_mul_sum {A : StarSubalgebra ℂ 𝔄} {p : Fin 3 → 𝔄}
    (h : IsFifthFamily L A p) (a b : Fin 3 → ℂ) :
    (∑ j, a j • p j) * (∑ j, b j • p j) = ∑ j, (a j * b j) • p j := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, h.mul_eq, smul_ite, smul_zero]
  simp

/-- The adjoint of a combination of the projections. -/
theorem IsFifthFamily.star_sum {A : StarSubalgebra ℂ 𝔄} {p : Fin 3 → 𝔄}
    (h : IsFifthFamily L A p) (a : Fin 3 → ℂ) :
    star (∑ j, a j • p j) = ∑ j, conj (a j) • p j := by
  simp [star_smul, h.star_eq]

/-- The trace of a combination of the projections. -/
theorem IsFifthFamily.tr_sum {A : StarSubalgebra ℂ 𝔄} {p : Fin 3 → 𝔄}
    (h : IsFifthFamily L A p) (a : Fin 3 → ℂ) :
    L.tr (∑ j, a j • p j) = (∑ j, a j) / 5 := by
  simp [map_sum, h.tr_eq, Finset.sum_mul, div_eq_mul_inv]

/-- A combination of the projections lies in the algebra. -/
theorem IsFifthFamily.sum_mem {A : StarSubalgebra ℂ 𝔄} {p : Fin 3 → 𝔄}
    (h : IsFifthFamily L A p) (a : Fin 3 → ℂ) : (∑ j, a j • p j) ∈ A :=
  _root_.sum_mem fun j _ => A.smul_mem (h.mem j) (a j)

/-- The coefficient of a projection in a combination. -/
theorem IsFifthFamily.coeff_eq {A : StarSubalgebra ℂ 𝔄} {p : Fin 3 → 𝔄}
    (h : IsFifthFamily L A p) {a b : Fin 3 → ℂ} (hab : ∑ j, a j • p j = ∑ j, b j • p j)
    (i : Fin 3) : a i = b i := by
  have e := congrArg (fun z => L.tr (z * p i)) hab
  simp only [Finset.sum_mul, smul_mul_assoc, h.mul_eq, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, map_smul, h.tr_eq, smul_eq_mul] at e
  linear_combination 5 * e

/-- The data of the two families and their overlaps. -/
structure AffineTurnData (L : LambdaLattice 𝔄) (p q : Fin 3 → 𝔄) (k : Fin 3 → Fin 3 → ℂ) :
    Prop where
  /-- The lattice is standard. -/
  standard : L.IsStandard
  /-- The index is five. -/
  modulus_sq : L.modulus ^ 2 = 5
  /-- The branches of the graph. -/
  left : IsFifthFamily L (L.alg 0 3) p
  /-- The branches of the dual graph. -/
  right : IsFifthFamily L (L.alg 1 4) q
  /-- The matrix of overlaps has the shape of a corner. -/
  shape : IsAffineShape k
  /-- The overlap of a branch with a dual branch is given by the matrix. -/
  tr_overlap : ∀ i j, L.tr (q i * (p j * (L.e 3 * L.e 2 * L.e 1))) = conj (k i j) / 500

namespace AffineTurnData

variable {p q : Fin 3 → 𝔄} {k : Fin 3 → Fin 3 → ℂ} (h : AffineTurnData L p q k)
include h

/-- The matrix of a click. -/
theorem sum_click {a : Fin 3 → ℂ} (ha : ∑ j, a j = 0) :
    ∑ i, ∑ j, conj (k i j) / 4 * a j = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.sum_div]
  simp only [← map_sum, h.shape.col, map_one]
  rw [← Finset.mul_sum, ha, mul_zero]

/-- A click keeps the norm of a combination of weight zero. -/
theorem sum_click_mul_conj {a : Fin 3 → ℂ} (ha : ∑ j, a j = 0) :
    ∑ i, (∑ j, conj (k i j) / 4 * a j) * conj (∑ j, conj (k i j) / 4 * a j) =
      ∑ j, a j * conj (a j) := by
  have e00 := h.shape.col_ortho 0 0
  have e01 := h.shape.col_ortho 0 1
  have e02 := h.shape.col_ortho 0 2
  have e10 := h.shape.col_ortho 1 0
  have e11 := h.shape.col_ortho 1 1
  have e12 := h.shape.col_ortho 1 2
  have e20 := h.shape.col_ortho 2 0
  have e21 := h.shape.col_ortho 2 1
  have e22 := h.shape.col_ortho 2 2
  simp only [Fin.sum_univ_three, Fin.reduceEq, reduceIte, map_add, map_mul, map_div₀, map_ofNat,
    Complex.conj_conj] at ha e00 e01 e02 e10 e11 e12 e20 e21 e22 ⊢
  linear_combination (a 0 * conj (a 0) / 16) * e00 + (a 0 * conj (a 1) / 16) * e01 +
    (a 0 * conj (a 2) / 16) * e02 + (a 1 * conj (a 0) / 16) * e10 +
    (a 1 * conj (a 1) / 16) * e11 + (a 1 * conj (a 2) / 16) * e12 +
    (a 2 * conj (a 0) / 16) * e20 + (a 2 * conj (a 1) / 16) * e21 +
    (a 2 * conj (a 2) / 16) * e22 - 5 / 16 * (conj (a 0) + conj (a 1) + conj (a 2)) * ha

/-- **The click of a combination of weight zero.** -/
theorem click_mul_e {a : Fin 3 → ℂ} (ha : ∑ j, a j = 0) :
    (∑ i, (∑ j, conj (k i j) / 4 * a j) • q i) * L.e 1 =
      ((L.modulus : ℂ) ^ 2) • ((∑ j, a j • p j) * L.e 3 * L.e 2 * L.e 1) := by
  set c : Fin 3 → ℂ := fun i => ∑ j, conj (k i j) / 4 * a j with hc
  have hd : (L.modulus : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, h.modulus_sq, Complex.ofReal_ofNat]
  have hl : (L.modulus : ℂ)⁻¹ ^ 2 = (5 : ℂ)⁻¹ := by rw [inv_pow, hd]
  have hs : ∀ n, 1 ≤ n → star (L.e n) = L.e n := fun n hn =>
    (L.e_isStarProjection n hn).isSelfAdjoint.star_eq
  have hp : ∀ n, 1 ≤ n → L.e n * L.e n = L.e n := fun n hn =>
    (L.e_isStarProjection n hn).isIdempotentElem.eq
  have hq1 : ∀ z ∈ L.alg 1 4, L.tr (z * L.e 1) = (5 : ℂ)⁻¹ * L.tr z := fun z hz => by
    rw [← L.tr_cond 1 4, L.cond_mul_of_mem_left hz, L.cond_e' 1 4 le_rfl (by omega),
      mul_smul_comm, mul_one, map_smul, hl, smul_eq_mul]
  set y := ∑ i, c i • q i with hy
  set x := ∑ j, a j • p j with hx
  have hym : y ∈ L.alg 1 4 := h.right.sum_mem c
  have hxm : x ∈ L.alg 0 3 := h.left.sum_mem a
  set w := L.e 3 * L.e 2 * L.e 1 with hw
  rw [hd, show x * L.e 3 * L.e 2 * L.e 1 = x * w by simp only [hw, mul_assoc]]
  have hww : w * star w = (25 : ℂ)⁻¹ • L.e 3 := by
    rw [hw, star_mul, star_mul, hs 3 (by omega), hs 2 (by omega), hs 1 le_rfl,
      show L.e 3 * L.e 2 * L.e 1 * (L.e 1 * (L.e 2 * L.e 3)) =
        L.e 3 * (L.e 2 * (L.e 1 * L.e 1) * L.e 2) * L.e 3 by simp only [mul_assoc],
      hp 1 le_rfl, show L.e 2 * L.e 1 * L.e 2 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 2 from
        L.e_succ_mul_e_mul_e_succ 1 le_rfl, mul_smul_comm, smul_mul_assoc,
      show L.e 3 * L.e 2 * L.e 3 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 3 from
        L.e_succ_mul_e_mul_e_succ 2 (by omega), smul_smul, hl]
    congr 1
    norm_num
  have e1 : L.tr (star (y * L.e 1) * (y * L.e 1)) = (∑ i, c i * conj (c i)) / 25 := by
    rw [star_mul, hs 1 le_rfl, L.tr_mul_comm,
      show y * L.e 1 * (L.e 1 * star y) = y * (L.e 1 * L.e 1) * star y by simp only [mul_assoc],
      hp 1 le_rfl, L.tr_mul_comm, ← mul_assoc, hq1 _ (mul_mem (star_mem hym) hym), hy,
      h.right.star_sum, h.right.sum_mul_sum, h.right.tr_sum]
    simp only [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : L.tr (star (x * w) * (x * w)) = (∑ j, a j * conj (a j)) / 625 := by
    rw [L.tr_mul_comm, star_mul,
      show x * w * (star w * star x) = x * (w * star w) * star x by simp only [mul_assoc],
      hww, mul_smul_comm, smul_mul_assoc, map_smul, L.tr_mul_comm, ← mul_assoc,
      L.tr_mul_e (show 1 ≤ 3 by omega) (mul_mem (star_mem hxm) hxm), hl, hx,
      h.left.star_sum, h.left.sum_mul_sum, h.left.tr_sum, smul_eq_mul]
    simp only [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hwe : w * L.e 1 = w := by rw [hw, mul_assoc, hp 1 le_rfl]
  have e3 : L.tr (star (y * L.e 1) * (x * w)) = (∑ i, c i * conj (c i)) / 125 := by
    rw [L.tr_mul_comm, star_mul, hs 1 le_rfl,
      show x * w * (L.e 1 * star y) = x * (w * L.e 1) * star y by simp only [mul_assoc],
      hwe, L.tr_mul_comm, hy, h.right.star_sum, hx]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      hw, h.tr_overlap, smul_eq_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e4 : L.tr (star (x * w) * (y * L.e 1)) = (∑ i, c i * conj (c i)) / 125 := by
    have e := congrArg conj e3
    rw [← L.tr_star, star_mul, star_star] at e
    rw [e]
    simp only [map_div₀, map_sum, map_mul, map_ofNat, Complex.conj_conj]
    exact congrArg (· / (125 : ℂ)) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  refine sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self ?_)
  rw [star_sub, star_smul, star_ofNat, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_mul_smul_comm, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, e1, e2, e3, e4,
    hc, h.sum_click_mul_conj ha]
  ring

/-- The transpose of a click takes conjugates back. -/
theorem click_transpose {a : Fin 3 → ℂ} (ha : ∑ j, a j = 0) (i : Fin 3) :
    ∑ j, conj (k i j) / 4 *
        conj (∑ l, conj (k l j) / 4 * ∑ m, conj (k l m) / 4 * a m) =
      conj (∑ m, conj (k i m) / 4 * a m) := by
  have hc := congrArg conj (h.sum_click ha)
  rw [map_zero, map_sum] at hc
  have e : ∀ l, ∑ j, conj (k i j) * k l j = (if i = l then 16 else 0) - 5 := fun l => by
    split_ifs with hil
    · subst hil
      rw [Fin.sum_univ_three]
      fin_cases i <;>
        simp [mul_comm (conj _), h.shape.diag, h.shape.off] <;> norm_num
    · rw [zero_sub, ← h.shape.ortho l i (Ne.symm hil)]
      simp [mul_comm]
  set g : Fin 3 → ℂ := fun l => ∑ m, conj (k l m) / 4 * a m
  change ∑ j, conj (k i j) / 4 * conj (∑ l, conj (k l j) / 4 * g l) = conj (g i)
  calc ∑ j, conj (k i j) / 4 * conj (∑ l, conj (k l j) / 4 * g l)
      = ∑ l, (∑ j, conj (k i j) * k l j) / 16 * conj (g l) := by
        simp only [map_sum, map_mul, map_div₀, map_ofNat, Complex.conj_conj, Finset.mul_sum,
          Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        replace hc : ∑ l, conj (g l) = 0 := hc
        rw [Fin.sum_univ_three] at hc ⊢
        rw [e 0, e 1, e 2]
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
          linear_combination (-5 / 16 : ℂ) * hc

/-- **The half turn on combinations of weight zero.** -/
theorem rotation_sum {a : Fin 3 → ℂ} (ha : ∑ j, a j = 0) :
    rotation L 3 (∑ j, a j • p j) = ∑ i, (∑ j, conj (k i j) / 4 *
      ∑ l, conj (k l j) / 4 * ∑ m, conj (k l m) / 4 * a m) • q i := by
  set b : Fin 3 → ℂ := fun j => ∑ l, conj (k l j) / 4 * ∑ m, conj (k l m) / 4 * a m with hb
  have hsb : ∑ j, b j = 0 := by
    rw [hb, Finset.sum_comm]
    have hr : ∀ l, ∑ j, conj (k l j) = 1 := fun l => by rw [← map_sum, h.shape.row, map_one]
    simp only [← Finset.sum_mul, ← Finset.sum_div, hr]
    rw [← Finset.mul_sum, h.sum_click ha, mul_zero]
  refine rotation_three_eq (h.right.sum_mem _) (h.left.sum_mem b) (h.right.sum_mem _)
    (h.click_mul_e ha) ?_ (h.click_mul_e hsb)
  have hsb' : ∑ j, conj (b j) = 0 := by rw [← map_sum, hsb, map_zero]
  have e := congrArg star (h.click_mul_e (a := fun j => conj (b j)) hsb')
  have hs : ∀ n, 1 ≤ n → star (L.e n) = L.e n := fun n hn =>
    (L.e_isStarProjection n hn).isSelfAdjoint.star_eq
  have hc : star ((L.modulus : ℂ) ^ 2) = (L.modulus : ℂ) ^ 2 := by
    rw [star_pow]; exact congrArg (· ^ 2) (Complex.conj_ofReal _)
  simp only [star_mul, star_smul, hc, h.right.star_sum, h.left.star_sum, Complex.conj_conj,
    hs 1 le_rfl, hs 2 one_le_two, hs 3 (by omega : 1 ≤ 3)] at e
  simp only [show ∀ i, ∑ j, conj (k i j) / 4 * conj (b j) = conj (∑ m, conj (k i m) / 4 * a m)
    from h.click_transpose ha, Complex.conj_conj] at e
  rw [e]
  simp only [mul_assoc]

/-- The entries of the matrix of the half turn differ by `0` or `± 1`. -/
theorem exists_int_sub (i j l : Fin 3) :
    ∃ n : ℤ, (∑ a, ∑ b, k i a * k b a * k b j) - ∑ a, ∑ b, k i a * k b a * k b l = 64 * n := by
  set a : Fin 3 → ℂ := fun m => (if m = j then 1 else 0) - if m = l then 1 else 0 with ha'
  have ha : ∑ m, a m = 0 := by simp [ha', Finset.sum_sub_distrib]
  have hcube : ∀ m, a m * a m * a m = a m := fun m => by
    simp only [ha']; split_ifs <;> norm_num
  set x := ∑ m, a m • p m
  have hxm : x ∈ L.alg 0 3 := h.left.sum_mem a
  have hx3 : x * x * x = x := by
    simp only [x, h.left.sum_mul_sum, hcube]
  have e := rotation_mul_mul h.standard hxm hxm hxm
  rw [hx3, h.rotation_sum ha, h.right.sum_mul_sum, h.right.sum_mul_sum] at e
  set t := ∑ a', conj (k i a') / 4 * ∑ b, conj (k b a') / 4 * ∑ m, conj (k b m) / 4 * a m with ht
  have et : t * t * t = t := (h.right.coeff_eq e i).symm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t = n := by
    have : t * (t - 1) * (t + 1) = 0 := by linear_combination et
    rcases mul_eq_zero.1 this with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact ⟨0, by simp [h'']⟩
      · exact ⟨1, by simp [sub_eq_zero.1 h'']⟩
    · exact ⟨-1, by push_cast; linear_combination h'⟩
  refine ⟨n, ?_⟩
  have hb : ∀ b, ∑ m, conj (k b m) / 4 * a m = conj (k b j - k b l) / 4 := fun b => by
    simp [ha', mul_sub, Finset.sum_sub_distrib, map_sub, sub_div]
  have hn' := congrArg conj hn
  simp only [ht, hb, map_sum, map_mul, map_div₀, map_sub, map_ofNat, map_intCast,
    Complex.conj_conj] at hn'
  rw [← hn']
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The turn condition.** -/
theorem turn (i : Fin 3) :
    ∃ n : ℤ, 3 * ∑ a, ∑ b, k i a * k b a * k b i = 1 + 64 * (n : ℂ) := by
  set M : Fin 3 → ℂ := fun l => ∑ a, ∑ b, k i a * k b a * k b l with hM
  have hsum : ∑ l, M l = 1 := by
    rw [hM, Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h.shape.row i)
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h.shape.row, mul_one, h.shape.col]
  choose n hn using fun l => h.exists_int_sub i i l
  refine ⟨∑ l, n l, ?_⟩
  have e : ∑ l, (M i - M l) = 64 * ((∑ l, n l : ℤ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => hn l
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at e
  change 3 * M i = _
  push_cast at e ⊢
  linear_combination e

end AffineTurnData

end SmallIndexSubfactors
