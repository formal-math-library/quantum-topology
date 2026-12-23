/-
Conjugacy of invertible two by two integer matrices is decidable.
-/
import Canon.Lemmas.Computability.WordPrimrec
import Canon.Lemmas.NormalSurfaces.Conjugacy.TorusMatrix.Bound
import Mathlib.Algebra.Group.Conj
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The conjugacy problem in `GL (Fin 2) ℤ`

The mapping classes of the torus are the invertible integer matrices.  Two of them are conjugate
exactly when a conjugator with entries below an explicit bound exists, so a search decides it.

For the bound let `g` conjugate `M` to `N`, let `u` be a vector with `det (u, M u) ≠ 0`, and put
`v = g u`.  Then `|det (v, N v)| = |det (u, M u)|`, and `N g` and `(t - N) g` conjugate as well,
`t` the trace, so `v` may be taken no longer than `N v` and `(t - N) v`.  Such a vector is short
(`NormalSurfaces.Conjugacy.vector_bound`).

## Main results

* `NormalSurfaces.Conjugacy.exists_bounded_conjugator`: the bound on a conjugator.
* `NormalSurfaces.Conjugacy.torusConjTest_eq_true_iff`: the test decides conjugacy.
-/

namespace NormalSurfaces.Conjugacy

section Conjugator

open Matrix

/-- The sum of the absolute values of the entries of two matrices, and four more. -/
def sizeOfPair (M N : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  (M 0 0).natAbs + (M 0 1).natAbs + (M 1 0).natAbs + (M 1 1).natAbs + ((N 0 0).natAbs +
    (N 0 1).natAbs + (N 1 0).natAbs + (N 1 1).natAbs) + 4

/-- A matrix that is not a scalar has a vector with entries `0`, `1` off its eigenlines. -/
theorem exists_vector_area_ne_zero (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : ¬ (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1)) : ∃ u w : ℤ, (0 ≤ u ∧ u ≤ 1) ∧
      (0 ≤ w ∧ w ≤ 1) ∧ u * (M 1 0 * u + M 1 1 * w) - w * (M 0 0 * u + M 0 1 * w) ≠ 0 := by
  by_cases hc : M 1 0 = 0
  · by_cases hb : M 0 1 = 0
    · refine ⟨1, 1, by norm_num, by norm_num, fun hz => h ⟨hb, hc, ?_⟩⟩
      simp [hb, hc] at hz
      linarith
    · exact ⟨0, 1, by norm_num, by norm_num, by simpa using hb⟩
  · exact ⟨1, 0, by norm_num, by norm_num, by simpa using hc⟩

/-- A scalar matrix is conjugate to itself alone. -/
theorem eq_of_scalar {M N g : Matrix (Fin 2) (Fin 2) ℤ}
    (hsc : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) (hg : g.det = 1 ∨ g.det = -1)
    (h : g * M = N * g) : M = N := by
  obtain ⟨hb, hc, hae⟩ := hsc
  have hN : M * g = N * g := by
    rw [← h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, hb, hc, hae] <;> ring
  have hu : IsUnit g.det := Int.isUnit_iff.2 hg
  calc M = M * g * g⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv g hu, mul_one]
    _ = N := by rw [hN, Matrix.mul_assoc, Matrix.mul_nonsing_inv g hu, mul_one]

/-- A number that is a combination of bounded ones, divided by a nonzero integer, is bounded. -/
theorem abs_le_of_mul_eq {r m X P s s' K L : ℤ} (hm : m ≠ 0) (hX : |X| ≤ K) (hP : |P| ≤ K)
    (hs : |s| ≤ L) (hs' : |s'| ≤ L) (h : r * m = X * s - P * s') : |r| ≤ 2 * (K * L) := by
  have h1 : |r| ≤ |r * m| := by
    rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg r) (Int.one_le_abs hm)
  rw [h] at h1
  refine h1.trans ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_mul, two_mul]
  exact add_le_add (mul_le_mul hX hs (abs_nonneg s) ((abs_nonneg X).trans hX))
    (mul_le_mul hP hs' (abs_nonneg s') ((abs_nonneg X).trans hX))

/-- The vector product of a matrix row and a short vector is bounded by the row. -/
theorem abs_combination_le {r s X Y K L : ℤ} (hrs : |r| + |s| ≤ L) (hX : |X| ≤ K) (hY : |Y| ≤ K) :
    |r * X + s * Y| ≤ L * K := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hrs ((abs_nonneg X).trans hX))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hX (abs_nonneg r))
    (mul_le_mul_of_nonneg_left hY (abs_nonneg s))

/-- A conjugator is bounded as soon as the image of a vector off the eigenlines is. -/
theorem conjugator_bound {M N k : Matrix (Fin 2) (Fin 2) ℤ} (h : k * M = N * k) {u w x y L : ℤ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (hm0 : u * (M 1 0 * u + M 1 1 * w) - w * (M 0 0 * u + M 0 1 * w) ≠ 0)
    (hx : x = k 0 0 * u + k 0 1 * w) (hy : y = k 1 0 * u + k 1 1 * w)
    (bx : |x| ≤ 100 * L ^ 6) (hby : |y| ≤ 100 * L ^ 6) (hL : 1 ≤ L)
    (hM : ∀ i, |M i 0| + |M i 1| ≤ L) (hN : ∀ i, |N i 0| + |N i 1| ≤ L) (i j : Fin 2) :
    |k i j| ≤ 200 * L ^ 8 := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hp : N 0 0 * x + N 0 1 * y = k 0 0 * (M 0 0 * u + M 0 1 * w) +
      k 0 1 * (M 1 0 * u + M 1 1 * w) := by
    rw [hx, hy]; linear_combination (-u) * e00 + (-w) * e01
  have hq : N 1 0 * x + N 1 1 * y = k 1 0 * (M 0 0 * u + M 0 1 * w) +
      k 1 1 * (M 1 0 * u + M 1 1 * w) := by
    rw [hx, hy]; linear_combination (-u) * e10 + (-w) * e11
  have h67 : 100 * L ^ 6 ≤ L * (100 * L ^ 6) := le_mul_of_one_le_left (by positivity) hL
  have small : ∀ r s : ℤ, |r| + |s| ≤ L → |r * u + s * w| ≤ L := fun r s hrs => by
    simpa using abs_combination_le (K := 1) hrs (by rw [abs_of_nonneg hu.1]; exact hu.2)
      (by rw [abs_of_nonneg hw.1]; exact hw.2)
  have su : |u| ≤ L := by rw [abs_of_nonneg hu.1]; linarith [hu.2]
  have sw : |w| ≤ L := by rw [abs_of_nonneg hw.1]; linarith [hw.2]
  have hK : 2 * (L * (100 * L ^ 6) * L) = 200 * L ^ 8 := by ring
  rw [← hK]
  fin_cases i <;> fin_cases j
  · exact abs_le_of_mul_eq hm0 (bx.trans h67) (abs_combination_le (hN 0) bx hby)
      (small _ _ (hM 1)) sw (by rw [hp, hx]; simp; ring)
  · exact abs_le_of_mul_eq hm0 (abs_combination_le (hN 0) bx hby) (bx.trans h67) su
      (small _ _ (hM 0)) (by rw [hp, hx]; simp; ring)
  · exact abs_le_of_mul_eq hm0 (hby.trans h67) (abs_combination_le (hN 1) bx hby)
      (small _ _ (hM 1)) sw (by rw [hq, hy]; simp; ring)
  · exact abs_le_of_mul_eq hm0 (abs_combination_le (hN 1) bx hby) (hby.trans h67) su
      (small _ _ (hM 0)) (by rw [hq, hy]; simp; ring)

/-- The area of a vector with entries `0`, `1` and its image is bounded by the matrix. -/
theorem abs_area_le (M : Matrix (Fin 2) (Fin 2) ℤ) {u w : ℤ} (hu : 0 ≤ u ∧ u ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) :
    |u * (M 1 0 * u + M 1 1 * w) - w * (M 0 0 * u + M 0 1 * w)| ≤
      |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hw0, hw1⟩ := hw
  interval_cases u <;> interval_cases w <;> simp <;>
    linarith [abs_nonneg (M 0 0), abs_nonneg (M 0 1), abs_nonneg (M 1 0), abs_nonneg (M 1 1),
      abs_sub (M 1 0 + M 1 1) (M 0 0 + M 0 1), abs_add_le (M 1 0) (M 1 1),
      abs_add_le (M 0 0) (M 0 1)]

/-- The squared length of the image of a vector by a matrix. -/
def imageLength (k : Matrix (Fin 2) (Fin 2) ℤ) (u w : ℤ) : ℤ :=
  (k 0 0 * u + k 0 1 * w) * (k 0 0 * u + k 0 1 * w) +
    (k 1 0 * u + k 1 1 * w) * (k 1 0 * u + k 1 1 * w)

/-- Among the conjugators there is one with a shortest image of a given vector. -/
theorem exists_shortest_conjugator {M N g : Matrix (Fin 2) (Fin 2) ℤ}
    (hg : g.det = 1 ∨ g.det = -1) (h : g * M = N * g) (u w : ℤ) :
    ∃ k : Matrix (Fin 2) (Fin 2) ℤ, (k.det = 1 ∨ k.det = -1) ∧ k * M = N * k ∧
      ∀ k', (k'.det = 1 ∨ k'.det = -1) → k' * M = N * k' →
        imageLength k u w ≤ imageLength k' u w := by
  classical
  have hex : ∃ l : ℕ, ∃ k : Matrix (Fin 2) (Fin 2) ℤ, (k.det = 1 ∨ k.det = -1) ∧ k * M = N * k ∧
      (imageLength k u w).natAbs = l := ⟨_, g, hg, h, rfl⟩
  obtain ⟨k, hk, hkM, hlen⟩ := Nat.find_spec hex
  refine ⟨k, hk, hkM, fun k' h1 h2 => ?_⟩
  have hle := Nat.find_min' hex ⟨k', h1, h2, rfl⟩
  rw [← hlen] at hle
  have n1 : 0 ≤ imageLength k u w := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have n2 : 0 ≤ imageLength k' u w := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  omega

/-- **A bounded conjugator.**  Of conjugate invertible matrices, one is carried to the other by
an invertible matrix whose entries are below an explicit bound in the sum of their entries. -/
theorem exists_bounded_conjugator {M N g : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M.det = 1 ∨ M.det = -1) (hg : g.det = 1 ∨ g.det = -1) (h : g * M = N * g) :
    ∃ g' : Matrix (Fin 2) (Fin 2) ℤ, (g'.det = 1 ∨ g'.det = -1) ∧ g' * M = N * g' ∧
      ∀ i j, (g' i j).natAbs ≤ 400 * sizeOfPair M N ^ 8 := by
  by_cases hsc : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1
  · refine ⟨1, Or.inl det_one, by rw [one_mul, mul_one, eq_of_scalar hsc hg h], fun i j => ?_⟩
    have : 1 ≤ sizeOfPair M N ^ 8 := Nat.one_le_pow _ _ (by unfold sizeOfPair; omega)
    fin_cases i <;> fin_cases j <;> simp <;> omega
  obtain ⟨L, hLdef⟩ : ∃ L : ℤ, L = ((sizeOfPair M N : ℕ) : ℤ) := ⟨_, rfl⟩
  have hL : |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| + (|N 0 0| + |N 0 1| + |N 1 0| + |N 1 1|) + 4 =
      L := by
    simp only [hLdef, sizeOfPair, Int.abs_eq_natAbs]; push_cast; ring
  have mm : ∀ i j, 0 ≤ |M i j| := fun i j => abs_nonneg _
  have nn : ∀ i j, 0 ≤ |N i j| := fun i j => abs_nonneg _
  obtain ⟨u, w, hu, hw, hm0⟩ := exists_vector_area_ne_zero M hsc
  obtain ⟨k, hk, hkM, hmin⟩ := exists_shortest_conjugator hg h u w
  have hdetN : N.det = M.det := by
    have e1 := congrArg det hkM
    rw [det_mul, det_mul] at e1
    rcases hk with e | e <;> rw [e] at e1 <;> linarith
  have hd : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 ∨ N 0 0 * N 1 1 - N 0 1 * N 1 0 = -1 := by
    rwa [← det_fin_two, hdetN]
  have h1 := hmin (N * k)
    (by rw [det_mul, hdetN]; rcases hk with e | e <;> rcases hM with e' | e' <;> simp [e, e'])
    (by rw [Matrix.mul_assoc, hkM])
  have h2 := hmin (N.adjugate * k)
    (by rw [det_mul, det_adjugate, hdetN]
        rcases hk with e | e <;> rcases hM with e' | e' <;> simp [e, e'])
    (by rw [Matrix.mul_assoc, hkM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul,
        mul_adjugate])
  simp only [imageLength, adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one, cons_val', cons_val_fin_one, empty_val'] at h1 h2
  obtain ⟨x, hx⟩ : ∃ x, x = k 0 0 * u + k 0 1 * w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = k 1 0 * u + k 1 1 * w := ⟨_, rfl⟩
  have e00 := congrFun (congrFun hkM 0) 0
  have e01 := congrFun (congrFun hkM 0) 1
  have e10 := congrFun (congrFun hkM 1) 0
  have e11 := congrFun (congrFun hkM 1) 1
  simp only [mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hm : x * (N 1 0 * x + N 1 1 * y) - y * (N 0 0 * x + N 0 1 * y) =
      k.det * (u * (M 1 0 * u + M 1 1 * w) - w * (M 0 0 * u + M 0 1 * w)) := by
    rw [det_fin_two, hx, hy]
    linear_combination (-(k 0 0 * u + k 0 1 * w)) * (u * e10 + w * e11) +
      (k 1 0 * u + k 1 1 * w) * (u * e00 + w * e01)
  have hsum : |N 0 0| + |N 0 1| + |N 1 0| + |N 1 1| + 2 ≤ L := by
    linarith [mm 0 0, mm 0 1, mm 1 0, mm 1 1]
  obtain ⟨bx, hby⟩ := vector_bound (x := x) (y := y) hd rfl rfl rfl (L := L)
    (by rw [hm]; exact mul_ne_zero (by rcases hk with e | e <;> simp [e]) hm0)
    (by rw [hm, abs_mul, show |k.det| = 1 by rcases hk with e | e <;> simp [e], one_mul]
        linarith [abs_area_le M hu hw, nn 0 0, nn 0 1, nn 1 0, nn 1 1, mm 0 0, mm 0 1, mm 1 0,
          mm 1 1])
    hsum (le_of_eq_of_le (by rw [hx, hy]) (h1.trans_eq (by rw [hx, hy]; ring)))
    (le_of_eq_of_le (by rw [hx, hy]) (h2.trans_eq (by rw [hx, hy]; ring)))
  refine ⟨k, hk, hkM, fun i j => ?_⟩
  have hL1 : 1 ≤ L := by linarith [mm 0 0, mm 0 1, mm 1 0, mm 1 1, nn 0 0, nn 0 1, nn 1 0, nn 1 1]
  have hb := conjugator_bound hkM hu hw hm0 hx hy bx hby hL1
    (Fin.forall_fin_two.2 ⟨by linarith [mm 1 0, mm 1 1, nn 0 0, nn 0 1, nn 1 0, nn 1 1],
      by linarith [mm 0 0, mm 0 1, nn 0 0, nn 0 1, nn 1 0, nn 1 1]⟩)
    (Fin.forall_fin_two.2 ⟨by linarith [nn 1 0, nn 1 1, mm 0 0, mm 0 1, mm 1 0, mm 1 1],
      by linarith [nn 0 0, nn 0 1, mm 0 0, mm 0 1, mm 1 0, mm 1 1]⟩) i j
  zify
  rw [← hLdef]
  linarith [show 0 ≤ L ^ 8 by positivity]

end Conjugator

section Algorithm

open Matrix

/-- The product of integers is primitive recursive. -/
theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec₂ fun x y : ℤ =>
      ((x.toNat * y.toNat + (-x).toNat * (-y).toNat : ℕ) : ℤ) -
        ((x.toNat * (-y).toNat + (-x).toNat * y.toNat : ℕ) : ℤ) := by
    have p := Primrec.int_toNat.comp (Primrec.fst (α := ℤ) (β := ℤ))
    have p' := Primrec.int_toNat.comp (Primrec.int_neg.comp (Primrec.fst (α := ℤ) (β := ℤ)))
    have q := Primrec.int_toNat.comp (Primrec.snd (α := ℤ) (β := ℤ))
    have q' := Primrec.int_toNat.comp (Primrec.int_neg.comp (Primrec.snd (α := ℤ) (β := ℤ)))
    exact Primrec.int_natCast_sub.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp p q)
      (Primrec.nat_mul.comp p' q')) (Primrec.nat_add.comp (Primrec.nat_mul.comp p q')
      (Primrec.nat_mul.comp p' q))
  refine h.of_eq fun x y => ?_
  have hx := Int.toNat_sub_toNat_neg x
  have hy := Int.toNat_sub_toNat_neg y
  push_cast
  conv_rhs => rw [← hx, ← hy]
  ring

/-- The absolute value of an integer is primitive recursive. -/
theorem primrec_int_natAbs : Primrec Int.natAbs := by
  refine (Primrec.nat_add.comp Primrec.int_toNat (Primrec.int_toNat.comp Primrec.int_neg)).of_eq
    fun z => ?_
  omega

/-- The matrix with the entries of a quadruple, row by row. -/
def matrixOf (v : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![v.1, v.2.1; v.2.2.1, v.2.2.2]

/-- The entries of a matrix, row by row. -/
def entriesOf (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ × ℤ × ℤ × ℤ := (M 0 0, M 0 1, M 1 0, M 1 1)

/-- A matrix is given by its entries. -/
theorem matrixOf_entriesOf (M : Matrix (Fin 2) (Fin 2) ℤ) : matrixOf (entriesOf M) = M :=
  (eta_fin_two M).symm

/-- The test of one conjugator. -/
def conjugatorTest (p : (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ) (g : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (a, b, c, d) := p.1
  let (a', b', c', d') := p.2
  let (x, y, z, w) := g
  decide ((x * w - y * z = 1 ∨ x * w - y * z = -1) ∧ x * a + y * c = a' * x + b' * z ∧
    x * b + y * d = a' * y + b' * w ∧ z * a + w * c = c' * x + d' * z ∧
    z * b + w * d = c' * y + d' * w)

/-- The test says that the candidate is invertible and conjugates. -/
theorem conjugatorTest_iff (p : (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ) (g : ℤ × ℤ × ℤ × ℤ) :
    conjugatorTest p g = true ↔ ((matrixOf g).det = 1 ∨ (matrixOf g).det = -1) ∧
      matrixOf g * matrixOf p.1 = matrixOf p.2 * matrixOf g := by
  simp [conjugatorTest, matrixOf, det_fin_two, and_assoc]

/-- The candidates for a conjugator. -/
def searchList (p : (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ) : List (ℤ × ℤ × ℤ × ℤ) :=
  let B := 400 * sizeOfPair (matrixOf p.1) (matrixOf p.2) ^ 8
  let box := (List.range (2 * B + 1)).map fun i : ℕ => (i : ℤ) - (B : ℤ)
  box.flatMap fun x => box.flatMap fun y => box.flatMap fun z => box.map fun w => (x, y, z, w)

/-- The candidates are computed primitive recursively. -/
theorem primrec_searchList : Primrec searchList := by
  have n1 : Primrec fun v : ℤ × ℤ × ℤ × ℤ => v.1.natAbs + v.2.1.natAbs + v.2.2.1.natAbs +
      v.2.2.2.natAbs :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (primrec_int_natAbs.comp Primrec.fst)
      (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd)))
      (primrec_int_natAbs.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (primrec_int_natAbs.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hs : Primrec fun p : (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ =>
      sizeOfPair (matrixOf p.1) (matrixOf p.2) :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (n1.comp Primrec.fst) (n1.comp Primrec.snd))
      (Primrec.const 4)).of_eq fun p => rfl
  have h2 := Primrec.nat_mul.comp hs hs
  have h4 := Primrec.nat_mul.comp h2 h2
  have hB : Primrec fun p : (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ =>
      400 * sizeOfPair (matrixOf p.1) (matrixOf p.2) ^ 8 :=
    (Primrec.nat_mul.comp (Primrec.const 400) (Primrec.nat_mul.comp h4 h4)).of_eq fun p => by ring
  have hbox : Primrec fun p : (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ =>
      (List.range (2 * (400 * sizeOfPair (matrixOf p.1) (matrixOf p.2) ^ 8) + 1)).map
        fun i : ℕ => (i : ℤ) - ((400 * sizeOfPair (matrixOf p.1) (matrixOf p.2) ^ 8 : ℕ) : ℤ) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) hB)))
      (Primrec.int_natCast_sub.comp Primrec.snd (hB.comp Primrec.fst)).to₂
  have h3 := hbox.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := (((ℤ × ℤ × ℤ × ℤ) ×
    ℤ × ℤ × ℤ × ℤ) × ℤ) × ℤ) (β := ℤ))))
  exact Primrec.list_flatMap hbox (Primrec.list_flatMap (hbox.comp Primrec.fst)
    (Primrec.list_flatMap (hbox.comp (Primrec.fst.comp Primrec.fst)) (Primrec.list_map h3
      ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).to₂).to₂).to₂

/-- Whether two matrices, given by their entries, are conjugate: a search for the conjugator. -/
def torusConjTest (p : (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ) : Bool :=
  (searchList p).any (conjugatorTest p)

/-- The search is primitive recursive. -/
theorem primrec_torusConjTest : Primrec torusConjTest := by
  have m : ∀ {f g : ((ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ → ℤ},
      Primrec f → Primrec g → Primrec fun v => f v * g v := fun hf hg => primrec_int_mul.comp hf hg
  have g1 := (Primrec.fst (α := ℤ) (β := ℤ × ℤ × ℤ))
  have g2 := Primrec.fst.comp (Primrec.snd (α := ℤ) (β := ℤ × ℤ × ℤ))
  have g3 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := ℤ) (β := ℤ × ℤ × ℤ)))
  have g4 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α := ℤ) (β := ℤ × ℤ × ℤ)))
  let π₁ := Primrec.fst.comp (Primrec.fst (α := (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ)
    (β := ℤ × ℤ × ℤ × ℤ))
  let π₂ := Primrec.snd.comp (Primrec.fst (α := (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ)
    (β := ℤ × ℤ × ℤ × ℤ))
  let π₃ := Primrec.snd (α := (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ) (β := ℤ × ℤ × ℤ × ℤ)
  have det := Primrec.int_sub.comp (m (g1.comp π₃) (g4.comp π₃)) (m (g2.comp π₃) (g3.comp π₃))
  have eqn {f f' g g' : ℤ × ℤ × ℤ × ℤ → ℤ} {h h' k k' : ℤ × ℤ × ℤ × ℤ → ℤ}
      (hf : Primrec f) (hf' : Primrec f') (hg : Primrec g) (hg' : Primrec g')
      (hh : Primrec h) (hh' : Primrec h') (hk : Primrec k) (hk' : Primrec k') :=
    Primrec.eq.comp (Primrec.int_add.comp (m (hf.comp π₃) (hf'.comp π₁))
      (m (hg.comp π₃) (hg'.comp π₁))) (Primrec.int_add.comp (m (hh.comp π₂) (hh'.comp π₃))
      (m (hk.comp π₂) (hk'.comp π₃)))
  have htest : Primrec₂ conjugatorTest :=
    (((Primrec.eq.comp det (Primrec.const 1)).or (Primrec.eq.comp det (Primrec.const (-1)))).and
      ((eqn g1 g1 g2 g3 g1 g1 g2 g3).and ((eqn g1 g2 g2 g4 g1 g2 g2 g4).and
        ((eqn g3 g1 g4 g3 g3 g1 g4 g3).and (eqn g3 g2 g4 g4 g3 g2 g4 g4))))).decide.of_eq
      fun v => by simp [conjugatorTest]
  have hR : PrimrecRel fun (g : ℤ × ℤ × ℤ × ℤ)
      (p : (ℤ × ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ × ℤ) => conjugatorTest p g = true :=
    Primrec.eq.comp (htest.comp Primrec.snd Primrec.fst) (Primrec.const true)
  exact ((hR.exists_mem_list.comp primrec_searchList Primrec.id).decide).of_eq fun p =>
    Bool.eq_iff_iff.2 (by simp [torusConjTest, List.any_eq_true])

/-- The search answers the conjugacy problem. -/
theorem torusConjTest_eq_true_iff (M N : GL (Fin 2) ℤ) :
    torusConjTest (entriesOf M, entriesOf N) = true ↔ IsConj M N := by
  have hdet : ∀ k : GL (Fin 2) ℤ, (k : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∨
      (k : Matrix (Fin 2) (Fin 2) ℤ).det = -1 :=
    fun k => Int.isUnit_iff.1 ((isUnit_iff_isUnit_det _).1 k.isUnit)
  simp only [torusConjTest, List.any_eq_true, conjugatorTest_iff, matrixOf_entriesOf]
  constructor
  · rintro ⟨g, -, hg, h⟩
    obtain ⟨k, hk⟩ := (isUnit_iff_isUnit_det (matrixOf g)).2 (Int.isUnit_iff.2 hg)
    refine isConj_iff.2 ⟨k, mul_inv_eq_iff_eq_mul.2 (Units.ext ?_)⟩
    rw [Units.val_mul, Units.val_mul, hk]
    exact h
  · intro hc
    obtain ⟨k, hk⟩ := isConj_iff.1 hc
    obtain ⟨g, hg, h, hb⟩ := exists_bounded_conjugator (hdet M) (hdet k)
      (congrArg Units.val (mul_inv_eq_iff_eq_mul.1 hk))
    refine ⟨entriesOf g, ?_, by rwa [matrixOf_entriesOf], by rwa [matrixOf_entriesOf]⟩
    simp only [searchList, entriesOf, List.mem_flatMap, List.mem_map,
      List.mem_range, Prod.mk.injEq]
    have mem : ∀ i j, ∃ n < 2 * (400 * sizeOfPair (M : Matrix (Fin 2) (Fin 2) ℤ) N ^ 8) + 1,
        (n : ℤ) - ((400 * sizeOfPair (M : Matrix (Fin 2) (Fin 2) ℤ) N ^ 8 : ℕ) : ℤ) = g i j := by
      intro i j
      have := hb i j
      exact ⟨(g i j + (400 * sizeOfPair (M : Matrix (Fin 2) (Fin 2) ℤ) N ^ 8 : ℕ)).toNat, by omega,
        by omega⟩
    exact ⟨_, mem 0 0, _, mem 0 1, _, mem 1 0, _, mem 1 1, rfl, rfl, rfl, rfl⟩

end Algorithm

end NormalSurfaces.Conjugacy
