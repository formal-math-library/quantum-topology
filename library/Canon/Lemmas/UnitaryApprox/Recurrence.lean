import Canon.Lemmas.UnitaryApprox.Frobenius
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

/-!
# Powers of a unitary matrix return near the identity

For a unitary matrix `g` of size `d` and a natural number `K > 0`, some power `g ^ m` with
`1 ≤ m ≤ (2 K + 1) ^ (2 d ^ 2)` lies within squared Frobenius distance `2 d ^ 2 / K ^ 2` of the
identity (`exists_pow_near_one`). The proof is the pigeonhole principle: the real and imaginary
parts of the entries of a unitary matrix lie in `[-1, 1]`, which is cut into `2 K + 1` boxes of
width `1 / K`; two of the powers `g ^ 0, …, g ^ N` with `N = (2 K + 1) ^ (2 d ^ 2)` have all
their entries in the same boxes, and multiplication by a unitary matrix keeps the Frobenius norm.
So `g⁻¹ = g ^ (m - 1)` up to a small error, with an exponent bounded by a polynomial in `K`.
-/

open Matrix

namespace UnitaryApprox

variable {n : Type*} [Fintype n]

/-- Two real numbers in `[-1, 1]` whose images under `x ↦ ⌊(x + 1) K⌋` agree differ by less than
`1 / K`, in the form `((x - y) K) ^ 2 < 1`. -/
theorem sq_sub_mul_lt_one_of_floor_eq {x y : ℝ} {K : ℕ} (hx : -1 ≤ x) (hy : -1 ≤ y)
    (h : ⌊(x + 1) * K⌋₊ = ⌊(y + 1) * K⌋₊) : ((x - y) * K) ^ 2 < 1 := by
  have hx0 : 0 ≤ (x + 1) * K := mul_nonneg (by linarith) (Nat.cast_nonneg K)
  have hy0 : 0 ≤ (y + 1) * K := mul_nonneg (by linarith) (Nat.cast_nonneg K)
  have h1 := Nat.floor_le hx0
  have h2 := Nat.lt_floor_add_one ((x + 1) * K)
  have h3 := Nat.floor_le hy0
  have h4 := Nat.lt_floor_add_one ((y + 1) * K)
  rw [h] at h1 h2
  have h5 : |(x - y) * K| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  calc ((x - y) * K) ^ 2 = |(x - y) * K| ^ 2 := (sq_abs _).symm
    _ < 1 ^ 2 := pow_lt_pow_left₀ h5 (abs_nonneg _) two_ne_zero
    _ = 1 := one_pow 2

/-- Two complex numbers of norm at most one, whose real and imaginary parts have the same images
under `x ↦ ⌊(x + 1) K⌋`, are at squared distance at most `2 / K ^ 2`. -/
theorem normSq_sub_le_of_floor_eq {z w : ℂ} {K : ℕ} (hK : 0 < K) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hre : ⌊(z.re + 1) * K⌋₊ = ⌊(w.re + 1) * K⌋₊)
    (him : ⌊(z.im + 1) * K⌋₊ = ⌊(w.im + 1) * K⌋₊) :
    Complex.normSq (z - w) ≤ 2 / (K : ℝ) ^ 2 := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h1 := sq_sub_mul_lt_one_of_floor_eq (K := K)
    (by linarith [(abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1])
    (by linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1]) hre
  have h2 := sq_sub_mul_lt_one_of_floor_eq (K := K)
    (by linarith [(abs_le.1 ((Complex.abs_im_le_norm z).trans hz)).1])
    (by linarith [(abs_le.1 ((Complex.abs_im_le_norm w).trans hw)).1]) him
  rw [le_div_iff₀ (by positivity), Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith

section Frobenius

open scoped Matrix.Norms.Frobenius

variable [DecidableEq n]

/-- For powers `g ^ a`, `g ^ b` of a unitary matrix with `a ≤ b`, the sum of `Complex.normSq`
over the entries of `g ^ b - g ^ a` is that of `g ^ (b - a) - 1`. -/
theorem sum_normSq_pow_sub_pow {g : Matrix n n ℂ} (hg : g ∈ Matrix.unitaryGroup n ℂ) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ i, ∑ j, Complex.normSq ((g ^ b - g ^ a) i j) =
      ∑ i, ∑ j, Complex.normSq ((g ^ (b - a) - 1) i j) := by
  have h : g ^ b - g ^ a = g ^ a * (g ^ (b - a) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab]
  rw [← frobenius_norm_sq, ← frobenius_norm_sq, h, frobenius_norm_unitary_mul (pow_mem hg a)]

end Frobenius

/-- **Recurrence of the powers of a unitary matrix.** For a unitary matrix `g` of size `d` and
`K > 0` there is an exponent `m` with `1 ≤ m ≤ (2 K + 1) ^ (2 d ^ 2)` such that the sum of
`Complex.normSq` over the entries of `g ^ m - 1` is at most `2 d ^ 2 / K ^ 2`. -/
theorem exists_pow_near_one [DecidableEq n] {g : Matrix n n ℂ}
    (hg : g ∈ Matrix.unitaryGroup n ℂ) {K : ℕ} (hK : 0 < K) :
    ∃ m, 1 ≤ m ∧ m ≤ (2 * K + 1) ^ (2 * Fintype.card n ^ 2) ∧
      ∑ i, ∑ j, Complex.normSq ((g ^ m - 1) i j) ≤ 2 * (Fintype.card n : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
  classical
  set N : ℕ := (2 * K + 1) ^ (2 * Fintype.card n ^ 2) with hN
  -- the boxes of the entries of `g ^ a`
  let f : ℕ → n × n → ℕ × ℕ := fun a p =>
    (⌊(((g ^ a) p.1 p.2).re + 1) * K⌋₊, ⌊(((g ^ a) p.1 p.2).im + 1) * K⌋₊)
  let t : Finset (n × n → ℕ × ℕ) :=
    Fintype.piFinset fun _ => Finset.range (2 * K + 1) ×ˢ Finset.range (2 * K + 1)
  have hentry : ∀ (a : ℕ) (i j : n), ‖(g ^ a) i j‖ ≤ 1 := fun a i j =>
    entry_norm_bound_of_unitary (pow_mem hg a) i j
  have hfloor : ∀ x : ℝ, |x| ≤ 1 → ⌊(x + 1) * K⌋₊ < 2 * K + 1 := by
    intro x hx
    have hK' : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [Nat.lt_add_one_iff]
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [(abs_le.1 hx).2]
  have hmaps : ∀ a ∈ Finset.range (N + 1), f a ∈ t := by
    intro a _
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨hfloor _ ((Complex.abs_re_le_norm _).trans (hentry a p.1 p.2)),
      hfloor _ ((Complex.abs_im_le_norm _).trans (hentry a p.1 p.2))⟩
  have hcard : t.card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range, Fintype.card_piFinset, Finset.prod_const, Finset.card_product,
      Finset.card_range, Finset.card_univ, Fintype.card_prod, Nat.lt_add_one_iff, hN, ← sq,
      ← pow_mul, ← sq]
  obtain ⟨a, ha, b, hb, hne, hfab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- the bound for two powers with the same boxes
  have key : ∀ a b : ℕ, a < b → b ≤ N → f a = f b →
      ∃ m, 1 ≤ m ∧ m ≤ N ∧ ∑ i, ∑ j, Complex.normSq ((g ^ m - 1) i j) ≤
        2 * (Fintype.card n : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
    intro a b hab hb hf
    refine ⟨b - a, Nat.sub_pos_of_lt hab, (Nat.sub_le b a).trans hb, ?_⟩
    rw [← sum_normSq_pow_sub_pow hg hab.le]
    have hle : ∀ i j : n, Complex.normSq ((g ^ b - g ^ a) i j) ≤ 2 / (K : ℝ) ^ 2 := by
      intro i j
      have hp := congrFun hf (i, j)
      rw [Matrix.sub_apply]
      exact normSq_sub_le_of_floor_eq hK (hentry b i j) (hentry a i j)
        (congrArg Prod.fst hp).symm (congrArg Prod.snd hp).symm
    calc ∑ i, ∑ j, Complex.normSq ((g ^ b - g ^ a) i j)
        ≤ ∑ _i : n, ∑ _j : n, 2 / (K : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
      _ = 2 * (Fintype.card n : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  rw [Finset.mem_range, Nat.lt_add_one_iff] at ha hb
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h hb hfab
  · exact key b a h ha hfab.symm

end UnitaryApprox
