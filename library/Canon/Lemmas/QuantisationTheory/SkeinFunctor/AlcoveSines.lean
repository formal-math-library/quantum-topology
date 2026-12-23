/-
The products of sines of the alcove diagrams and their rule for adding a cell.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.WeylGaussSum
import Canon.Lemmas.KazhdanWenzl.AlcoveColumn
import Canon.Lemmas.KazhdanWenzl.AlcoveLagrange
import Mathlib.LinearAlgebra.Lagrange

/-!
# Products of sines on alcove diagrams

For an alcove diagram `μ` with at most `n` rows at the level `l - n` the product of the sines of
the differences of the coordinates `λ i + n - 1 - i` is positive, is unchanged by a column of `n`
cells, and summed over the cells that can be added is `sin(π n / l) / sin(π / l)` times its
value.  Up to a factor it is the only such function.

## Main results

* `QuantisationTheory.SkeinFunctor.sum_prod_sin_shift`: the trigonometric identity.
* `QuantisationTheory.SkeinFunctor.sum_edge_pairSines`: the rule for adding a cell.
* `QuantisationTheory.SkeinFunctor.pairSines_mul_eq_of_sum_edge`: uniqueness.
-/

open Finset Real KazhdanWenzl YoungDiagram
open FarTopology.ConformalBlocks

noncomputable section

namespace QuantisationTheory.SkeinFunctor

variable {N n l : ℕ}

/-- The difference of two points of the unit circle, one of them turned, through a sine. -/
theorem exp_mul_exp_sub_exp (a b δ : ℝ) :
    Complex.exp (2 * δ * Complex.I) * Complex.exp (2 * a * Complex.I) -
        Complex.exp (2 * b * Complex.I) =
      Complex.exp (((a + b + δ : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * (Real.sin (a + δ - b) : ℂ)) := by
  rw [← Complex.exp_add]
  have h := Skein.exp_two_mul_sub_exp_two_mul (a + δ) b
  push_cast at h ⊢
  rw [show (a : ℂ) + b + δ = (a : ℂ) + δ + b by ring, ← h]
  congr 2
  ring

/-- Interpolation at the points `z`: the quotients of differences with one point multiplied by
`t` sum to `1 + t + ⋯ + t ^ (N - 1)`. -/
theorem sum_prod_sub_div_sub {z : Fin N → ℂ} (hz : Function.Injective z) (h0 : ∀ i, z i ≠ 0)
    (t : ℂ) :
    (t - 1) * ∑ i, ∏ j ∈ univ.erase i, (t * z i - z j) / (z i - z j) = t ^ N - 1 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set P : Polynomial ℂ := (∏ j, (Polynomial.C t * Polynomial.X - Polynomial.C (z j))) -
    Polynomial.C (t ^ N) * ∏ j, (Polynomial.X - Polynomial.C (z j)) with hP
  have hdeg : P.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
    have h1 : ∀ j : Fin N, (Polynomial.C t * Polynomial.X - Polynomial.C (z j)).natDegree ≤ 1 :=
      fun j => by compute_degree
    have h2 : ∀ j : Fin N, (Polynomial.X - Polynomial.C (z j)).natDegree ≤ 1 :=
      fun j => by compute_degree
    rw [hP, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have e1 := Polynomial.coeff_prod_of_natDegree_le
        (s := (univ : Finset (Fin N))) _ 1 fun j _ => h1 j
      have e2 := Polynomial.coeff_prod_of_natDegree_le
        (s := (univ : Finset (Fin N))) _ 1 fun j _ => h2 j
      simp only [card_univ, Fintype.card_fin, mul_one] at e1 e2
      rw [e1, e2]
      simp
    · have b1 : (∏ j, (Polynomial.C t * Polynomial.X - Polynomial.C (z j))).natDegree < m :=
        lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans
          ((sum_le_sum fun j _ => h1 j).trans (by simp))) hlt
      have b2 : (∏ j, (Polynomial.X - Polynomial.C (z j))).natDegree < m :=
        lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans
          ((sum_le_sum fun j _ => h2 j).trans (by simp))) hlt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt b1,
        Polynomial.coeff_eq_zero_of_natDegree_lt b2, mul_zero, sub_zero]
  have hL := congrArg (Polynomial.eval 0)
    (Lagrange.eq_interpolate (s := (univ : Finset (Fin N))) hz.injOn hdeg)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hL
  have hbasis : ∀ i, (Lagrange.basis univ z i).eval 0 =
      ∏ j ∈ univ.erase i, (-z j) / (z i - z j) := fun i => by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    exact prod_congr rfl fun j _ => by rw [div_eq_mul_inv, mul_comm]
  have hval : ∀ i, P.eval (z i) = (t - 1) * z i * ∏ j ∈ univ.erase i, (t * z i - z j) := fun i => by
    have hz0 : ∏ j, (z i - z j) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
    simp only [hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_C, Polynomial.eval_X, hz0, mul_zero, sub_zero]
    rw [← mul_prod_erase univ _ (mem_univ i)]
    ring
  have hP0 : P.eval 0 = (∏ j, -z j) * (1 - t ^ N) := by
    simp only [hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_sub]
    ring
  rw [hP0] at hL
  have hterm : ∀ i, (Polynomial.C (P.eval (z i)) * Lagrange.basis univ z i).eval 0 =
      -((t - 1) * (∏ j, -z j) * ∏ j ∈ univ.erase i, (t * z i - z j) / (z i - z j)) := fun i => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, hbasis, hval,
      ← mul_prod_erase univ (fun j => -z j) (mem_univ i), prod_div_distrib, prod_div_distrib]
    ring
  rw [sum_congr rfl fun i _ => hterm i, sum_neg_distrib, ← mul_sum] at hL
  have hz' : (∏ j, -z j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => neg_ne_zero.2 (h0 j)
  apply mul_left_cancel₀ hz'
  linear_combination hL

/-- **The quotients of sines with one argument moved by `δ` sum to `sin (N δ) / sin δ`.** -/
theorem sum_prod_sin_shift (a : Fin N → ℝ) (δ : ℝ)
    (ha : ∀ i j, i ≠ j → Real.sin (a i - a j) ≠ 0) :
    Real.sin δ * ∑ i, ∏ j ∈ univ.erase i, Real.sin (a i + δ - a j) / Real.sin (a i - a j) =
      Real.sin (N * δ) := by
  set z : Fin N → ℂ := fun i => Complex.exp (2 * a i * Complex.I) with hz
  set e : ℂ := Complex.exp ((δ : ℂ) * Complex.I)
  have hne : ∀ i j, i ≠ j → z i - z j ≠ 0 := fun i j hij => by
    rw [hz, Skein.exp_two_mul_sub_exp_two_mul]
    simp only [ne_eq, mul_eq_zero, Complex.exp_ne_zero, false_or, OfNat.ofNat_ne_zero,
      Complex.I_ne_zero, Complex.ofReal_eq_zero]
    exact ha i j hij
  have hterm : ∀ i, ∀ j ∈ univ.erase i, (e ^ 2 * z i - z j) / (z i - z j) =
      e * ((Real.sin (a i + δ - a j) / Real.sin (a i - a j) : ℝ) : ℂ) := fun i j hj => by
    have hs := ha i j (Ne.symm (ne_of_mem_erase hj))
    rw [div_eq_iff (hne i j (Ne.symm (ne_of_mem_erase hj))), hz,
      Skein.exp_two_mul_sub_exp_two_mul,
      show e ^ 2 = Complex.exp (2 * δ * Complex.I) by rw [← Complex.exp_nat_mul]; ring_nf,
      exp_mul_exp_sub_exp, Complex.ofReal_div]
    have hs' : ((Real.sin (a i - a j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    rw [show Complex.exp (((a i + a j + δ : ℝ) : ℂ) * Complex.I) =
        e * Complex.exp (((a i + a j : ℝ) : ℂ) * Complex.I) by
      rw [← Complex.exp_add]; push_cast; ring_nf]
    field_simp
  have h := sum_prod_sub_div_sub (z := z) (fun i j h => by
    by_contra hij
    exact hne i j hij (sub_eq_zero.2 h)) (fun i => Complex.exp_ne_zero _) (e ^ 2)
  rw [sum_congr rfl fun i _ => (prod_congr rfl (hterm i)).trans prod_mul_distrib] at h
  simp only [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  rw [← mul_sum] at h
  have key : ∀ x : ℝ, Complex.exp (x * Complex.I) ^ 2 - 1 =
      Complex.exp (x * Complex.I) * (2 * Complex.I * (Real.sin x : ℂ)) := fun x => by
    have := Skein.exp_two_mul_sub_exp_two_mul x 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, add_zero, sub_zero]
      at this
    rw [← this, ← Complex.exp_nat_mul]
    ring_nf
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have he : (e ^ 2) ^ N - 1 = e ^ N * (2 * Complex.I * (Real.sin (N * δ) : ℂ)) := by
    have := key (N * δ)
    push_cast at this
    rw [mul_assoc, Complex.exp_nat_mul] at this
    rw [← pow_mul, mul_comm 2, pow_mul]
    push_cast
    exact this
  rw [he, key δ] at h
  have hpow : e ^ N = e * e ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel hN]
  rw [hpow] at h
  have hne' : e * e ^ (N - 1) * (2 * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Complex.exp_ne_zero _)))
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ hne'
  push_cast at h ⊢
  linear_combination h

/-- The coordinates `λ i + N - 1 - i` of a diagram. -/
def alcovePoint (N : ℕ) (μ : YoungDiagram) (i : Fin N) : ℤ :=
  (μ.rowLen i : ℤ) + Skein.rhoPoint N i

/-- A product over the pairs `i < j` that is `1` off the pairs of `c` is a product over the
other members of the pairs of `c`. -/
theorem prod_pairs_eq (c : Fin N) (g : Fin N → Fin N → ℝ)
    (hg : ∀ i j, i ≠ c → j ≠ c → g i j = 1) :
    ∏ i, ∏ j ∈ Ioi i, g i j = ∏ j ∈ univ.erase c, if c < j then g c j else g j c := by
  classical
  rw [← mul_prod_erase univ _ (mem_univ c)]
  have h1 : ∀ i ∈ univ.erase c, ∏ j ∈ Ioi i, g i j = if i < c then g i c else 1 := fun i hi => by
    split_ifs with h
    · exact prod_eq_single c (fun j _ hj => hg i j (ne_of_mem_erase hi) hj)
        (fun h' => absurd (mem_Ioi.2 h) h')
    · exact prod_eq_one fun j hj => hg i j (ne_of_mem_erase hi) fun e => h (e ▸ mem_Ioi.1 hj)
  rw [prod_congr rfl h1, show Ioi c = (univ.erase c).filter (c < ·) by
    ext j
    simp only [mem_Ioi, mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun h => ⟨ne_of_gt h, h⟩, fun h => h.2⟩, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with h | h
  · rw [if_neg h.not_gt, if_pos h, if_neg h.not_gt, one_mul]
  · rw [if_pos h, if_neg h.not_gt, if_pos h, mul_one]

/-- Raising one coordinate by `1` multiplies the product of sines by quotients of sines. -/
theorem pairSines_update {κ : ℕ} (y : Fin N → ℤ)
    (hy : ∀ i j, i ≠ j → Real.sin (π * ((y i : ℝ) - y j) / κ) ≠ 0) (c : Fin N) :
    Skein.pairSines κ (Function.update y c (y c + 1)) = Skein.pairSines κ y *
      ∏ j ∈ univ.erase c, Real.sin (π * y c / κ + π / κ - π * y j / κ) /
        Real.sin (π * y c / κ - π * y j / κ) := by
  set y' := Function.update y c (y c + 1) with hy'
  have hs : ∀ i j, i ≠ j → 2 * Real.sin (π * ((y i : ℝ) - y j) / κ) ≠ 0 := fun i j h =>
    mul_ne_zero two_ne_zero (hy i j h)
  have h := prod_pairs_eq c (fun i j => if i = j then 1 else
    (2 * Real.sin (π * ((y' i : ℝ) - y' j) / κ)) / (2 * Real.sin (π * ((y i : ℝ) - y j) / κ)))
    fun i j hi hj => by
      split_ifs with e
      · rfl
      · rw [hy', Function.update_of_ne hi, Function.update_of_ne hj, div_self (hs i j e)]
  rw [Skein.pairSines, Skein.pairSines]
  have h2 : ∏ i, ∏ j ∈ Ioi i, 2 * Real.sin (π * ((y' i : ℝ) - y' j) / κ) =
      (∏ i, ∏ j ∈ Ioi i, 2 * Real.sin (π * ((y i : ℝ) - y j) / κ)) *
        ∏ i, ∏ j ∈ Ioi i, (if i = j then 1 else (2 * Real.sin (π * ((y' i : ℝ) - y' j) / κ)) /
          (2 * Real.sin (π * ((y i : ℝ) - y j) / κ))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    rw [if_neg (ne_of_lt (mem_Ioi.1 hj)), mul_div_cancel₀ _ (hs i j (ne_of_lt (mem_Ioi.1 hj)))]
  rw [h2, h]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hjc := ne_of_mem_erase hj
  have hyc : (y' c : ℝ) = y c + 1 := by simp [hy']
  have hyj : y' j = y j := Function.update_of_ne hjc _ _
  by_cases hlt : c < j
  · rw [if_pos hlt, if_neg (Ne.symm hjc), hyc, hyj, mul_div_mul_left _ _ two_ne_zero]
    ring_nf
  · rw [if_neg hlt, if_neg hjc, hyc, hyj, mul_div_mul_left _ _ two_ne_zero,
      show π * ((y j : ℝ) - (y c + 1)) / κ = -(π * y c / κ + π / κ - π * y j / κ) by ring,
      show π * ((y j : ℝ) - y c) / κ = -(π * y c / κ - π * y j / κ) by ring,
      Real.sin_neg, Real.sin_neg, neg_div_neg_eq]

/-- The coordinates of an alcove diagram decrease strictly and spread over less than `l`. -/
theorem alcovePoint_sub_pos (hnl : n < l) {m : ℕ} (μ : Alc n l m) {i j : Fin n} (h : i < j) :
    0 < alcovePoint n μ.1.1 i - alcovePoint n μ.1.1 j ∧
      alcovePoint n μ.1.1 i - alcovePoint n μ.1.1 j < l := by
  have hij : (i : ℕ) < j := h
  have := j.isLt
  have h1 := μ.1.1.rowLen_anti i j hij.le
  have h2 := μ.2
  have h3 := μ.1.1.rowLen_anti 0 i (Nat.zero_le _)
  have h4 := μ.1.1.rowLen_anti j (n - 1) (by omega)
  simp only [alcovePoint, Skein.rhoPoint]
  omega

/-- The sine of a difference in the open range is positive. -/
theorem sin_pos_of_lt {a : ℤ} (h0 : 0 < a) (h1 : a < l) : 0 < Real.sin (π * (a : ℝ) / l) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (lt_trans h0 h1)
  have ha : (a : ℝ) < l := by exact_mod_cast h1
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hl]
  exact mul_lt_mul_of_pos_left ha Real.pi_pos

/-- The sines of an alcove diagram do not vanish. -/
theorem sin_alcovePoint_ne_zero (hnl : n < l) {m : ℕ} (μ : Alc n l m) (i j : Fin n)
    (h : i ≠ j) :
    Real.sin (π * ((alcovePoint n μ.1.1 i : ℝ) - alcovePoint n μ.1.1 j) / l) ≠ 0 := by
  rw [← Int.cast_sub]
  rcases lt_or_gt_of_ne h with h | h
  · exact (sin_pos_of_lt (alcovePoint_sub_pos hnl μ h).1 (alcovePoint_sub_pos hnl μ h).2).ne'
  · rw [← neg_sub, Int.cast_neg, mul_neg, neg_div, Real.sin_neg, neg_ne_zero]
    exact (sin_pos_of_lt (alcovePoint_sub_pos hnl μ h).1 (alcovePoint_sub_pos hnl μ h).2).ne'

/-- The product of sines of an alcove diagram is positive. -/
theorem pairSines_alcovePoint_pos (hnl : n < l) {m : ℕ} (μ : Alc n l m) :
    0 < Skein.pairSines l (alcovePoint n μ.1.1) := by
  refine prod_pos fun i _ => prod_pos fun j hj => mul_pos two_pos ?_
  rw [← Int.cast_sub]
  have := alcovePoint_sub_pos hnl μ (mem_Ioi.1 hj)
  exact sin_pos_of_lt this.1 this.2

/-- A column of `n` cells does not change the product of sines. -/
theorem pairSines_addCol {m : ℕ} (μ : Alc n l m) :
    Skein.pairSines l (alcovePoint n (Alc.addCol μ).1.1) =
      Skein.pairSines l (alcovePoint n μ.1.1) := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  simp only [alcovePoint, Alc.rowLen_addCol, if_pos i.isLt, if_pos j.isLt]
  push_cast
  ring_nf

/-- Adding a cell in the row `c` raises the coordinate `c` by `1`. -/
theorem alcovePoint_of_cells_eq_insert {μ ν : YoungDiagram} {x : ℕ × ℕ} (hx : μ.IsAddable x)
    (hν : ν.cells = insert x μ.cells) {c : Fin n} (hc : (c : ℕ) = x.1) :
    alcovePoint n ν = Function.update (alcovePoint n μ) c (alcovePoint n μ c + 1) := by
  funext i
  rcases eq_or_ne i c with rfl | hi
  · rw [Function.update_self, alcovePoint, alcovePoint, rowLen_of_cells_eq_insert hx hν,
      if_pos hc]
    push_cast
    ring
  · rw [Function.update_of_ne hi, alcovePoint, alcovePoint, rowLen_of_cells_eq_insert hx hν,
      if_neg fun e => hi (Fin.ext (e.trans hc.symm))]

open Classical in
/-- **The rule for adding a cell.** -/
theorem sum_edge_pairSines (hn : 2 ≤ n) (hnl : n < l) {m : ℕ} (μ : Alc n l m) :
    Real.sin (π / l) * ∑ ν : Alc n l (m + 1),
        (if Alc.edge n l m μ ν then Skein.pairSines l (alcovePoint n ν.1.1) else 0) =
      Real.sin (n * (π / l)) * Skein.pairSines l (alcovePoint n μ.1.1) := by
  set y := alcovePoint n μ.1.1 with hy
  have hne := sin_alcovePoint_ne_zero hnl μ
  rw [← sum_prod_sin_shift (fun i => π * y i / l) (π / l) (fun i j h => by
    rw [show π * (y i : ℝ) / l - π * y j / l = π * ((y i : ℝ) - y j) / l by ring]
    exact hne i j h), mul_assoc, sum_mul]
  congr 1
  rw [sum_congr rfl fun c _ => ((mul_comm _ _).trans (pairSines_update y hne c).symm), ← sum_filter]
  have hadd : ∀ (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν),
      μ.1.1.IsAddable (newCell (Alc.covBy_of_edge h)) := fun ν h =>
    isAddable_of_cells_eq_insert (newCell_notMem _) (cells_eq_insert_newCell _)
  refine sum_bij_ne_zero (fun ν hν _ => (⟨(newCell (Alc.covBy_of_edge (mem_filter.1 hν).2)).1,
    ν.fst_lt (newCell_mem _)⟩ : Fin n)) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro ν hν _ ν' hν' _ he
    have h := (mem_filter.1 hν).2
    have h' := (mem_filter.1 hν').2
    have := (hadd ν h).eq_of_fst_eq (hadd ν' h') (congrArg Fin.val he)
    refine Alc.ext (YoungDiagram.ext ?_)
    rw [cells_eq_insert_newCell (Alc.covBy_of_edge h),
      cells_eq_insert_newCell (Alc.covBy_of_edge h'), this]
  · intro c _ hc
    have hw : ∀ i j : Fin n, i < j →
        Real.sin (π * ((Function.update y c (y c + 1) i : ℝ) -
          (Function.update y c (y c + 1) j : ℤ)) / l) ≠ 0 := fun i j hij h0 => hc
      (prod_eq_zero (mem_univ i) (prod_eq_zero (mem_Ioi.2 hij) (by rw [h0, mul_zero])))
    have hlt : (c : ℕ) ≠ 0 → μ.1.1.rowLen c < μ.1.1.rowLen ((c : ℕ) - 1) := fun h0 => by
      by_contra hle
      have := μ.1.1.rowLen_anti ((c : ℕ) - 1) c (Nat.sub_le _ _)
      have hlt : (⟨(c : ℕ) - 1, by omega⟩ : Fin n) < c := Fin.lt_def.2 (by simp only; omega)
      refine hw _ _ hlt ?_
      rw [Function.update_self, Function.update_of_ne (ne_of_lt hlt)]
      have e : y ⟨(c : ℕ) - 1, by omega⟩ = y c + 1 := by
        simp only [hy, alcovePoint, Skein.rhoPoint]
        omega
      simp [e]
    have hfirst : (c : ℕ) = 0 → μ.1.1.rowLen 0 < μ.1.1.rowLen (n - 1) + (l - n) := fun h0 => by
      by_contra hle
      have h2 := μ.2
      have hlt : c < (⟨n - 1, by omega⟩ : Fin n) := Fin.lt_def.2 (by simp only; omega)
      refine hw _ _ hlt ?_
      rw [Function.update_self, Function.update_of_ne (ne_of_gt hlt)]
      have e : y c + 1 = y ⟨n - 1, by omega⟩ + l := by
        simp only [hy, alcovePoint, Skein.rhoPoint, h0]
        omega
      rw [e]
      push_cast
      rw [add_sub_cancel_left, mul_div_assoc,
        div_self (Nat.cast_ne_zero.2 (by omega : l ≠ 0)), mul_one, Real.sin_pi]
    have hx : μ.1.1.IsAddable ((c : ℕ), μ.1.1.rowLen c) := by
      refine ⟨fun h => lt_irrefl _ (mem_iff_lt_rowLen.1 h), ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos (c : ℕ) with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (mem_iff_lt_rowLen.2 (hlt h0.ne'))
      · rcases Nat.eq_zero_or_pos (μ.1.1.rowLen c) with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (mem_iff_lt_rowLen.2 (by simp only; omega))
    obtain ⟨ν, hcov, hν⟩ := hx.exists_covBy
    have hal : IsAlcove n (l - n) ν :=
      (isAlcove_iff_of_cells_eq_insert hn μ.isAlcove hx hν).2 ⟨c.isLt, hfirst⟩
    have hcard : ν.card = m + 1 := by rw [(covBy_iff.1 hcov).2, μ.1.2.1]
    have he : Alc.edge n l m μ (Alc.ofIsAlcove hal hcard) := Alc.edge_of_covBy hcov
    have hnew : ((c : ℕ), μ.1.1.rowLen c) = newCell (Alc.covBy_of_edge he) :=
      eq_newCell _ (by rw [← mem_cells, Alc.ofIsAlcove_val, hν]; exact mem_insert_self _ _) hx.1
    refine ⟨Alc.ofIsAlcove hal hcard, mem_filter.2 ⟨mem_univ _, he⟩,
      (pairSines_alcovePoint_pos hnl _).ne', Fin.ext ?_⟩
    exact (congrArg Prod.fst hnew).symm
  · intro ν hν _
    have h := (mem_filter.1 hν).2
    rw [alcovePoint_of_cells_eq_insert (hadd ν h) (cells_eq_insert_newCell _)
      (c := ⟨_, ν.fst_lt (newCell_mem (Alc.covBy_of_edge h))⟩) rfl]

/-- A diagram with a row among the first `n` shorter than the first row can be continued by a
cell outside the first row. -/
theorem exists_edge_of_lt (hn : 2 ≤ n) {m : ℕ} (μ : Alc n l m) {i : ℕ} (hi : i < n)
    (hlt : μ.1.1.rowLen i < μ.1.1.rowLen 0) :
    ∃ ν : Alc n l (m + 1), Alc.edge n l m μ ν ∧ ν.1.1.rowLen 0 = μ.1.1.rowLen 0 := by
  classical
  have hex : ∃ i, μ.1.1.rowLen i < μ.1.1.rowLen 0 := ⟨i, hlt⟩
  set c := Nat.find hex with hc
  have hc1 : μ.1.1.rowLen c < μ.1.1.rowLen 0 := Nat.find_spec hex
  have hcn : c < n := lt_of_le_of_lt (Nat.find_le hlt) hi
  have hc0 : c ≠ 0 := fun h => lt_irrefl _ (h ▸ hc1)
  have hprev : μ.1.1.rowLen 0 ≤ μ.1.1.rowLen (c - 1) :=
    not_lt.1 (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hc0) one_pos))
  have hx : μ.1.1.IsAddable (c, μ.1.1.rowLen c) := by
    refine ⟨fun h => lt_irrefl _ (mem_iff_lt_rowLen.1 h),
      Or.inr (mem_iff_lt_rowLen.2 (lt_of_lt_of_le hc1 hprev)), ?_⟩
    rcases Nat.eq_zero_or_pos (μ.1.1.rowLen c) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mem_iff_lt_rowLen.2 (by simp only; omega))
  obtain ⟨ν, hcov, hν⟩ := hx.exists_covBy
  have hal : IsAlcove n (l - n) ν :=
    (isAlcove_iff_of_cells_eq_insert hn μ.isAlcove hx hν).2 ⟨hcn, fun h => absurd h hc0⟩
  refine ⟨Alc.ofIsAlcove hal (by rw [(covBy_iff.1 hcov).2, μ.1.2.1]), Alc.edge_of_covBy hcov, ?_⟩
  rw [Alc.ofIsAlcove_val, rowLen_of_cells_eq_insert hx hν, if_neg (Ne.symm hc0)]

open Classical in
/-- **The only such function**: a function on alcove diagrams that is unchanged by a column of
`n` cells and follows the rule for adding a cell is a multiple of the product of sines. -/
theorem pairSines_mul_eq_of_sum_edge (hn : 2 ≤ n) (hnl : n < l) (f : ∀ m, Alc n l m → ℂ)
    (hcol : ∀ m (μ : Alc n l m), f (n + m) (Alc.addCol μ) = f m μ)
    (hedge : ∀ m (μ : Alc n l m), (Real.sin (π / l) : ℂ) *
        ∑ ν : Alc n l (m + 1), (if Alc.edge n l m μ ν then f (m + 1) ν else 0) =
      (Real.sin (n * (π / l)) : ℂ) * f m μ)
    (f0 : ∀ μ : Alc n l 0, f 0 μ = 1) {m : ℕ} (μ : Alc n l m) :
    (Skein.pairSines l (Skein.rhoPoint n) : ℂ) * f m μ =
      (Skein.pairSines l (alcovePoint n μ.1.1) : ℂ) := by
  set W : ∀ m, Alc n l m → ℝ := fun m μ => Skein.pairSines l (alcovePoint n μ.1.1) with hW
  have hWpos : ∀ m (μ : Alc n l m), 0 < W m μ := fun m μ => pairSines_alcovePoint_pos hnl μ
  set e : ∀ m, Alc n l m → ℂ :=
    fun m μ => (Skein.pairSines l (Skein.rhoPoint n) : ℂ) * f m μ - (W m μ : ℂ) with he
  set u : ∀ m, Alc n l m → ℝ := fun m μ => ‖e m μ‖ / W m μ with hu
  have hsl : (1 : ℝ) < l := by exact_mod_cast (by omega : 1 < l)
  have hs1 : 0 < Real.sin (π / l) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos hsl)
  have hsn : 0 < Real.sin (n * (π / l)) := by
    have := sin_pos_of_lt (l := l) (a := (n : ℤ)) (by omega) (by omega)
    rwa [Int.cast_natCast, mul_comm π, mul_div_assoc] at this
  have hucol : ∀ m (μ : Alc n l m), u (n + m) (Alc.addCol μ) = u m μ := fun m μ => by
    simp only [hu, he, hW, pairSines_addCol, hcol]
  have hzero : ∀ μ : Alc n l 0, u 0 μ = 0 := fun μ => by
    have : alcovePoint n μ.1.1 = Skein.rhoPoint n := funext fun i => by
      have h : μ.1.1.rowLen i = 0 := Nat.eq_zero_of_not_pos fun h => by
        have := mem_iff_lt_rowLen.2 h
        rw [eq_bot_of_card_eq_zero μ.1.2.1] at this
        exact notMem_bot _ this
      simp [alcovePoint, h]
    simp [hu, he, hW, f0, this]
  -- every value is a value at a diagram with empty `n`-th row, of which there are finitely many
  have hred : ∀ m (μ : Alc n l m), ∃ m' ∈ Finset.range (n * (l - n) + 1),
      ∃ κ : Alc n l m', u m μ = u m' κ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro μ
      rcases Nat.eq_zero_or_pos (μ.1.1.rowLen (n - 1)) with h | h
      · refine ⟨m, mem_range.2 (Nat.lt_succ_of_le ?_), μ, rfl⟩
        have h2 := μ.2
        rw [h, zero_add] at h2
        have hsub : μ.1.1.cells ⊆ range n ×ˢ range (l - n) := fun x hx => by
          rw [mem_product, mem_range, mem_range]
          have h3 := mem_iff_lt_rowLen.1 ((mem_cells _).1 hx)
          have h4 := μ.1.1.rowLen_anti 0 x.1 (Nat.zero_le _)
          exact ⟨μ.fst_lt ((mem_cells _).1 hx), by omega⟩
        have := card_le_card hsub
        rw [card_product, card_range, card_range] at this
        exact le_of_eq_of_le μ.1.2.1.symm this
      · obtain ⟨m', κ, rfl, hκ⟩ := Alc.exists_addCol_eq (by omega) μ h
        obtain rfl : Alc.addCol κ = μ := Alc.ext hκ
        obtain ⟨j, hj, κ', hκ'⟩ := ih m' (by omega) κ
        exact ⟨j, hj, κ', (hucol m' κ).trans hκ'⟩
  set B : Finset ((j : ℕ) × Alc n l j) :=
    (range (n * (l - n) + 1)).sigma fun _ => univ with hB
  have hBne : B.Nonempty := by
    obtain ⟨j, hj, κ, -⟩ := hred 0 (Alc.colLabel n l hnl (Nat.zero_le n))
    exact ⟨⟨j, κ⟩, mem_sigma.2 ⟨hj, mem_univ _⟩⟩
  obtain ⟨⟨m₁, μ₁⟩, -, hmax⟩ := B.exists_max_image (fun p => u p.1 p.2) hBne
  set t := u m₁ μ₁ with ht
  have hle : ∀ m (μ : Alc n l m), u m μ ≤ t := fun m μ => by
    obtain ⟨j, hj, κ, hκ⟩ := hred m μ
    exact hκ.trans_le (hmax ⟨j, κ⟩ (mem_sigma.2 ⟨hj, mem_univ _⟩))
  -- the largest value spreads along the edges
  have hspread : ∀ m (μ : Alc n l m), u m μ = t → ∀ ν, Alc.edge n l m μ ν → u (m + 1) ν = t := by
    intro m μ hμ ν hν
    refine le_antisymm (hle _ ν) (not_lt.1 fun hlt => ?_)
    have h1 : (Real.sin (π / l) : ℂ) *
        ∑ ν : Alc n l (m + 1), (if Alc.edge n l m μ ν then e (m + 1) ν else 0) =
        (Real.sin (n * (π / l)) : ℂ) * e m μ := by
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) (sum_edge_pairSines hn hnl μ)
      simp only [Complex.ofReal_mul, Complex.ofReal_sum, apply_ite Complex.ofReal,
        Complex.ofReal_zero] at h2
      simp only [← sum_filter] at h2 ⊢
      simp only [he, hW, sum_sub_distrib, ← mul_sum]
      have h3 := hedge m μ
      rw [← sum_filter] at h3
      linear_combination (Skein.pairSines l (Skein.rhoPoint n) : ℂ) * h3 - h2
    have h2 : ‖(Real.sin (n * (π / l)) : ℂ) * e m μ‖ <
        Real.sin (n * (π / l)) * (t * W m μ) := by
      rw [← h1, ← mul_assoc, mul_comm _ t, mul_assoc, ← sum_edge_pairSines hn hnl μ,
        mul_left_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs1]
      refine mul_lt_mul_of_pos_left ?_ hs1
      rw [← sum_filter, ← sum_filter, mul_sum]
      refine (norm_sum_le _ _).trans_lt (sum_lt_sum (fun κ _ => ?_) ⟨ν, by simp [hν], ?_⟩)
      · exact (div_le_iff₀ (hWpos _ κ)).1 (hle _ κ)
      · exact (div_lt_iff₀ (hWpos _ ν)).1 hlt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsn] at h2
    have h3 : ‖e m μ‖ = t * W m μ := (div_eq_iff (hWpos m μ).ne').1 hμ
    rw [h3] at h2
    exact lt_irrefl _ h2
  -- and reaches the empty diagram
  have hreach : ∀ (d r m : ℕ) (μ : Alc n l m), μ.1.1.rowLen 0 = r → n * r ≤ m + d →
      u m μ = t → t = 0 := by
    intro d
    induction d with
    | zero =>
      intro r
      induction r with
      | zero =>
        intro m μ hr _ hμ
        have : μ.1.1 = ⊥ := YoungDiagram.ext (Finset.eq_empty_of_forall_notMem fun x hx => by
          have h1 := mem_iff_lt_rowLen.1 ((mem_cells _).1 hx)
          have h2 := μ.1.1.rowLen_anti 0 x.1 (Nat.zero_le _)
          omega)
        obtain rfl : m = 0 := by rw [← μ.1.2.1, this, card_bot]
        exact hμ.symm.trans (hzero μ)
      | succ r ih =>
        intro m μ hr hm hμ
        have hpos : 0 < μ.1.1.rowLen (n - 1) := by
          by_contra h0
          have hsub : μ.1.1.cells ⊆ range (n - 1) ×ˢ range (r + 1) := fun x hx => by
            rw [mem_product, mem_range, mem_range]
            have h1 := mem_iff_lt_rowLen.1 ((mem_cells _).1 hx)
            have h2 := μ.1.1.rowLen_anti 0 x.1 (Nat.zero_le _)
            have h3 := μ.fst_lt ((mem_cells _).1 hx)
            refine ⟨?_, by omega⟩
            by_contra h4
            have h5 : x.1 = n - 1 := by omega
            rw [h5] at h1
            omega
          have := card_le_card hsub
          rw [card_product, card_range, card_range] at this
          have h5 : m ≤ (n - 1) * (r + 1) := le_of_eq_of_le μ.1.2.1.symm this
          have h6 : (n - 1) * (r + 1) < n * (r + 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        obtain ⟨m', κ, rfl, hκ⟩ := Alc.exists_addCol_eq (by omega) μ hpos
        obtain rfl : Alc.addCol κ = μ := Alc.ext hκ
        refine ih m' κ ?_ (by rw [Nat.mul_succ] at hm; omega) ((hucol m' κ).symm.trans hμ)
        rw [Alc.rowLen_addCol, if_pos (by omega)] at hr
        omega
    | succ d ih =>
      intro r m μ hr hm hμ
      by_cases hfull : n * r ≤ m
      · exact ih r m μ hr (by omega) hμ
      obtain ⟨i, hi, hlt⟩ : ∃ i < n, μ.1.1.rowLen i < μ.1.1.rowLen 0 := by
        by_contra! h
        refine hfull ?_
        have hsub : range n ×ˢ range r ⊆ μ.1.1.cells := fun x hx => by
          rw [mem_product, mem_range, mem_range] at hx
          have := h x.1 hx.1
          exact (mem_cells _).2 (mem_iff_lt_rowLen.2 (by omega))
        have := card_le_card hsub
        rw [card_product, card_range, card_range] at this
        exact this.trans_eq μ.1.2.1
      obtain ⟨ν, hν, hν0⟩ := exists_edge_of_lt hn μ hi hlt
      exact ih r (m + 1) ν (hν0.trans hr) (by omega) (hspread m μ hμ ν hν)
  have ht0 : t = 0 := hreach _ _ m₁ μ₁ rfl (Nat.le_add_left _ _) rfl
  have := (hle m μ).trans_eq ht0
  have h0 : ‖e m μ‖ ≤ 0 := by
    have := (div_le_iff₀ (hWpos m μ)).1 this
    rwa [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end QuantisationTheory.SkeinFunctor

end
