/-
Products of sines over the positive roots of type `B` at the level two.
-/
import Canon.Lemmas.GaussSum.Product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval

/-!
# Products of sines for `SO(m)₂`

Let `m = 2r + 1`.  In the coordinates in which the positive roots of type `B_r` are `ε i`,
`ε i ± ε j` (`i < j`), Weyl's product at an odd or even integral vector `L` and at the level two
is `Metaplectic.typeBSineProduct m L`, a product of the numbers `sin (π x / 2m)`.  Its values at
the vectors `x + ρ`, for the weights `x` of the alcove, are compared here with its value at
`ρ = (2r - 1, …, 3, 1)`: the quotients are `1` for `0` and `2ω₁`, `2` for `ω_j` (`j < r`) and
`2ω_r`, and `√m` for `ω_r` and `ω₁ + ω_r`.

* `Metaplectic.typeBSineProduct_pos`: positivity.
* `Metaplectic.typeBSineProduct_rho_add_four`: the weight `2ω₁`.
* `Metaplectic.typeBSineProduct_rho_add_two`: the weights `ω_j` and `2ω_r`.
* `Metaplectic.typeBSineProduct_even`, `Metaplectic.typeBSineProduct_even_add_two`: the weights
  `ω_r` and `ω₁ + ω_r`.
-/

namespace Metaplectic

open Finset Real

/-- The number `sin (π x / 2m)`. -/
noncomputable def halfSin (m : ℕ) (x : ℤ) : ℝ :=
  sin (π * x / (2 * m))

/-- Weyl's product of sines of type `B_r` in orthogonal coordinates, at the denominator `2m`:
the factors of the roots `ε i ± ε j`, `i < j`, and of the roots `ε i`. -/
noncomputable def typeBSineProduct (m : ℕ) {r : ℕ} (L : Fin r → ℤ) : ℝ :=
  (∏ i, ∏ j ∈ Ioi i, halfSin m (L i - L j) * halfSin m (L i + L j)) * ∏ i, halfSin m (L i)

/-- The number `sin (π x / 2m)` is positive for `0 < x < 2m`. -/
theorem halfSin_pos {m : ℕ} {x : ℤ} (h₀ : 0 < x) (h₁ : x < 2 * m) : 0 < halfSin m x := by
  have h₀' : (0 : ℝ) < x := by exact_mod_cast h₀
  have h₁' : (x : ℝ) < 2 * m := by exact_mod_cast h₁
  apply sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos pi_pos h₀') (by linarith)
  · rw [div_lt_iff₀ (by linarith)]
    exact mul_lt_mul_of_pos_left h₁' pi_pos

/-- The reflection `x ↦ 2m - x` fixes `sin (π x / 2m)`. -/
theorem halfSin_two_mul_sub {m : ℕ} (hm : m ≠ 0) (x : ℤ) :
    halfSin m (2 * m - x) = halfSin m x := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold halfSin
  rw [← sin_pi_sub]
  congr 1
  push_cast
  field_simp
  ring

/-- The reflection `x ↦ m - x` turns the sine into the cosine. -/
theorem halfSin_sub_eq_cos {m : ℕ} (hm : m ≠ 0) (x : ℤ) :
    halfSin m (m - x) = cos (π * x / (2 * m)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold halfSin
  rw [← sin_pi_div_two_sub]
  congr 1
  push_cast
  field_simp

/-- The doubling formula `sin (πx/m) = 2 sin (πx/2m) sin (π(m-x)/2m)`. -/
theorem halfSin_two_mul {m : ℕ} (hm : m ≠ 0) (x : ℤ) :
    halfSin m (2 * x) = 2 * halfSin m x * halfSin m (m - x) := by
  rw [halfSin_sub_eq_cos hm, halfSin, halfSin, ← sin_two_mul]
  congr 1
  push_cast
  ring

/-- The product of sines is positive at a decreasing positive vector whose entries, and sums
of two entries, are less than `2m`. -/
theorem typeBSineProduct_pos {m r : ℕ} {L : Fin r → ℤ} (hanti : ∀ i j, i < j → L j < L i)
    (hpos : ∀ i, 0 < L i) (hlt : ∀ i, L i < 2 * m)
    (hsum : ∀ i j, i < j → L i + L j < 2 * m) : 0 < typeBSineProduct m L := by
  refine mul_pos (prod_pos fun i _ => prod_pos fun j hj => ?_)
    (prod_pos fun i _ => halfSin_pos (hpos i) (hlt i))
  have hij : i < j := Finset.mem_Ioi.mp hj
  have := hanti i j hij
  have := hpos j
  have := hlt i
  exact mul_pos (halfSin_pos (by omega) (by omega))
    (halfSin_pos (by omega) (hsum i j hij))

/-- Reflecting the first entry `c` to `2m - c` does not change the product. -/
theorem typeBSineProduct_update_zero {m r : ℕ} (hm : m ≠ 0) {L L' : Fin (r + 1) → ℤ}
    (h₀ : L' 0 = 2 * m - L 0) (h : ∀ i : Fin r, L' i.succ = L i.succ) :
    typeBSineProduct m L' = typeBSineProduct m L := by
  simp only [typeBSineProduct, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, h, h₀,
    halfSin_two_mul_sub hm]
  congr 2
  refine prod_congr rfl fun j _ => ?_
  rw [show 2 * (m : ℤ) - L 0 - L j.succ = 2 * m - (L 0 + L j.succ) by ring,
    show 2 * (m : ℤ) - L 0 + L j.succ = 2 * m - (L 0 - L j.succ) by ring,
    halfSin_two_mul_sub hm, halfSin_two_mul_sub hm, mul_comm]

/-- A product over the pairs `i < j` of a symmetric function, with one index taken out. -/
theorem prod_Ioi_succAbove {M : Type*} [CommMonoid M] {n : ℕ} (p : Fin (n + 1))
    (g : Fin (n + 1) → Fin (n + 1) → M) (hg : ∀ i j, g i j = g j i) :
    ∏ i, ∏ j ∈ Ioi i, g i j =
      (∏ i, g p (p.succAbove i)) * ∏ i, ∏ j ∈ Ioi i, g (p.succAbove i) (p.succAbove j) := by
  have hfil : ∀ (k : ℕ) (G : Fin k → M) (i : Fin k),
      ∏ j ∈ Ioi i, G j = ∏ j, if i < j then G j else 1 := by
    intro k G i
    rw [← prod_filter]
    congr 1
    ext j
    simp
  simp only [hfil]
  rw [Fin.prod_univ_succAbove _ p]
  simp only [Fin.prod_univ_succAbove (fun j => if _ < j then g _ j else 1) p, lt_irrefl,
    if_false, one_mul, (Fin.strictMono_succAbove p).lt_iff_lt]
  rw [prod_mul_distrib, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rcases lt_or_gt_of_ne (Fin.succAbove_ne p i) with h | h
  · rw [if_neg h.le.not_gt, if_pos h, one_mul, hg]
  · rw [if_pos h, if_neg h.le.not_gt, mul_one]

/-- The product at a decreasing vector with one entry taken out. -/
theorem typeBSineProduct_succAbove {m r : ℕ} {L : Fin (r + 1) → ℤ}
    (hanti : ∀ i j, i < j → L j < L i) (p : Fin (r + 1)) :
    typeBSineProduct m L =
      (halfSin m (L p) * ∏ i, halfSin m |L p - L (p.succAbove i)| *
          halfSin m (L p + L (p.succAbove i))) *
        typeBSineProduct m (fun i => L (p.succAbove i)) := by
  let g : Fin (r + 1) → Fin (r + 1) → ℝ :=
    fun i j => halfSin m |L i - L j| * halfSin m (L i + L j)
  have hg : ∀ i j, g i j = g j i := fun i j => by simp only [g, abs_sub_comm, add_comm]
  have h₁ : ∀ i j, i < j → g i j = halfSin m (L i - L j) * halfSin m (L i + L j) := by
    intro i j hij
    simp only [g, abs_of_pos (sub_pos.mpr (hanti i j hij))]
  have h₂ : ∏ i, ∏ j ∈ Ioi i, halfSin m (L i - L j) * halfSin m (L i + L j) =
      ∏ i, ∏ j ∈ Ioi i, g i j :=
    prod_congr rfl fun i _ => prod_congr rfl fun j hj => (h₁ i j (Finset.mem_Ioi.mp hj)).symm
  have h₃ : ∏ i, ∏ j ∈ Ioi i, g (p.succAbove i) (p.succAbove j) =
      ∏ i, ∏ j ∈ Ioi i, halfSin m (L (p.succAbove i) - L (p.succAbove j)) *
        halfSin m (L (p.succAbove i) + L (p.succAbove j)) :=
    prod_congr rfl fun i _ => prod_congr rfl fun j hj =>
      h₁ _ _ (Fin.strictMono_succAbove p (Finset.mem_Ioi.mp hj))
  rw [typeBSineProduct, typeBSineProduct, h₂, prod_Ioi_succAbove p g hg, h₃,
    Fin.prod_univ_succAbove (fun i => halfSin m (L i)) p]
  ring

/-! ### The sines at `π n / (2r + 1)` -/

/-- The number `sin (π n / (2r + 1))`. -/
private noncomputable def f (r n : ℕ) : ℝ :=
  halfSin (2 * r + 1) (2 * n)

/-- The product `∏ sin (π k / (2r + 1))` over `1 ≤ k ≤ n`. -/
private noncomputable def F (r n : ℕ) : ℝ :=
  ∏ i ∈ range n, f r (i + 1)

private theorem f_reflect (r : ℕ) {a b : ℕ} (h : a + b = 2 * r + 1) : f r a = f r b := by
  rw [f, f, ← halfSin_two_mul_sub (m := 2 * r + 1) (by omega) (2 * (b : ℤ))]
  congr 1
  omega

private theorem F_pos (r : ℕ) {n : ℕ} (h : n ≤ 2 * r) : 0 < F r n :=
  prod_pos fun i hi => halfSin_pos (by omega) (by have := mem_range.mp hi; omega)

private theorem F_two_mul_eq (r : ℕ) {l : ℕ} (h : l ≤ r) :
    F r (2 * r) = F r (r + l) * F r (r - l) := by
  rw [F, F, F, show 2 * r = r + l + (r - l) by omega, prod_range_add]
  congr 1
  rw [← prod_range_reflect (fun i => f r (i + 1)) (r - l)]
  exact prod_congr rfl fun i hi => f_reflect r (by have := mem_range.mp hi; omega)

private theorem prod_f_odd (r : ℕ) :
    ∏ k ∈ range r, f r (2 * k + 1) = √(2 * r + 1) / 2 ^ r := by
  rw [eq_div_iff (by positivity), ← GaussBinomial.prod_two_sin_odd r, prod_mul_distrib,
    prod_const, card_range, mul_comm]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [f, halfSin]
  congr 1
  push_cast
  field_simp

private theorem F_self (r : ℕ) : F r r = √(2 * r + 1) / 2 ^ r := by
  rw [← prod_f_odd]
  set G := ∏ k ∈ range r, f r (2 * k + 1)
  have h₁ : F r (2 * r) = G * G := by
    rw [F, GaussBinomial.prod_range_two_mul (fun i => f r (i + 1)) r, prod_mul_distrib]
    congr 1
    rw [← prod_range_reflect (fun i => f r (2 * i + 1 + 1)) r]
    exact prod_congr rfl fun i hi => f_reflect r (by have := mem_range.mp hi; omega)
  have h₂ : F r (2 * r) = F r r * F r r := by simpa using F_two_mul_eq r (Nat.zero_le r)
  have hG : 0 < G := prod_pos fun k hk => halfSin_pos (by omega)
    (by have := mem_range.mp hk; omega)
  nlinarith [F_pos r (show r ≤ 2 * r by omega)]

private theorem prod_halfSin_even (r : ℕ) :
    ∏ k ∈ range r, halfSin (2 * r + 1) (2 * ((r : ℤ) - k)) = √(2 * r + 1) / 2 ^ r := by
  rw [← F_self, F, ← prod_range_reflect (fun i => f r (i + 1)) r]
  exact prod_congr rfl fun i hi => by
    rw [f]; congr 1; have := mem_range.mp hi; omega

private theorem prod_halfSin_odd (r : ℕ) :
    ∏ k ∈ range r, halfSin (2 * r + 1) (2 * (k : ℤ) + 1) = 1 / 2 ^ r := by
  have h := prod_f_odd r
  have hf : ∀ k, f r (2 * k + 1) =
      2 * halfSin (2 * r + 1) (2 * (k : ℤ) + 1) *
        halfSin (2 * r + 1) (2 * ((r : ℤ) - k)) := by
    intro k
    rw [f, show 2 * (((2 * k + 1 : ℕ)) : ℤ) = 2 * (2 * (k : ℤ) + 1) by push_cast; ring,
      halfSin_two_mul (by omega)]
    congr 2
    push_cast
    ring
  simp only [hf, prod_mul_distrib, prod_halfSin_even, prod_const, card_range] at h
  have hs : √(2 * (r : ℝ) + 1) / 2 ^ r ≠ 0 := by positivity
  have := mul_right_cancel₀ hs (h.trans (one_mul _).symm)
  rw [eq_div_iff (by positivity), mul_comm]
  exact this

private theorem prod_deleted (r l : ℕ) (hl : l ≤ r) :
    (∏ k ∈ range (r + 1), if k = l then 1 else
        halfSin (2 * r + 1) |2 * (l : ℤ) + 1 - (2 * k + 1)| *
          halfSin (2 * r + 1) (2 * (l : ℤ) + 1 + (2 * k + 1))) *
      halfSin (2 * r + 1) (2 * (l : ℤ) + 1) =
      if l = r then F r (2 * r) else F r (2 * r) / 2 := by
  have hd : ∀ k, k ≠ l → halfSin (2 * r + 1) |2 * (l : ℤ) + 1 - (2 * k + 1)| *
      halfSin (2 * r + 1) (2 * (l : ℤ) + 1 + (2 * k + 1)) =
      f r (if k < l then l - k else k - l) * f r (k + l + 1) := by
    intro k hk
    rw [f, f]
    congr 2
    · rcases lt_or_gt_of_ne hk with h | h
      · rw [if_pos h, abs_of_pos (by omega)]; omega
      · rw [if_neg (by omega), abs_of_neg (by omega)]; omega
    · push_cast; ring
  rcases eq_or_lt_of_le hl with rfl | hlt
  · rw [if_pos rfl, prod_range_succ, if_pos rfl, mul_one]
    have h1 : halfSin (2 * l + 1) (2 * (l : ℤ) + 1) = 1 := by
      rw [halfSin, ← sin_pi_div_two]
      congr 1
      push_cast
      field_simp
    rw [h1, mul_one, F, show 2 * l = l + l by ring, prod_range_add,
      ← prod_range_reflect (fun i => f l (i + 1)) l, ← prod_mul_distrib,
      show l + l = 2 * l by ring]
    refine prod_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [if_neg (by omega), hd k (by omega), if_pos hk']
    congr 2 <;> omega
  · rw [if_neg (by omega)]
    set P := ∏ k ∈ range (r + 1), if k = l then 1 else
      halfSin (2 * r + 1) |2 * (l : ℤ) + 1 - (2 * k + 1)| *
        halfSin (2 * r + 1) (2 * (l : ℤ) + 1 + (2 * k + 1))
    have hP : P * f r (2 * l + 1) = F r l * F r (r - l) *
        ∏ k ∈ range (r + 1), f r (k + l + 1) := by
      have h1 : ∀ k ∈ range (r + 1),
          (if k = l then 1 else halfSin (2 * r + 1) |2 * (l : ℤ) + 1 - (2 * k + 1)| *
            halfSin (2 * r + 1) (2 * (l : ℤ) + 1 + (2 * k + 1))) *
            (if k = l then f r (k + l + 1) else 1) =
          (if k = l then 1 else f r (if k < l then l - k else k - l)) * f r (k + l + 1) := by
        intro k _
        by_cases h : k = l
        · simp [h]
        · simp only [if_neg h, mul_one, hd k h]
      have h2 : ∏ k ∈ range (r + 1), (if k = l then f r (k + l + 1) else 1) =
          f r (2 * l + 1) := by
        rw [prod_ite_eq' _ l, if_pos (mem_range.mpr (by omega))]
        congr 1; omega
      rw [← h2, ← prod_mul_distrib, prod_congr rfl h1, prod_mul_distrib]
      congr 1
      rw [show r + 1 = l + (1 + (r - l)) by omega, prod_range_add, prod_range_add]
      simp only [prod_range_one, add_zero, if_pos, one_mul, F]
      congr 1
      · rw [← prod_range_reflect (fun i => f r (i + 1)) l]
        refine prod_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [if_neg (by omega), if_pos hk']
        congr 1; omega
      · refine prod_congr rfl fun k _ => ?_
        rw [if_neg (by omega), if_neg (by omega)]
        congr 1; omega
    have hshift : F r l * ∏ k ∈ range (r + 1), f r (k + l + 1) =
        F r (r + l) * f r (r + l + 1) := by
      rw [F, F, ← prod_range_succ (fun i => f r (i + 1)), show r + l + 1 = l + (r + 1) by ring,
        prod_range_add (fun i => f r (i + 1)) l (r + 1)]
      congr 1
      exact prod_congr rfl fun k _ => by congr 1; ring
    have hc : f r (r + l + 1) = halfSin (2 * r + 1) (2 * ((r : ℤ) - l)) := by
      rw [f_reflect r (show r + l + 1 + (r - l) = 2 * r + 1 by omega), f]
      congr 1; omega
    have hdbl : f r (2 * l + 1) = 2 * halfSin (2 * r + 1) (2 * (l : ℤ) + 1) *
        halfSin (2 * r + 1) (2 * ((r : ℤ) - l)) := by
      rw [f, show 2 * (((2 * l + 1 : ℕ)) : ℤ) = 2 * (2 * (l : ℤ) + 1) by push_cast; ring,
        halfSin_two_mul (by omega)]
      congr 2
      push_cast; ring
    have hne : 0 < halfSin (2 * r + 1) (2 * ((r : ℤ) - l)) :=
      halfSin_pos (by omega) (by omega)
    rw [F_two_mul_eq r hl, eq_div_iff two_ne_zero]
    apply mul_right_cancel₀ hne.ne'
    rw [hdbl] at hP
    rw [hc] at hshift
    linear_combination hP + F r (r - l) * hshift

/-! ### The values -/

/-- The product of sines at `ρ = (2r - 1, …, 3, 1)` is positive. -/
theorem typeBSineProduct_rho_pos (r : ℕ) :
    0 < typeBSineProduct (2 * r + 1) fun i : Fin r => 2 * ((r : ℤ) - i) - 1 :=
  typeBSineProduct_pos (fun i j h => by have := Fin.lt_def.mp h; omega)
    (fun i => by have := i.2; omega) (fun i => by omega) (fun i j _ => by omega)

/-- The weight `2ω₁` has the product of `ρ`. -/
theorem typeBSineProduct_rho_add_four (r : ℕ) :
    typeBSineProduct (2 * r + 1)
        (fun i : Fin r => 2 * ((r : ℤ) - i) - 1 + if (i : ℕ) = 0 then 4 else 0) =
      typeBSineProduct (2 * r + 1) fun i : Fin r => 2 * ((r : ℤ) - i) - 1 := by
  cases r with
  | zero => simp [typeBSineProduct]
  | succ r =>
    refine typeBSineProduct_update_zero (by omega) ?_ fun i => ?_
    · simp; ring
    · simp

/-- The weight `ω₁ + ω_r` has the product of `ω_r`. -/
theorem typeBSineProduct_even_add_two (r : ℕ) :
    typeBSineProduct (2 * r + 1)
        (fun i : Fin r => 2 * ((r : ℤ) - i) + if (i : ℕ) = 0 then 2 else 0) =
      typeBSineProduct (2 * r + 1) fun i : Fin r => 2 * ((r : ℤ) - i) := by
  cases r with
  | zero => simp [typeBSineProduct]
  | succ r =>
    refine typeBSineProduct_update_zero (by omega) ?_ fun i => ?_
    · simp; ring
    · simp

/-- The weight `ω_r` has `√m` times the product of `ρ`. -/
theorem typeBSineProduct_even (r : ℕ) :
    typeBSineProduct (2 * r + 1) (fun i : Fin r => 2 * ((r : ℤ) - i)) =
      √(2 * r + 1) * typeBSineProduct (2 * r + 1) fun i : Fin r => 2 * ((r : ℤ) - i) - 1 := by
  have hpairs : ∏ i : Fin r, ∏ j ∈ Ioi i,
        halfSin (2 * r + 1) (2 * ((r : ℤ) - i) - 2 * ((r : ℤ) - j)) *
          halfSin (2 * r + 1) (2 * ((r : ℤ) - i) + 2 * ((r : ℤ) - j)) =
      ∏ i : Fin r, ∏ j ∈ Ioi i,
        halfSin (2 * r + 1) (2 * ((r : ℤ) - i) - 1 - (2 * ((r : ℤ) - j) - 1)) *
          halfSin (2 * r + 1) (2 * ((r : ℤ) - i) - 1 + (2 * ((r : ℤ) - j) - 1)) := by
    rw [prod_sigma', prod_sigma']
    refine prod_bij' (fun p _ => ⟨p.2.rev, p.1.rev⟩) (fun p _ => ⟨p.2.rev, p.1.rev⟩)
      (fun p hp => ?_) (fun p hp => ?_) (fun p _ => by simp) (fun p _ => by simp)
      fun p hp => ?_
    · simpa using hp
    · simpa using hp
    · simp only [Fin.val_rev]
      rw [← halfSin_two_mul_sub (m := 2 * r + 1) (by omega)
        (2 * ((r : ℤ) - p.1) + 2 * ((r : ℤ) - p.2))]
      have := p.1.2
      have := p.2.2
      congr 2 <;> omega
  have h₁ : ∏ i : Fin r, halfSin (2 * r + 1) (2 * ((r : ℤ) - i)) =
      √(2 * r + 1) / 2 ^ r := by
    rw [Fin.prod_univ_eq_prod_range (fun k => halfSin (2 * r + 1) (2 * ((r : ℤ) - k))),
      prod_halfSin_even]
  have h₂ : ∏ i : Fin r, halfSin (2 * r + 1) (2 * ((r : ℤ) - i) - 1) = 1 / 2 ^ r := by
    rw [Fin.prod_univ_eq_prod_range (fun k => halfSin (2 * r + 1) (2 * ((r : ℤ) - k) - 1)),
      ← prod_halfSin_odd r,
      ← prod_range_reflect (fun k => halfSin (2 * r + 1) (2 * (k : ℤ) + 1))]
    exact prod_congr rfl fun k hk => by congr 1; have := mem_range.mp hk; omega
  simp only [typeBSineProduct, h₁, h₂, hpairs]
  ring

/-- The weights `ω_j`, `1 ≤ j < r`, and `2ω_r` (`j = r`) have twice the product of `ρ`. -/
theorem typeBSineProduct_rho_add_two (r j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ r) :
    typeBSineProduct (2 * r + 1)
        (fun i : Fin r => 2 * ((r : ℤ) - i) - 1 + if (i : ℕ) < j then 2 else 0) =
      2 * typeBSineProduct (2 * r + 1) fun i : Fin r => 2 * ((r : ℤ) - i) - 1 := by
  set L : Fin (r + 1) → ℤ := fun i => 2 * ((r : ℤ) - i) + 1 with hL
  have hanti : ∀ i k, i < k → L k < L i := fun i k h => by
    have := Fin.lt_def.mp h
    simp only [hL]; omega
  have key : ∀ p : Fin (r + 1), typeBSineProduct (2 * r + 1) L =
      (if (p : ℕ) = 0 then F r (2 * r) else F r (2 * r) / 2) *
        typeBSineProduct (2 * r + 1)
          (fun i : Fin r => 2 * ((r : ℤ) - i) - 1 + if (i : ℕ) < p then 2 else 0) := by
    intro p
    have hp := p.2
    rw [typeBSineProduct_succAbove hanti p]
    congr 1
    · rw [show (if (p : ℕ) = 0 then F r (2 * r) else F r (2 * r) / 2) =
          if r - (p : ℕ) = r then F r (2 * r) else F r (2 * r) / 2 by
            congr 1; exact propext (by omega),
        ← prod_deleted r (r - p) (by omega), mul_comm]
      congr 1
      · rw [← prod_range_reflect, ← Fin.prod_univ_eq_prod_range, Fin.prod_univ_succAbove _ p,
          if_pos (by omega), one_mul]
        refine prod_congr rfl fun i _ => ?_
        have hne : (p.succAbove i : ℕ) ≠ p := fun h => Fin.succAbove_ne p i (Fin.ext h)
        have := (p.succAbove i).2
        rw [if_neg (by omega)]
        simp only [hL]
        congr 3 <;> omega
      · simp only [hL]; congr 1; omega
    · congr 1
      funext i
      simp only [hL]
      by_cases h : (i : ℕ) < p
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos h, Fin.val_castSucc]; ring
      · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h), if_neg h,
          Fin.val_succ]
        push_cast; ring
  have h₀ := key 0
  have h₁ := key ⟨j, by omega⟩
  rw [Fin.val_zero, if_pos rfl] at h₀
  simp only [Nat.not_lt_zero, if_false, add_zero] at h₀
  rw [if_neg (by omega : ¬ j = 0), h₀] at h₁
  apply mul_left_cancel₀ (F_pos r le_rfl).ne'
  linear_combination (-2 : ℝ) * h₁

end Metaplectic
