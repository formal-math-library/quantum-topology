import Canon.Lemmas.LowRank.HardCoreThree
import Canon.Lemmas.LowRank.HardCoreFourDouble

/-!
# Rank four: the fusion rule from the `S`-matrix of a Galois cycle of length three

Let `N`, `S`, `d`, `θ` be congruence data on four self-dual labels `one`, `x`, `y`, `z`.  When a
field automorphism has a Galois permutation that carries `one` to `x`, `x` to `y` and `y` to
`one`, the Galois symmetry gives signs `a`, `b` with

`S x x = a d y`, `S x y = b`, `S y y = a b d x`, `S x z = a b d z`, `S y z = a d z`.

This file shows that such an `S`-matrix with `S z z = 0` has the fusion rule of the integer spins
of `SU(2)` at level `7`
(`ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_three_of_three_cycle_of_S_eq_zero`).

The proof uses integers only.  The function `(1, a b, a, 0)` on the labels is the character
`S z · / d z` of the fusion rule, which gives six linear relations between the multiplicities;
they have no solution in natural numbers when `b = 1`.  When `b = -1` the cases `a = -1` and
`a = 1` differ by the exchange of `x` and `y`, and for `a = -1` the relations read
`N x x x = N x x y`, `N x y y = N x x y + 1`, `N x x z = N x y z`, `N y y y = N x y y`,
`N y y z = N x y z`, `N y z z = N x z z + 1`.  The determinants of the fusion matrices of `x` and
`y` are the products of the values of the four characters (`det_fusionMatrix`), both equal to
`1`; hence `N x z z = N x x y =: q` and `(N x y z) ^ 2 = q ^ 2 + q + 1`, so `q = 0` and
`N x y z = 1`.  The associativity of `x y z z` then gives `N z z z = 1`, and the rule is that of
the spins `3`, `2`, `1` for `x`, `y`, `z`.
-/

namespace ModularData

open Finset Matrix

/-- The determinant of a matrix on `Fin 4` whose first column vanishes outside the second
row. -/
private theorem det_fin_four_of_column {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)
    (h0 : A 0 0 = 0) (h2 : A 2 0 = 0) (h3 : A 3 0 = 0) :
    A.det = -(A 1 0 * (A 0 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
      - A 0 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
      + A 0 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))) := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  simp [Fin.succAbove, h0, h2, h3]
  ring

/-- The only natural numbers with `t ^ 2 = q ^ 2 + q + 1` are `q = 0` and `t = 1`. -/
private theorem eq_zero_and_eq_one_of_mul_self_eq {q t : ℕ} (h : t * t = (q + 1) * q + 1) :
    q = 0 ∧ t = 1 := by
  have hq : q = 0 := by
    by_contra hq0
    have hq : 0 < q := Nat.pos_of_ne_zero hq0
    have h1 : q < t := by nlinarith
    have h2 : t < q + 1 := by nlinarith
    omega
  subst hq
  refine ⟨rfl, ?_⟩
  have h1 : t ≤ 1 := by nlinarith
  interval_cases t <;> simp_all

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The determinant of a matrix on four labels whose column of the label `o` vanishes outside
the row of the label `x`. -/
private theorem det_of_card_eq_four (hcard : Fintype.card I = 4) {o x y z : I} (hx : x ≠ o)
    (hy : y ≠ o) (hz : z ≠ o) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (M : Matrix I I ℂ)
    (h0 : M o o = 0) (h2 : M y o = 0) (h3 : M z o = 0) :
    M.det = -(M x o * (M o x * (M y y * M z z - M y z * M z y)
      - M o y * (M y x * M z z - M y z * M z x)
      + M o z * (M y x * M z y - M y y * M z x))) := by
  have hinj : Function.Injective ![o, x, y, z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hsurj : Function.Surjective ![o, x, y, z] := by
    intro w
    rcases eq_or_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz w with
      rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective ![o, x, y, z] ⟨hinj, hsurj⟩) M,
    det_fin_four_of_column _ h0 h2 h3]
  rfl

/-- A product over a type with four elements, listed. -/
private theorem prod_eq_of_card_eq_four (hcard : Fintype.card I = 4) {o x y z : I} (hx : x ≠ o)
    (hy : y ≠ o) (hz : z ≠ o) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (f : I → ℂ) :
    ∏ v, f v = f o * f x * f y * f z := by
  have huniv : (Finset.univ : Finset I) = {o, x, y, z} := by
    ext w
    simpa using eq_or_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz w
  rw [huniv, Finset.prod_insert, Finset.prod_insert, Finset.prod_pair hyz]
  · simp only [mul_assoc]
  · simp [hxy, hxz]
  · simp [hx.symm, hy.symm, hz.symm]

namespace IsCongruenceData

variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I ℂ} {d θ : I → ℂ}
  {D γ : ℂ}

/-- The case `b = 1` of the `S`-matrix of a cycle of length three does not occur. -/
private theorem false_of_S_eq_one (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 4) (hsd : ∀ v, dual v = v) {x y z : I} (hx : x ≠ one)
    (hy : y ≠ one) (hz : z ≠ one) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {a : ℂ}
    (ha : a = 1 ∨ a = -1) (hxz' : S x z = a * d z) (hyz' : S y z = a * d z)
    (hzz : S z z = 0) : False := by
  have hsum : ∀ f : I → ℂ, ∑ v, f v = f one + f x + f y + f z :=
    sum_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz
  have hdz := h.pre.hd z
  have n1 : ∀ u v, N u v one = if u = v then 1 else 0 := fun u v => by
    rw [h.N_right_one, hsd]
  have c1 : S z one / d z = 1 := by rw [h.pre.hone, div_self hdz]
  have cx : S z x / d z = a := by rw [h.pre.hsymm z x, hxz', mul_div_assoc, div_self hdz, mul_one]
  have cy : S z y / d z = a := by rw [h.pre.hsymm z y, hyz', mul_div_assoc, div_self hdz, mul_one]
  have cz : S z z / d z = 0 := by rw [hzz, zero_div]
  have e1 := h.div_dim_mul_div_dim z x x
  have e2 := h.div_dim_mul_div_dim z x y
  have e3 := h.div_dim_mul_div_dim z y y
  rw [hsum, c1, cx, cy, cz, n1, if_pos rfl] at e1
  rw [hsum, c1, cx, cy, cz, n1, if_neg hxy] at e2
  rw [hsum, c1, cx, cy, cz, n1, if_pos rfl] at e3
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at haa
  have f1 : ((N x x x + N x x y : ℕ) : ℂ) = 0 := by
    have : ((N x x x + N x x y : ℕ) : ℂ) * a = 0 := by push_cast; linear_combination haa - e1
    exact (mul_eq_zero.mp this).resolve_right ha0
  have f3 : ((N y y x + N y y y : ℕ) : ℂ) = 0 := by
    have : ((N y y x + N y y y : ℕ) : ℂ) * a = 0 := by push_cast; linear_combination haa - e3
    exact (mul_eq_zero.mp this).resolve_right ha0
  have g1 : N x x x + N x x y = 0 := by exact_mod_cast f1
  have g3 : N y y x + N y y y = 0 := by exact_mod_cast f3
  have hc13 : ∀ u v w, N u v w = N w v u := fun u v w => by rw [h.pre.hfrob u v w, hsd]
  have k1 : N x y x = 0 := by
    rw [h.pre.hcomm x y x, hc13 y x x, h.pre.hcomm x x y]
    omega
  have k2 : N x y y = 0 := by
    rw [hc13 x y y]
    omega
  rw [k1, k2] at e2
  have : (1 : ℂ) = 0 := by linear_combination e2 - haa
  exact one_ne_zero this

/-- The fusion rule from the `S`-matrix of a cycle of length three with both signs `-1`. -/
private theorem fusionRuleEquiv_of_S_eq_neg (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 4) (hsd : ∀ v, dual v = v) {x y z : I} (hx : x ≠ one)
    (hy : y ≠ one) (hz : z ≠ one) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxx : S x x = -d y) (hxy' : S x y = -1) (hyy : S y y = d x) (hxz' : S x z = d z)
    (hyz' : S y z = -d z) (hzz : S z z = 0) : FusionRuleEquiv N (psu2Rule 3) := by
  have hsum : ∀ f : I → ℂ, ∑ v, f v = f one + f x + f y + f z :=
    sum_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz
  have hsumN : ∀ f : I → ℕ, ∑ v, f v = f one + f x + f y + f z :=
    sum_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz
  have hmem := eq_or_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz
  have hdx := h.pre.hd x
  have hdy := h.pre.hd y
  have hdz := h.pre.hd z
  have hc12 : ∀ u v w, N u v w = N v u w := h.pre.hcomm
  have hc13 : ∀ u v w, N u v w = N w v u := fun u v w => by rw [h.pre.hfrob u v w, hsd]
  have hc23 : ∀ u v w, N u v w = N u w v := fun u v w => by
    rw [hc12 u v w, hc13 v u w, hc12 w u v]
  have n1 : ∀ u v, N u v one = if u = v then 1 else 0 := fun u v => by
    rw [h.N_right_one, hsd]
  -- the entries of the fusion rule, sorted
  have s1 : N x y x = N x x y := hc23 x y x
  have s2 : N y x x = N x x y := (hc12 y x x).trans s1
  have s3 : N x z x = N x x z := hc23 x z x
  have s4 : N z x x = N x x z := (hc12 z x x).trans s3
  have s5 : N y x y = N x y y := hc12 y x y
  have s6 : N y y x = N x y y := (hc23 y y x).trans s5
  have s7 : N x z y = N x y z := hc23 x z y
  have s8 : N y x z = N x y z := hc12 y x z
  have s9 : N y z x = N x y z := (hc23 y z x).trans s8
  have s10 : N z x y = N x y z := (hc12 z x y).trans s7
  have s11 : N z y x = N x y z := (hc12 z y x).trans s9
  have s12 : N z x z = N x z z := hc12 z x z
  have s13 : N z z x = N x z z := (hc23 z z x).trans s12
  have s14 : N y z y = N y y z := hc23 y z y
  have s15 : N z y y = N y y z := (hc12 z y y).trans s14
  have s16 : N z y z = N y z z := hc12 z y z
  have s17 : N z z y = N y z z := (hc23 z z y).trans s16
  -- the character of `z`
  have c1 : S z one / d z = 1 := by rw [h.pre.hone, div_self hdz]
  have cx : S z x / d z = 1 := by rw [h.pre.hsymm z x, hxz', div_self hdz]
  have cy : S z y / d z = -1 := by rw [h.pre.hsymm z y, hyz', neg_div, div_self hdz]
  have cz : S z z / d z = 0 := by rw [hzz, zero_div]
  have e1 := h.div_dim_mul_div_dim z x x
  have e2 := h.div_dim_mul_div_dim z x y
  have e3 := h.div_dim_mul_div_dim z x z
  have e4 := h.div_dim_mul_div_dim z y y
  have e5 := h.div_dim_mul_div_dim z y z
  have e6 := h.div_dim_mul_div_dim z z z
  rw [hsum, c1, cx, cy, cz, n1, if_pos rfl] at e1
  rw [hsum, c1, cx, cy, cz, n1, if_neg hxy, s1] at e2
  rw [hsum, c1, cx, cy, cz, n1, if_neg hxz, s3, s7] at e3
  rw [hsum, c1, cx, cy, cz, n1, if_pos rfl, s6] at e4
  rw [hsum, c1, cx, cy, cz, n1, if_neg hyz, s9, s14] at e5
  rw [hsum, c1, cx, cy, cz, n1, if_pos rfl, s13, s17] at e6
  have g1 : N x x x = N x x y := by
    have : (N x x x : ℂ) = N x x y := by linear_combination -e1
    exact_mod_cast this
  have g2 : N x y y = N x x y + 1 := by
    have : (N x y y : ℂ) = (N x x y + 1 : ℕ) := by push_cast; linear_combination e2
    exact_mod_cast this
  have g3 : N x x z = N x y z := by
    have : (N x x z : ℂ) = N x y z := by linear_combination -e3
    exact_mod_cast this
  have g4 : N y y y = N x y y := by
    have : (N y y y : ℂ) = N x y y := by linear_combination e4
    exact_mod_cast this
  have g5 : N y y z = N x y z := by
    have : (N y y z : ℂ) = N x y z := by linear_combination e5
    exact_mod_cast this
  have g6 : N y z z = N x z z + 1 := by
    have : (N y z z : ℂ) = (N x z z + 1 : ℕ) := by push_cast; linear_combination e6
    exact_mod_cast this
  -- the determinants of the fusion matrices of `x` and `y`
  have hdetx : (Matrix.of fun w v => (N x v w : ℂ)).det = 1 := by
    rw [h.det_fusionMatrix x, prod_eq_of_card_eq_four hcard hx hy hz hxy hxz hyz,
      h.pre.hsymm one x, h.pre.hone, h.pre.hd1, hxx, h.pre.hsymm y x, hxy', cx]
    field_simp
  have hdety : (Matrix.of fun w v => (N y v w : ℂ)).det = 1 := by
    rw [h.det_fusionMatrix y, prod_eq_of_card_eq_four hcard hy hx hz hxy.symm hyz hxz,
      h.pre.hsymm one y, h.pre.hone, h.pre.hd1, hxy', hyy, cy]
    field_simp
  rw [det_of_card_eq_four hcard hx hy hz hxy hxz hyz _
    (by simp [h.N_one_right, hx]) (by simp [h.N_one_right, hxy])
    (by simp [h.N_one_right, hxz])] at hdetx
  rw [det_of_card_eq_four hcard hy hx hz hxy.symm hyz hxz _
    (by simp [h.N_one_right, hy]) (by simp [h.N_one_right, hxy.symm])
    (by simp [h.N_one_right, hyz])] at hdety
  simp only [Matrix.of_apply, h.N_one_right, n1, if_pos, if_neg hxy, if_neg hxz, s7] at hdetx
  simp only [Matrix.of_apply, h.N_one_right, n1, if_pos, if_neg hxy.symm, if_neg hyz, s2, s8,
    s9] at hdety
  have d1 : N x y z * N x y z = N x y y * N x z z + 1 := by
    have : ((N x y z * N x y z : ℕ) : ℂ) = (N x y y * N x z z + 1 : ℕ) := by
      push_cast
      linear_combination hdetx
    exact_mod_cast this
  have d2 : N x y z * N x y z = N x x y * N y z z + 1 := by
    have : ((N x y z * N x y z : ℕ) : ℂ) = (N x x y * N y z z + 1 : ℕ) := by
      push_cast
      linear_combination hdety
    exact_mod_cast this
  -- the arithmetic
  have hu : N x z z = N x x y := by
    have e : N x y y * N x z z = N x x y * N y z z := by omega
    rw [g2, g6, add_mul, mul_add, one_mul, mul_one] at e
    omega
  rw [g2, hu] at d1
  obtain ⟨hq, ht⟩ := eq_zero_and_eq_one_of_mul_self_eq d1
  -- the associativity of `x y z z`
  have hassoc := h.pre.hassoc x y z z
  rw [hsumN, hsumN, n1, if_neg hxy, n1, if_neg hyz, s1, s9, s14, g5, g3, g2, g6, hu, hq,
    ht] at hassoc
  have hk : N z z z = 1 := by omega
  -- the table
  let f : I → Fin 4 := fun w => if w = one then 0 else if w = z then 1 else if w = y then 2 else 3
  have f1 : f one = 0 := if_pos rfl
  have fz : f z = 1 := by simp [f, hz]
  have fy : f y = 2 := by simp [f, hy, hyz]
  have fx : f x = 3 := by simp [f, hx, hxz, hxy]
  have hinj : Function.Injective f := by
    intro u v huv
    rcases hmem u with rfl | rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp only [f1, fx, fy, fz] at huv; exact absurd huv (by decide))
  have hsurj : Function.Surjective f := by
    intro i
    fin_cases i
    exacts [⟨one, f1⟩, ⟨z, fz⟩, ⟨y, fy⟩, ⟨x, fx⟩]
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun u v w => ?_⟩
  change N u v w = psu2Rule 3 (f u) (f v) (f w)
  have t1 : N x x x = 0 := g1.trans hq
  have t2 : N x x z = 1 := g3.trans ht
  have t3 : N x y y = 1 := by rw [g2, hq]
  have t4 : N x z z = 0 := hu.trans hq
  have t5 : N y y y = 1 := g4.trans t3
  have t6 : N y y z = 1 := g5.trans ht
  have t7 : N y z z = 1 := by rw [g6, t4]
  rcases hmem u with rfl | rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl | rfl <;>
    rcases hmem w with rfl | rfl | rfl | rfl <;>
    simp only [f1, fx, fy, fz, h.N_one_left, h.N_one_right, n1, s1, s2, s3, s4, s5, s6, s7, s8,
      s9, s10, s11, s12, s13, s14, s15, s16, s17, t1, hq, t2, t3, ht, t4, t5, t6, t7, hk, hx,
      hy, hz, hxy, hxz, hyz, hx.symm, hy.symm, hz.symm, hxy.symm, hxz.symm, hyz.symm, if_true,
      if_false] <;>
    decide

/-- Congruence data on four self-dual labels `one`, `x`, `y`, `z` whose `S`-matrix has the
shape given by a Galois permutation `one ↦ x ↦ y ↦ one`, with signs `a` and `b`, and the entry
`S z z = 0`, have the fusion rule of the integer spins of `SU(2)` at level `7`. -/
theorem fusionRuleEquiv_psu2Rule_three_of_three_cycle_of_S_eq_zero
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 4)
    (hsd : ∀ v, dual v = v) {x y z : I} (hx : x ≠ one) (hy : y ≠ one) (hz : z ≠ one)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {a b : ℂ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hxx : S x x = a * d y) (hxy' : S x y = b)
    (hyy : S y y = a * b * d x) (hxz' : S x z = a * b * d z) (hyz' : S y z = a * d z)
    (hzz : S z z = 0) : FusionRuleEquiv N (psu2Rule 3) := by
  rcases hb with rfl | rfl
  · exact (h.false_of_S_eq_one hcard hsd hx hy hz hxy hxz hyz ha (by rw [hxz', mul_one]) hyz'
      hzz).elim
  · rcases ha with rfl | rfl
    · exact h.fusionRuleEquiv_of_S_eq_neg hcard hsd hy hx hz hxy.symm hyz hxz
        (by rw [hyy]; ring) (by rw [h.pre.hsymm y x, hxy']) (by rw [hxx, one_mul])
        (by rw [hyz', one_mul]) (by rw [hxz']; ring) hzz
    · exact h.fusionRuleEquiv_of_S_eq_neg hcard hsd hx hy hz hxy hxz hyz (by rw [hxx]; ring)
        hxy' (by rw [hyy]; ring) (by rw [hxz']; ring) (by rw [hyz']; ring) hzz

end IsCongruenceData

end ModularData
