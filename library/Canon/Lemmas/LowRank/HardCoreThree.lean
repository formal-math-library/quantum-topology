import Canon.Lemmas.LowRank.Fusion
import Canon.Lemmas.LowRank.HardCoreIntegral
import Canon.Lemmas.ModularData.Normalized

/-!
# Modular data of rank three without invertible labels

Congruence data on three labels in which the unit is the only invertible label have the fusion
rule of the integer spins of `SU(2)` at level `5`
(`ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_two`).

The proof is elementary.  Let `x`, `y` be the labels other than the unit.

* If `x` and `y` are dual to each other, then `x x = a x + b y`, `x y = 1 + b x + b y` and the
  associativity of `x x y` forces `b = 0`, so `x` is invertible (`false_of_dual_eq`).
* Otherwise the labels are self-dual, with `x x = 1 + a x + b y`, `x y = b x + c y` and
  `y y = 1 + c x + e y`.  The determinant of a fusion matrix is the product of the values of
  the characters (`det_fusionMatrix`), so that `-b = d x * (S x x / d x) * (S y x / d y)` and
  `-c = d y * (S x y / d x) * (S y y / d y)`.
* Some field automorphism `σ` has a Galois permutation `π` that moves the unit
  (`exists_galois_one_ne_one`), say to `x`; it permutes the characters.
* If `π` is the transposition of the unit and `x`, the orthogonality of the characters and the
  balancing equation give an identity between the twists of `x`, `y` and their images under
  `σ²`, which contradicts the fact that twists have norm one (`false_of_perm_one_eq`).
* If `π` is a cycle of length three, the three characters are conjugate, so the integers `b` and
  `c` are norms of the units `d x` and `d y`, hence `b = c = 1` (`fusion_eq_one_of_perm`), and
  the associativity of `x x y` gives `a + e = 1`, which is the fusion rule of `SU(2)` at
  level `5`, up to the exchange of `x` and `y` (`fusionRuleEquiv_of_table`).
-/

namespace ModularData

open Finset Matrix

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The unit occurs in the product of `x` and `y` exactly when `y` is the dual of `x`. -/
private theorem N_right_one' (h : IsCongruenceData N dual one S d θ D γ) (x y : I) :
    N x y one = if y = dual x then 1 else 0 := by
  rw [h.pre.hcomm, h.N_right_one]

/-- The row of the unit in the `S`-matrix holds the dimensions. -/
private theorem S_one_apply (h : IsCongruenceData N dual one S d θ D γ) (y : I) :
    S one y = d y := by
  rw [h.pre.hsymm, h.pre.hone]

/-- The determinant of the fusion matrix of `y` is the product of the values at `y` of the
characters `S x y / d x`. -/
theorem det_fusionMatrix (h : IsCongruenceData N dual one S d θ D γ) (y : I) :
    (Matrix.of fun w z => (N y z w : ℂ)).det = ∏ x, S x y / d x := by
  have h1 := congrArg Matrix.det (S_mul_fusionMatrix h.pre.hS h.pre.hd y)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h1
  exact mul_right_cancel₀ h.det.ne_zero h1

section Galois

variable {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ}

/-- A Galois permutation acts on the dimensions divided by `D` with its signs. -/
private theorem galois_dim_div (h : IsCongruenceData N dual one S d θ D γ)
    (hσ : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x : I) :
    σ (d x / D) = ε x * (d (π x) / D) := by
  have h1 := hσ x one
  rwa [h.pre.hone, h.pre.hone] at h1

/-- A field automorphism permutes the characters `S x y / d x` as it permutes the rows of the
normalised `S`-matrix. -/
private theorem galois_char (h : IsCongruenceData N dual one S d θ D γ)
    (hσ : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (x y : I) :
    σ (S x y / d x) = S (π x) y / d (π x) := by
  rw [h.pre.hsymm x y, h.galois_div_dim hσ y x, h.pre.hsymm]

end Galois

/-- Two complex numbers `z`, `w` of norm one do not satisfy
`w R (1 + z) = -2 e z (1 + e R)` for `R = e + r` with `e ≥ 1` and `r > 0`. -/
private theorem false_of_norm_eq_one {e : ℕ} {r : ℝ} (he : 1 ≤ e) (hr : 0 < r) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : w * ((e : ℂ) + r) * (1 + z) = -(2 * (e : ℂ)) * (z * (1 + e * ((e : ℂ) + r)))) :
    False := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h1 : ((e : ℂ) + r) = ((e + r : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 + (e : ℂ) * ((e : ℂ) + r)) = ((1 + e * (e + r) : ℝ) : ℂ) := by push_cast; ring
  have h3 := congrArg norm h
  rw [h2, h1] at h3
  simp only [norm_mul, norm_neg, hz, hw, Complex.norm_real, Complex.norm_ofNat,
    Complex.norm_natCast, one_mul] at h3
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h3
  have h4 : ‖1 + z‖ ≤ 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, hz]; norm_num
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ e + r),
    mul_le_mul_of_nonneg_left he' (by positivity : (0 : ℝ) ≤ e * (e + r))]

/-- The numbers of a modular datum of rank three, with self-dual labels `x` and `y` neither of
which is invertible, for which some field automorphism exchanges the unit label and `x`: there
are none.  Here `a`, `b`, `c`, `e` are the multiplicities in `x x = 1 + a x + b y`,
`x y = b x + c y`, `y y = 1 + c x + e y`. -/
private theorem false_of_two_cycle {a b c e : ℕ} {dx dy sxx sxy syy θx θy : ℂ} {σ : ℂ ≃+* ℂ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (hring : 1 + a * c + b * e = b * b + c * c)
    (hax : ¬(a = 0 ∧ b = 0)) (hay : ¬(c = 0 ∧ e = 0))
    (hy1 : sxy / dy * (sxy / dy) = 1 + a * (sxy / dy) + b * (syy / dy))
    (hy3 : syy / dy * (syy / dy) = 1 + c * (sxy / dy) + e * (syy / dy))
    (hK1 : -(c : ℂ) = sxx * sxy / dy) (hK2 : -(b : ℂ) = sxy * syy / dx)
    (hO1 : 1 + dx * (sxx / dx) + dy * (sxy / dx) = 0)
    (hO2 : 1 + dx * (sxy / dy) + dy * (syy / dy) = 0)
    (hsxx : sxx = 1 ∨ sxx = -1)
    (hσx : σ dx = sxx / dx) (hσy : σ dy = sxy / dx)
    (hbal : θx * θy * sxy = b * (θx * dx) + c * (θy * dy))
    (hθx : ‖θx‖ = 1) (hθy : ‖θy‖ = 1) (hσθx : ‖σ θx‖ = 1) (hσθy : ‖σ θy‖ = 1) : False := by
  rcases hsxx with rfl | rfl
  · -- `S x x = 1`
    have h1 : dy * sxy = -2 * dx := by
      have h' := hO1
      field_simp at h'
      linear_combination h'
    have h2 : sxy = -c * dy := by
      have h' := hK1
      field_simp at h'
      linear_combination -h'
    have hE1 : (c : ℂ) * dy ^ 2 = 2 * dx := by
      rw [h2] at h1
      linear_combination -h1
    have hσ1 := congrArg σ hE1
    simp only [map_mul, map_pow, map_natCast, map_ofNat, hσx, hσy] at hσ1
    rw [h2] at hσ1
    have hE2 : (c : ℂ) ^ 3 * dy ^ 2 = 2 * dx := by
      field_simp at hσ1
      linear_combination hσ1
    have hc3 : (c : ℂ) ^ 3 = c := by
      have h' : ((c : ℂ) ^ 3 - c) * dy ^ 2 = 0 := by linear_combination hE2 - hE1
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact sub_eq_zero.mp h''
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h'') hdy
    have hc3' : c ^ 3 = c := by exact_mod_cast hc3
    have hc : c = 1 := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · exfalso
        subst h0
        simp only [Nat.cast_zero, zero_mul] at hE1
        exact hdx (by linear_combination -(1 / 2 : ℂ) * hE1)
      · have h' : c * (c * c) = c * 1 := by rw [mul_one]; nlinarith
        have h'' := Nat.eq_of_mul_eq_mul_left hpos h'
        exact Nat.eq_one_of_mul_eq_one_left h''
    subst hc
    simp only [Nat.cast_one, neg_mul, one_mul] at h2 hE1 hbal hy3
    have hp : sxy / dy = -1 := by rw [h2]; field_simp
    have hsyy : dy * syy = b * dx := by
      have h' := hK2
      rw [h2] at h'
      field_simp at h'
      linear_combination h'
    have hq : syy / dy = b / 2 := by
      rw [div_eq_div_iff hdy two_ne_zero]
      refine mul_left_cancel₀ hdy ?_
      linear_combination 2 * hsyy - (b : ℂ) * hE1
    rw [hp, hq] at hy1 hy3 hO2
    have hab : 2 * a = b * b := by
      have h' : (2 * a : ℂ) = b * b := by linear_combination 2 * hy1
      exact_mod_cast h'
    have hbe : b * b = 2 * e * b := by
      have h' : (b * b : ℂ) = 2 * e * b := by linear_combination 4 * hy3
      exact_mod_cast h'
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hax ⟨by omega, rfl⟩
    have hb : b = 2 * e := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb0) hbe
    have he : 1 ≤ e := by omega
    have hdx' : dx = 1 + e * dy := by
      rw [hb] at hO2
      push_cast at hO2
      linear_combination -hO2
    have hE3 : θy * dy * (1 + θx) = -(2 * (e : ℂ)) * (θx * dx) := by
      rw [h2, hb] at hbal
      push_cast at hbal
      linear_combination -hbal
    set r : ℝ := Real.sqrt ((e : ℝ) ^ 2 + 2) with hr
    have hr2 : r ^ 2 = (e : ℝ) ^ 2 + 2 := Real.sq_sqrt (by positivity)
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2' : (r : ℂ) ^ 2 = (e : ℂ) ^ 2 + 2 := by exact_mod_cast hr2
    have hdy' : (dy - e) ^ 2 = (r : ℂ) ^ 2 := by
      rw [hr2']
      linear_combination hE1 + 2 * hdx'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdy' with h' | h'
    · have hdy'' : dy = e + r := by linear_combination h'
      rw [hdx', hdy''] at hE3
      exact false_of_norm_eq_one he hr0 hθx hθy hE3
    · have hdy'' : dy = e - r := by linear_combination h'
      have hσy' : σ dy = e + r := by
        rw [hσy, h2, div_eq_iff hdx, hdx', hdy'']
        linear_combination (e : ℂ) * hr2'
      have hσx' : σ dx = 1 + e * (e + r) := by
        rw [hdx', map_add, map_one, map_mul, map_natCast, hσy']
      have hσ3 := congrArg σ hE3
      simp only [map_mul, map_add, map_one, map_neg, map_natCast, map_ofNat, hσy', hσx'] at hσ3
      exact false_of_norm_eq_one he hr0 hσθx hσθy hσ3
  · -- `S x x = -1`
    have h1 : sxy = 0 := by
      have h' := hO1
      field_simp at h'
      have h'' : dy * sxy = 0 := by linear_combination h'
      exact (mul_eq_zero.mp h'').resolve_left hdy
    have hc : c = 0 := by
      rw [h1] at hK1
      have h' : (c : ℂ) = 0 := by linear_combination -hK1
      exact_mod_cast h'
    subst hc
    have hring' : b * e + 1 = b * b := by
      simp only [mul_zero, add_zero] at hring
      omega
    have hb : b = 1 := Nat.dvd_one.mp
      ((Nat.dvd_add_right (dvd_mul_right b e)).mp (hring' ▸ dvd_mul_right b b))
    subst hb
    exact hay ⟨rfl, by omega⟩

section Three

variable {x y : I}

/-- A sum over three labels. -/
private theorem sum_three {M : Type*} [AddCommMonoid M] (hx : x ≠ one) (hy : y ≠ one)
    (hxy : x ≠ y) (hu : ∀ z : I, z = one ∨ z = x ∨ z = y) (f : I → M) :
    ∑ w, f w = f one + f x + f y := by
  have huniv : (univ : Finset I) = {one, x, y} := by
    ext z
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact hu z
  rw [huniv, sum_insert, sum_insert, sum_singleton, add_assoc]
  · simpa using hxy
  · simp [hx.symm, hy.symm]

/-- A product over three labels. -/
private theorem prod_three {M : Type*} [CommMonoid M] (hx : x ≠ one) (hy : y ≠ one)
    (hxy : x ≠ y) (hu : ∀ z : I, z = one ∨ z = x ∨ z = y) (f : I → M) :
    ∏ w, f w = f one * f x * f y := by
  have huniv : (univ : Finset I) = {one, x, y} := by
    ext z
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact hu z
  rw [huniv, prod_insert, prod_insert, prod_singleton, mul_assoc]
  · simpa using hxy
  · simp [hx.symm, hy.symm]

/-- The determinant of a matrix on three labels. -/
private theorem det_three (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y)
    (hu : ∀ z : I, z = one ∨ z = x ∨ z = y) (M : Matrix I I ℂ) :
    M.det = M one one * M x x * M y y - M one one * M x y * M y x - M one x * M x one * M y y +
      M one x * M x y * M y one + M one y * M x one * M y x - M one y * M x x * M y one := by
  have hinj : Function.Injective ![one, x, y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hsurj : Function.Surjective ![one, x, y] := by
    intro z
    rcases hu z with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective ![one, x, y] ⟨hinj, hsurj⟩) M,
    Matrix.det_fin_three]
  rfl

/-- With three labels of which `x` and `y` are dual to each other, both are invertible. -/
private theorem false_of_dual_eq (h : IsCongruenceData N dual one S d θ D γ) (hx : x ≠ one)
    (hy : y ≠ one) (hxy : x ≠ y) (hu : ∀ z : I, z = one ∨ z = x ∨ z = y) (hdx : dual x = y)
    (hninv : ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) : False := by
  have hdy : dual y = x := by rw [← hdx, h.pre.hdual]
  have h1 : N x y one = 1 := by rw [h.N_right_one', if_pos hdx.symm]
  have h2 : N x x one = 0 := by rw [h.N_right_one', if_neg (by rw [hdx]; exact hxy)]
  have h3 : N x x x = N x y x := by
    have h' := h.pre.hfrob x x x
    rwa [hdx] at h'
  have h4 : N x y y = N x y x := by
    have h' := h.pre.hfrob x y y
    rw [hdy] at h'
    rw [h', h.pre.hcomm]
  have h5 : N y y x = N x x y := by
    have h' := h.pre.hfrob x x y
    rw [hdx] at h'
    exact h'.symm
  have h7 : N x one x = 1 := by rw [h.N_one_right, if_pos rfl]
  have hassoc := h.pre.hassoc x x y x
  rw [sum_three hx hy hxy hu, sum_three hx hy hxy hu, h2, h3, h5, h1, h7, h4] at hassoc
  have ha : N x y x = 0 := by
    have hlt : N x y x < N x x y := by
      by_contra hle
      have := Nat.mul_le_mul (not_lt.mp hle) (not_lt.mp hle)
      omega
    nlinarith
  obtain ⟨z, hz1, hz⟩ := hninv
  rw [hdx] at hz
  rcases hu z with rfl | rfl | rfl
  · exact hz1 rfl
  · exact hz ha
  · exact hz (h4.trans ha)

/-- The determinant of the fusion matrix of `x`, for three self-dual labels. -/
private theorem neg_fusion_eq (h : IsCongruenceData N dual one S d θ D γ) (hx : x ≠ one)
    (hy : y ≠ one) (hxy : x ≠ y) (hu : ∀ z : I, z = one ∨ z = x ∨ z = y) (hdx : dual x = x) :
    -(N x y y : ℂ) = S x x * S x y / d y := by
  have hdet := h.det_fusionMatrix x
  rw [det_three hx hy hxy hu, prod_three hx hy hxy hu] at hdet
  simp only [Matrix.of_apply] at hdet
  have h1 : N x one one = 0 := by rw [h.N_one_right, if_neg hx]
  have h2 : N x x one = 1 := by rw [h.N_right_one', if_pos hdx.symm]
  have h3 : N x one x = 1 := by rw [h.N_one_right, if_pos rfl]
  have h4 : N x one y = 0 := by rw [h.N_one_right, if_neg hxy]
  have h5 : N x y one = 0 := by rw [h.N_right_one', if_neg (by rw [hdx]; exact hxy.symm)]
  rw [h1, h2, h3, h4, h5, h.S_one_apply, h.pre.hd1, h.pre.hsymm y x] at hdet
  have hdx0 := h.pre.hd x
  have hdy0 := h.pre.hd y
  have h6 : d x / 1 * (S x x / d x) * (S x y / d y) = S x x * S x y / d y := by field_simp
  rw [h6] at hdet
  rw [← hdet]
  push_cast
  ring

/-- The unit occurs once in the square of a self-dual label. -/
private theorem fusion_self_one (h : IsCongruenceData N dual one S d θ D γ) (hdx : dual x = x) :
    N x x one = 1 := by
  rw [h.N_right_one', if_pos hdx.symm]

/-- The unit does not occur in the product of a self-dual label with another label. -/
private theorem fusion_ne_one (h : IsCongruenceData N dual one S d θ D γ) (hdx : dual x = x)
    (hxy : x ≠ y) : N x y one = 0 := by
  rw [h.N_right_one', if_neg (by rw [hdx]; exact hxy.symm)]

/-- Frobenius reciprocity for a self-dual label `x`. -/
private theorem fusion_xyx (h : IsCongruenceData N dual one S d θ D γ) (hdx : dual x = x) :
    N x y x = N x x y := by
  have h' := h.pre.hfrob x x y
  rw [hdx] at h'
  rw [h.pre.hcomm x y x, h']

/-- Frobenius reciprocity for a self-dual label `y`. -/
private theorem fusion_yyx (h : IsCongruenceData N dual one S d θ D γ) (hdy : dual y = y) :
    N y y x = N x y y := by
  have h' := h.pre.hfrob y y x
  rwa [hdy] at h'

/-- Associativity of the fusion rule of three self-dual labels. -/
private theorem fusion_assoc_three (h : IsCongruenceData N dual one S d θ D γ) (hx : x ≠ one)
    (hy : y ≠ one) (hxy : x ≠ y) (hu : ∀ z : I, z = one ∨ z = x ∨ z = y) (hdx : dual x = x) :
    1 + N x x x * N x y y + N x x y * N y y y = N x x y * N x x y + N x y y * N x y y := by
  have h' := h.pre.hassoc x x y y
  have h1yy : N one y y = 1 := by rw [h.N_one_left, if_pos rfl]
  have hx1y : N x one y = 0 := by rw [h.N_one_right, if_neg hxy]
  rw [sum_three hx hy hxy hu, sum_three hx hy hxy hu, fusion_self_one h hdx, h1yy,
    fusion_ne_one h hdx hxy, hx1y, fusion_xyx (y := y) h hdx] at h'
  simpa using h'

/-- The fusion rule with `x x = 1 + x + y`, `x y = x + y` and `y y = 1 + x` is the rule of the
integer spins of `SU(2)` at level `5`. -/
private theorem fusionRuleEquiv_of_table (h : IsCongruenceData N dual one S d θ D γ)
    (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (hu : ∀ z : I, z = one ∨ z = x ∨ z = y)
    (hxx1 : N x x one = 1) (hxxx : N x x x = 1) (hxxy : N x x y = 1)
    (hxy1 : N x y one = 0) (hxyx : N x y x = 1) (hxyy : N x y y = 1)
    (hyy1 : N y y one = 1) (hyyx : N y y x = 1) (hyyy : N y y y = 0) :
    FusionRuleEquiv N (psu2Rule 2) := by
  let f : I → Fin 3 := fun z => if z = one then 0 else if z = x then 1 else 2
  have f1 : f one = 0 := if_pos rfl
  have fx : f x = 1 := by simp [f, hx]
  have fy : f y = 2 := by simp [f, hy, hxy.symm]
  have hinj : Function.Injective f := by
    intro u v huv
    rcases hu u with rfl | rfl | rfl <;> rcases hu v with rfl | rfl | rfl <;>
      simp_all
  have hsurj : Function.Surjective f := by
    intro i
    fin_cases i
    exacts [⟨one, f1⟩, ⟨x, fx⟩, ⟨y, fy⟩]
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun u v w => ?_⟩
  change N u v w = psu2Rule 2 (f u) (f v) (f w)
  have hyx : ∀ w, N y x w = N x y w := fun w => h.pre.hcomm y x w
  rcases hu u with rfl | rfl | rfl <;> rcases hu v with rfl | rfl | rfl <;>
    rcases hu w with rfl | rfl | rfl <;>
    simp only [f1, fx, fy, h.N_one_left, h.N_one_right, hyx, hxx1, hxxx, hxxy, hxy1,
      hxyx, hxyy, hyy1, hyyx, hyyy, hx, hy, hxy, hx.symm, hy.symm, hxy.symm, if_true,
      if_false] <;>
    decide

/-- No field automorphism exchanges the unit label and a label `x`, when the three labels are
self-dual and `x` and `y` are not invertible. -/
private theorem false_of_perm_one_eq (h : IsCongruenceData N dual one S d θ D γ) (hx : x ≠ one)
    (hy : y ≠ one) (hxy : x ≠ y) (hu : ∀ z : I, z = one ∨ z = x ∨ z = y) (hdx : dual x = x)
    (hdy : dual y = y) (hnx : ¬(N x x x = 0 ∧ N x x y = 0))
    (hny : ¬(N x y y = 0 ∧ N y y y = 0)) {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ}
    (hε : ∀ x, ε x = 1 ∨ ε x = -1) (hσ : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D))
    (hπ1 : π one = x) (hπx : π x = one) : False := by
  have hdx0 := h.pre.hd x
  have hdy0 := h.pre.hd y
  have hD := h.D_ne_zero
  have hu' : ∀ z : I, z = one ∨ z = y ∨ z = x := fun z => by
    rcases hu z with h' | h' | h' <;> simp [h']
  -- the character of `y`
  have hy1 := div_mul_div_eq_sum h.pre.hS h.pre.hd y x x
  rw [sum_three hx hy hxy hu, fusion_self_one h hdx, h.pre.hone, div_self hdy0,
    h.pre.hsymm y x] at hy1
  have hy3 := div_mul_div_eq_sum h.pre.hS h.pre.hd y y y
  rw [sum_three hx hy hxy hu, fusion_self_one h hdy, fusion_yyx h hdy, h.pre.hone,
    div_self hdy0, h.pre.hsymm y x] at hy3
  simp only [Nat.cast_one, mul_one] at hy1 hy3
  -- the determinants of the fusion matrices
  have hK1 := h.neg_fusion_eq hx hy hxy hu hdx
  have hK2 := h.neg_fusion_eq hy hx hxy.symm hu' hdy
  rw [h.pre.hcomm y x x, fusion_xyx (y := y) h hdx, h.pre.hsymm y x, mul_comm (S y y)] at hK2
  -- orthogonality of the characters
  have hO1 := (h.sum_div_dim_mul_div_dim_dual one x).trans (if_neg hx.symm)
  rw [sum_three hx hy hxy hu, h.dual_one, hdx, hdy] at hO1
  simp only [h.S_one_apply, h.pre.hd1, div_one, h.pre.hone, div_self hdx0, mul_one] at hO1
  have hO2 := (h.sum_div_dim_mul_div_dim_dual one y).trans (if_neg hy.symm)
  rw [sum_three hx hy hxy hu, h.dual_one, hdx, hdy] at hO2
  simp only [h.S_one_apply, h.pre.hd1, div_one, h.pre.hone, div_self hdy0, mul_one,
    h.pre.hsymm y x] at hO2
  -- the automorphism
  have hσx : σ (d x) = S x x / d x := by
    have h' := h.galois_char hσ one x
    rwa [h.S_one_apply, h.pre.hd1, div_one, hπ1] at h'
  have hσy : σ (d y) = S x y / d x := by
    have h' := h.galois_char hσ one y
    rwa [h.S_one_apply, h.pre.hd1, div_one, hπ1] at h'
  have hsxx : S x x = 1 ∨ S x x = -1 := by
    have e1 := h.galois_dim_div hσ one
    have e2 := h.galois_dim_div hσ x
    rw [h.pre.hd1, hπ1] at e1
    rw [hπx, h.pre.hd1] at e2
    have e3 : σ (d x / D) = σ (d x) * σ (1 / D) := by
      rw [← map_mul]
      congr 1
      ring
    rw [e2, e1, hσx] at e3
    have e4 : ε x = S x x * ε one := by
      field_simp at e3
      linear_combination e3
    rcases hε one with h0 | h0 <;> rcases hε x with h1 | h1 <;> rw [h0, h1] at e4
    · exact Or.inl (by linear_combination -e4)
    · exact Or.inr (by linear_combination -e4)
    · exact Or.inr (by linear_combination e4)
    · exact Or.inl (by linear_combination e4)
  -- the balancing equation
  have hbal := h.pre.hθ x y
  rw [sum_three hx hy hxy hu, fusion_ne_one h hdx hxy, fusion_xyx (y := y) h hdx] at hbal
  simp only [Nat.cast_zero, zero_mul, zero_add] at hbal
  obtain ⟨m, hm, hθx⟩ := h.twist x
  obtain ⟨m', hm', hθy⟩ := h.twist y
  exact false_of_two_cycle hdx0 hdy0 (fusion_assoc_three h hx hy hxy hu hdx) hnx hny hy1 hy3 hK1
    hK2 hO1 hO2 hsxx hσx hσy hbal (Complex.norm_eq_one_of_pow_eq_one hθx hm.ne')
    (Complex.norm_eq_one_of_pow_eq_one hθy hm'.ne')
    (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hθx, map_one]) hm.ne')
    (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hθy, map_one]) hm'.ne')

/-- A natural number whose negative is `1` or `-1` is `1`. -/
private theorem eq_one_of_neg_cast_eq {c : ℕ} {u : ℂ} (hc : -(c : ℂ) = u)
    (hu : u = 1 ∨ u = -1) : c = 1 := by
  rcases hu with rfl | rfl
  · have h' : ((c + 1 : ℕ) : ℂ) = 0 := by
      push_cast
      linear_combination -hc
    exact absurd (Nat.cast_eq_zero.mp h') (Nat.succ_ne_zero c)
  · have h' : (c : ℂ) = (1 : ℕ) := by
      push_cast
      linear_combination -hc
    exact Nat.cast_injective h'

/-- If a field automorphism permutes three self-dual labels cyclically, the fusion matrices of
`x` and `y` have determinant `-1`. -/
private theorem fusion_eq_one_of_perm (h : IsCongruenceData N dual one S d θ D γ) (hx : x ≠ one)
    (hy : y ≠ one) (hxy : x ≠ y) (hu : ∀ z : I, z = one ∨ z = x ∨ z = y) (hdx : dual x = x)
    (hdy : dual y = y) {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ}
    (hε : ∀ x, ε x = 1 ∨ ε x = -1) (hσ : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D))
    (hπ1 : π one = x) (hπx : π x = y) (hπy : π y = one) : N x y y = 1 ∧ N x x y = 1 := by
  have hdx0 := h.pre.hd x
  have hdy0 := h.pre.hd y
  have hD := h.D_ne_zero
  have hu' : ∀ z : I, z = one ∨ z = y ∨ z = x := fun z => by
    rcases hu z with h' | h' | h' <;> simp [h']
  have hK1 := h.neg_fusion_eq hx hy hxy hu hdx
  have hK2 := h.neg_fusion_eq hy hx hxy.symm hu' hdy
  rw [h.pre.hcomm y x x, fusion_xyx (y := y) h hdx, h.pre.hsymm y x] at hK2
  have hσx : σ (d x) = S x x / d x := by
    have h' := h.galois_char hσ one x
    rwa [h.S_one_apply, h.pre.hd1, div_one, hπ1] at h'
  have hσy : σ (d y) = S x y / d x := by
    have h' := h.galois_char hσ one y
    rwa [h.S_one_apply, h.pre.hd1, div_one, hπ1] at h'
  have e1 := h.galois_dim_div hσ one
  have e2 := h.galois_dim_div hσ x
  have e3 := h.galois_dim_div hσ y
  rw [h.pre.hd1, hπ1] at e1
  rw [hπx] at e2
  rw [hπy, h.pre.hd1] at e3
  have e4 : σ (d x / D) = σ (d x) * σ (1 / D) := by
    rw [← map_mul]
    congr 1
    ring
  have e5 : σ (d y / D) = σ (d y) * σ (1 / D) := by
    rw [← map_mul]
    congr 1
    ring
  rw [e2, e1, hσx] at e4
  rw [e3, e1, hσy] at e5
  have h0 : ε one ≠ 0 := by rcases hε one with h' | h' <;> rw [h'] <;> norm_num
  have h1 : ε x ≠ 0 := by rcases hε x with h' | h' <;> rw [h'] <;> norm_num
  have hsxx : S x x = ε x * d y / ε one := by
    rw [eq_div_iff h0]
    field_simp at e4
    linear_combination -e4
  have hsxy : S x y = ε y / ε one := by
    rw [eq_div_iff h0]
    field_simp at e5
    linear_combination -e5
  have hsxy' : σ (S x y) = S x y := by
    rw [hsxy]
    rcases hε one with h' | h' <;> rcases hε y with h'' | h'' <;> rw [h', h''] <;> simp
  have e6 := h.galois_char hσ x y
  rw [hπx, map_div₀, hsxy', hσx] at e6
  have hsyy : S y y = ε y * d x / ε x := by
    rw [eq_div_iff h1]
    rw [hsxx, hsxy] at e6
    field_simp at e6
    linear_combination -e6
  constructor
  · refine eq_one_of_neg_cast_eq hK1 ?_
    rw [hsxx, hsxy]
    rcases hε one with g0 | g0 <;> rcases hε x with g1 | g1 <;> rcases hε y with g2 | g2 <;>
      rw [g0, g1, g2] <;> field_simp <;> norm_num
  · refine eq_one_of_neg_cast_eq hK2 ?_
    rw [hsyy, hsxy]
    rcases hε one with g0 | g0 <;> rcases hε x with g1 | g1 <;> rcases hε y with g2 | g2 <;>
      rw [g0, g1, g2] <;> field_simp <;> norm_num

end Three

/-- **Rank three, no invertible label.**  Modular data with three labels, none of them
invertible but the unit, for which some field automorphism moves the unit label, have the fusion
rule of the integer spins of `SU(2)` at level `5`. -/
theorem fusionRuleEquiv_psu2Rule_two_of_galois (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 3)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0)
    {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ} (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hσ : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) (hπ : π one ≠ one) :
    FusionRuleEquiv N (psu2Rule 2) := by
  obtain ⟨x, hπ1⟩ : ∃ x, π one = x := ⟨_, rfl⟩
  have hx : x ≠ one := hπ1 ▸ hπ
  -- the third label
  obtain ⟨y, hy, hxy, hu⟩ : ∃ y, y ≠ one ∧ x ≠ y ∧ ∀ z, z = one ∨ z = x ∨ z = y := by
    have hc : ((univ.erase one).erase x).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hx, mem_univ x⟩), card_erase_of_mem (mem_univ one),
        card_univ, hcard]
    obtain ⟨y, hy⟩ := card_eq_one.mp hc
    have hy' : ∀ z, z ∈ (univ.erase one).erase x ↔ z = y := fun z => by
      rw [hy, mem_singleton]
    have hymem := (hy' y).mpr rfl
    simp only [mem_erase, mem_univ, and_true] at hymem hy'
    refine ⟨y, hymem.2, fun h' => hymem.1 h'.symm, fun z => ?_⟩
    by_cases hz1 : z = one
    · exact Or.inl hz1
    by_cases hzx : z = x
    · exact Or.inr (Or.inl hzx)
    exact Or.inr (Or.inr ((hy' z).mp ⟨hzx, hz1⟩))
  -- the labels are self-dual
  have hdx1 : dual x ≠ one := fun h' => hx (by rw [← h.pre.hdual x, h', h.dual_one])
  rcases hu (dual x) with h' | hdx | hdx
  · exact absurd h' hdx1
  swap
  · exact (false_of_dual_eq h hx hy hxy hu hdx (hninv x hx)).elim
  have hdy : dual y = y := by
    rcases hu (dual y) with h' | h' | h'
    · exact absurd (by rw [← h.pre.hdual y, h', h.dual_one] : y = one) hy
    · exact absurd (by rw [← h.pre.hdual y, h', hdx] : y = x) hxy.symm
    · exact h'
  -- neither is invertible
  have hnx : ¬(N x x x = 0 ∧ N x x y = 0) := by
    obtain ⟨z, hz1, hz⟩ := hninv x hx
    rw [hdx] at hz
    rintro ⟨h1, h2⟩
    rcases hu z with rfl | rfl | rfl
    exacts [hz1 rfl, hz h1, hz h2]
  have hny : ¬(N x y y = 0 ∧ N y y y = 0) := by
    obtain ⟨z, hz1, hz⟩ := hninv y hy
    rw [hdy] at hz
    rintro ⟨h1, h2⟩
    rcases hu z with rfl | rfl | rfl
    exacts [hz1 rfl, hz ((fusion_yyx h hdy).trans h1), hz h2]
  -- the permutation is a transposition or a cycle of length three
  have hπx : π x ≠ x := fun h' => hx (π.injective (h'.trans hπ1.symm))
  rcases hu (π x) with hπx1 | h' | hπxy
  · exact (false_of_perm_one_eq h hx hy hxy hu hdx hdy hnx hny hε hσ hπ1 hπx1).elim
  · exact absurd h' hπx
  have hπy : π y = one := by
    rcases hu (π y) with h' | h' | h'
    · exact h'
    · exact absurd (π.injective (h'.trans hπ1.symm)) hy
    · exact absurd (π.injective (h'.trans hπxy.symm)) hxy.symm
  obtain ⟨hc, hb⟩ := fusion_eq_one_of_perm h hx hy hxy hu hdx hdy hε hσ hπ1 hπxy hπy
  have hring := fusion_assoc_three h hx hy hxy hu hdx
  rw [hc, hb] at hring
  have hu' : ∀ z : I, z = one ∨ z = y ∨ z = x := fun z => by
    rcases hu z with h' | h' | h' <;> simp [h']
  have hae : (N x x x = 1 ∧ N y y y = 0) ∨ (N x x x = 0 ∧ N y y y = 1) := by omega
  rcases hae with ⟨ha, he⟩ | ⟨ha, he⟩
  · exact fusionRuleEquiv_of_table h hx hy hxy hu (fusion_self_one h hdx) ha hb
      (fusion_ne_one h hdx hxy) ((fusion_xyx (y := y) h hdx).trans hb) hc (fusion_self_one h hdy)
      ((fusion_yyx h hdy).trans hc) he
  · exact fusionRuleEquiv_of_table h hy hx hxy.symm hu' (fusion_self_one h hdy) he
      ((fusion_yyx h hdy).trans hc) (fusion_ne_one h hdy hxy.symm)
      ((h.pre.hcomm y x y).trans hc)
      ((h.pre.hcomm y x x).trans ((fusion_xyx (y := y) h hdx).trans hb))
      (fusion_self_one h hdx) hb ha

/-- **Rank three, no invertible label.**  Congruence data on three labels, none of them
invertible but the unit, have the fusion rule of the integer spins of `SU(2)` at level `5`. -/
theorem fusionRuleEquiv_psu2Rule_two (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 3)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) :
    FusionRuleEquiv N (psu2Rule 2) := by
  obtain ⟨σ, π, ε, hε, hσ, -, hπ⟩ :=
    h.exists_galois_one_ne_one (by omega) (by omega) hninv
  exact h.fusionRuleEquiv_psu2Rule_two_of_galois hcard hninv hε hσ hπ

end IsCongruenceData

end ModularData
