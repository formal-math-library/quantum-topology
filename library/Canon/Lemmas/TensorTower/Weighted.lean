import Canon.Lemmas.TensorTower.Lattice

/-!
# Weighted states on the tensor power of `M_2(ℂ)`

Diagonal matrices at one site of the infinite tensor power of `M_2(ℂ)`, the conditional
expectations that integrate out a site against a diagonal density, and the projections onto
the weighted entangled vectors `√(1 - s) |00⟩ + √s |11⟩` of two neighbouring sites.
-/

open Module

namespace TensorTower

variable {S T : Finset ℕ}

/-! ### Two identities in a complex algebra -/

/-- If `e f e = c e`, and `r`, `r'` are exchanged with `D` around `e` as below, then the
conjugates `r e r` and `r' f r'` satisfy the same relation with the constant `κ² c`. -/
theorem conj_mul_conj_mul_conj {A : Type*} [Ring A] [Algebra ℂ A] {r r' D e f : A} {κ c : ℂ}
    (h1 : e * r = e * D) (h2 : r * e = D * e) (h3 : D * r' = κ • 1) (h4 : r' * D = κ • 1)
    (h : e * f * e = c • e) :
    r * e * r * (r' * f * r') * (r * e * r) = (κ * κ * c) • (r * e * r) := by
  calc r * e * r * (r' * f * r') * (r * e * r)
      = r * ((e * r) * r' * f * r' * (r * e)) * r := by simp only [mul_assoc]
    _ = r * (e * (D * r') * f * (r' * D) * e) * r := by
        rw [h1, h2]
        simp only [mul_assoc]
    _ = (κ * κ) • (r * (e * f * e) * r) := by
        rw [h3, h4]
        simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul]
    _ = (κ * κ * c) • (r * e * r) := by
        rw [h, mul_smul_comm, smul_mul_assoc, smul_smul]

/-- If `f e f = c f`, and `r`, `r'` are exchanged with `D` around `e` as below, then the
conjugates `r' f r'` and `r e r` satisfy the same relation with the constant `κ² c`. -/
theorem conj_mul_conj_mul_conj' {A : Type*} [Ring A] [Algebra ℂ A] {r r' D e f : A} {κ c : ℂ}
    (h1 : e * r = e * D) (h2 : r * e = D * e) (h3 : D * r' = κ • 1) (h4 : r' * D = κ • 1)
    (h : f * e * f = c • f) :
    r' * f * r' * (r * e * r) * (r' * f * r') = (κ * κ * c) • (r' * f * r') := by
  have h5 : r * e * r = D * e * D := by rw [h2, mul_assoc, h1, ← mul_assoc]
  calc r' * f * r' * (r * e * r) * (r' * f * r')
      = r' * (f * (r' * D) * e * (D * r') * f) * r' := by
        rw [h5]
        simp only [mul_assoc]
    _ = (κ * κ) • (r' * (f * e * f) * r') := by
        rw [h3, h4]
        simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul]
    _ = (κ * κ * c) • (r' * f * r') := by
        rw [h, mul_smul_comm, smul_mul_assoc, smul_smul]

/-! ### Diagonal matrices at a site -/

/-- The diagonal matrix with entries `c₀`, `c₁` at the site `a`. -/
noncomputable def diag (a : ℕ) (c₀ c₁ : ℂ) : TensorTower 2 :=
  c₀ • siteUnit a 0 0 + c₁ • siteUnit a 1 1

/-- A diagonal matrix at the site `a` lies in the local algebra of the site `a`. -/
theorem diag_mem_loc (a : ℕ) (c₀ c₁ : ℂ) : diag a c₀ c₁ ∈ loc 2 {a} :=
  add_mem ((loc 2 {a}).smul_mem (siteUnit_mem_loc a 0 0) _)
    ((loc 2 {a}).smul_mem (siteUnit_mem_loc a 1 1) _)

/-- A diagonal matrix at a site of `T` lies in the local algebra of the sites `T`. -/
theorem diag_mem_loc_of_mem {a : ℕ} (ha : a ∈ T) (c₀ c₁ : ℂ) : diag a c₀ c₁ ∈ loc 2 T :=
  loc_mono (Finset.singleton_subset_iff.2 ha) (diag_mem_loc a c₀ c₁)

/-- Diagonal matrices at one site multiply entry by entry. -/
theorem diag_mul_diag (a : ℕ) (c₀ c₁ d₀ d₁ : ℂ) :
    diag a c₀ c₁ * diag a d₀ d₁ = diag a (c₀ * d₀) (c₁ * d₁) := by
  unfold diag
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, siteUnit_mul_siteUnit_same, siteUnit_mul_siteUnit_same,
    siteUnit_mul_siteUnit_of_ne a (by decide), siteUnit_mul_siteUnit_of_ne a (by decide),
    smul_zero, smul_zero, add_zero, zero_add]

/-- A diagonal matrix with two equal entries is a scalar. -/
theorem diag_same (a : ℕ) (c : ℂ) : diag a c c = c • 1 := by
  unfold diag
  rw [← smul_add, ← sum_siteUnit_diag a, Fin.sum_univ_two]

/-- The diagonal matrix with both entries `1` is the unit. -/
theorem diag_one (a : ℕ) : diag a 1 1 = 1 := by rw [diag_same, one_smul]

/-- The adjoint of a diagonal matrix is the diagonal matrix of the conjugate entries. -/
theorem star_diag (a : ℕ) (c₀ c₁ : ℂ) :
    star (diag a c₀ c₁) = diag a (starRingEnd ℂ c₀) (starRingEnd ℂ c₁) := by
  unfold diag
  rw [star_add, star_smul, star_smul, star_siteUnit, star_siteUnit]
  rfl

/-- A diagonal matrix with real entries is self-adjoint. -/
theorem star_diag_ofReal (a : ℕ) (p₀ p₁ : ℝ) : star (diag a p₀ p₁) = diag a p₀ p₁ := by
  rw [star_diag, Complex.conj_ofReal, Complex.conj_ofReal]

/-- A diagonal matrix at a site outside `T` commutes with the local algebra of the sites `T`. -/
theorem diag_commute {a : ℕ} (ha : a ∉ T) (c₀ c₁ : ℂ) {y : TensorTower 2} (hy : y ∈ loc 2 T) :
    diag a c₀ c₁ * y = y * diag a c₀ c₁ :=
  commute_of_mem_loc (Finset.disjoint_singleton_left.2 ha) (diag_mem_loc a c₀ c₁) hy

/-- Diagonal matrices at two distinct sites commute. -/
theorem diag_commute_diag {a b : ℕ} (hab : a ≠ b) (c₀ c₁ d₀ d₁ : ℂ) :
    diag a c₀ c₁ * diag b d₀ d₁ = diag b d₀ d₁ * diag a c₀ c₁ :=
  diag_commute (T := {b}) (fun h => hab (Finset.mem_singleton.1 h)) c₀ c₁ (diag_mem_loc b d₀ d₁)

/-- The conditional expectation of a diagonal matrix at a site outside `S` is its normalised
trace. -/
theorem cond_diag {a : ℕ} (ha : a ∉ S) (c₀ c₁ : ℂ) :
    cond S (diag a c₀ c₁) = ((c₀ + c₁) / 2) • 1 := by
  unfold diag
  rw [map_add, map_smul, map_smul, cond_siteUnit ha, cond_siteUnit ha, if_pos rfl, if_pos rfl,
    smul_smul, smul_smul, ← add_smul]
  have hc : c₀ * ((2 : ℕ) : ℂ)⁻¹ + c₁ * ((2 : ℕ) : ℂ)⁻¹ = (c₀ + c₁) / 2 := by
    push_cast
    ring
  rw [hc]

/-- The transpose trick for diagonal matrices: on `jonesAt a b` a diagonal matrix at `a` acts
as the same matrix at `b`. -/
theorem diag_mul_jonesAt {a b : ℕ} (hab : a ≠ b) (c₀ c₁ : ℂ) :
    diag a c₀ c₁ * jonesAt a b = diag b c₀ c₁ * jonesAt a b := by
  unfold diag jonesAt
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, siteUnit_mul_pairSum_transpose hab]

/-- The transpose trick on the other side: to the right of `jonesAt a b`, for distinct sites `a` and
`b`, a diagonal matrix at `a` may be replaced by the same matrix at `b`. -/
theorem jonesAt_mul_diag {a b : ℕ} (hab : a ≠ b) (c₀ c₁ : ℂ) :
    jonesAt a b * diag a c₀ c₁ = jonesAt a b * diag b c₀ c₁ := by
  have h := congrArg star (diag_mul_jonesAt hab (starRingEnd ℂ c₀) (starRingEnd ℂ c₁))
  rwa [star_mul, star_mul, star_jonesAt hab, star_diag, star_diag, Complex.conj_conj,
    Complex.conj_conj] at h

/-- The conditional expectation onto `S` is a trace over the sites outside `S`. -/
theorem cond_mul_comm_of_mem_loc {a : ℕ} (ha : a ∉ S) {r : TensorTower 2} (hr : r ∈ loc 2 {a})
    (z : TensorTower 2) : cond S (z * r) = cond S (r * z) := by
  refine eq_cond_of_tr_mul_eq (cond_mem_loc S _) fun y hy => ?_
  have hc : r * y = y * r :=
    commute_of_mem_loc (Finset.disjoint_singleton_left.2 ha) hr hy
  rw [tr_cond_mul S _ hy, mul_assoc, hc, ← mul_assoc, tr_mul_comm, ← mul_assoc]

/-! ### Integrating out a site against a diagonal density -/

/-- Integrating out the site `a` against a density of total mass `2` fixes the local algebra
of `S`. -/
theorem cond_mul_diag_of_mem {a : ℕ} (ha : a ∉ S) {c₀ c₁ : ℂ} (hc : c₀ + c₁ = 2)
    {x : TensorTower 2} (hx : x ∈ loc 2 S) : cond S (x * diag a c₀ c₁) = x := by
  have h := cond_mul_mul S hx (one_mem _) (diag a c₀ c₁)
  rw [mul_one, mul_one] at h
  rw [h, cond_diag ha, hc, div_self two_ne_zero, one_smul, mul_one]

/-- Integrating out the site `a` against a diagonal density is a map of bimodules over the
local algebra of `S`. -/
theorem cond_mul_mul_diag {a : ℕ} (ha : a ∉ S) (c₀ c₁ : ℂ) {u v : TensorTower 2}
    (hu : u ∈ loc 2 S) (hv : v ∈ loc 2 S) (x : TensorTower 2) :
    cond S (u * x * v * diag a c₀ c₁) = u * cond S (x * diag a c₀ c₁) * v := by
  rw [mul_assoc (u * x), ← diag_commute ha c₀ c₁ hv, ← mul_assoc, mul_assoc u,
    cond_mul_mul S hu hv]

/-- Integrating out the site `a` against a positive diagonal density sends `star x * x` to the
conditional expectation of an element of the same form. -/
theorem cond_star_mul_self_diag {a : ℕ} (ha : a ∉ S) {p₀ p₁ : ℝ} (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁)
    (x : TensorTower 2) :
    cond S (star x * x * diag a p₀ p₁) =
      cond S (star (x * diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ)) *
        (x * diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ))) := by
  have hsq : diag a p₀ p₁ = diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ) *
      diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ) := by
    rw [diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt h₀,
      Real.mul_self_sqrt h₁]
  have h1 : star (x * diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ)) *
      (x * diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ)) =
      diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ) *
        (star x * x * diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ)) := by
    rw [star_mul, star_diag_ofReal]
    simp only [mul_assoc]
  rw [h1, ← cond_mul_comm_of_mem_loc ha (diag_mem_loc a _ _), mul_assoc (star x * x), ← hsq]

/-- Integrating out the site `a` against a positive diagonal density is faithful. -/
theorem eq_zero_of_cond_star_mul_self_diag {a : ℕ} (ha : a ∉ S) {p₀ p₁ : ℝ} (h₀ : 0 < p₀)
    (h₁ : 0 < p₁) {x : TensorTower 2}
    (h : cond S (star x * x * diag a p₀ p₁) = 0) : x = 0 := by
  rw [cond_star_mul_self_diag ha h₀.le h₁.le] at h
  have h2 := tr_cond S (star (x * diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ)) *
      (x * diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ)))
  rw [h, map_zero] at h2
  have h3 := tr_star_mul_self_eq_zero h2.symm
  have hinv : diag a (Real.sqrt p₀ : ℝ) (Real.sqrt p₁ : ℝ) *
      diag a ((Real.sqrt p₀)⁻¹ : ℝ) ((Real.sqrt p₁)⁻¹ : ℝ) = 1 := by
    rw [diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 h₀).ne', mul_inv_cancel₀ (Real.sqrt_pos.2 h₁).ne',
      Complex.ofReal_one, diag_one]
  have h4 := congrArg (· * diag a ((Real.sqrt p₀)⁻¹ : ℝ) ((Real.sqrt p₁)⁻¹ : ℝ)) h3
  simp only [zero_mul] at h4
  rwa [mul_assoc, hinv, mul_one] at h4

/-! ### The weights -/

/-- The weight of the site `a`: `t` at the even sites and `1 - t` at the odd sites. -/
noncomputable def wt (t : ℝ) (a : ℕ) : ℝ := if Even a then t else 1 - t

/-- The weight of the site `0` is `t`. -/
theorem wt_zero (t : ℝ) : wt t 0 = t := if_pos Even.zero

/-- The weights of two neighbouring sites add up to `1`. -/
theorem wt_succ (t : ℝ) (a : ℕ) : wt t (a + 1) = 1 - wt t a := by
  unfold wt
  by_cases ha : Even a
  · rw [if_pos ha, if_neg (by rw [Nat.even_add_one]; exact not_not.2 ha)]
  · rw [if_neg ha, if_pos (by rw [Nat.even_add_one]; exact ha)]
    ring

/-- For `0 < t < 1` every weight is positive. -/
theorem wt_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) (a : ℕ) : 0 < wt t a := by
  unfold wt
  split_ifs
  · exact ht
  · linarith

/-- For `0 < t < 1` every weight is less than `1`. -/
theorem wt_lt_one {t : ℝ} (ht : 0 < t) (ht' : t < 1) (a : ℕ) : wt t a < 1 := by
  unfold wt
  split_ifs
  · exact ht'
  · linarith

/-- At every site the product of the weight `s` with `1 - s` is `t * (1 - t)`. -/
theorem wt_mul (t : ℝ) (a : ℕ) : wt t a * (1 - wt t a) = t * (1 - t) := by
  unfold wt
  split_ifs <;> ring

/-- The density at the site `a` of the horizontal state: weights `1 - s`, `s` for the weight
`s` of the site. -/
noncomputable def hdens (t : ℝ) (a : ℕ) : TensorTower 2 :=
  diag a ((2 * (1 - wt t a) : ℝ) : ℂ) ((2 * wt t a : ℝ) : ℂ)

/-- The density at the site `a` of the vertical state: weights `s`, `1 - s` for the weight
`s` of the site. -/
noncomputable def vdens (t : ℝ) (a : ℕ) : TensorTower 2 :=
  diag a ((2 * wt t a : ℝ) : ℂ) ((2 * (1 - wt t a) : ℝ) : ℂ)

/-- The square root of the horizontal density at the site `a`. -/
noncomputable def wroot (t : ℝ) (a : ℕ) : TensorTower 2 :=
  diag a (Real.sqrt (2 * (1 - wt t a)) : ℝ) (Real.sqrt (2 * wt t a) : ℝ)

/-- The inverse of the square root of the horizontal density at the site `a`. -/
noncomputable def wrootInv (t : ℝ) (a : ℕ) : TensorTower 2 :=
  diag a ((Real.sqrt (2 * (1 - wt t a)))⁻¹ : ℝ) ((Real.sqrt (2 * wt t a))⁻¹ : ℝ)

/-- The horizontal density at the site `a` lies in the local algebra of the site `a`. -/
theorem hdens_mem_loc (t : ℝ) (a : ℕ) : hdens t a ∈ loc 2 {a} := diag_mem_loc a _ _

/-- The vertical density at the site `a` lies in the local algebra of the site `a`. -/
theorem vdens_mem_loc (t : ℝ) (a : ℕ) : vdens t a ∈ loc 2 {a} := diag_mem_loc a _ _

/-- The square root of the horizontal density at the site `a` lies in the local algebra of the site
`a`. -/
theorem wroot_mem_loc (t : ℝ) (a : ℕ) : wroot t a ∈ loc 2 {a} := diag_mem_loc a _ _

/-- The inverse square root of the horizontal density at the site `a` lies in the local algebra of
the site `a`. -/
theorem wrootInv_mem_loc (t : ℝ) (a : ℕ) : wrootInv t a ∈ loc 2 {a} := diag_mem_loc a _ _

/-- The square root of the horizontal density is self-adjoint. -/
theorem star_wroot (t : ℝ) (a : ℕ) : star (wroot t a) = wroot t a := star_diag_ofReal a _ _

section

variable {t : ℝ} (ht : 0 < t) (ht' : t < 1)

include ht ht'

/-- For `0 < t < 1` the square of `wroot t a` is the horizontal density `hdens t a`. -/
theorem wroot_mul_wroot (a : ℕ) : wroot t a * wroot t a = hdens t a := by
  have h0 : 0 ≤ 2 * (1 - wt t a) := by have := wt_lt_one ht ht' a; linarith
  have h1 : 0 ≤ 2 * wt t a := by have := wt_pos ht ht' a; linarith
  unfold wroot hdens
  rw [diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt h0,
    Real.mul_self_sqrt h1]

/-- For `0 < t < 1` the element `wrootInv t a` is a right inverse of `wroot t a`. -/
theorem wroot_mul_wrootInv (a : ℕ) : wroot t a * wrootInv t a = 1 := by
  have h0 : 0 < 2 * (1 - wt t a) := by have := wt_lt_one ht ht' a; linarith
  have h1 : 0 < 2 * wt t a := by have := wt_pos ht ht' a; linarith
  unfold wroot wrootInv
  rw [diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne',
    Complex.ofReal_one, diag_one]

/-- For `0 < t < 1` the element `wrootInv t a` is a left inverse of `wroot t a`. -/
theorem wrootInv_mul_wroot (a : ℕ) : wrootInv t a * wroot t a = 1 := by
  have h0 : 0 < 2 * (1 - wt t a) := by have := wt_lt_one ht ht' a; linarith
  have h1 : 0 < 2 * wt t a := by have := wt_pos ht ht' a; linarith
  unfold wroot wrootInv
  rw [diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 h0).ne', inv_mul_cancel₀ (Real.sqrt_pos.2 h1).ne',
    Complex.ofReal_one, diag_one]

end

/-- The horizontal density of a site, moved to the next site, is the vertical density there. -/
theorem vdens_succ (t : ℝ) (a : ℕ) :
    vdens t (a + 1) = diag (a + 1) ((2 * (1 - wt t a) : ℝ) : ℂ) ((2 * wt t a : ℝ) : ℂ) := by
  unfold vdens
  rw [wt_succ, sub_sub_cancel]

/-- The vertical density of a site, moved to the next site, is the horizontal density there. -/
theorem hdens_succ (t : ℝ) (a : ℕ) :
    hdens t (a + 1) = diag (a + 1) ((2 * wt t a : ℝ) : ℂ) ((2 * (1 - wt t a) : ℝ) : ℂ) := by
  unfold hdens
  rw [wt_succ, sub_sub_cancel]

/-! ### The weighted Jones projections -/

/-- The projection onto the weighted entangled vector `√(1 - s) |00⟩ + √s |11⟩` of the sites
`a` and `a + 1`, where `s` is the weight of the site `a`. -/
noncomputable def wjonesAt (t : ℝ) (a : ℕ) : TensorTower 2 :=
  wroot t a * jonesAt a (a + 1) * wroot t a

/-- The `j`-th weighted Jones projection, on the sites `j - 1` and `j`, and zero for `j = 0`. -/
noncomputable def wjones (t : ℝ) (j : ℕ) : TensorTower 2 :=
  if j = 0 then 0 else wjonesAt t (j - 1)

/-- The weighted Jones projection of index `0` is zero. -/
theorem wjones_zero (t : ℝ) : wjones t 0 = 0 := if_pos rfl

/-- The weighted Jones projection of index `a + 1` is the projection `wjonesAt t a` of the sites `a`
and `a + 1`. -/
theorem wjones_succ (t : ℝ) (a : ℕ) : wjones t (a + 1) = wjonesAt t a := by
  unfold wjones
  rw [if_neg (Nat.succ_ne_zero a), Nat.add_sub_cancel]

/-- The element `wjonesAt t a` lies in the local algebra of the sites `a` and `a + 1`. -/
theorem wjonesAt_mem_loc (t : ℝ) (a : ℕ) : wjonesAt t a ∈ loc 2 {a, a + 1} :=
  mul_mem (mul_mem (diag_mem_loc_of_mem (by simp) _ _) (jonesAt_mem_loc a (a + 1)))
    (diag_mem_loc_of_mem (by simp) _ _)

/-- The element `wjonesAt t a` is self-adjoint. -/
theorem star_wjonesAt (t : ℝ) (a : ℕ) : star (wjonesAt t a) = wjonesAt t a := by
  unfold wjonesAt
  rw [star_mul, star_mul, star_wroot, star_jonesAt (by omega : a ≠ a + 1), mul_assoc]

/-- The Temperley-Lieb relation for the projections onto the maximally entangled vectors of
the sites `a`, `a + 1` and `a + 1`, `a + 2`. -/
theorem jonesAt_mul_jonesAt_succ_mul_jonesAt (a : ℕ) :
    jonesAt (n := 2) a (a + 1) * jonesAt (a + 1) (a + 1 + 1) * jonesAt a (a + 1) =
      ((2 : ℂ)⁻¹ ^ 2) • jonesAt a (a + 1) := by
  have h := jones_mul_jones_succ_mul_jones (n := 2) (a + 1) (by omega)
  rw [jones_of_pos (by omega : 1 ≤ a + 1), jones_of_pos (by omega : 1 ≤ a + 1 + 1),
    Nat.add_sub_cancel, Nat.add_sub_cancel] at h
  exact_mod_cast h

/-- The other Temperley-Lieb relation for the same two projections. -/
theorem jonesAt_succ_mul_jonesAt_mul_jonesAt_succ (a : ℕ) :
    jonesAt (n := 2) (a + 1) (a + 1 + 1) * jonesAt a (a + 1) * jonesAt (a + 1) (a + 1 + 1) =
      ((2 : ℂ)⁻¹ ^ 2) • jonesAt (a + 1) (a + 1 + 1) := by
  have h := jones_succ_mul_jones_mul_jones_succ (n := 2) (a + 1) (by omega)
  rw [jones_of_pos (by omega : 1 ≤ a + 1), jones_of_pos (by omega : 1 ≤ a + 1 + 1),
    Nat.add_sub_cancel, Nat.add_sub_cancel] at h
  exact_mod_cast h

section

variable {t : ℝ} (ht : 0 < t) (ht' : t < 1)

include ht ht'

/-- The weighted Jones projections are idempotent. -/
theorem wjonesAt_mul_self (a : ℕ) : wjonesAt t a * wjonesAt t a = wjonesAt t a := by
  have h1 : jonesAt a (a + 1) * hdens t a * jonesAt a (a + 1) = jonesAt (n := 2) a (a + 1) := by
    have h := jonesAt_mul_mul_jonesAt (n := 2) (T := {a}) (a := a) (b := a + 1) (by simp)
      (by simp) (hdens_mem_loc t a)
    have h2 : cond ((({a} : Finset ℕ)).erase a) (hdens t a) = 1 := by
      unfold hdens
      rw [cond_diag (by simp), ← Complex.ofReal_add]
      have : (2 * (1 - wt t a) + 2 * wt t a : ℝ) = 2 := by ring
      rw [this]
      norm_num
    rw [h, h2, one_mul]
  unfold wjonesAt
  calc wroot t a * jonesAt a (a + 1) * wroot t a * (wroot t a * jonesAt a (a + 1) * wroot t a)
      = wroot t a * (jonesAt a (a + 1) * (wroot t a * wroot t a) * jonesAt a (a + 1)) *
          wroot t a := by simp only [mul_assoc]
    _ = wroot t a * jonesAt a (a + 1) * wroot t a := by rw [wroot_mul_wroot ht ht', h1]

/-- The weighted Jones projection of the sites `a`, `a + 1` implements the expectation that
integrates out the site `a` against the horizontal density. -/
theorem wjonesAt_mul_mul_wjonesAt {a : ℕ} (ha : a ∈ T) (hb : a + 1 ∉ T) {x : TensorTower 2}
    (hx : x ∈ loc 2 T) :
    wjonesAt t a * x * wjonesAt t a = cond (T.erase a) (x * hdens t a) * wjonesAt t a := by
  have hr : wroot t a ∈ loc 2 T :=
    loc_mono (Finset.singleton_subset_iff.2 ha) (wroot_mem_loc t a)
  have h1 := jonesAt_mul_mul_jonesAt (n := 2) ha hb (mul_mem (mul_mem hr hx) hr)
  have h2 : cond (T.erase a) (wroot t a * x * wroot t a) = cond (T.erase a) (x * hdens t a) := by
    rw [mul_assoc, ← cond_mul_comm_of_mem_loc (Finset.notMem_erase a T) (wroot_mem_loc t a),
      mul_assoc, wroot_mul_wroot ht ht']
  have h3 : wroot t a * cond (T.erase a) (x * hdens t a) =
      cond (T.erase a) (x * hdens t a) * wroot t a :=
    diag_commute (Finset.notMem_erase a T) _ _ (cond_mem_loc _ _)
  unfold wjonesAt
  calc wroot t a * jonesAt a (a + 1) * wroot t a * x *
        (wroot t a * jonesAt a (a + 1) * wroot t a)
      = wroot t a * (jonesAt a (a + 1) * (wroot t a * x * wroot t a) * jonesAt a (a + 1)) *
          wroot t a := by simp only [mul_assoc]
    _ = wroot t a * (cond (T.erase a) (x * hdens t a) * jonesAt a (a + 1)) * wroot t a := by
        rw [h1, h2]
    _ = cond (T.erase a) (x * hdens t a) * (wroot t a * jonesAt a (a + 1) * wroot t a) := by
        rw [← mul_assoc, h3]
        simp only [mul_assoc]

/-- The weighted Jones projection of the sites `a`, `a + 1` implements the expectation that
integrates out the site `a + 1` against the vertical density. -/
theorem wjonesAt_mul_mul_wjonesAt' {a : ℕ} (ha : a ∉ T) (hb : a + 1 ∈ T) {x : TensorTower 2}
    (hx : x ∈ loc 2 T) :
    wjonesAt t a * x * wjonesAt t a =
      cond (T.erase (a + 1)) (x * vdens t (a + 1)) * wjonesAt t a := by
  have hab : a ≠ a + 1 := by omega
  have hv : vdens t (a + 1) ∈ loc 2 T :=
    loc_mono (Finset.singleton_subset_iff.2 hb) (vdens_mem_loc t (a + 1))
  have h1 := jonesAt_mul_mul_jonesAt (n := 2) hb ha (mul_mem hx hv)
  rw [jonesAt_comm (a + 1) a] at h1
  have h2 : wroot t a * x = x * wroot t a := diag_commute ha _ _ hx
  have h3 : hdens t a * jonesAt a (a + 1) = vdens t (a + 1) * jonesAt a (a + 1) := by
    rw [vdens_succ]
    exact diag_mul_jonesAt hab _ _
  have h4 : wroot t a * cond (T.erase (a + 1)) (x * vdens t (a + 1)) =
      cond (T.erase (a + 1)) (x * vdens t (a + 1)) * wroot t a :=
    diag_commute (fun h => ha (Finset.mem_of_mem_erase h)) _ _ (cond_mem_loc _ _)
  unfold wjonesAt
  calc wroot t a * jonesAt a (a + 1) * wroot t a * x *
        (wroot t a * jonesAt a (a + 1) * wroot t a)
      = wroot t a * jonesAt a (a + 1) * (wroot t a * x) * wroot t a * jonesAt a (a + 1) *
          wroot t a := by simp only [mul_assoc]
    _ = wroot t a * (jonesAt a (a + 1) * x * (wroot t a * wroot t a * jonesAt a (a + 1))) *
          wroot t a := by
        rw [h2]
        simp only [mul_assoc]
    _ = wroot t a * (jonesAt a (a + 1) * (x * vdens t (a + 1)) * jonesAt a (a + 1)) *
          wroot t a := by
        rw [wroot_mul_wroot ht ht', h3]
        simp only [mul_assoc]
    _ = wroot t a * (cond (T.erase (a + 1)) (x * vdens t (a + 1)) * jonesAt a (a + 1)) *
          wroot t a := by rw [h1]
    _ = cond (T.erase (a + 1)) (x * vdens t (a + 1)) *
          (wroot t a * jonesAt a (a + 1) * wroot t a) := by
        rw [← mul_assoc, h4]
        simp only [mul_assoc]

/-- The product of the two entries of the root of the density, squared. -/
theorem sqrt_mul_sqrt_mul_self (a : ℕ) :
    (Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * wt t a)) *
      (Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * wt t a)) = 4 * (t * (1 - t)) := by
  have e0 : Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * (1 - wt t a)) = 2 * (1 - wt t a) :=
    Real.mul_self_sqrt (by have := wt_lt_one ht ht' a; linarith)
  have e1 : Real.sqrt (2 * wt t a) * Real.sqrt (2 * wt t a) = 2 * wt t a :=
    Real.mul_self_sqrt (by have := wt_pos ht ht' a; linarith)
  calc Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * wt t a) *
        (Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * wt t a))
      = (Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * (1 - wt t a))) *
          (Real.sqrt (2 * wt t a) * Real.sqrt (2 * wt t a)) := by ring
    _ = 4 * (wt t a * (1 - wt t a)) := by rw [e0, e1]; ring
    _ = 4 * (t * (1 - t)) := by rw [wt_mul]

omit ht ht' in
/-- The root of the density at the site `a`, moved to the site `a + 1`, times the root of the
density there, is a scalar. -/
theorem diag_mul_wroot_succ (a : ℕ) :
    diag (a + 1) (Real.sqrt (2 * (1 - wt t a)) : ℝ) (Real.sqrt (2 * wt t a) : ℝ) *
      wroot t (a + 1) =
        ((Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * wt t a) : ℝ) : ℂ) • 1 := by
  unfold wroot
  rw [wt_succ, sub_sub_cancel, diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_comm (Real.sqrt (2 * wt t a)), diag_same]

omit ht ht' in
/-- The root of the density at the site `a + 1` times the root of the density at the site `a`,
moved to the site `a + 1`, is a scalar. -/
theorem wroot_succ_mul_diag (a : ℕ) :
    wroot t (a + 1) *
      diag (a + 1) (Real.sqrt (2 * (1 - wt t a)) : ℝ) (Real.sqrt (2 * wt t a) : ℝ) =
        ((Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * wt t a) : ℝ) : ℂ) • 1 := by
  unfold wroot
  rw [wt_succ, sub_sub_cancel, diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_comm (Real.sqrt (2 * wt t a)), diag_same]

/-- The constant of the Temperley-Lieb relations. -/
theorem sqrt_mul_sqrt_mul_inv_sq (a : ℕ) :
    ((Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * wt t a) : ℝ) : ℂ) *
      ((Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * wt t a) : ℝ) : ℂ) * (2 : ℂ)⁻¹ ^ 2 =
        ((t * (1 - t) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, sqrt_mul_sqrt_mul_self ht ht' a]
  push_cast
  ring

/-- The Temperley-Lieb relation `e j e (j + 1) e j = t (1 - t) e j` for the weighted Jones
projections. -/
theorem wjonesAt_mul_wjonesAt_succ_mul_wjonesAt (a : ℕ) :
    wjonesAt t a * wjonesAt t (a + 1) * wjonesAt t a = ((t * (1 - t) : ℝ) : ℂ) • wjonesAt t a := by
  have hab : a ≠ a + 1 := by omega
  have h := conj_mul_conj_mul_conj (jonesAt_mul_diag hab _ _) (diag_mul_jonesAt hab _ _)
    (diag_mul_wroot_succ (t := t) a) (wroot_succ_mul_diag (t := t) a)
    (jonesAt_mul_jonesAt_succ_mul_jonesAt a)
  rw [sqrt_mul_sqrt_mul_inv_sq ht ht' a] at h
  exact h

/-- The Temperley-Lieb relation `e (j + 1) e j e (j + 1) = t (1 - t) e (j + 1)` for the weighted
Jones projections. -/
theorem wjonesAt_succ_mul_wjonesAt_mul_wjonesAt_succ (a : ℕ) :
    wjonesAt t (a + 1) * wjonesAt t a * wjonesAt t (a + 1) =
      ((t * (1 - t) : ℝ) : ℂ) • wjonesAt t (a + 1) := by
  have hab : a ≠ a + 1 := by omega
  have h := conj_mul_conj_mul_conj' (jonesAt_mul_diag hab _ _) (diag_mul_jonesAt hab _ _)
    (diag_mul_wroot_succ (t := t) a) (wroot_succ_mul_diag (t := t) a)
    (jonesAt_succ_mul_jonesAt_mul_jonesAt_succ a)
  rw [sqrt_mul_sqrt_mul_inv_sq ht ht' a] at h
  exact h

/-- The Markov condition for the horizontal state: integrating out the site `a + 1` of the
weighted Jones projection of the sites `a`, `a + 1` against the horizontal density gives
`t (1 - t)`. -/
theorem cond_wjonesAt_mul_hdens {a : ℕ} (ha : a ∈ S) (hb : a + 1 ∉ S) :
    cond S (wjonesAt t a * hdens t (a + 1)) = ((t * (1 - t) : ℝ) : ℂ) • 1 := by
  have hab : a ≠ a + 1 := by omega
  have h0 : 0 ≤ 2 * (1 - wt t a) := by have := wt_lt_one ht ht' a; linarith
  have h1 : 0 ≤ 2 * wt t a := by have := wt_pos ht ht' a; linarith
  have hr : wroot t a ∈ loc 2 S :=
    loc_mono (Finset.singleton_subset_iff.2 ha) (wroot_mem_loc t a)
  have hv : vdens t a * wroot t a ∈ loc 2 S :=
    loc_mono (Finset.singleton_subset_iff.2 ha)
      (mul_mem (vdens_mem_loc t a) (wroot_mem_loc t a))
  have h2 : wroot t a * hdens t (a + 1) = hdens t (a + 1) * wroot t a := by
    rw [hdens_succ]
    exact diag_commute_diag hab _ _ _ _
  have h3 : jonesAt a (a + 1) * hdens t (a + 1) = jonesAt a (a + 1) * vdens t a := by
    rw [hdens_succ]
    exact (jonesAt_mul_diag hab _ _).symm
  have h4 : wjonesAt t a * hdens t (a + 1) =
      wroot t a * jonesAt a (a + 1) * (vdens t a * wroot t a) := by
    unfold wjonesAt
    rw [mul_assoc, h2, ← mul_assoc, mul_assoc (wroot t a), h3]
    simp only [mul_assoc]
  have h5 : wroot t a * (vdens t a * wroot t a) = ((4 * (t * (1 - t)) : ℝ) : ℂ) • 1 := by
    unfold wroot vdens
    rw [diag_mul_diag, diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have e0 : Real.sqrt (2 * (1 - wt t a)) * (2 * wt t a * Real.sqrt (2 * (1 - wt t a))) =
        4 * (t * (1 - t)) := by
      calc Real.sqrt (2 * (1 - wt t a)) * (2 * wt t a * Real.sqrt (2 * (1 - wt t a)))
          = 2 * wt t a * (Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * (1 - wt t a))) := by
            ring
        _ = 4 * (wt t a * (1 - wt t a)) := by rw [Real.mul_self_sqrt h0]; ring
        _ = 4 * (t * (1 - t)) := by rw [wt_mul]
    have e1 : Real.sqrt (2 * wt t a) * (2 * (1 - wt t a) * Real.sqrt (2 * wt t a)) =
        4 * (t * (1 - t)) := by
      calc Real.sqrt (2 * wt t a) * (2 * (1 - wt t a) * Real.sqrt (2 * wt t a))
          = 2 * (1 - wt t a) * (Real.sqrt (2 * wt t a) * Real.sqrt (2 * wt t a)) := by ring
        _ = 4 * (wt t a * (1 - wt t a)) := by rw [Real.mul_self_sqrt h1]; ring
        _ = 4 * (t * (1 - t)) := by rw [wt_mul]
    rw [e0, e1, diag_same]
  have hc : ((2 : ℕ) : ℂ)⁻¹ ^ 2 * ((4 * (t * (1 - t)) : ℝ) : ℂ) = ((t * (1 - t) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h4, cond_mul_mul S hr hv, cond_jonesAt hab hb, mul_smul_comm, mul_one, smul_mul_assoc, h5,
    smul_smul, hc]

/-- The Markov condition for the vertical state: integrating out the site `a` of the weighted
Jones projection of the sites `a`, `a + 1` against the vertical density gives `t (1 - t)`. -/
theorem cond_wjonesAt_mul_vdens {a : ℕ} (ha : a ∉ S) (hb : a + 1 ∈ S) :
    cond S (wjonesAt t a * vdens t a) = ((t * (1 - t) : ℝ) : ℂ) • 1 := by
  have hab : a ≠ a + 1 := by omega
  have h0 : 0 ≤ 2 * (1 - wt t a) := by have := wt_lt_one ht ht' a; linarith
  have h1 : 0 ≤ 2 * wt t a := by have := wt_pos ht ht' a; linarith
  have hD : diag (a + 1) (Real.sqrt (2 * (1 - wt t a)) : ℝ) (Real.sqrt (2 * wt t a) : ℝ) ∈
      loc 2 S := diag_mem_loc_of_mem hb _ _
  have hw : diag (a + 1) ((Real.sqrt (2 * (1 - wt t a)) * (2 * wt t a) : ℝ) : ℂ)
      ((Real.sqrt (2 * wt t a) * (2 * (1 - wt t a)) : ℝ) : ℂ) ∈ loc 2 S :=
    diag_mem_loc_of_mem hb _ _
  have h2 : wroot t a * vdens t a = diag a ((Real.sqrt (2 * (1 - wt t a)) * (2 * wt t a) : ℝ) : ℂ)
      ((Real.sqrt (2 * wt t a) * (2 * (1 - wt t a)) : ℝ) : ℂ) := by
    unfold wroot vdens
    rw [diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have h3 : wjonesAt t a * vdens t a =
      diag (a + 1) (Real.sqrt (2 * (1 - wt t a)) : ℝ) (Real.sqrt (2 * wt t a) : ℝ) *
        jonesAt a (a + 1) *
        diag (a + 1) ((Real.sqrt (2 * (1 - wt t a)) * (2 * wt t a) : ℝ) : ℂ)
          ((Real.sqrt (2 * wt t a) * (2 * (1 - wt t a)) : ℝ) : ℂ) := by
    have h6 : wroot t a * jonesAt a (a + 1) =
        diag (a + 1) (Real.sqrt (2 * (1 - wt t a)) : ℝ) (Real.sqrt (2 * wt t a) : ℝ) *
          jonesAt a (a + 1) := diag_mul_jonesAt hab _ _
    unfold wjonesAt
    rw [mul_assoc, h2, mul_assoc, jonesAt_mul_diag hab, ← mul_assoc, h6]
  have h5 : diag (a + 1) (Real.sqrt (2 * (1 - wt t a)) : ℝ) (Real.sqrt (2 * wt t a) : ℝ) *
      diag (a + 1) ((Real.sqrt (2 * (1 - wt t a)) * (2 * wt t a) : ℝ) : ℂ)
        ((Real.sqrt (2 * wt t a) * (2 * (1 - wt t a)) : ℝ) : ℂ) =
      ((4 * (t * (1 - t)) : ℝ) : ℂ) • 1 := by
    rw [diag_mul_diag, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have e0 : Real.sqrt (2 * (1 - wt t a)) * (Real.sqrt (2 * (1 - wt t a)) * (2 * wt t a)) =
        4 * (t * (1 - t)) := by
      calc Real.sqrt (2 * (1 - wt t a)) * (Real.sqrt (2 * (1 - wt t a)) * (2 * wt t a))
          = 2 * wt t a * (Real.sqrt (2 * (1 - wt t a)) * Real.sqrt (2 * (1 - wt t a))) := by
            ring
        _ = 4 * (wt t a * (1 - wt t a)) := by rw [Real.mul_self_sqrt h0]; ring
        _ = 4 * (t * (1 - t)) := by rw [wt_mul]
    have e1 : Real.sqrt (2 * wt t a) * (Real.sqrt (2 * wt t a) * (2 * (1 - wt t a))) =
        4 * (t * (1 - t)) := by
      calc Real.sqrt (2 * wt t a) * (Real.sqrt (2 * wt t a) * (2 * (1 - wt t a)))
          = 2 * (1 - wt t a) * (Real.sqrt (2 * wt t a) * Real.sqrt (2 * wt t a)) := by ring
        _ = 4 * (wt t a * (1 - wt t a)) := by rw [Real.mul_self_sqrt h1]; ring
        _ = 4 * (t * (1 - t)) := by rw [wt_mul]
    rw [e0, e1, diag_same]
  have hc : ((2 : ℕ) : ℂ)⁻¹ ^ 2 * ((4 * (t * (1 - t)) : ℝ) : ℂ) = ((t * (1 - t) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h3, cond_mul_mul S hD hw, cond_jonesAt' hab ha, mul_smul_comm, mul_one, smul_mul_assoc, h5,
    smul_smul, hc]

/-- Right multiplication by a weighted Jones projection has the same rank, on an algebra that
contains the root of the density and its inverse, as right multiplication by the projection
onto the maximally entangled vector. -/
theorem finrank_map_mulRight_wjonesAt (A : StarSubalgebra ℂ (TensorTower 2)) {a : ℕ}
    (hr : wroot t a ∈ A) (hri : wrootInv t a ∈ A) :
    finrank ℂ (A.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (wjonesAt t a))) =
      finrank ℂ (A.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (jonesAt a (a + 1)))) := by
  let φ : TensorTower 2 ≃ₗ[ℂ] TensorTower 2 :=
    LinearEquiv.ofLinearMap (LinearMap.mulRight ℂ (wroot t a)) (LinearMap.mulRight ℂ (wrootInv t a))
      (LinearMap.ext fun x => by
        show x * wrootInv t a * wroot t a = x
        rw [mul_assoc, wrootInv_mul_wroot ht ht', mul_one])
      (LinearMap.ext fun x => by
        show x * wroot t a * wrootInv t a = x
        rw [mul_assoc, wroot_mul_wrootInv ht ht', mul_one])
  have hmap : A.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (wjonesAt t a)) =
      (A.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (jonesAt a (a + 1)))).map
        (φ : TensorTower 2 →ₗ[ℂ] TensorTower 2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x * wroot t a * jonesAt a (a + 1), ⟨x * wroot t a, A.mul_mem hx hr, rfl⟩, ?_⟩
      show x * wroot t a * jonesAt a (a + 1) * wroot t a = x * wjonesAt t a
      unfold wjonesAt
      simp only [mul_assoc]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x * wrootInv t a, A.mul_mem hx hri, ?_⟩
      show x * wrootInv t a * wjonesAt t a = x * jonesAt a (a + 1) * wroot t a
      unfold wjonesAt
      rw [mul_assoc x, ← mul_assoc (wrootInv t a), ← mul_assoc (wrootInv t a),
        wrootInv_mul_wroot ht ht', one_mul, ← mul_assoc]
  rw [hmap, LinearEquiv.finrank_map_eq]

end

/-! ### The weight `1/2` -/

/-- For `t = 1/2` every weight is `1/2`. -/
theorem wt_half (a : ℕ) : wt (1 / 2) a = 1 / 2 := by
  unfold wt
  split_ifs <;> norm_num

/-- For `t = 1/2` every horizontal density is the unit. -/
theorem hdens_half (a : ℕ) : hdens (1 / 2) a = 1 := by
  unfold hdens
  rw [wt_half]
  norm_num
  exact diag_one a

/-- For `t = 1/2` every vertical density is the unit. -/
theorem vdens_half (a : ℕ) : vdens (1 / 2) a = 1 := by
  unfold vdens
  rw [wt_half]
  norm_num
  exact diag_one a

/-- For `t = 1/2` the square root of every horizontal density is the unit. -/
theorem wroot_half (a : ℕ) : wroot (1 / 2) a = 1 := by
  unfold wroot
  rw [wt_half]
  norm_num
  exact diag_one a

/-- For the weight `1/2` the weighted Jones projections are the projections onto the maximally
entangled vectors. -/
theorem wjones_half : wjones (1 / 2) = jones 2 := by
  funext j
  unfold wjones jones wjonesAt
  by_cases hj : j = 0
  · rw [if_pos hj, if_pos hj]
  · rw [if_neg hj, if_neg hj, wroot_half, one_mul, mul_one, Nat.sub_add_cancel (by omega)]

end TensorTower
