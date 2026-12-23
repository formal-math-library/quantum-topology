import Canon.Lemmas.ModularData.TwistOrder
import Canon.Lemmas.ModularData.TwistOrderAssembly

/-!
# Characters of a fusion rule, their codegrees, and the orders of twists

Let `N : I → I → I → ℕ` be the structure constants of a commutative fusion rule with Frobenius
reciprocity on a finite label set.  A function `χ : I → k` is multiplicative for `N` when
`χ x * χ y = ∑ z, N x y z * χ z`; for a duality `dual` on the labels, its codegree is the number
`∑ x, χ x * χ (dual x)`.  This file proves, in this numerical language, the bound of
Etingof–Gelaki–Nikshych–Ostrik, Corollary 8.18.2 (i), on the orders of the twists of a
pre-modular category, using the modular data of its centre.

* `sq_sum_mul_smul_eq_zero_of_amv`: the computation of Vafa's theorem carried out with two
  weight functions `χ` and `e` in place of the dimension function.  Elements of a module that
  satisfy the Anderson–Moore–Vafa equations are annihilated by `(∑ x, e x * χ x) ^ 2 * χ m`.
  For units `T x` of a field of characteristic zero and a multiplicative `χ` this says that the
  order of `T m` divides `codegree ^ 2 * χ m` in the ring of algebraic integers
  (`isIntegral_sq_codegree_mul_div_orderOf_of_amv`).
* `codegree_ne_zero_and_isIntegral_div_codegree`: the codegree of a multiplicative function
  divides the global dimension `D` (a theorem of Ostrik).  The proof pushes `χ` forward along the
  multiplicity matrix of the forgetful functor from the centre, identifies the result with a row
  of the `S`-matrix of the centre, and counts its codegree in two ways.
* `exists_finset_sum_mul_dual_div_codegree`: the multiplicative functions obtained by
  restricting the rows of the `S`-matrix of the centre satisfy the second orthogonality
  relation.
* `isIntegral_pow_five_div_sq_orderOf_of_center`: the square of the order of `T m` divides
  `D ^ 5` (the three facts above, summed up by `isIntegral_pow_five_div_sq_of_sum_eq_one`).

The book deduces the bound from the divisibility of `D` by the squares of the dimensions, which
is available for modular categories only (in the category of representations of the symmetric
group on three letters `D = 6` and one dimension is `2`); the argument here replaces the
dimension function by all multiplicative functions.
-/

namespace ModularData

open Finset

section Module

variable {I R M : Type*} [Fintype I] [CommRing R] [AddCommGroup M] [Module R M]
variable {N : I → I → I → ℕ} {χ e : I → R} {τ : I → M}

/-- The Anderson–Moore–Vafa equations summed over the last label with weights `χ` and over the
first label with weights `e`, where `χ` is multiplicative for the structure constants and
`∑ i, e i * N i j p = e p * χ j`. -/
theorem amv_sum_first_fourth_of_weights
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : R) * χ z)
    (hkey : ∀ j p, ∑ i, e i * (N i j p : R) = e p * χ j)
    (hamv : ∀ i j m r, (∑ p, N i j p * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r) • τ p)
    (j m : I) :
    ((∑ x, e x * χ x) * (χ j * χ m)) • (τ j + τ m)
      = (∑ x, e x * χ x) • ∑ p, ((N j m p : R) * χ p) • τ p := by
  have h1 := fun i => amv_sum_fourth hχ hamv i j m
  have h2 : ∑ i, e i • ((χ i * χ j * χ m) • (τ i + τ j + τ m)
        + ∑ r, (χ r * ∑ p, (N i j p : R) * N p m r) • τ r)
      = ∑ i, e i • ∑ p, ((N i j p : R) * (χ p * χ m) + (N i m p : R) * (χ j * χ p)
          + (N j m p : R) * (χ i * χ p)) • τ p :=
    sum_congr rfl fun i _ => by rw [h1 i]
  have hL : ∑ i, e i • ((χ i * χ j * χ m) • (τ i + τ j + τ m)
        + ∑ r, (χ r * ∑ p, (N i j p : R) * N p m r) • τ r)
      = ∑ p, (e p * χ p * (χ j * χ m)) • τ p + ((∑ x, e x * χ x) * (χ j * χ m)) • (τ j + τ m)
        + ∑ p, (e p * χ p * (χ j * χ m)) • τ p := by
    have e1 : ∑ i, e i • ((χ i * χ j * χ m) • (τ i + τ j + τ m))
        = ∑ p, (e p * χ p * (χ j * χ m)) • τ p
          + ((∑ x, e x * χ x) * (χ j * χ m)) • (τ j + τ m) := by
      rw [sum_mul, sum_smul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_smul, add_assoc, smul_add]
      congr 2 <;> ring
    have e2 : ∑ i, e i • ∑ r, (χ r * ∑ p, (N i j p : R) * N p m r) • τ r
        = ∑ r, (e r * χ r * (χ j * χ m)) • τ r := by
      simp_rw [smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_smul]
      congr 1
      calc ∑ i, e i * (χ r * ∑ p, (N i j p : R) * N p m r)
          = ∑ i, ∑ p, χ r * (e i * (N i j p : R) * N p m r) := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun p _ => by ring
        _ = ∑ p, ∑ i, χ r * (e i * (N i j p : R) * N p m r) := sum_comm
        _ = χ r * ∑ p, (∑ i, e i * (N i j p : R)) * N p m r := by
            rw [mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [sum_mul, mul_sum]
        _ = χ r * (χ j * ∑ p, e p * (N p m r : R)) := by
            congr 1
            rw [mul_sum]
            exact sum_congr rfl fun p _ => by rw [hkey]; ring
        _ = e r * χ r * (χ j * χ m) := by
            rw [hkey]
            ring
    calc ∑ i, e i • ((χ i * χ j * χ m) • (τ i + τ j + τ m)
          + ∑ r, (χ r * ∑ p, (N i j p : R) * N p m r) • τ r)
        = ∑ i, e i • ((χ i * χ j * χ m) • (τ i + τ j + τ m))
          + ∑ i, e i • ∑ r, (χ r * ∑ p, (N i j p : R) * N p m r) • τ r := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => smul_add _ _ _
      _ = ∑ p, (e p * χ p * (χ j * χ m)) • τ p + ((∑ x, e x * χ x) * (χ j * χ m)) • (τ j + τ m)
          + ∑ p, (e p * χ p * (χ j * χ m)) • τ p := by
          rw [e1, e2]
  have hR : ∑ i, e i • ∑ p, ((N i j p : R) * (χ p * χ m) + (N i m p : R) * (χ j * χ p)
          + (N j m p : R) * (χ i * χ p)) • τ p
      = ∑ p, (e p * χ p * (χ j * χ m)) • τ p + ∑ p, (e p * χ p * (χ j * χ m)) • τ p
        + (∑ x, e x * χ x) • ∑ p, ((N j m p : R) * χ p) • τ p := by
    simp_rw [smul_sum, smul_smul]
    rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_smul, ← add_smul, ← add_smul]
    congr 1
    calc ∑ i, e i * ((N i j p : R) * (χ p * χ m) + (N i m p : R) * (χ j * χ p)
          + (N j m p : R) * (χ i * χ p))
        = (∑ i, e i * (N i j p : R)) * (χ p * χ m) + (∑ i, e i * (N i m p : R)) * (χ j * χ p)
          + (∑ i, e i * χ i) * ((N j m p : R) * χ p) := by
          simp_rw [sum_mul]
          rw [← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ = e p * χ p * (χ j * χ m) + e p * χ p * (χ j * χ m)
          + (∑ x, e x * χ x) * ((N j m p : R) * χ p) := by
          rw [hkey, hkey]
          ring
  rw [hL, hR, add_right_comm] at h2
  exact add_left_cancel h2

/-- Vafa's computation with two weights: elements `τ x` of a module that satisfy the
Anderson–Moore–Vafa equations are annihilated by `(∑ x, e x * χ x) ^ 2 * χ m`, for any function
`χ` that is multiplicative for the structure constants and any function `e` with
`∑ i, e i * N i j p = e p * χ j`. -/
theorem sq_sum_mul_smul_eq_zero_of_amv
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : R) * χ z)
    (hkey : ∀ j p, ∑ i, e i * (N i j p : R) = e p * χ j)
    (hamv : ∀ i j m r, (∑ p, N i j p * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r) • τ p)
    (m : I) :
    ((∑ x, e x * χ x) ^ 2 * χ m) • τ m = 0 := by
  have h1 := fun j => amv_sum_first_fourth_of_weights hχ hkey hamv j m
  have h2 : ∑ j, e j • (((∑ x, e x * χ x) * (χ j * χ m)) • (τ j + τ m))
      = ∑ j, e j • ((∑ x, e x * χ x) • ∑ p, ((N j m p : R) * χ p) • τ p) :=
    sum_congr rfl fun j _ => by rw [h1 j]
  have hL : ∑ j, e j • (((∑ x, e x * χ x) * (χ j * χ m)) • (τ j + τ m))
      = ∑ p, ((∑ x, e x * χ x) * (e p * χ p * χ m)) • τ p
        + ((∑ x, e x * χ x) ^ 2 * χ m) • τ m := by
    have e0 : (∑ x, e x * χ x) ^ 2 * χ m
        = ∑ j, e j * ((∑ x, e x * χ x) * (χ j * χ m)) := by
      have e' : ∀ j, e j * ((∑ x, e x * χ x) * (χ j * χ m))
          = e j * χ j * ((∑ x, e x * χ x) * χ m) := fun j => by ring
      simp_rw [e']
      rw [← sum_mul]
      ring
    rw [e0, sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_add]
    congr 2
    ring
  have hR : ∑ j, e j • ((∑ x, e x * χ x) • ∑ p, ((N j m p : R) * χ p) • τ p)
      = ∑ p, ((∑ x, e x * χ x) * (e p * χ p * χ m)) • τ p := by
    have e0 : ∀ p, ∑ j, e j * ((∑ x, e x * χ x) * ((N j m p : R) * χ p))
        = (∑ x, e x * χ x) * (e p * χ p * χ m) := by
      intro p
      have e' : ∀ j, e j * ((∑ x, e x * χ x) * ((N j m p : R) * χ p))
          = e j * (N j m p : R) * ((∑ x, e x * χ x) * χ p) := fun j => by ring
      simp_rw [e']
      rw [← sum_mul, hkey]
      ring
    calc ∑ j, e j • ((∑ x, e x * χ x) • ∑ p, ((N j m p : R) * χ p) • τ p)
        = ∑ j, ∑ p, (e j * ((∑ x, e x * χ x) * ((N j m p : R) * χ p))) • τ p := by
          refine sum_congr rfl fun j _ => ?_
          rw [smul_sum, smul_sum]
          exact sum_congr rfl fun p _ => by rw [smul_smul, smul_smul, mul_assoc]
      _ = ∑ p, (∑ j, e j * ((∑ x, e x * χ x) * ((N j m p : R) * χ p))) • τ p := by
          rw [sum_comm]
          exact sum_congr rfl fun p _ => by rw [sum_smul]
      _ = ∑ p, ((∑ x, e x * χ x) * (e p * χ p * χ m)) • τ p :=
          sum_congr rfl fun p _ => by rw [e0 p]
  rw [hL, hR] at h2
  exact add_left_cancel
    (a := ∑ p, ((∑ x, e x * χ x) * (e p * χ p * χ m)) • τ p) (by rw [h2, add_zero])

end Module

section Units

open TensorProduct

variable {I k : Type*} [Fintype I] [Field k] [CharZero k]
variable {N : I → I → I → ℕ} {χ e : I → k} {T : I → kˣ}

/-- Let `R` be a subring of a field of characteristic zero that is finitely generated as a
`ℤ`-module, `a` an element of `R` and `u` a unit of the field.  If `a ⊗ u` vanishes in
`R ⊗ kˣ`, then `a` divided by the order of `u` is integral over `ℤ`. -/
theorem isIntegral_div_orderOf_of_tmul_eq_zero (R : Subalgebra ℤ k)
    (hfg : (Subalgebra.toSubmodule R).FG) (a : R) (u : kˣ)
    (h : a ⊗ₜ[ℤ] Additive.ofMul u = 0) :
    IsIntegral ℤ ((a : k) / (orderOf u : k)) := by
  classical
  by_cases ha0 : a = 0
  · rw [ha0, ZeroMemClass.coe_zero, zero_div]
    exact isIntegral_zero
  have : Module.Finite ℤ R := .of_fg hfg
  have : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  have hφ : ∀ φ : R →ₗ[ℤ] ℤ, u ^ φ a = 1 := by
    intro φ
    have h' := congrArg (TensorProduct.lift ((LinearMap.lsmul ℤ (Additive kˣ)).comp φ)) h
    rw [TensorProduct.lift.tmul, map_zero] at h'
    simpa [← ofMul_zpow] using h'
  let b := Module.Free.chooseBasis ℤ R
  have hcoord : ∀ i, u ^ b.repr a i = 1 := fun i => hφ (b.coord i)
  obtain ⟨i0, hi0⟩ : ∃ i, b.repr a i ≠ 0 := by
    by_contra hall
    refine ha0 (b.repr.injective ?_)
    ext i
    by_contra hi
    exact hall ⟨i, by simpa using hi⟩
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_zpow_eq_one.mpr ⟨_, hi0, hcoord i0⟩
  have hdvd : ∀ i, (orderOf u : ℤ) ∣ b.repr a i := fun i =>
    orderOf_dvd_iff_zpow_eq_one.mpr (hcoord i)
  choose c hc using hdvd
  have haa' : a = (orderOf u : ℤ) • ∑ i, c i • b i := by
    rw [← b.sum_repr a, smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul, ← hc i]
  have hn0 : ((orderOf u : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr hfin.orderOf_pos.ne'
  have hquot : (a : k) / (orderOf u : k) = ((∑ i, c i • b i : R) : k) := by
    have hcast : (((orderOf u : ℤ) • ∑ i, c i • b i : R) : k)
        = (orderOf u : k) * ((∑ i, c i • b i : R) : k) := by
      simp
    rw [haa', hcast, mul_div_cancel_left₀ _ hn0]
  rw [hquot]
  exact IsIntegral.of_mem_of_fg R hfg _ (∑ i, c i • b i : R).2

/-- Vafa's theorem with two weights: let the units `T x` of a field of characteristic zero
satisfy the Anderson–Moore–Vafa equations, let `χ` be multiplicative for the structure constants
and let `e` satisfy `∑ i, e i * N i j p = e p * χ j`, both with values integral over `ℤ`.  Then
the order of `T m` divides `(∑ x, e x * χ x) ^ 2 * χ m` in the ring of algebraic integers. -/
theorem isIntegral_sq_sum_mul_div_orderOf_of_amv
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z)
    (hkey : ∀ j p, ∑ i, e i * (N i j p : k) = e p * χ j)
    (hintχ : ∀ x, IsIntegral ℤ (χ x)) (hinte : ∀ x, IsIntegral ℤ (e x))
    (hamv : ∀ i j m r, (T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
      = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r))
    (m : I) :
    IsIntegral ℤ ((∑ x, e x * χ x) ^ 2 * χ m / (orderOf (T m) : k)) := by
  classical
  -- the ring generated by the values of `χ` and `e`, a `ℤ`-module of finite type
  let R : Subalgebra ℤ k := Algebra.adjoin ℤ (Set.range χ ∪ Set.range e)
  have hfg : (Subalgebra.toSubmodule R).FG := by
    refine fg_adjoin_of_finite ((Set.finite_range χ).union (Set.finite_range e)) ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact hintχ x
    · exact hinte x
  let χR : I → R := fun x =>
    ⟨χ x, Algebra.subset_adjoin (Or.inl (Set.mem_range_self x))⟩
  let eR : I → R := fun x =>
    ⟨e x, Algebra.subset_adjoin (Or.inr (Set.mem_range_self x))⟩
  let τ : I → R ⊗[ℤ] Additive kˣ := fun x => (1 : R) ⊗ₜ[ℤ] Additive.ofMul (T x)
  have hχR : ∀ x y, χR x * χR y = ∑ z, (N x y z : R) * χR z := by
    intro x y
    apply Subtype.ext
    simpa [χR] using hχ x y
  have hkeyR : ∀ j p, ∑ i, eR i * (N i j p : R) = eR p * χR j := by
    intro j p
    apply Subtype.ext
    simpa [χR, eR] using hkey j p
  have hamv' : ∀ i j m r, (∑ p, N i j p * N p m r) • (τ i + τ j + τ m + τ r)
      = ∑ p, (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r) • τ p := by
    intro i j m r
    have h := congrArg (fun u => (1 : R) ⊗ₜ[ℤ] Additive.ofMul u) (hamv i j m r)
    simp only [ofMul_pow, ofMul_mul, ofMul_prod, tmul_add, tmul_sum, tmul_smul] at h
    simpa [τ] using h
  have key := sq_sum_mul_smul_eq_zero_of_amv hχR hkeyR hamv' m
  have hak : (((∑ x, eR x * χR x) ^ 2 * χR m : R) : k) = (∑ x, e x * χ x) ^ 2 * χ m := by
    simp [χR, eR]
  have hat : ((∑ x, eR x * χR x) ^ 2 * χR m) ⊗ₜ[ℤ] Additive.ofMul (T m) = 0 := by
    rw [← key, smul_tmul', smul_eq_mul, mul_one]
  rw [← hak]
  exact isIntegral_div_orderOf_of_tmul_eq_zero R hfg _ (T m) hat

end Units

section Characters

variable {I k : Type*} [Fintype I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {χ : I → k}

omit [Fintype I] in
/-- The structure constants of a commutative fusion rule with Frobenius reciprocity are
invariant under the duality applied to all three labels. -/
theorem fusion_dual_dual_dual
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z) (x y z : I) :
    N (dual x) (dual y) (dual z) = N x y z := by
  rw [hcomm x y z, hfrob y x z, hcomm z (dual x) y, hfrob (dual x) z y,
    hcomm y (dual z) (dual x), hfrob (dual z) y (dual x)]

/-- If `χ` is multiplicative for the structure constants, so is `χ ∘ dual`. -/
theorem dual_mul_dual_eq_sum
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (x y : I) :
    χ (dual x) * χ (dual y) = ∑ z, (N x y z : k) * χ (dual z) := by
  rw [hχ]
  rw [← Equiv.sum_comp hdual.toPerm]
  refine sum_congr rfl fun z _ => ?_
  rw [Function.Involutive.coe_toPerm, fusion_dual_dual_dual hfrob hcomm]

/-- Frobenius reciprocity for a multiplicative function: the sum of `χ (dual i) * N i j p` over
`i` is `χ (dual p) * χ j`. -/
theorem sum_dual_mul_fusion
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (j p : I) :
    ∑ i, χ (dual i) * (N i j p : k) = χ (dual p) * χ j := by
  have h := dual_mul_dual_eq_sum hdual hfrob hcomm hχ p (dual j)
  rw [hdual j] at h
  rw [h]
  exact sum_congr rfl fun i _ => by rw [hfrob i j p, mul_comm]

end Characters

section Codegree

variable {I k : Type*} [Fintype I] [Field k] [CharZero k]
variable {N : I → I → I → ℕ} {dual : I → I} {χ : I → k} {T : I → kˣ}

/-- Vafa's theorem for a character: let the units `T x` of a field of characteristic zero
satisfy the Anderson–Moore–Vafa equations and let `χ` be a nonzero function that is
multiplicative for the structure constants.  Then the order of `T m` divides
`(∑ x, χ x * χ (dual x)) ^ 2 * χ m` in the ring of algebraic integers. -/
theorem isIntegral_sq_codegree_mul_div_orderOf_of_amv
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (hχ0 : χ ≠ 0)
    (hamv : ∀ i j m r, (T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
      = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r))
    (m : I) :
    IsIntegral ℤ ((∑ x, χ x * χ (dual x)) ^ 2 * χ m / (orderOf (T m) : k)) := by
  have hint : ∀ x, IsIntegral ℤ (χ x) := isIntegral_of_mul_eq_sum hχ hχ0
  have h := isIntegral_sq_sum_mul_div_orderOf_of_amv (e := fun x => χ (dual x)) hχ
    (sum_dual_mul_fusion hdual hfrob hcomm hχ) hint (fun x => hint (dual x)) hamv m
  have hsum : ∑ x, χ (dual x) * χ x = ∑ x, χ x * χ (dual x) :=
    sum_congr rfl fun x _ => mul_comm _ _
  rwa [hsum] at h

/-- Vafa's theorem for a character, at the dual label: the order of `T m` divides
`(∑ x, χ x * χ (dual x)) ^ 2 * χ (dual m)` in the ring of algebraic integers. -/
theorem isIntegral_sq_codegree_mul_dual_div_orderOf_of_amv
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (hχ0 : χ ≠ 0)
    (hamv : ∀ i j m r, (T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
      = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r))
    (m : I) :
    IsIntegral ℤ ((∑ x, χ x * χ (dual x)) ^ 2 * χ (dual m) / (orderOf (T m) : k)) := by
  have hχ0' : (fun x => χ (dual x)) ≠ 0 := by
    intro h0
    refine hχ0 (funext fun x => ?_)
    have h1 := congrFun h0 (dual x)
    rwa [hdual x] at h1
  have h := isIntegral_sq_codegree_mul_div_orderOf_of_amv (χ := fun x => χ (dual x)) hdual hfrob
    hcomm (dual_mul_dual_eq_sum hdual hfrob hcomm hχ) hχ0' hamv m
  have hsum : ∑ x, χ (dual x) * χ (dual (dual x)) = ∑ x, χ x * χ (dual x) :=
    (Equiv.sum_comp hdual.toPerm fun x => χ x * χ (dual x))
  rwa [hsum] at h

end Codegree

section Centre

variable {I J k : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I}
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {S : Matrix J J k} {dJ : J → k}
variable {Fm : J → I → ℕ}

/-- For an invertible `S`-matrix, every nonzero function that is multiplicative for the
structure constants is one of the functions `z ↦ S j z / d j`. -/
theorem exists_eq_S_div_of_mul_eq_sum (hdet : IsUnit S.det)
    (hdualJ : Function.Involutive dualJ)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w)
    (hdJ : ∀ x, dJ x ≠ 0)
    {ψ : J → k} (hψ : ∀ x y, ψ x * ψ y = ∑ z, (M x y z : k) * ψ z) (hψ0 : ψ ≠ 0) :
    ∃ j, ∀ z, ψ z = S j z / dJ j := by
  by_contra hne
  have h0 : ∀ j, ∑ x, S j x * ψ (dualJ x) = 0 := by
    intro j
    have hnej : (fun z => S j z / dJ j) ≠ ψ := fun h =>
      hne ⟨j, fun z => (congrFun h z).symm⟩
    have h1 := sum_mul_dual_eq_zero_of_ne hdualJ hfrobJ hcommJ (div_mul_div_eq_sum hS hdJ j) hψ
      hnej
    have h2 : ∑ x, S j x * ψ (dualJ x) = dJ j * ∑ x, S j x / dJ j * ψ (dualJ x) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have hj := hdJ j
      field_simp
    rw [h2, h1, mul_zero]
  have hv : S.mulVec (fun x => ψ (dualJ x)) = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct] using h0 j
  have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero hv
  refine hψ0 (funext fun z => ?_)
  have h3 := congrFun hv0 (dualJ z)
  simpa [hdualJ z] using h3

/-- For an invertible `S`-matrix, the function `z ↦ S j z / d j` has codegree
`(∑ x, d x ^ 2) / d j ^ 2`. -/
theorem sum_S_div_mul_S_dual_div (hdet : IsUnit S.det)
    (hdualJ : Function.Involutive dualJ)
    (hM1 : ∀ y, M y (dualJ y) oneJ = 1)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x oneJ = dJ x)
    (hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y)
    (hdJ : ∀ x, dJ x ≠ 0) (hdJdual : ∀ x, dJ (dualJ x) = dJ x) (hdJ1 : dJ oneJ = 1) (j : J) :
    ∑ z, S j z / dJ j * (S j (dualJ z) / dJ j) = (∑ x, dJ x ^ 2) / dJ j ^ 2 := by
  have h1 : (S * S) j (dualJ j) = ∑ x, dJ x ^ 2 := by
    rw [S_mul_S_apply hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone hSdual hdJ hdJdual hdJ1,
      if_pos (hdualJ j).symm]
  rw [← h1, Matrix.mul_apply, sum_div]
  refine sum_congr rfl fun y _ => ?_
  have h3 : S y (dualJ j) = S j (dualJ y) := by
    have h4 := hSdual j (dualJ y)
    rw [hdualJ y] at h4
    rw [hsymm y (dualJ j), h4]
  rw [h3, div_mul_div_comm, sq]

omit [DecidableEq J] in
/-- The push-forward of a multiplicative function along a multiplicity matrix that is compatible
with the products is multiplicative. -/
theorem pushforward_mul_eq_sum
    (hFmul : ∀ z z' x, ∑ w, M z z' w * Fm w x = ∑ x₁, ∑ x₂, Fm z x₁ * Fm z' x₂ * N x₁ x₂ x)
    {χ : I → k} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (z z' : J) :
    (∑ x, (Fm z x : k) * χ x) * (∑ x, (Fm z' x : k) * χ x)
      = ∑ w, (M z z' w : k) * ∑ x, (Fm w x : k) * χ x := by
  have hcast : ∀ x, ∑ w, (M z z' w : k) * (Fm w x : k)
      = ∑ x₁, ∑ x₂, (Fm z x₁ : k) * (Fm z' x₂ : k) * (N x₁ x₂ x : k) := by
    intro x
    have h := congrArg (Nat.cast : ℕ → k) (hFmul z z' x)
    push_cast at h
    exact h
  calc (∑ x, (Fm z x : k) * χ x) * (∑ x, (Fm z' x : k) * χ x)
      = ∑ x₁, ∑ x₂, (Fm z x₁ : k) * (Fm z' x₂ : k) * (χ x₁ * χ x₂) := by
        rw [sum_mul_sum]
        exact sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => by ring
    _ = ∑ x₁, ∑ x₂, ∑ x, (Fm z x₁ : k) * (Fm z' x₂ : k) * (N x₁ x₂ x : k) * χ x := by
        refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => ?_
        rw [hχ, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = ∑ x, (∑ x₁, ∑ x₂, (Fm z x₁ : k) * (Fm z' x₂ : k) * (N x₁ x₂ x : k)) * χ x := by
        symm
        simp_rw [sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x₁ _ => sum_comm
    _ = ∑ x, (∑ w, (M z z' w : k) * (Fm w x : k)) * χ x :=
        sum_congr rfl fun x _ => by rw [hcast x]
    _ = ∑ w, (M z z' w : k) * ∑ x, (Fm w x : k) * χ x := by
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by ring

omit [DecidableEq J] in
/-- The count behind the integrality of the codegrees: for a multiplicity matrix `Fm` that is
compatible with the dualities and satisfies the induction identity
`∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y`, the codegree of the push-forward of
a multiplicative function `χ` is the square of the codegree of `χ`. -/
theorem sum_pushforward_mul_pushforward_dual
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hFdual : ∀ z x, Fm (dualJ z) (dual x) = Fm z x)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y)
    {χ : I → k} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) :
    ∑ z, (∑ x, (Fm z x : k) * χ x) * (∑ x, (Fm (dualJ z) x : k) * χ x)
      = (∑ x, χ x * χ (dual x)) ^ 2 := by
  have hχ' := dual_mul_dual_eq_sum hdual hfrob hcomm hχ
  have step1 : ∀ z, ∑ y, (Fm (dualJ z) y : k) * χ y = ∑ y, (Fm z y : k) * χ (dual y) := by
    intro z
    rw [← Equiv.sum_comp hdual.toPerm]
    exact sum_congr rfl fun y _ => by rw [Function.Involutive.coe_toPerm, hFdual]
  have hcast : ∀ x y, ∑ z, (Fm z x : k) * (Fm z y : k)
      = ∑ t, ∑ u, (N (dual t) x u : k) * (N u t y : k) := by
    intro x y
    have h := congrArg (Nat.cast : ℕ → k) (hFind x y)
    push_cast at h
    exact h
  calc ∑ z, (∑ x, (Fm z x : k) * χ x) * (∑ x, (Fm (dualJ z) x : k) * χ x)
      = ∑ z, ∑ x, ∑ y, (Fm z x : k) * (Fm z y : k) * (χ x * χ (dual y)) := by
        refine sum_congr rfl fun z _ => ?_
        rw [step1 z, sum_mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, (∑ z, (Fm z x : k) * (Fm z y : k)) * (χ x * χ (dual y)) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => by rw [sum_mul]
    _ = ∑ x, ∑ y, ∑ t, ∑ u, (N (dual t) x u : k) * (N u t y : k) * (χ x * χ (dual y)) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [hcast x y, sum_mul]
        exact sum_congr rfl fun t _ => by rw [sum_mul]
    _ = ∑ x, ∑ t, ∑ u, (N (dual t) x u : k) * χ x * ∑ y, (N u t y : k) * χ (dual y) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ t, χ x * χ (dual t) * ∑ u, (N (dual t) x u : k) * χ (dual u) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [← hχ' u t]
        ring
    _ = ∑ x, ∑ t, χ x * χ (dual x) * (χ t * χ (dual t)) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
        rw [← hχ' (dual t) x, hdual t]
        ring
    _ = (∑ x, χ x * χ (dual x)) ^ 2 := by
        rw [sq, sum_mul_sum]

/-- Integrality of the codegrees (a theorem of Ostrik for the characters of a fusion rule).  Let
`N` be a commutative fusion rule with Frobenius reciprocity on `I`, and let `M`, `S`, `dJ` be
modular data on a second label set `J` (the centre), with `∑ z, dJ z ^ 2 = D ^ 2`.  Let `Fm` be a
matrix of multiplicities (the forgetful functor) that respects units, duals and products and
satisfies the induction identity.  Then for every function `χ` that is multiplicative for `N`
and takes the value `1` at the unit label, the codegree `∑ x, χ x * χ (dual x)` is nonzero and
divides `D` in the ring of algebraic integers. -/
theorem codegree_ne_zero_and_isIntegral_div_codegree
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hdet : IsUnit S.det)
    (hdualJ : Function.Involutive dualJ)
    (hM1 : ∀ y, M y (dualJ y) oneJ = 1)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x oneJ = dJ x)
    (hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y)
    (hdJ : ∀ x, dJ x ≠ 0) (hdJdual : ∀ x, dJ (dualJ x) = dJ x) (hdJ1 : dJ oneJ = 1)
    (hFone : Fm oneJ one = 1) (hFone' : ∀ x, x ≠ one → Fm oneJ x = 0)
    (hFdual : ∀ z x, Fm (dualJ z) (dual x) = Fm z x)
    (hFmul : ∀ z z' x, ∑ w, M z z' w * Fm w x = ∑ x₁, ∑ x₂, Fm z x₁ * Fm z' x₂ * N x₁ x₂ x)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y)
    {D : k} (hD : ∑ z, dJ z ^ 2 = D ^ 2)
    {χ : I → k} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (hχ1 : χ one = 1) :
    ∑ x, χ x * χ (dual x) ≠ 0 ∧ IsIntegral ℤ (D / ∑ x, χ x * χ (dual x)) := by
  -- the push-forward of `χ` is a nonzero multiplicative function on `J`, hence a row of `S`
  have hψ1 : ∑ x, (Fm oneJ x : k) * χ x = 1 := by
    rw [sum_eq_single one (fun x _ hx => by rw [hFone' x hx, Nat.cast_zero, zero_mul])
      (fun h => absurd (mem_univ one) h), hFone, Nat.cast_one, one_mul, hχ1]
  have hψ0 : (fun z => ∑ x, (Fm z x : k) * χ x) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 oneJ
    rw [Pi.zero_apply] at h1
    rw [hψ1] at h1
    exact one_ne_zero h1
  obtain ⟨j, hj⟩ := exists_eq_S_div_of_mul_eq_sum hdet hdualJ hfrobJ hcommJ hS hdJ
    (pushforward_mul_eq_sum hFmul hχ) hψ0
  -- the codegree of that row, computed in two ways
  have hcount := sum_pushforward_mul_pushforward_dual (dualJ := dualJ) hdual hfrob hcomm hFdual
    hFind hχ
  have hrow := sum_S_div_mul_S_dual_div hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone hSdual hdJ
    hdJdual hdJ1 j
  have hsq : (∑ x, χ x * χ (dual x)) ^ 2 = D ^ 2 / dJ j ^ 2 := by
    rw [← hcount, ← hD, ← hrow]
    exact sum_congr rfl fun z _ => by rw [hj z, hj (dualJ z)]
  have hD0 : D ≠ 0 := by
    have h := sum_dim_sq_ne_zero hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone hSdual hdJ hdJdual
      hdJ1
    rw [hD] at h
    exact fun h0 => h (by rw [h0]; ring)
  have hf0 : ∑ x, χ x * χ (dual x) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    have h1 : D ^ 2 / dJ j ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hD0) (pow_ne_zero 2 (hdJ j))
    exact h1 (by rw [← hsq]; ring)
  refine ⟨hf0, IsIntegral.of_pow (n := 2) (by norm_num) ?_⟩
  have h2 : (D / ∑ x, χ x * χ (dual x)) ^ 2 = dJ j ^ 2 := by
    have hj0 := hdJ j
    rw [div_pow, hsq]
    field_simp
  rw [h2]
  exact (isIntegral_dim hS hsymm hone hdJ1 j).pow 2

end Centre

section Completeness

variable {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I}
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {S : Matrix J J k} {dJ : J → k}
variable {g : I → J}

omit [DecidableEq I] in
/-- The rows of an `S`-matrix on `J`, divided by the dimensions and restricted along an
injective map `g : I → J` that is compatible with the structure constants, are multiplicative
for the structure constants on `I`. -/
theorem S_comp_div_mul_eq_sum
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w)
    (hdJ : ∀ x, dJ x ≠ 0) (hg : Function.Injective g)
    (hgmul : ∀ x y c, M (g x) (g y) (g c) = N x y c)
    (hgmul' : ∀ x y w, w ∉ Set.range g → M (g x) (g y) w = 0) (j : J) (x y : I) :
    S j (g x) / dJ j * (S j (g y) / dJ j) = ∑ c, (N x y c : k) * (S j (g c) / dJ j) := by
  rw [div_mul_div_eq_sum hS hdJ j (g x) (g y),
    ← sum_subset (subset_univ (univ.image g))]
  · rw [sum_image fun a _ b _ h => hg h]
    exact sum_congr rfl fun c _ => by rw [hgmul]
  · intro w _ hw
    have hw' : w ∉ Set.range g := by
      rintro ⟨c, rfl⟩
      exact hw (mem_image_of_mem g (mem_univ c))
    rw [hgmul' x y w hw', Nat.cast_zero, zero_mul]

omit [Fintype I] in
/-- The square of an invertible `S`-matrix on `J`, read along an injective map `g : I → J`
that commutes with the dualities: the restricted rows, with weights `d j ^ 2 / ∑ z, d z ^ 2`,
satisfy the second orthogonality relation on `I`. -/
theorem sum_sq_div_mul_S_comp_div_mul_S_comp_dual_div (hdet : IsUnit S.det)
    (hdualJ : Function.Involutive dualJ)
    (hM1 : ∀ y, M y (dualJ y) oneJ = 1)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x oneJ = dJ x)
    (hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y)
    (hdJ : ∀ x, dJ x ≠ 0) (hdJdual : ∀ x, dJ (dualJ x) = dJ x) (hdJ1 : dJ oneJ = 1)
    (hg : Function.Injective g) (hgdual : ∀ x, g (dual x) = dualJ (g x)) (x y : I) :
    ∑ j, dJ j ^ 2 / (∑ z, dJ z ^ 2) * (S j (g x) / dJ j) * (S j (g (dual y)) / dJ j)
      = if x = y then 1 else 0 := by
  have hD := sum_dim_sq_ne_zero hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone hSdual hdJ hdJdual
    hdJ1
  have h1 : ∑ j, dJ j ^ 2 / (∑ z, dJ z ^ 2) * (S j (g x) / dJ j) * (S j (g (dual y)) / dJ j)
      = (S * S) (g x) (dualJ (g y)) / ∑ z, dJ z ^ 2 := by
    rw [Matrix.mul_apply, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have hj := hdJ j
    rw [hgdual y, hsymm (g x) j]
    field_simp
  rw [h1, S_mul_S_apply hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone hSdual hdJ hdJdual hdJ1,
    hdualJ (g y)]
  by_cases hxy : x = y
  · rw [if_pos hxy, if_pos (congrArg g hxy), div_self hD]
  · rw [if_neg hxy, if_neg fun h => hxy (hg h), zero_div]

open Classical in
/-- Let `ψ i` be a finite family of functions that are multiplicative for a commutative fusion
rule with Frobenius reciprocity, with weights `w i` for which the second orthogonality relation
holds.  Then every multiplicative function `χ` with value `1` at the unit label occurs in the
family, and the weights of its occurrences add up to the inverse of its codegree. -/
theorem sum_filter_mul_codegree_eq_one {ι : Type*} [Fintype ι]
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    {ψ : ι → I → k} {w : ι → k}
    (hψ : ∀ i x y, ψ i x * ψ i y = ∑ z, (N x y z : k) * ψ i z)
    (horth : ∀ x, ∑ i, w i * ψ i one * ψ i (dual x) = if one = x then 1 else 0)
    {χ : I → k} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) (hχ1 : χ one = 1) :
    (∑ i with ψ i = χ, w i) * ∑ x, χ x * χ (dual x) = 1 := by
  have h1 : ∀ i, ∑ y, χ y * ψ i (dual y) = if ψ i = χ then ∑ x, χ x * χ (dual x) else 0 := by
    intro i
    split_ifs with hi
    · rw [hi]
    · exact sum_mul_dual_eq_zero_of_ne hdual hfrob hcomm hχ (hψ i) fun h => hi h.symm
  calc (∑ i with ψ i = χ, w i) * ∑ x, χ x * χ (dual x)
      = ∑ i, w i * ψ i one * ∑ y, χ y * ψ i (dual y) := by
        rw [sum_filter, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [h1 i]
        split_ifs with hi
        · rw [hi, hχ1, mul_one]
        · rw [zero_mul, mul_zero]
    _ = ∑ y, χ y * ∑ i, w i * ψ i one * ψ i (dual y) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
    _ = 1 := by
        simp_rw [horth]
        rw [sum_eq_single one (fun y _ hy => by rw [if_neg (Ne.symm hy), mul_zero])
          (fun h => absurd (mem_univ one) h), if_pos rfl, mul_one, hχ1]

open Classical in
/-- Completeness of the characters of a fusion rule that embeds in modular data.  Let `N` be a
commutative fusion rule with Frobenius reciprocity on `I`, let `M`, `S`, `dJ` be modular data
on `J`, and let `g : I → J` be an injective map that respects units, duals and structure
constants.  Then there is a finite set of functions on `I`, multiplicative for `N` and with
value `1` at the unit label, that satisfies the second orthogonality relation: the sum of
`χ x * χ (dual y)` divided by the codegree of `χ` is `1` for `x = y` and `0` otherwise. -/
theorem exists_finset_sum_mul_dual_div_codegree
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hdet : IsUnit S.det)
    (hdualJ : Function.Involutive dualJ)
    (hM1 : ∀ y, M y (dualJ y) oneJ = 1)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x oneJ = dJ x)
    (hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y)
    (hdJ : ∀ x, dJ x ≠ 0) (hdJdual : ∀ x, dJ (dualJ x) = dJ x) (hdJ1 : dJ oneJ = 1)
    (hg : Function.Injective g) (hgone : g one = oneJ)
    (hgdual : ∀ x, g (dual x) = dualJ (g x))
    (hgmul : ∀ x y c, M (g x) (g y) (g c) = N x y c)
    (hgmul' : ∀ x y w, w ∉ Set.range g → M (g x) (g y) w = 0) :
    ∃ X : Finset (I → k),
      (∀ χ ∈ X, (∀ x y, χ x * χ y = ∑ z, (N x y z : k) * χ z) ∧ χ one = 1) ∧
      ∀ x y, ∑ χ ∈ X, χ x * χ (dual y) / (∑ z, χ z * χ (dual z)) = if x = y then 1 else 0 := by
  let ψ : J → I → k := fun j x => S j (g x) / dJ j
  let w : J → k := fun j => dJ j ^ 2 / ∑ z, dJ z ^ 2
  have hψ : ∀ j x y, ψ j x * ψ j y = ∑ z, (N x y z : k) * ψ j z := fun j x y =>
    S_comp_div_mul_eq_sum hS hdJ hg hgmul hgmul' j x y
  have hψ1 : ∀ j, ψ j one = 1 := fun j => by
    simp only [ψ]
    rw [hgone, hone, div_self (hdJ j)]
  have horth : ∀ x y, ∑ j, w j * ψ j x * ψ j (dual y) = if x = y then 1 else 0 :=
    sum_sq_div_mul_S_comp_div_mul_S_comp_dual_div hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone
      hSdual hdJ hdJdual hdJ1 hg hgdual
  refine ⟨univ.image ψ, ?_, ?_⟩
  · intro χ hχ
    obtain ⟨j, -, rfl⟩ := mem_image.mp hχ
    exact ⟨hψ j, hψ1 j⟩
  · intro x y
    rw [← horth x y, ← sum_fiberwise_of_maps_to (g := ψ) (t := univ.image ψ)
      fun j _ => mem_image_of_mem ψ (mem_univ j)]
    refine sum_congr rfl fun χ hχ => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.mp hχ
    have hc := sum_filter_mul_codegree_eq_one hdual hfrob hcomm hψ (fun x => horth one x) (hψ j)
      (hψ1 j)
    have hf : ∑ z, ψ j z * ψ j (dual z) ≠ 0 := right_ne_zero_of_mul_eq_one hc
    have hR : ∑ i with ψ i = ψ j, w i * ψ i x * ψ i (dual y)
        = (∑ i with ψ i = ψ j, w i) * (ψ j x * ψ j (dual y)) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2, mul_assoc]
    rw [hR, div_eq_iff hf, mul_right_comm, hc, one_mul]

end Completeness

section Assembly

/-- The Anderson–Moore–Vafa bound through the centre, abstract form.  Let `N` be a commutative
fusion rule with Frobenius reciprocity on `I` and let the units `T x` of a field of
characteristic zero satisfy the Anderson–Moore–Vafa equations.  Let `M`, `S`, `dJ` be modular
data on a second label set `J` (the centre) with `∑ z, dJ z ^ 2 = D ^ 2`, let `Fm` be the matrix
of multiplicities of the forgetful functor and `g : I → J` the embedding of the labels.  Then
the square of the order of `T m` divides `D ^ 5` in the ring of algebraic integers. -/
theorem isIntegral_pow_five_div_sq_orderOf_of_center
    {I J k : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Field k] [CharZero k]
    {N : I → I → I → ℕ} {dual : I → I} {one : I} {T : I → kˣ}
    {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J} {S : Matrix J J k} {dJ : J → k}
    {Fm : J → I → ℕ} {g : I → J}
    -- the fusion rules of `C` and the Anderson–Moore–Vafa equations
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hamv : ∀ i j m r, (T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
      = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r))
    -- the modular data of the centre
    (hdet : IsUnit S.det) (hdualJ : Function.Involutive dualJ)
    (hM1 : ∀ y, M y (dualJ y) oneJ = 1)
    (hfrobJ : ∀ x y z, M x y z = M z (dualJ y) x)
    (hcommJ : ∀ x y z, M x y z = M y x z)
    (hS : ∀ x y z, S x y * S x z = dJ x * ∑ w, (M y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x oneJ = dJ x)
    (hSdual : ∀ x y, S (dualJ x) (dualJ y) = S x y)
    (hdJ : ∀ x, dJ x ≠ 0) (hdJdual : ∀ x, dJ (dualJ x) = dJ x) (hdJ1 : dJ oneJ = 1)
    -- the multiplicities of the forgetful functor
    (hFone : Fm oneJ one = 1) (hFone' : ∀ x, x ≠ one → Fm oneJ x = 0)
    (hFdual : ∀ z x, Fm (dualJ z) (dual x) = Fm z x)
    (hFmul : ∀ z z' x, ∑ w, M z z' w * Fm w x = ∑ x₁, ∑ x₂, Fm z x₁ * Fm z' x₂ * N x₁ x₂ x)
    (hFind : ∀ x y, ∑ z, Fm z x * Fm z y = ∑ t, ∑ u, N (dual t) x u * N u t y)
    -- the embedding of `C` in its centre
    (hg : Function.Injective g) (hg1 : g one = oneJ)
    (hgdual : ∀ x, g (dual x) = dualJ (g x))
    (hgmul : ∀ x y c, M (g x) (g y) (g c) = N x y c)
    (hgmul' : ∀ x y w, w ∉ Set.range g → M (g x) (g y) w = 0)
    -- the dimension of the centre
    {D : k} (hD : ∑ z, dJ z ^ 2 = D ^ 2) (m : I) :
    IsIntegral ℤ (D ^ 5 / (orderOf (T m) : k) ^ 2) := by
  classical
  obtain ⟨X, hX, horth⟩ := exists_finset_sum_mul_dual_div_codegree (k := k) hdual hfrob hcomm
    hdet hdualJ hM1 hfrobJ hcommJ hS hsymm hone hSdual hdJ hdJdual hdJ1 hg hg1 hgdual hgmul
    hgmul'
  have h1 := horth m m
  rw [if_pos rfl] at h1
  have hχ0 : ∀ χ ∈ X, χ ≠ 0 := by
    intro χ hχ h0
    have h2 := (hX χ hχ).2
    rw [h0, Pi.zero_apply] at h2
    exact zero_ne_one h2
  exact isIntegral_pow_five_div_sq_of_sum_eq_one X (a := fun χ => χ m)
    (b := fun χ => χ (dual m)) (f := fun χ => ∑ z, χ z * χ (dual z)) h1
    (fun χ hχ => (codegree_ne_zero_and_isIntegral_div_codegree hdual hfrob hcomm hdet hdualJ hM1
      hfrobJ hcommJ hS hsymm hone hSdual hdJ hdJdual hdJ1 hFone hFone' hFdual hFmul hFind hD
      (hX χ hχ).1 (hX χ hχ).2).2)
    (fun χ hχ => isIntegral_sq_codegree_mul_div_orderOf_of_amv hdual hfrob hcomm (hX χ hχ).1
      (hχ0 χ hχ) hamv m)
    (fun χ hχ => isIntegral_sq_codegree_mul_dual_div_orderOf_of_amv hdual hfrob hcomm
      (hX χ hχ).1 (hχ0 χ hχ) hamv m)

end Assembly

end ModularData
