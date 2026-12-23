/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.LocalizedCech
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Cohomology of the line bundles on projective space

Let `A` be a commutative ring and `σ` a finite ordered type. The Čech complex of the cover of the
projective space by the loci where a variable is invertible is, in all degrees at once, the
complex of localizations of `A[X i : i ∈ σ]` at products of variables. An element of such a
localization is a Laurent polynomial whose exponents are nonnegative at the other variables, so
the complex splits by exponent, and for each exponent with a nonnegative entry it is contracted
by adding that index to a set.

So the augmented complex is exact except at the full set, where the classes are the Laurent
polynomials with all exponents negative. In degree `m` the complex of the cover is exact for
`-|σ| < m < 0`, has the constants as classes for `m = 0` and the monomial with all exponents `-1`
for `m = -|σ|`. All statements keep track of a set containing the exponents of a cochain, so they
hold in each degree, and in each weight of the torus, separately.

## Main results

* `LaurentCech.exists_differential_eq`: the augmented complex off the negative exponents.
* `LaurentCech.exists_cover_eq`: cocycles of the cover are boundaries plus a global section.
* `LaurentCech.exists_boundary_of_degree`, `LaurentCech.exists_constant_of_degree_zero`,
  `LaurentCech.exists_top_of_degree`: the three degrees that occur in the projection formula.
-/

noncomputable section

open Finset MvPolynomial LocalizedCech

namespace OblomkovRozansky.LaurentCech

variable {A : Type*} [CommRing A] {σ : Type*} [LinearOrder σ]

section Contraction

variable {E V : Type*} [AddCommGroup V] [Module A V]

variable (A) in
/-- The alternating sum of the components at the sets with one index less. -/
def coboundary (x : Finset σ → E →₀ V) (J : Finset σ) : E →₀ V :=
  ∑ i ∈ J, (sign i J : A) • x (J.erase i)

variable (A) in
/-- The contraction which puts the chosen index `f e` of each exponent `e` into the set. -/
def contraction [Fintype σ] (f : E → Option σ) (x : Finset σ → E →₀ V) (J : Finset σ) : E →₀ V :=
  ∑ i ∈ Jᶜ, (sign i (insert i J) : A) • (x (insert i J)).filter fun e => f e = some i

/-- The square of a sign is one. -/
theorem sign_mul_self (i : σ) (J : Finset σ) : (sign i J : A) * sign i J = 1 := by
  rw [sign, ← mul_pow]
  simp

/-- The contraction is a homotopy from the identity to the part with no chosen index. -/
theorem coboundary_contraction_add [Fintype σ]
    (f : E → Option σ) (x : Finset σ → E →₀ V) (J : Finset σ) (e : E) :
    coboundary A (contraction A f x) J e + contraction A f (coboundary A x) J e =
      if f e = none then 0 else x J e := by
  classical
  simp only [coboundary, contraction, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.filter_apply]
  rcases hf : f e with _ | a
  · simp
  simp only [Option.some.injEq, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_compl,
    if_false, reduceCtorEq]
  by_cases ha : a ∈ J
  · rw [if_neg (not_not_intro ha), add_zero, Finset.sum_eq_single a]
    · rw [if_pos (Finset.notMem_erase a J), Finset.insert_erase ha, smul_smul, sign_mul_self,
        one_smul]
    · intro i _ hi
      rw [if_neg]
      simp [ha, Ne.symm hi]
    · exact fun h => absurd ha h
  rw [if_pos ha, Finset.sum_insert ha, Finset.erase_insert ha, smul_add, smul_smul,
    sign_mul_self, one_smul, ← add_assoc, add_comm _ (x J e), add_assoc, add_eq_left,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hai : a ≠ i := fun h => ha (h ▸ hi)
  have hK : insert a (J.erase i) = (insert a J).erase i :=
    (Finset.erase_insert_of_ne hai).symm
  rw [if_pos (fun h => ha (Finset.mem_of_mem_erase h)), hK, smul_smul, smul_smul, ← add_smul]
  have h := sign_mul_sign_add (R := A) (Finset.mem_insert_of_mem hi)
    (Finset.mem_insert_self a J) hai.symm
  rw [Finset.erase_insert ha] at h
  have h₁ := sign_mul_self (A := A) i J
  have h₂ := sign_mul_self (A := A) i (insert a J)
  rw [show (sign i J : A) * sign a ((insert a J).erase i) +
      sign a (insert a J) * sign i (insert a J) = sign i J * sign i (insert a J) *
      (sign i (insert a J) * sign a ((insert a J).erase i) + sign a (insert a J) * sign i J) by
    linear_combination -(sign i J * sign a ((insert a J).erase i)) * h₂ -
      (sign a (insert a J) * sign i (insert a J)) * h₁, h, mul_zero, zero_smul]

end Contraction

section Laurent

variable (A σ) in
/-- The polynomials among the Laurent polynomials. -/
def ofPolynomial : MvPolynomial σ A →+* AddMonoidAlgebra A (σ →₀ ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom A (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

/-- Exponents of polynomials as exponents of Laurent polynomials. -/
abbrev toExponent (n : σ →₀ ℕ) : σ →₀ ℤ :=
  Finsupp.mapRange Nat.cast Nat.cast_zero n

omit [LinearOrder σ] in
/-- The exponents of polynomials are read off injectively. -/
theorem toExponent_injective : Function.Injective (toExponent : (σ →₀ ℕ) → σ →₀ ℤ) :=
  Finsupp.mapRange_injective _ _ Nat.cast_injective

omit [LinearOrder σ] in
/-- A monomial as a Laurent monomial. -/
theorem ofPolynomial_monomial (n : σ →₀ ℕ) (a : A) :
    ofPolynomial A σ (monomial n a) = AddMonoidAlgebra.single (toExponent n) a :=
  AddMonoidAlgebra.mapDomain_single

omit [LinearOrder σ] in
/-- A polynomial is determined by its Laurent polynomial. -/
theorem ofPolynomial_injective : Function.Injective (ofPolynomial A σ) :=
  AddMonoidAlgebra.mapDomain_injective toExponent_injective

omit [LinearOrder σ] in
/-- A constant as a Laurent polynomial. -/
theorem ofPolynomial_C (a : A) : ofPolynomial A σ (C a) = AddMonoidAlgebra.single 0 a := by
  rw [C_apply, ofPolynomial_monomial, toExponent, Finsupp.mapRange_zero]

omit [LinearOrder σ] in
/-- The coefficients of a polynomial as a Laurent polynomial. -/
theorem coeff_ofPolynomial (p : MvPolynomial σ A) :
    (ofPolynomial A σ p).coeff = Finsupp.mapDomain toExponent (AddMonoidAlgebra.coeff p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [ofPolynomial_monomial, AddMonoidAlgebra.coeff_single]
    exact Finsupp.mapDomain_single.symm
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, hp, hq]
    exact Finsupp.mapDomain_add.symm

omit [LinearOrder σ] in
/-- Exponents of polynomials are nonnegative. -/
theorem exists_toExponent_eq {p : MvPolynomial σ A} {e : σ →₀ ℤ}
    (h : (ofPolynomial A σ p).coeff e ≠ 0) : ∃ n, toExponent n = e := by
  by_contra hn
  rw [coeff_ofPolynomial, Finsupp.mapDomain_of_notMem_range] at h
  · exact h rfl
  · exact fun ⟨n, h'⟩ => hn ⟨n, h'⟩

/-- The sum of the unit exponents in the indices of `J`. -/
def ones (J : Finset σ) : σ →₀ ℤ :=
  ∑ j ∈ J, Finsupp.single j 1

/-- A value of the sum of the unit exponents. -/
theorem ones_apply (J : Finset σ) (i : σ) : ones J i = if i ∈ J then 1 else 0 := by
  simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

omit [LinearOrder σ] in
/-- A power of a product of variables as a Laurent monomial. -/
theorem ofPolynomial_prod_pow (J : Finset σ) (k : ℕ) :
    ofPolynomial A σ ((∏ j ∈ J, X j) ^ k) = AddMonoidAlgebra.single (k • ones J) 1 := by
  classical
  have h : ofPolynomial A σ (∏ j ∈ J, X j) = AddMonoidAlgebra.single (ones J) 1 := by
    induction J using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, map_one, ones, Finset.sum_empty]; rfl
    | @insert j J hj ih =>
      rw [Finset.prod_insert hj, map_mul, ih, X, ofPolynomial_monomial, toExponent,
        Finsupp.mapRange_single, AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_one]
      simp [ones, Finset.sum_insert hj]
  rw [map_pow, h, AddMonoidAlgebra.single_pow, one_pow]

omit [LinearOrder σ] in
/-- The powers of a product of variables are units among the Laurent polynomials. -/
theorem isUnit_ofPolynomial {J : Finset σ} {u : MvPolynomial σ A}
    (hu : u ∈ Submonoid.powers (∏ j ∈ J, X j)) : IsUnit (ofPolynomial A σ u) := by
  obtain ⟨k, rfl⟩ := hu
  rw [ofPolynomial_prod_pow]
  exact IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-(k • ones J)) 1) (by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def])

end Laurent

variable {N : Finset σ → Type*} [∀ J, AddCommGroup (N J)]
  [∀ J, Module (MvPolynomial σ A) (N J)]
  (φ : ∀ J, MvPolynomial σ A →ₗ[MvPolynomial σ A] N J)
  [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, (X j : MvPolynomial σ A))) (φ J)]

/-- An element of a localization as a Laurent polynomial. -/
def toLaurent (J : Finset σ) : N J →+ AddMonoidAlgebra A (σ →₀ ℤ) :=
  letI := Module.compHom (AddMonoidAlgebra A (σ →₀ ℤ)) (ofPolynomial A σ)
  (IsLocalizedModule.lift (Submonoid.powers (∏ j ∈ J, (X j : MvPolynomial σ A))) (φ J)
    ({ toFun := ofPolynomial A σ
       map_add' := map_add _
       map_smul' := fun p q => map_mul (ofPolynomial A σ) p q } :
      MvPolynomial σ A →ₗ[MvPolynomial σ A] AddMonoidAlgebra A (σ →₀ ℤ))
    fun u => (Module.End.isUnit_iff _).2 <| by
      obtain ⟨v, hv⟩ := isUnit_ofPolynomial (A := A) u.2
      change Function.Bijective fun y => ofPolynomial A σ (u : MvPolynomial σ A) * y
      rw [← hv]
      exact v.mulLeft.bijective).toAddMonoidHom

omit [LinearOrder σ] in
/-- A polynomial in a localization as a Laurent polynomial. -/
theorem toLaurent_apply (J : Finset σ) (p : MvPolynomial σ A) :
    toLaurent φ J (φ J p) = ofPolynomial A σ p := by
  let := Module.compHom (AddMonoidAlgebra A (σ →₀ ℤ)) (ofPolynomial A σ)
  simp only [toLaurent, LinearMap.toAddMonoidHom_coe, IsLocalizedModule.lift_apply]
  rfl

omit [LinearOrder σ] in
/-- Polynomials act by multiplication. -/
theorem toLaurent_smul (J : Finset σ) (p : MvPolynomial σ A) (v : N J) :
    toLaurent φ J (p • v) = ofPolynomial A σ p * toLaurent φ J v := by
  let := Module.compHom (AddMonoidAlgebra A (σ →₀ ℤ)) (ofPolynomial A σ)
  simp only [toLaurent, LinearMap.toAddMonoidHom_coe, LinearMap.map_smul]
  rfl

omit [LinearOrder σ] in
/-- An element of a localization is determined by its Laurent polynomial. -/
theorem toLaurent_injective (J : Finset σ) : Function.Injective (toLaurent φ J) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨⟨p, u⟩, h⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ J, (X j : MvPolynomial σ A))) (φ J) v
  have h' := congrArg (toLaurent φ J) h
  rw [Submonoid.smul_def, toLaurent_smul, hv, mul_zero, toLaurent_apply] at h'
  have hp : p = 0 := ofPolynomial_injective (by rw [← h', map_zero])
  refine IsLocalizedModule.smul_injective (φ J) u ?_
  simp only at h
  change u • v = u • 0
  rw [smul_zero, h, hp, map_zero]

/-- The restrictions do not change the Laurent polynomial. -/
theorem toLaurent_restrict {I J : Finset σ} (hIJ : I ⊆ J) (v : N I) :
    toLaurent φ J (restrict X φ I J v) = toLaurent φ I v := by
  obtain ⟨⟨p, u⟩, h⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ I, (X j : MvPolynomial σ A))) (φ I) v
  simp only [Submonoid.smul_def] at h
  refine (isUnit_ofPolynomial (A := A) u.2).mul_left_cancel ?_
  rw [← toLaurent_smul, ← map_smul, h, restrict_apply X φ hIJ, toLaurent_apply, ← toLaurent_smul,
    h, toLaurent_apply]

/-- The coefficients of an element of a localization. -/
def coefficients (J : Finset σ) : N J →+ ((σ →₀ ℤ) →₀ A) :=
  AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp (toLaurent φ J)

omit [LinearOrder σ] in
/-- An element is determined by its coefficients. -/
theorem coefficients_injective (J : Finset σ) : Function.Injective (coefficients φ J) :=
  AddMonoidAlgebra.coeff_injective.comp (toLaurent_injective φ J)

omit [LinearOrder σ] in
/-- The coefficients of a polynomial. -/
theorem coefficients_apply (J : Finset σ) (p : MvPolynomial σ A) :
    coefficients φ J (φ J p) = Finsupp.mapDomain toExponent (AddMonoidAlgebra.coeff p) := by
  rw [← coeff_ofPolynomial, ← toLaurent_apply φ J]
  rfl

omit [LinearOrder σ] in
/-- A polynomial is zero in a localization only if it is zero. -/
theorem eq_zero_of_apply_eq_zero {J : Finset σ} {p : MvPolynomial σ A} (h : φ J p = 0) : p = 0 :=
  ofPolynomial_injective (by rw [← toLaurent_apply φ J, h, map_zero, map_zero])

omit [LinearOrder σ] in
/-- The constant scalars act on the coefficients. -/
theorem coefficients_C_smul (J : Finset σ) (a : A) (v : N J) :
    coefficients φ J ((C a : MvPolynomial σ A) • v) = a • coefficients φ J v := by
  change (toLaurent φ J _).coeff = a • (toLaurent φ J v).coeff
  rw [toLaurent_smul, ofPolynomial_C, ← AddMonoidAlgebra.coeff_smul]
  congr 1
  ext e
  simp

/-- The exponents at `J` are nonnegative at the other indices. -/
theorem nonneg_of_coefficients_ne_zero {J : Finset σ} {v : N J} {e : σ →₀ ℤ}
    (he : coefficients φ J v e ≠ 0) {i : σ} (hi : i ∉ J) : 0 ≤ e i := by
  obtain ⟨⟨p, ⟨_, k, rfl⟩⟩, h⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ J, (X j : MvPolynomial σ A))) (φ J) v
  have h' := congrArg (toLaurent φ J) h
  simp only [Submonoid.smul_def] at h'
  rw [toLaurent_smul, toLaurent_apply, ofPolynomial_prod_pow] at h'
  obtain ⟨n, hn⟩ := exists_toExponent_eq (p := p) (e := k • ones J + e) (by
    rw [← h', AddMonoidAlgebra.coeff_single_mul_add, one_mul]
    exact he)
  have := DFunLike.congr_fun hn i
  simp [ones_apply, hi] at this
  omega

variable [Fintype σ]

/-- Every Laurent polynomial with exponents nonnegative off `J` occurs at `J`. -/
theorem exists_coefficients_eq {J : Finset σ} (c : (σ →₀ ℤ) →₀ A)
    (hc : ∀ e, c e ≠ 0 → ∀ i ∉ J, 0 ≤ e i) : ∃ v, coefficients φ J v = c := by
  suffices h : ∀ e ∈ c.support, Finsupp.single e (c e) ∈ (coefficients φ J).range by
    rw [← AddMonoidHom.mem_range, ← Finsupp.sum_single c]
    exact sum_mem h
  intro e he
  let k : ℕ := univ.sup fun i => (-e i).toNat
  let n : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ((k • ones J + e) i).toNat
  have hn : toExponent n = k • ones J + e := by
    ext i
    have hk : (-e i).toNat ≤ k := Finset.le_sup (f := fun i => (-e i).toNat) (mem_univ i)
    have he' := fun hi => hc e (Finsupp.mem_support_iff.1 he) i hi
    by_cases hi : i ∈ J <;> simp [n, ones_apply, hi] <;> [omega; exact he' hi]
  refine ⟨IsLocalizedModule.mk' (φ J) (monomial n (c e))
    (⟨(∏ j ∈ J, X j) ^ k, k, rfl⟩ : Submonoid.powers (∏ j ∈ J, (X j : MvPolynomial σ A))), ?_⟩
  have h := congrArg (toLaurent φ J) (IsLocalizedModule.mk'_cancel' (φ J) (monomial n (c e))
    (⟨(∏ j ∈ J, X j) ^ k, k, rfl⟩ : Submonoid.powers (∏ j ∈ J, (X j : MvPolynomial σ A))))
  simp only [Submonoid.smul_def] at h
  rw [toLaurent_smul, toLaurent_apply, ofPolynomial_prod_pow, ofPolynomial_monomial, hn] at h
  ext e'
  have h' := congrArg (fun f => f.coeff (k • ones J + e')) h
  simp only [AddMonoidAlgebra.coeff_single_mul_add, one_mul, AddMonoidAlgebra.coeff_single] at h'
  refine h'.trans ?_
  classical
  simp [Finsupp.single_apply]

omit [Fintype σ] in
/-- The coefficients of a component of the differential. -/
theorem coefficients_differential (x : ∀ J, N J) (J : Finset σ) :
    coefficients φ J (differential X φ 0 x J) =
      coboundary A (fun I => coefficients φ I (x I)) J := by
  rw [differential_apply, map_zero, LinearMap.zero_apply, smul_zero, zero_add, map_sum, coboundary]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (sign i J : MvPolynomial σ A) = C (sign i J : A) by simp [sign], coefficients_C_smul]
  congr 1
  exact congrArg AddMonoidAlgebra.coeff (toLaurent_restrict φ (J.erase_subset i) _)

/-- An index at which an exponent is nonnegative, if there is one. -/
def nonnegIndex (e : σ →₀ ℤ) : Option σ :=
  open scoped Classical in if h : ∃ i, 0 ≤ e i then some h.choose else none

omit [LinearOrder σ] in
/-- The chosen index has nonnegative exponent. -/
theorem nonneg_of_nonnegIndex_eq {e : σ →₀ ℤ} {i : σ} (h : nonnegIndex e = some i) : 0 ≤ e i := by
  rw [nonnegIndex] at h
  split at h
  next h' => exact Option.some.inj h ▸ h'.choose_spec
  next => cases h

omit [LinearOrder σ] in
/-- There is no chosen index exactly if all exponents are negative. -/
theorem nonnegIndex_eq_none_iff {e : σ →₀ ℤ} : nonnegIndex e = none ↔ ∀ i, e i < 0 := by
  simp [nonnegIndex]

/-- **The augmented Čech complex is exact off the negative exponents**: a cocycle differs from
the coboundary of a cochain with the same exponents by its part with all exponents negative. -/
theorem exists_differential_eq {x : ∀ J, N J} (hx : differential X φ 0 x = 0)
    {S : Set (σ →₀ ℤ)} (hS : ∀ J e, coefficients φ J (x J) e ≠ 0 → e ∈ S) :
    ∃ y : ∀ J, N J, (∀ J e, coefficients φ J (y J) e ≠ 0 → e ∈ S) ∧
      ∀ J e, coefficients φ J (differential X φ 0 y J) e =
        if ∀ i, e i < 0 then 0 else coefficients φ J (x J) e := by
  classical
  set c := fun I => coefficients φ I (x I) with hc
  have hsupp : ∀ J e, contraction A nonnegIndex c J e ≠ 0 →
      ∃ i ∉ J, nonnegIndex e = some i ∧ c (insert i J) e ≠ 0 := by
    intro J e h
    simp only [contraction, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.filter_apply] at h
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hie : nonnegIndex e = some i
    · exact ⟨i, by simpa using hi, hie, fun h0 => hne (by simp [h0])⟩
    · simp [hie] at hne
  have hex : ∀ J, ∃ v, coefficients φ J v = contraction A nonnegIndex c J := fun J =>
    exists_coefficients_eq φ _ fun e he j hj => by
      obtain ⟨i, _, hie, hne⟩ := hsupp J e he
      by_cases hji : j = i
      · exact hji ▸ nonneg_of_nonnegIndex_eq hie
      · exact nonneg_of_coefficients_ne_zero φ hne (by simp [hji, hj])
  choose y hy using hex
  refine ⟨y, fun J e he => ?_, fun J e => ?_⟩
  · obtain ⟨i, _, _, hne⟩ := hsupp J e (by rwa [hy] at he)
    exact hS _ e hne
  · have h := coboundary_contraction_add (A := A) nonnegIndex c J e
    have h0 : coboundary A c = 0 := funext fun I => by
      rw [hc, ← coefficients_differential, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
    rw [h0] at h
    simp only [contraction, Pi.zero_apply, Finsupp.filter_zero, smul_zero, Finset.sum_const_zero,
      Finsupp.coe_zero, add_zero, nonnegIndex_eq_none_iff] at h
    rw [coefficients_differential, show (fun I => coefficients φ I (y I)) =
      contraction A nonnegIndex c from funext hy]
    exact h

omit [Fintype σ] in
/-- The coboundaries have no coefficient with all exponents negative. -/
theorem coefficients_differential_of_neg (y : ∀ J, N J) (J : Finset σ) {e : σ →₀ ℤ}
    (he : ∀ i, e i < 0) : coefficients φ J (differential X φ 0 y J) e = 0 := by
  rw [coefficients_differential, coboundary, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra h
  have := nonneg_of_coefficients_ne_zero φ (v := y (J.erase i)) (e := e)
    (fun h0 => h (by simp [h0])) (Finset.notMem_erase i J)
  exact absurd (he i) (not_lt.2 this)

/-- The exponents with all entries negative occur only at the full set. -/
theorem eq_univ_of_neg {J : Finset σ} {v : N J} {e : σ →₀ ℤ}
    (h : coefficients φ J v e ≠ 0) (he : ∀ i, e i < 0) : J = univ :=
  Finset.eq_univ_of_forall fun i => by_contra fun hi =>
    absurd (he i) (not_lt.2 (nonneg_of_coefficients_ne_zero φ h hi))

/-- **The Čech complex of the cover**: a cocycle with no negative coefficient at the full set is
the coboundary of a cochain of the cover plus a polynomial at the single indices, with exponents
among those of the cocycle. -/
theorem exists_cover_eq {x : ∀ J, N J}
    (hcycle : ∀ J ∈ cover univ, differential X φ 0 x J = 0)
    (htop : ∀ e, (∀ i, e i < 0) → coefficients φ univ (x univ) e = 0)
    {S : Set (σ →₀ ℤ)} (hS : ∀ J e, coefficients φ J (x J) e ≠ 0 → e ∈ S) :
    ∃ (y : ∀ J, N J) (p : MvPolynomial σ A), y ∅ = 0 ∧
      (∀ J e, coefficients φ J (y J) e ≠ 0 → e ∈ S) ∧
      (∀ n, p.coeff n ≠ 0 → toExponent n ∈ S) ∧
      ∀ J, x J = differential X φ 0 y J + if J.card = 1 then φ J p else 0 := by
  classical
  have hd : differential X φ 0 x = 0 := funext fun J => by
    by_cases hJ : J.Nonempty
    · exact hcycle J ⟨hJ, subset_univ J⟩
    · simp [Finset.not_nonempty_iff_eq_empty.1 hJ, differential_apply]
  obtain ⟨y, hy, hyx⟩ := exists_differential_eq φ hd hS
  have hyx' : ∀ J, differential X φ 0 y J = x J := fun J => coefficients_injective φ J <| by
    ext e
    rw [hyx]
    split_ifs with he
    · by_contra h
      obtain rfl := eq_univ_of_neg φ (Ne.symm h) he
      exact h (htop e he).symm
    · rfl
  obtain ⟨⟨p, ⟨_, k, hk⟩⟩, hp⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ ∅, (X j : MvPolynomial σ A))) (φ ∅) (y ∅)
  simp only [Finset.prod_empty, one_pow] at hk
  subst hk
  simp only [Submonoid.smul_def, one_smul] at hp
  refine ⟨Function.update y ∅ 0, p, Function.update_self .., fun J e he => ?_, fun n hn => ?_,
    fun J => ?_⟩
  · by_cases hJ : J = ∅
    · subst hJ
      simp at he
    · rw [Function.update_of_ne hJ] at he
      exact hy J e he
  · refine hy ∅ _ ?_
    rwa [hp, coefficients_apply, Finsupp.mapDomain_apply toExponent_injective]
  · rw [← hyx' J, differential_apply, differential_apply]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_add]
    by_cases hJ : J.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hJ
      rw [Finset.sum_singleton, Finset.sum_singleton, Finset.erase_singleton, Function.update_self,
        map_zero, smul_zero, zero_add, if_pos hJ, hp, restrict_apply X φ (Finset.empty_subset _)]
      simp [sign, Finset.filter_singleton]
    · rw [if_neg hJ, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne]
      exact fun h => hJ (by rw [← Finset.card_erase_add_one hi, h, Finset.card_empty])

omit [Fintype σ] in
/-- A global section is a coboundary of the cover only if it is zero. -/
theorem eq_zero_of_differential_eq {y : ∀ J, N J} (hy₀ : y ∅ = 0) {p : MvPolynomial σ A} {i : σ}
    (h : differential X φ 0 y {i} = φ {i} p) : p = 0 := by
  refine eq_zero_of_apply_eq_zero φ (J := {i}) ?_
  rw [← h, differential_apply, Finset.sum_singleton, Finset.erase_singleton, hy₀]
  simp

/-- A negative exponent has degree at most `-|σ|`, with equality only for all entries `-1`. -/
theorem sum_le_of_neg {e : σ →₀ ℤ} (he : ∀ i, e i < 0) :
    ∑ i, e i ≤ -(Fintype.card σ : ℤ) ∧ (∑ i, e i = -(Fintype.card σ : ℤ) → e = -ones univ) := by
  have hle : ∀ i ∈ (univ : Finset σ), e i ≤ -1 := fun i _ => by have := he i; omega
  have hsum : ∑ _i : σ, (-1 : ℤ) = -(Fintype.card σ : ℤ) := by simp
  refine ⟨hsum ▸ Finset.sum_le_sum hle, fun h => ?_⟩
  ext i
  rw [← hsum] at h
  simp [ones_apply, (Finset.sum_eq_sum_iff_of_le hle).1 h i (mem_univ i)]

variable {x : ∀ J, N J} (hcycle : ∀ J ∈ cover univ, differential X φ 0 x J = 0)

include hcycle in
/-- In the degrees strictly between `-|σ|` and `0` the Čech complex of the cover is exact. -/
theorem exists_boundary_of_degree {m : ℤ} (hm₀ : m < 0) (hm : -(Fintype.card σ : ℤ) < m)
    (hdeg : ∀ J e, coefficients φ J (x J) e ≠ 0 → ∑ i, e i = m) :
    ∃ y : ∀ J, N J, y ∅ = 0 ∧ (∀ J e, coefficients φ J (y J) e ≠ 0 → ∑ i, e i = m) ∧
      ∀ J, differential X φ 0 y J = x J := by
  obtain ⟨y, p, hy₀, hy, hp, hyx⟩ := exists_cover_eq φ hcycle (fun e he => by
    by_contra h
    have := hdeg _ e h
    have := (sum_le_of_neg he).1
    omega) (S := {e | ∑ i, e i = m}) hdeg
  have hp0 : p = 0 := MvPolynomial.ext _ _ fun n => by
    rw [MvPolynomial.coeff_zero]
    by_contra h
    have h1 : ∑ i, toExponent n i = m := hp n h
    have h2 : (0 : ℤ) ≤ ∑ i, toExponent n i := Finset.sum_nonneg fun i _ => by simp
    omega
  exact ⟨y, hy₀, hy, fun J => by simpa [hp0] using (hyx J).symm⟩

include hcycle in
/-- In degree `0` the classes of the Čech complex of the cover are the constants. -/
theorem exists_constant_of_degree_zero [Nonempty σ]
    (hdeg : ∀ J e, coefficients φ J (x J) e ≠ 0 → ∑ i, e i = 0) :
    ∃ (y : ∀ J, N J) (a : A), y ∅ = 0 ∧
      (∀ J e, coefficients φ J (y J) e ≠ 0 → ∑ i, e i = 0) ∧
      ∀ J, x J = differential X φ 0 y J + if J.card = 1 then φ J (C a) else 0 := by
  obtain ⟨y, p, hy₀, hy, hp, hyx⟩ := exists_cover_eq φ hcycle (fun e he => by
    by_contra h
    have := hdeg _ e h
    have := (sum_le_of_neg he).1
    have := Fintype.card_pos (α := σ)
    omega) (S := {e | ∑ i, e i = 0}) hdeg
  have hp0 : p = C (p.coeff 0) := MvPolynomial.ext _ _ fun n => by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs with h
    · rw [h]
    · by_contra hn
      have h1 : ∑ i, toExponent n i = 0 := hp n hn
      refine h (Finsupp.ext fun i => ?_).symm
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by simp).1 h1 i (mem_univ i)
  exact ⟨y, p.coeff 0, hy₀, hy, fun J => hp0 ▸ hyx J⟩

include hcycle in
/-- In degree `-|σ|` the class of a cocycle of the cover is its coefficient at the full set of
the monomial with all exponents `-1`. -/
theorem exists_top_of_degree [Nonempty σ] {v : N univ}
    (hv : coefficients φ univ v = Finsupp.single (-ones univ) 1)
    (hdeg : ∀ J e, coefficients φ J (x J) e ≠ 0 → ∑ i, e i = -(Fintype.card σ : ℤ)) :
    ∃ y : ∀ J, N J, y ∅ = 0 ∧
      (∀ J e, coefficients φ J (y J) e ≠ 0 → ∑ i, e i = -(Fintype.card σ : ℤ)) ∧
      ∀ J, x J = differential X φ 0 y J +
        Pi.single (M := N) univ
          ((C (coefficients φ univ (x univ) (-ones univ)) : MvPolynomial σ A) • v) J := by
  classical
  set w : ∀ J, N J := Pi.single (M := N) univ
    ((C (coefficients φ univ (x univ) (-ones univ)) : MvPolynomial σ A) • v) with hw
  have hwcycle : differential X φ 0 w = 0 := funext fun J => by
    simp only [differential_apply, map_zero, LinearMap.zero_apply, smul_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hw, Pi.single_eq_of_ne (fun h : J.erase i = univ => Finset.notMem_erase i J
      (by rw [h]; exact mem_univ i)), map_zero,
      smul_zero]
  have hwuniv : coefficients φ univ (w univ) =
      Finsupp.single (-ones univ) (coefficients φ univ (x univ) (-ones univ)) := by
    rw [hw, Pi.single_eq_same, coefficients_C_smul, hv, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hdeg' : ∀ J e, coefficients φ J ((x - w) J) e ≠ 0 →
      ∑ i, e i = -(Fintype.card σ : ℤ) := by
    intro J e he
    by_cases hx : coefficients φ J (x J) e = 0
    · rw [Pi.sub_apply, map_sub, Finsupp.sub_apply, hx, zero_sub, neg_ne_zero] at he
      obtain rfl : J = univ := by_contra fun hJ => he (by simp [hw, hJ])
      rw [hwuniv, Finsupp.single_apply] at he
      obtain rfl : -ones univ = e := by_contra fun h => he (if_neg h)
      simp [ones_apply]
    · exact hdeg J e hx
  obtain ⟨y, p, hy₀, hy, hp, hyx⟩ := exists_cover_eq φ (x := x - w)
    (fun J hJ => by rw [map_sub, hwcycle, sub_zero]; exact hcycle J hJ)
    (fun e he => by
      by_contra h
      obtain rfl := (sum_le_of_neg he).2 (hdeg' _ e h)
      simp [hwuniv] at h)
    (S := {e | ∑ i, e i = -(Fintype.card σ : ℤ)}) hdeg'
  have hp0 : p = 0 := MvPolynomial.ext _ _ fun n => by
    rw [MvPolynomial.coeff_zero]
    by_contra h
    have h1 : ∑ i, toExponent n i = -(Fintype.card σ : ℤ) := hp n h
    have h2 : (0 : ℤ) ≤ ∑ i, toExponent n i := Finset.sum_nonneg fun i _ => by simp
    have := Fintype.card_pos (α := σ)
    omega
  refine ⟨y, hy₀, hy, fun J => ?_⟩
  have h := hyx J
  rw [hp0] at h
  simp only [Pi.sub_apply, map_zero, ite_self, add_zero, sub_eq_iff_eq_add] at h
  exact h

end OblomkovRozansky.LaurentCech

end
