/-
The sign of the torsion under changes of the order and the orientation of the bases.
-/
import Canon.Lemmas.Torsion.TwoTerm
import Canon.Torsion.SignRefined
import Mathlib.Data.Sign.Basic

/-!
# Signs of torsions and changes of bases

Turaev's torsion of an Euler structure is the product of the torsion of a based complex `C` over
a field `F` with the sign of the sign-refined torsion of a based real complex `D` with based
homology; both complexes are based by the same cells.  Another order or other orientations of
the cells change the two factors by the same sign, so the product does not change.  This file
has the algebra of this cancellation.

* `Torsion.torsion_eq_mul_of_det_eq_sign`, `Torsion.acyclicTorsion_eq_mul_of_det_eq_sign`: a
  change of the chain bases whose determinants are signs `s i` multiplies the torsion by the
  product of the `s i`.
* `Torsion.signRefinedTorsion_eq_neg_one_pow_mul`, `Torsion.signRefinedTorsion_eq_zero`: the
  sign-refined torsion of a complex of length `m`, and its value `0` for other complexes.
* `Torsion.signRefinedTorsion_eq_of_even`: for a complex of even total dimension the
  sign-refined torsion does not depend on the length.
* `Torsion.sign_torsion_eq_of_prod_det_pos`: over an ordered field, a change of the homology
  bases of positive total determinant keeps the sign of the torsion.
* `Torsion.coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq`: the cancellation.
* `Torsion.card_homology_eq_zero`: the homology vanishes where the chain space vanishes.
-/

open CategoryTheory

namespace Torsion

universe u v w v'

section Sign

variable {F : Type u} [Field F]

/-- A sign is not changed by the exponents `±1`. -/
theorem intUnits_cast_zpow_neg_one_pow (s : ℤˣ) (k : ℕ) :
    (((s : ℤ) : F)) ^ ((-1 : ℤ) ^ k) = ((s : ℤ) : F) := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, zpow_one]
  · rw [h, zpow_neg_one]
    rcases Int.units_eq_one_or s with h' | h' <;> rw [h'] <;> simp

variable {C : ChainComplex (ModuleCat.{v} F) ℕ} {n : ℕ → ℕ}

/-- A change of the chain bases whose determinants are signs `s i` multiplies the torsion by the
product of the signs. -/
theorem torsion_eq_mul_of_det_eq_sign {k : ℕ → ℕ}
    (c c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0)
    (s : ℕ → ℤˣ) (hs : ∀ i, (c' i).det (c i) = ((s i : ℤ) : F)) :
    torsion C c' h = (((∏ i ∈ Finset.range (m + 1), s i : ℤˣ) : ℤ) : F) * torsion C c h := by
  rw [torsion_chain_basis_change C c c' h m hm]
  congr 1
  rw [Units.coe_prod, Int.cast_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [hs, intUnits_cast_zpow_neg_one_pow]

/-- A change of the chain bases whose determinants are signs `s i` multiplies the torsion of an
acyclic complex by the product of the signs. -/
theorem acyclicTorsion_eq_mul_of_det_eq_sign
    (c c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0)
    (s : ℕ → ℤˣ) (hs : ∀ i, (c' i).det (c i) = ((s i : ℤ) : F)) :
    acyclicTorsion C c' =
      (((∏ i ∈ Finset.range (m + 1), s i : ℤˣ) : ℤ) : F) * acyclicTorsion C c := by
  rw [acyclicTorsion_chain_basis_change c c' m hm]
  congr 1
  rw [Units.coe_prod, Int.cast_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [hs, intUnits_cast_zpow_neg_one_pow]

/-- A homology space of a based complex with based homology vanishes where the chain space
vanishes. -/
theorem card_homology_eq_zero {k : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) {i : ℕ} (hi : n i = 0) : k i = 0 := by
  have : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting C h
  have := hs.card_eq c i
  omega

/-- The sign-refined torsion of a complex of length `m`, that is, without chain spaces above
degree `m`, is `(-1)^{N(C)} τ(C)`. -/
theorem signRefinedTorsion_eq_neg_one_pow_mul (m : ℕ) (C : ChainComplex (ModuleCat.{v} F) ℕ)
    {n k : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (hm : ∀ i, m < i → n i = 0) :
    signRefinedTorsion m C c h = (-1) ^ signRefinedTorsion.exponent m n k * torsion C c h := by
  rw [signRefinedTorsion, if_pos hm]

/-- The sign-refined torsion for the length `m` of a complex with a non-zero chain space above
degree `m` is `0`. -/
theorem signRefinedTorsion_eq_zero (m : ℕ) (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) {i : ℕ} (hi : m < i) (hn : n i ≠ 0) :
    signRefinedTorsion m C c h = 0 := by
  rw [signRefinedTorsion, if_neg fun hm => hn (hm i hi)]

/-- For a complex that vanishes above degree `m` and whose total dimension is even, the
sign-refined torsion is the same for every length `m' ≥ m`. -/
theorem signRefinedTorsion_eq_of_le_of_even
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m m' : ℕ) (hmm : m ≤ m')
    (hn : ∀ i, m < i → n i = 0) (he : Even (∑ i ∈ Finset.range (m + 1), n i)) :
    signRefinedTorsion m' C c h = signRefinedTorsion m C c h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmm
  rw [signRefinedTorsion_eq_neg_one_pow_mul (m + d) C c h fun i hi => hn i (by omega),
    signRefinedTorsion_eq_neg_one_pow_mul m C c h hn]
  congr 1
  induction d with
  | zero => rfl
  | succ d ih =>
    have hsum : ∑ j ∈ Finset.range (m + d + 2), n j = ∑ i ∈ Finset.range (m + 1), n i := by
      symm
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
      rw [Finset.mem_range] at hi
      exact hn i (by omega)
    have hexp : signRefinedTorsion.exponent (m + d + 1) n k =
        signRefinedTorsion.exponent (m + d) n k +
          (∑ j ∈ Finset.range (m + d + 2), n j) * ∑ j ∈ Finset.range (m + d + 2), k j := by
      unfold signRefinedTorsion.exponent
      rw [Finset.sum_range_succ]
    rw [← add_assoc, hexp, pow_add, ih (Nat.le_add_right m d), hsum,
      (he.mul_right _).neg_one_pow, mul_one]

/-- For a complex whose total dimension is even, the sign-refined torsion is the same for all
lengths above which the complex vanishes. -/
theorem signRefinedTorsion_eq_of_even
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m m' : ℕ)
    (hn : ∀ i, m < i → n i = 0) (hn' : ∀ i, m' < i → n i = 0)
    (he : Even (∑ i ∈ Finset.range (m + 1), n i)) :
    signRefinedTorsion m' C c h = signRefinedTorsion m C c h := by
  rcases le_total m m' with hmm | hmm
  · exact signRefinedTorsion_eq_of_le_of_even C c h m m' hmm hn he
  · refine (signRefinedTorsion_eq_of_le_of_even C c h m' m hmm hn' ?_).symm
    have hsum : ∑ i ∈ Finset.range (m' + 1), n i = ∑ i ∈ Finset.range (m + 1), n i := by
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
      rw [Finset.mem_range] at hi
      exact hn' i (by omega)
    rwa [hsum]

end Sign

section Ordered

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {D : ChainComplex (ModuleCat.{v} K) ℕ} {n k : ℕ → ℕ}

/-- The sign of a number is not changed by the exponents `±1`. -/
theorem sign_zpow_neg_one_pow (x : K) (j : ℕ) :
    SignType.sign (x ^ ((-1 : ℤ) ^ j)) = SignType.sign x := by
  rcases neg_one_pow_eq_or ℤ j with h | h
  · rw [h, zpow_one]
  · rw [h, zpow_neg_one]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [sign_neg hx, sign_neg (inv_lt_zero.2 hx)]
    · rw [inv_zero]
    · rw [sign_pos hx, sign_pos (inv_pos.2 hx)]

/-- A change of the homology bases of positive total determinant keeps the sign of the
torsion. -/
theorem sign_torsion_eq_of_prod_det_pos (c : ∀ i, Module.Basis (Fin (n i)) K (D.X i))
    (h h' : ∀ i, Module.Basis (Fin (k i)) K (D.homology i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) (hpos : 0 < ∏ i ∈ Finset.range (m + 1), (h i).det (h' i)) :
    SignType.sign (torsion D c h') = SignType.sign (torsion D c h) := by
  rw [torsion_homology_basis_change D c h h' m hm, sign_mul]
  have h1 : SignType.sign (∏ i ∈ Finset.range (m + 1), (h i).det (h' i) ^ ((-1 : ℤ) ^ (i + 1))) =
      SignType.sign (∏ i ∈ Finset.range (m + 1), (h i).det (h' i)) := by
    have h2 : ∀ f : ℕ → K, SignType.sign (∏ i ∈ Finset.range (m + 1), f i) =
        ∏ i ∈ Finset.range (m + 1), SignType.sign (f i) := fun f =>
      map_prod (signHom : K →*₀ SignType) f _
    rw [h2, h2]
    exact Finset.prod_congr rfl fun i _ => sign_zpow_neg_one_pow _ _
  rw [h1, sign_pos hpos, one_mul]

/-- The sign of a number times a sign `s = ±1`, in another field. -/
theorem coe_sign_intUnits_mul {F : Type w} [Field F] (s : ℤˣ) (x : K) :
    ((SignType.sign ((((s : ℤ) : K)) * x) : SignType) : F) =
      ((s : ℤ) : F) * ((SignType.sign x : SignType) : F) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp [Left.sign_neg, SignType.coe_neg]

/-- **The sign of the sign-refined torsion cancels the sign of a monomial change of bases.**
Let `C` be a based complex over a field `F` and `D` a based complex with based homology over an
ordered field `K`, with chain spaces of the same dimensions, vanishing above the degrees `m` and
`m'`, and of even total dimension. If the bases of `C` and of `D` are changed so that the
determinants of the changes are the same signs `s i` in every degree, and the homology bases of
`D` by a change of positive total determinant, then the product of the sign of the sign-refined
torsion of `D` with the torsion of `C` is not changed. -/
theorem coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq {F : Type w} [Field F]
    {C : ChainComplex (ModuleCat.{v'} F) ℕ}
    (c c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (d d' : ∀ i, Module.Basis (Fin (n i)) K (D.X i))
    (h h' : ∀ i, Module.Basis (Fin (k i)) K (D.homology i)) (s : ℕ → ℤˣ)
    (hc : ∀ i, (c' i).det (c i) = ((s i : ℤ) : F))
    (hd : ∀ i, (d' i).det (d i) = ((s i : ℤ) : K)) (m m' : ℕ) (hm : ∀ i, m < i → n i = 0)
    (hm' : ∀ i, m' < i → n i = 0) (he : Even (∑ i ∈ Finset.range (m + 1), n i))
    (hpos : 0 < ∏ i ∈ Finset.range (m + 1), (h i).det (h' i)) :
    ((SignType.sign (signRefinedTorsion m' D d' h') : SignType) : F) * acyclicTorsion C c' =
      ((SignType.sign (signRefinedTorsion m D d h) : SignType) : F) * acyclicTorsion C c := by
  have h1 : SignType.sign (signRefinedTorsion m' D d' h') =
      SignType.sign ((((∏ i ∈ Finset.range (m + 1), s i : ℤˣ) : ℤ) : K) *
        signRefinedTorsion m D d h) := by
    rw [signRefinedTorsion_eq_of_even D d' h' m m' hm hm' he,
      signRefinedTorsion_eq_neg_one_pow_mul m D d' h' hm,
      signRefinedTorsion_eq_neg_one_pow_mul m D d h hm]
    rw [sign_mul, sign_mul, sign_mul, sign_torsion_eq_of_prod_det_pos d' h h' m hm hpos,
      torsion_eq_mul_of_det_eq_sign d d' h m hm s hd, sign_mul]
    rw [mul_left_comm]
  have hsq : (((∏ i ∈ Finset.range (m + 1), s i : ℤˣ) : ℤ) : F) *
      (((∏ i ∈ Finset.range (m + 1), s i : ℤˣ) : ℤ) : F) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [h1, coe_sign_intUnits_mul, acyclicTorsion_eq_mul_of_det_eq_sign c c' m hm s hc,
    mul_mul_mul_comm, hsq, one_mul]

end Ordered

end Torsion
