import Canon.Lemmas.OblomkovRozansky.CechHomotopy
import Canon.Lemmas.OblomkovRozansky.WeylKoszul
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The translation complex of a fibre contracts to its constants

Over any algebra `S` over a field of characteristic zero, the Koszul complex of the partial
derivatives of `S[X i : i ∈ τ]` is homotopy equivalent to `S` by `S`-linear maps
(`exists_homotopy`).  With `CechHomotopy.sub_cochainMap_cochainMap` this identifies, over a chart
of the free flag Hilbert scheme of rank one less, the total complex of the Čech cover by the
extended charts and the translations of the fibre with the Čech complex in the homogeneous
coordinates (`differential_inclusion`, `differential_evaluation`, `exists_cechHomotopy`).
-/

noncomputable section

open Finset MvPolynomial LocalizedCech

namespace OblomkovRozansky.FibreKoszul

variable (S : Type*) [CommRing S] (τ : Type*) [LinearOrder τ]

/-- The Koszul differential of the partial derivatives. -/
def translationDifferential : Module.End S (Finset τ → MvPolynomial τ S) :=
  WeylKoszul.koszul fun i => (pderiv i).toLinearMap

/-- The constants at the empty set. -/
def inclusion : S →ₗ[S] (Finset τ → MvPolynomial τ S) :=
  LinearMap.single S (fun _ : Finset τ => MvPolynomial τ S) ∅ ∘ₗ Algebra.linearMap S _

/-- The constant coefficient at the empty set. -/
def evaluation : (Finset τ → MvPolynomial τ S) →ₗ[S] S :=
  lcoeff S 0 ∘ₗ LinearMap.proj ∅

variable {S τ}

omit [LinearOrder τ] in
/-- The evaluation of a cochain. -/
theorem evaluation_apply (x : Finset τ → MvPolynomial τ S) :
    evaluation S τ x = coeff 0 (x ∅) :=
  rfl

/-- The inclusion at a set. -/
theorem inclusion_apply (c : S) (J : Finset τ) :
    inclusion S τ c J = if J = ∅ then C c else 0 := by
  simp [inclusion, Pi.single_apply, MvPolynomial.algebraMap_eq]

/-- The evaluation splits the inclusion. -/
theorem evaluation_comp_inclusion : (evaluation S τ).comp (inclusion S τ) = LinearMap.id := by
  ext
  simp [evaluation_apply, inclusion_apply]

/-- Constants are cocycles. -/
theorem translationDifferential_comp_inclusion :
    (translationDifferential S τ).comp (inclusion S τ) = 0 := by
  refine LinearMap.ext fun c => funext fun J => ?_
  rw [LinearMap.comp_apply, translationDifferential, WeylKoszul.koszul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inclusion_apply]
  split <;> simp

/-- Coboundaries vanish at the empty set. -/
theorem evaluation_comp_translationDifferential :
    (evaluation S τ).comp (translationDifferential S τ) = 0 := by
  refine LinearMap.ext fun x => ?_
  simp [translationDifferential, evaluation_apply, WeylKoszul.koszul_apply]

variable (S) in
/-- The polynomials free of the variables in `s`, as a projection. -/
def freeOf (s : Finset τ) : Module.End S (MvPolynomial τ S) :=
  (basisMonomials τ S).constr S fun e => if Disjoint e.support s then monomial e 1 else 0

/-- The projection on a monomial. -/
theorem freeOf_monomial (s : Finset τ) (e : τ →₀ ℕ) (a : S) :
    freeOf S s (monomial e a) = if Disjoint e.support s then monomial e a else 0 := by
  have h : monomial e a = a • (basisMonomials τ S) e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [h, map_smul, freeOf, Module.Basis.constr_basis]
  split <;> simp [smul_monomial]

/-- A partial derivative outside `s` commutes with the projection, one inside kills its image. -/
theorem pderiv_freeOf (s : Finset τ) (i : τ) (p : MvPolynomial τ S) :
    pderiv i (freeOf S s p) = if i ∈ s then 0 else freeOf S s (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [freeOf_monomial, pderiv_monomial, freeOf_monomial]
    rcases Nat.eq_zero_or_pos (e i) with h0 | hpos
    · split <;> simp [pderiv_monomial, h0]
    · have hi : i ∈ e.support := Finsupp.mem_support_iff.mpr hpos.ne'
      by_cases his : i ∈ s
      · rw [if_neg (fun h => Finset.disjoint_left.mp h hi his), map_zero, if_pos his]
      · rw [if_neg his]
        have hiff : Disjoint (e - Finsupp.single i 1).support s ↔ Disjoint e.support s := by
          simp only [Finset.disjoint_left, Finsupp.mem_support_iff, Finsupp.coe_tsub, Pi.sub_apply]
          refine ⟨fun h j hj hjs => ?_, fun h j hj => h fun hj0 => hj (by rw [hj0]; simp)⟩
          have hji : i ≠ j := fun e => his (e ▸ hjs)
          exact h (by simpa [Finsupp.single_eq_of_ne' hji] using hj) hjs
        simp only [hiff]
        split <;> simp [pderiv_monomial]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    split <;> simp

variable {K : Type*} [Field K] [CharZero K] [Algebra K S]

variable (S K) in
/-- Integration in the variable `i`. -/
def integral (i : τ) : Module.End S (MvPolynomial τ S) :=
  (basisMonomials τ S).constr S fun e =>
    monomial (e + Finsupp.single i 1) (algebraMap K S ((e i + 1 : ℕ) : K)⁻¹)

omit [CharZero K] [LinearOrder τ] in
/-- Integration of a monomial. -/
theorem integral_monomial (i : τ) (e : τ →₀ ℕ) (a : S) :
    integral S K i (monomial e a) =
      monomial (e + Finsupp.single i 1) (a * algebraMap K S ((e i + 1 : ℕ) : K)⁻¹) := by
  have h : monomial e a = a • (basisMonomials τ S) e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, integral, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

omit [LinearOrder τ] in
/-- Integration is a right inverse of the derivative. -/
theorem pderiv_integral (i : τ) (p : MvPolynomial τ S) : pderiv i (integral S K i p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [integral_monomial, pderiv_monomial, add_tsub_cancel_right]
    congr 2
    have hne : ((e i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [Finsupp.add_apply, Finsupp.single_eq_same, mul_assoc, ← map_natCast (algebraMap K S),
      ← map_mul, inv_mul_cancel₀ hne, map_one, mul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

omit [CharZero K] [LinearOrder τ] in
/-- Integration commutes with the other derivatives. -/
theorem pderiv_integral_of_ne {i j : τ} (hji : j ≠ i) (p : MvPolynomial τ S) :
    pderiv j (integral S K i p) = integral S K i (pderiv j p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [integral_monomial, pderiv_monomial, pderiv_monomial, integral_monomial,
      Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_eq_of_ne hji.symm, tsub_zero]
    rcases Nat.eq_zero_or_pos (e j) with h0 | hpos
    · simp [h0]
    · rw [tsub_add_eq_add_tsub (Finsupp.single_le_iff.mpr hpos)]
      congr 1
      ring
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The projection off one more variable. -/
theorem sub_integral_freeOf (i : τ) (s : Finset τ) (p : MvPolynomial τ S) :
    freeOf S s p - integral S K i (pderiv i (freeOf S s p)) = freeOf S (insert i s) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [freeOf_monomial, freeOf_monomial]
    simp only [Finset.disjoint_insert_right, Finsupp.mem_support_iff, not_not]
    by_cases hd : Disjoint e.support s
    · rw [if_pos hd, pderiv_monomial, integral_monomial]
      rcases Nat.eq_zero_or_pos (e i) with h0 | hpos
      · simp [h0, hd]
      · have hne : ((e i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
        have he : (e - Finsupp.single i 1 : τ →₀ ℕ) i + 1 = e i := by
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos), he,
          ← map_natCast (algebraMap K S), mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one,
          mul_one, sub_self, if_neg fun h => hpos.ne' h.1]
    · simp [hd]
  | add p q hp hq =>
    simp only [map_add, ← hp, ← hq]
    abel

variable (K) in
include K in
/-- **The translation complex contracts to the constants.** -/
theorem exists_homotopy [Fintype τ] :
    ∃ h : Module.End S (Finset τ → MvPolynomial τ S),
      translationDifferential S τ * h + h * translationDifferential S τ =
        LinearMap.id - (inclusion S τ).comp (evaluation S τ) := by
  suffices key : ∀ s : Finset τ, ∃ h : Module.End S (Finset τ → MvPolynomial τ S), ∀ x J,
      x J - (translationDifferential S τ (h x) J + h (translationDifferential S τ x) J) =
        if Disjoint J s then freeOf S s (x J) else 0 by
    obtain ⟨h, hh⟩ := key univ
    refine ⟨h, LinearMap.ext fun x => funext fun J => ?_⟩
    have hJ := hh x J
    rw [sub_eq_iff_eq_add, eq_comm, add_comm, ← eq_sub_iff_add_eq] at hJ
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Pi.add_apply, hJ,
      LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      inclusion_apply, evaluation_apply]
    have hu : ∀ p : MvPolynomial τ S, freeOf S univ p = C (coeff 0 p) := fun p => by
      induction p using MvPolynomial.induction_on' with
      | monomial e a =>
        rw [freeOf_monomial, coeff_monomial]
        rcases eq_or_ne e 0 with rfl | he
        · simp
        · rw [if_neg, if_neg he, map_zero]
          rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ]
          exact Finsupp.support_nonempty_iff.mpr he |>.ne_empty
      | add p q hp hq => rw [map_add, hp, hq, coeff_add, map_add]
    rcases eq_or_ne J ∅ with rfl | hJ0
    · rw [if_pos (Finset.disjoint_empty_left _), if_pos rfl, hu]
    · rw [if_neg (by simpa [Finset.disjoint_iff_inter_eq_empty] using hJ0), if_neg hJ0]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun x J => ?_⟩
    have h1 : freeOf S (∅ : Finset τ) (x J) = x J := by
      induction x J using MvPolynomial.induction_on' with
      | monomial e a => simp [freeOf_monomial]
      | add p q hp hq => rw [map_add, hp, hq]
    simp [h1]
  | insert i s his ih =>
    obtain ⟨h, hh⟩ := ih
    set P := integral S K i with hPdef
    let Q : Module.End S (Finset τ → MvPolynomial τ S) :=
      LinearMap.pi fun J => if Disjoint J s then freeOf S s ∘ₗ LinearMap.proj J else 0
    have hQ : ∀ x J, Q x J = if Disjoint J s then freeOf S s (x J) else 0 := fun x J => by
      simp only [Q, LinearMap.pi_apply]
      split <;> rfl
    refine ⟨h + WeylKoszul.contraction P i ∘ₗ Q, fun x J => ?_⟩
    have hQd : Q (translationDifferential S τ x) = translationDifferential S τ (Q x) := by
      funext J
      rw [hQ, translationDifferential, WeylKoszul.koszul_apply, WeylKoszul.koszul_apply]
      simp only [hQ, Derivation.coeFn_coe, apply_ite, map_zero, pderiv_freeOf]
      by_cases hJ : Disjoint J s
      · rw [if_pos hJ, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (hJ.mono_left (J.erase_subset j)), if_neg (Finset.disjoint_left.mp hJ hj),
          map_smul]
      · rw [if_neg hJ, Finset.sum_eq_zero]
        intro j hj
        by_cases hd : Disjoint (J.erase j) s
        · rw [if_pos hd, if_pos, smul_zero]
          by_contra hjs
          refine hJ (Finset.disjoint_left.mpr fun k hk => ?_)
          rcases eq_or_ne k j with rfl | hkj
          · exact hjs
          · exact Finset.disjoint_left.mp hd (mem_erase.mpr ⟨hkj, hk⟩)
        · rw [if_neg hd, smul_zero]
    have hc := WeylKoszul.koszul_contraction_add
      (D := fun i : τ => ((pderiv i).toLinearMap : Module.End S (MvPolynomial τ S)))
      (P := P) (fun p => pderiv_integral i p) (fun j hj p => pderiv_integral_of_ne hj p) (Q x) J
    simp only [Derivation.coeFn_coe, ← translationDifferential.eq_def] at hc
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, Pi.add_apply, hQd]
    rw [add_add_add_comm, ← sub_sub, hh, hc, hQ]
    simp only [Finset.disjoint_insert_right]
    by_cases hJ : Disjoint J s
    · rw [if_pos hJ]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_neg fun h => h.1 hi, sub_self]
      · rw [if_neg hi, if_pos ⟨hi, hJ⟩, hPdef, sub_integral_freeOf]
    · simp [hJ]

section Cech

variable {ι : Type*} [LinearOrder ι] (g : ι → S) {N : Finset ι → Type*}
  [∀ J, AddCommGroup (N J)] [∀ J, Module S (N J)]
  (φ : ∀ J, (Finset τ → MvPolynomial τ S) →ₗ[S] N J)
  [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ J)]
  {N₀ : Finset ι → Type*} [∀ J, AddCommGroup (N₀ J)] [∀ J, Module S (N₀ J)]
  (φ₀ : ∀ J, S →ₗ[S] N₀ J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ₀ J)]

/-- The inclusion of the Čech complex of the constants is a chain map. -/
theorem differential_inclusion (y : ∀ J, N₀ J) :
    differential g φ (translationDifferential S τ)
        (CechHomotopy.cochainMap g φ₀ φ (inclusion S τ) y) =
      CechHomotopy.cochainMap g φ₀ φ (inclusion S τ) (differential g φ₀ 0 y) :=
  CechHomotopy.differential_cochainMap g φ₀ φ
    (by rw [translationDifferential_comp_inclusion, LinearMap.comp_zero]) y

/-- The evaluation to the Čech complex of the constants is a chain map. -/
theorem differential_evaluation (x : ∀ J, N J) :
    differential g φ₀ 0 (CechHomotopy.cochainMap g φ φ₀ (evaluation S τ) x) =
      CechHomotopy.cochainMap g φ φ₀ (evaluation S τ)
        (differential g φ (translationDifferential S τ) x) :=
  CechHomotopy.differential_cochainMap g φ φ₀
    (by rw [evaluation_comp_translationDifferential, LinearMap.zero_comp]) x

variable (K) in
include K in
/-- The total complex of the cover and the translations is homotopy equivalent to the Čech complex
of the constants. -/
theorem exists_cechHomotopy [Fintype τ] :
    ∃ h : Module.End S (Finset τ → MvPolynomial τ S), ∀ x : ∀ J, N J,
      x - CechHomotopy.cochainMap g φ₀ φ (inclusion S τ)
          (CechHomotopy.cochainMap g φ φ₀ (evaluation S τ) x) =
        differential g φ (translationDifferential S τ) (CechHomotopy.cochainHomotopy g φ h x) +
          CechHomotopy.cochainHomotopy g φ h
            (differential g φ (translationDifferential S τ) x) := by
  obtain ⟨h, hh⟩ := exists_homotopy (S := S) (τ := τ) K
  exact ⟨h, CechHomotopy.sub_cochainMap_cochainMap g φ φ₀ hh⟩

end Cech

end OblomkovRozansky.FibreKoszul
