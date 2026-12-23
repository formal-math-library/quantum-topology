/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ExteriorMonomials
import Canon.Lemmas.StatementNotions.OblomkovRozansky.StrictKoszul
import Canon.MatrixFactorization.Equivariant.Sections
import Canon.OblomkovRozansky.KoszulMatrices.Presentation

/-!
# Presentations by Koszul matrices on the monomials of the generators

A factorization is presented by a Koszul matrix if the differential has the signs of the Koszul
complex on some basis, after exchanging the columns of some rows.  Conversely every presentation
gives such bases.

## Main results

* `FurtherTheory.KoszulPresentation.ofDiff`: a presentation from the differential.
* `FurtherTheory.exists_koszulPresentation_of_basis`: a presentation from a basis.
* `FurtherTheory.KoszulPresentation.exists_basis`: the bases of a presentation.
* `FurtherTheory.KoszulPresentation.exists_mul_prod_inv_eq`: the eigenvalues of the group.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky FurtherNotions

open scoped symmDiff

namespace FurtherTheory

open ExteriorMonomial

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι]

/-- The derivation of the exterior algebra that extends the change `θ_k ↦ ∑ j, c k j θ_j` of the
generators. -/
def generatorDerivation (c : ι → ι → ℂ) :
    ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ) :=
  ∑ k, LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (c k)) ∘ₗ
    CliffordAlgebra.contractLeft (LinearMap.proj k)

theorem generatorDerivation_zero : generatorDerivation (0 : ι → ι → ℂ) = 0 :=
  Finset.sum_eq_zero fun k _ => by ext; simp

theorem generatorDerivation_ι (c : ι → ι → ℂ) (x : ι → ℂ) :
    generatorDerivation c (ExteriorAlgebra.ι ℂ x) = ExteriorAlgebra.ι ℂ (∑ k, x k • c k) := by
  have h : ∀ β : (ι → ℂ) →ₗ[ℂ] ℂ, CliffordAlgebra.contractLeft β (ExteriorAlgebra.ι ℂ x) =
      algebraMap ℂ _ (β x) := fun β => CliffordAlgebra.contractLeft_ι _ β x
  simp only [generatorDerivation, LinearMap.sum_apply, LinearMap.comp_apply, h, map_sum,
    LinearMap.mulLeft_apply, map_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [← Algebra.commutes, ← Algebra.smul_def]; rfl

/-- The Leibniz rule. -/
theorem generatorDerivation_mul (c : ι → ι → ℂ) (v w : ExteriorAlgebra ℂ (ι → ℂ)) :
    generatorDerivation c (v * w) = generatorDerivation c v * w + v * generatorDerivation c w := by
  have h1 : ∀ x v, generatorDerivation c (ExteriorAlgebra.ι ℂ x * v) =
      generatorDerivation c (ExteriorAlgebra.ι ℂ x) * v +
        ExteriorAlgebra.ι ℂ x * generatorDerivation c v := fun x v => by
    have h : ∀ β : (ι → ℂ) →ₗ[ℂ] ℂ, CliffordAlgebra.contractLeft β (ExteriorAlgebra.ι ℂ x * v) =
        β x • v - ExteriorAlgebra.ι ℂ x * CliffordAlgebra.contractLeft β v :=
      fun β => CliffordAlgebra.contractLeft_ι_mul _ _ _
    rw [generatorDerivation_ι, map_sum, Finset.sum_mul]
    simp only [generatorDerivation, LinearMap.sum_apply, LinearMap.comp_apply, h,
      LinearMap.mulLeft_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sub, mul_smul_comm, map_smul, smul_mul_assoc, ← mul_assoc, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (c k) x), neg_mul, sub_neg_eq_add]
    rfl
  induction v using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h : generatorDerivation c (algebraMap ℂ (ExteriorAlgebra ℂ (ι → ℂ)) r) = 0 := by
      simp [generatorDerivation]
    refine Eq.trans ?_ (congrArg₂ (· * w + ·) h.symm rfl)
    rw [zero_mul, zero_add]
    exact (congrArg _ (Algebra.smul_def r w).symm).trans
      ((map_smul _ r w).trans (Algebra.smul_def r _))
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul, add_mul]; abel
  | ι_mul x m hx =>
    have e : CliffordAlgebra.ι 0 m = ExteriorAlgebra.ι ℂ m := rfl
    rw [e, mul_assoc, h1, h1, hx, add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]

variable {a b : ι → S.Point → ℂ} {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
  {X : MixedFactorization S F}

theorem _root_.FurtherNotions.sharp_diff (X : MixedFactorization S F) :
    (sharp X).1.diff ∅ = X.diff ∅ :=
  Forms.single_apply_self (∅ : Finset (Root n ℓ)) (X.diff ∅)

namespace KoszulPresentation

variable (P : KoszulPresentation a b ρ X)

include P in
theorem left_mem (k : ι) : a k ∈ S.ring :=
  P.isKoszul.left_mem k

include P in
theorem right_mem (k : ι) : b k ∈ S.ring :=
  P.isKoszul.right_mem k

include P in
theorem sum_mul (z : S.Point) : ∑ k, a k z * b k z = F z :=
  P.isKoszul.sum_mul z

theorem sign_gens (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    X.sign (P.gens v) = P.gens (CliffordAlgebra.involute v) :=
  P.isKoszul.sign_gens v

theorem diff_gens (z : S.Point) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    X.diff ∅ z (P.gens v) = P.gens (ExteriorAlgebra.ι ℂ (fun k => a k z) * v +
      CliffordAlgebra.contractLeft (∑ k, b k z • LinearMap.proj k) v) := by
  have h := P.isKoszul.diff_gens z v
  rwa [sharp_diff] at h

end KoszulPresentation

/-- A strictly equivariant factorization is that of a Koszul matrix if its differential is: the
columns are regular and have the product `F`, as the differential is regular and has the square
`F`. -/
theorem _root_.FurtherNotions.IsKoszulFactorization.of_diff {K : StrictFactorization S F}
    {gens : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] K.1.carrier}
    (rep_gens : ∀ h v, K.1.rep h (gens v) = gens (ExteriorAlgebra.map (ρ h) v))
    (sign_gens : ∀ v, K.1.sign (gens v) = gens (CliffordAlgebra.involute v))
    (diff_gens : ∀ z v, K.1.diff ∅ z (gens v) = gens (ExteriorAlgebra.ι ℂ (fun k => a k z) * v +
      CliffordAlgebra.contractLeft (∑ k, b k z • LinearMap.proj k) v)) :
    IsKoszulFactorization a b ρ K gens where
  left_mem k := by
    have h := regularMaps_complex.1 (linearMap_comp_mem_regularMaps
      ((LinearMap.proj k : (ι → ℂ) →ₗ[ℂ] ℂ) ∘ₗ ExteriorAlgebra.ιInv ∘ₗ gens.symm.toLinearMap)
        (K.1.homogeneous.regular ∅ (gens 1)))
    convert h using 1
    funext z
    show _ = ExteriorAlgebra.ιInv (gens.symm (K.1.diff ∅ z (gens 1))) k
    rw [diff_gens, mul_one, CliffordAlgebra.contractLeft_one, add_zero,
      LinearEquiv.symm_apply_apply]
    exact (congrFun (ExteriorAlgebra.ι_leftInverse fun k => a k z) k).symm
  right_mem k := by
    classical
    have h := regularMaps_complex.1 (linearMap_comp_mem_regularMaps
      (ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ gens.symm.toLinearMap)
        (K.1.homogeneous.regular ∅ (gens (ExteriorAlgebra.ι ℂ (Pi.single k 1)))))
    convert h using 1
    funext z
    show _ = ExteriorAlgebra.algebraMapInv (gens.symm (K.1.diff ∅ z (gens _)))
    have h0 : ∀ v : ι → ℂ, ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ v) = 0 := fun v => by
      simp [ExteriorAlgebra.algebraMapInv]
    rw [diff_gens, LinearEquiv.symm_apply_apply, map_add, map_mul, h0, zero_mul, zero_add,
      show ExteriorAlgebra.ι ℂ (Pi.single k 1 : ι → ℂ) = CliffordAlgebra.ι 0 (Pi.single k 1) from
        rfl,
      CliffordAlgebra.contractLeft_ι]
    simp [ExteriorAlgebra.algebraMap_leftInverse _ _, Pi.single_apply]
  sum_mul z := by
    have h := diff_diff_empty K.1 (const_mem_regularMaps (gens 1)) z
    rw [diff_gens, mul_one, CliffordAlgebra.contractLeft_one, add_zero, diff_gens,
      ExteriorAlgebra.ι_sq_zero, zero_add, ← map_smul] at h
    have e := gens.injective h
    rw [show ExteriorAlgebra.ι ℂ (fun k => a k z) = CliffordAlgebra.ι 0 (fun k => a k z) from rfl,
      CliffordAlgebra.contractLeft_ι] at e
    simpa [mul_comm] using congrArg ExteriorAlgebra.algebraMapInv e
  rep_gens := rep_gens
  sign_gens := sign_gens
  diff_gens := diff_gens

/-- A presentation from the generators and the differential. -/
def KoszulPresentation.ofDiff (gens : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] X.carrier)
    (rep_gens : ∀ h v, X.rep h (gens v) = gens (ExteriorAlgebra.map (ρ h) v))
    (sign_gens : ∀ v, X.sign (gens v) = gens (CliffordAlgebra.involute v))
    (diff_gens : ∀ z v, X.diff ∅ z (gens v) = gens (ExteriorAlgebra.ι ℂ (fun k => a k z) * v +
      CliffordAlgebra.contractLeft (∑ k, b k z • LinearMap.proj k) v)) :
    KoszulPresentation a b ρ X where
  gens := gens
  rep_gens := rep_gens
  isKoszul := .of_diff (fun h => rep_gens _) sign_gens fun z v => by
    rw [sharp_diff]
    exact diff_gens z v

/-- The corrections of a presented factorization are `κ` on the products of the generators. -/
def KoszulPresentation.HasCorrections (P : KoszulPresentation a b ρ X)
    (κ : S.Field (ExteriorAlgebra ℂ (ι → ℂ)) (ExteriorAlgebra ℂ (ι → ℂ))) : Prop :=
  ∀ T ≠ ∅, ∀ z v, X.diff T z (P.gens v) = P.gens (κ T z v)

variable [LinearOrder ι]

/-- No linear change of the generators alters the exterior degree or ends at `1`. -/
theorem extInt_single_eq_zero (c : ι → ι → S.Point → ℂ) (z : S.Point) {A A' : Finset ι}
    (h : A'.card < A.card ∨ A' = ∅) :
    Forms.extInt c (fun C _ => (Pi.single A 1 : Finset ι → ℂ) C) A' z = 0 := by
  rw [Forms.extInt_apply]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Forms.ext_apply]
  split_ifs with hj
  · have hne : insert k (A'.erase j) ≠ A := fun e => by
      have h1 := Finset.card_insert_le k (A'.erase j)
      rw [e, Finset.card_erase_add_one hj] at h1
      exact (h.resolve_right (Finset.ne_empty_of_mem hj)).not_ge h1
    simp [Forms.int, Pi.single_eq_of_ne hne]
  · rw [mul_zero]

/-- Corrections that are linear changes of the generators, as far as they do not raise the exterior
degree, neither lower it nor end at `1`. -/
theorem correction_eq_zero_of_changes {V : Type} [AddCommGroup V] [Module ℂ V]
    {d : Finset (Root n ℓ) → S.Point → V →ₗ[ℂ] V} {e : Module.Basis (Finset ι) ℂ V}
    {c : Root n ℓ → ι → ι → S.Point → ℂ}
    (hone : ∀ r z A A', A'.card ≤ A.card → e.repr (d {r} z (e A)) A' =
      Forms.extInt (c r) (fun C _ => (Pi.single A 1 : Finset ι → ℂ) C) A' z)
    (hmore : ∀ T, 1 < T.card → ∀ z A A', A'.card ≤ A.card → e.repr (d T z (e A)) A' = 0)
    (T : Finset (Root n ℓ)) (hT : T ≠ ∅) (z : S.Point) (A A' : Finset ι)
    (hA : A'.card < A.card ∨ A' = ∅) : e.repr (d T z (e A)) A' = 0 := by
  have hle : A'.card ≤ A.card := hA.elim le_of_lt fun h => by simp [h]
  by_cases h1 : T.card = 1
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 h1
    rw [hone r z A A' hle, extInt_single_eq_zero _ z hA]
  · exact hmore T (by have := (Finset.nonempty_iff_ne_empty.2 hT).card_pos; omega) z A A' hle

omit [Fintype ι] in
/-- A factorization with the differential of a Koszul matrix on some basis stabilises the Koszul
complex of its first column: the part that lowers the degree comes from this column alone. -/
theorem isKoszulStabilisation_of_basis {X : MixedFactorization S F}
    {row col : ι → S.Point → ℂ} {w : ι → StrongGroup G n ℓ → ℂˣ} {w₀ : StrongGroup G n ℓ → ℂˣ}
    {p₀ : ℕ} {e : Module.Basis (Finset ι) ℂ X.carrier}
    (he : ∀ h A, X.rep h (e A) = ((w₀ (strongProj G n ℓ h) *
      ∏ k ∈ A, w k (strongProj G n ℓ h) : ℂˣ) : ℂ) • e A)
    (hs : ∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A)
    (hd : ∀ z A A', e.repr (X.diff ∅ z (e A)) A' = koszulCoeff row z A A' + koszulCoeff col z A' A)
    (hT : ∀ T, T ≠ ∅ → ∀ z A A', A'.card < A.card ∨ A' = ∅ → e.repr (X.diff T z (e A)) A' = 0) :
    IsKoszulStabilisation row w w₀ p₀ X := by
  refine ⟨e, fun s A => ?_, hs, fun z A A' hA => ?_, hT⟩
  · simpa only [strongProj_strongIncl] using he (strongIncl G n ℓ s) A
  · rw [hd z A A', add_eq_left]
    refine Finset.sum_eq_zero fun k hk => if_neg fun h => ?_
    have := Finset.card_erase_add_one hk
    rw [← h] at this
    omega

/-- A flipped basis presents a factorization. -/
theorem exists_koszulPresentation_of_basis {e : Module.Basis (Finset ι) ℂ X.carrier}
    {row col : ι → S.Point → ℂ}
    {w : ι → StrongGroup G n ℓ → ℂˣ} {w₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ} {R : Finset ι}
    (hrep : ∀ h A, X.rep h (e A) = ((w₀ (strongProj G n ℓ h) *
      ∏ k ∈ A, w k (strongProj G n ℓ h) : ℂˣ) : ℂ) • e A)
    (hsign : ∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A)
    (hdiff : ∀ z A A', e.repr (X.diff ∅ z (e A)) A' =
      koszulCoeff row z A A' + koszulCoeff col z A' A)
    (hcorr : ∀ T ≠ ∅, ∀ z A A', A'.card < A.card ∨ A' = ∅ → e.repr (X.diff T z (e A)) A' = 0)
    (hw : ∀ s, w₀ s * ∏ k ∈ R, w k s = 1) (hp : Even (p₀ + R.card)) :
    ∃ P : KoszulPresentation (fun k => if k ∈ R then row k else col k)
      (fun k => if k ∈ R then col k else row k)
      (weightAction fun k => if k ∈ R then w k else (w k)⁻¹) X, P.IsNormalised R := by
  let θ := (Pi.basisFun ℂ ι).ExteriorAlgebra
  let φ : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] X.carrier := θ.equiv (flip e R) (Equiv.refl _)
  have hφ : ∀ A, φ (θ A) = flip e R A := fun A => θ.equiv_apply A (flip e R) (Equiv.refl _)
  have hD : ∀ z v, X.diff ∅ z (φ v) = φ (ExteriorAlgebra.ι ℂ
      (fun k => (if k ∈ R then row k else col k) z) * v + CliffordAlgebra.contractLeft
        (∑ k, (if k ∈ R then col k else row k) z • LinearMap.proj k) v) := fun z v => by
    refine koszul_of_basis (fun A => ?_) v
    rw [show (Pi.basisFun ℂ ι).ExteriorAlgebra = θ from rfl, hφ,
      flip_koszul (f := e) (a := fun k => col k z) (c := fun k => row k z)
        (fun A => e.repr.injective (Finsupp.ext fun A' => by rw [repr_koszul, hdiff])) R A]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hφ]
    congr 2
    split_ifs <;> rfl
  refine ⟨.ofDiff φ (fun h => map_of_basis fun A => ?_) (involute_of_basis fun A => ?_) hD,
    fun r z => ?_⟩
  · rw [show (Pi.basisFun ℂ ι).ExteriorAlgebra = θ from rfl, hφ, flip_apply, map_smul, hrep,
      smul_comm, prod_switch (fun k => w k (strongProj G n ℓ h)) (hw _), Units.coe_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    beta_reduce
    split_ifs <;> rfl
  · rw [show (Pi.basisFun ℂ ι).ExteriorAlgebra = θ from rfl, hφ, flip_apply, map_smul, hsign,
      smul_comm, pow_card_symmDiff hp]
  · have hb : θ.map φ = flip e R := Module.Basis.eq_of_apply_eq fun A => by
      rw [Module.Basis.map_apply, hφ]
    have h1 : θ.repr (φ.symm (X.diff {r} z (φ (θ R)))) R =
        (flip e R).repr (X.diff {r} z (flip e R R)) R := by
      rw [← hφ, ← hb]
      rfl
    refine h1.trans ?_
    rw [flip_repr, flip_apply, map_smul, map_smul, Finsupp.smul_apply,
      hcorr {r} (Finset.singleton_ne_empty r) z _ _ (Or.inr (symmDiff_self R)), smul_zero, mul_zero]

variable {χ : ι → StrongGroup G n ℓ → ℂˣ}

/-- The monomials after exchanging the columns of the rows in `R`: the equations are contracted. -/
theorem KoszulPresentation.exists_basis (P : KoszulPresentation a b (weightAction χ) X)
    (R : Finset ι) :
    ∃ e : Module.Basis (Finset ι) ℂ X.carrier,
      (∀ A, e A = Forms.shuffle A R • P.gens ((Pi.basisFun ℂ ι).ExteriorAlgebra (R ∆ A))) ∧
      (∀ h A, X.rep h (e A) = (((∏ k ∈ R, (χ k (strongProj G n ℓ h))⁻¹) *
        ∏ k ∈ A, (if k ∈ R then χ k else (χ k)⁻¹) (strongProj G n ℓ h) : ℂˣ) : ℂ) • e A) ∧
      (∀ A, X.sign (e A) = (-1 : ℂ) ^ (R.card + A.card) • e A) ∧
      (∀ z A A', e.repr (X.diff ∅ z (e A)) A' = koszulCoeff (fun k => if k ∈ R then a k else b k)
        z A A' + koszulCoeff (fun k => if k ∈ R then b k else a k) z A' A) ∧
      ∀ T z, e.repr (X.diff T z (e ∅)) ∅ = (Pi.basisFun ℂ ι).ExteriorAlgebra.repr
        (P.gens.symm (X.diff T z (P.gens ((Pi.basisFun ℂ ι).ExteriorAlgebra R)))) R := by
  let f := (Pi.basisFun ℂ ι).ExteriorAlgebra.map P.gens
  have hf : ∀ A, f A = P.gens ((Pi.basisFun ℂ ι).ExteriorAlgebra A) := fun A =>
    Module.Basis.map_apply _ _ _
  refine ⟨flip f R, fun A => (flip_apply f R A).trans (congrArg _ (hf _)), fun g A => ?_,
    fun A => ?_, fun z A A' => ?_, fun T z => ?_⟩
  · let s := strongProj G n ℓ g
    have h := prod_switch (fun k => (χ k s)⁻¹) (inv_mul_cancel (∏ k ∈ R, (χ k s)⁻¹)) A
    rw [inv_mul_eq_iff_eq_mul] at h
    replace h := congrArg Units.val h
    rw [Units.coe_prod] at h
    rw [flip_apply, map_smul, hf, P.rep_gens, map_basis _ (c := fun k => (((χ k s)⁻¹ : ℂˣ) : ℂ)),
      map_smul, smul_comm, h]
    · congr 3
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ R <;> simp [hk, s]
    · intro k
      funext j
      by_cases hj : j = k
      · subst hj; simp [weightAction, s]
      · simp [weightAction, hj]
  · have h := pow_card_symmDiff (p := R.card) (R := R) ⟨_, rfl⟩ A
    rw [flip_apply, map_smul, hf, P.sign_gens, involute_basis, map_smul, smul_comm, pow_add,
      ← h, pow_add, ← mul_assoc, ← mul_pow]
    simp
  · rw [flip_koszul (a := fun k => a k z) (c := fun k => b k z) (fun A => ?_) R A]
    · refine Eq.trans ?_ (repr_koszul (flip f R) (fun k => if k ∈ R then a k else b k)
        (fun k => if k ∈ R then b k else a k) z A A')
      simp only [ite_apply]
    · rw [hf, P.diff_gens, koszul_monomial, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hf]
  · rw [flip_repr, flip_apply, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc,
      Forms.shuffle_mul_self, one_mul, show R ∆ ∅ = R from symmDiff_bot R, hf]
    rfl

/-- The eigenvalues of the group are inverse products of weights of generators, also after a twist
by `c`. -/
theorem KoszulPresentation.exists_mul_prod_inv_eq (P : KoszulPresentation a b (weightAction χ) X)
    {h : EquivGroup G n ℓ} {v : X.carrier} (hv : v ≠ 0) {c d : ℂ}
    (hd : c • X.rep h v = d • v) :
    ∃ A : Finset ι, c * ∏ k ∈ A, (χ k (strongProj G n ℓ h) : ℂ)⁻¹ = d := by
  obtain ⟨e, -, he, -⟩ := P.exists_basis ∅
  obtain ⟨A, hA⟩ : ∃ A, e.repr v A ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv (e.repr.injective (Finsupp.ext fun A => by simpa using hno A))
  let p : ℂ := ∏ k ∈ A, (χ k (strongProj G n ℓ h) : ℂ)⁻¹
  have hp : e.coord A ∘ₗ X.rep h = p • e.coord A := e.ext fun B => by
    rcases eq_or_ne B A with rfl | hB
    · simp [he, p]
    · simp [he, hB]
  have h1 : e.repr (X.rep h v) A = p * e.repr v A := LinearMap.congr_fun hp v
  have h2 := congrArg (fun w => e.repr w A) hd
  simp only [map_smul, Finsupp.smul_apply, h1, smul_eq_mul, ← mul_assoc] at h2
  exact ⟨A, mul_right_cancel₀ hA h2⟩

end FurtherTheory
