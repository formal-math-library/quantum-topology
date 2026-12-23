/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeHilbertFibreHomotopy
import Canon.Lemmas.OblomkovRozansky.LaurentCech
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The fibres of the projection forgetting a row

Over a chart of one rank less the functions on the first rows are the polynomials in translation
coordinates `τ` over `S = A[X i : i ∈ σ]`, the homogeneous coordinates.  A cover of the fibre is
given by members of `S` in the ideal of the coordinates, among which every coordinate occurs up to
a unit.  So the total complex of this cover and the translations computes the cohomology of
projective space: in degree `0` the constants, in degree `-|σ|` the coefficient of the monomial
with all exponents `-1`, and nothing strictly between.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.fibreCoefficient`: the coefficients of a cochain at a set of
  coordinates.
* `OblomkovRozansky.Markov.constantCochain`: a constant at the single members.

## Main results

* `OblomkovRozansky.Markov.exists_boundary_of_middle`: degrees strictly between `-|σ|` and `0`.
* `OblomkovRozansky.Markov.exists_constant_of_zero`, `eq_zero_of_constant_eq`: degree `0`.
* `OblomkovRozansky.Markov.exists_boundary_of_bottom`, `fibreCoefficient_differential`: degree
  `-|σ|`.
-/

noncomputable section

open Finset MvPolynomial LocalizedCech

namespace OblomkovRozansky.Markov

/-- Localizing at the powers of `a` is localizing at those of a unit times `a`. -/
theorem isLocalizedModule_powers_mul {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {u a : R} (hu : IsUnit u)
    (f : M →ₗ[R] N) [IsLocalizedModule (Submonoid.powers a) f] :
    IsLocalizedModule (Submonoid.powers (u * a)) f := by
  refine ⟨fun x => ?_, fun y => ?_, fun {x₁ x₂} e => ?_⟩
  · obtain ⟨_, k, rfl⟩ := x
    show IsUnit (algebraMap R (Module.End R N) ((u * a) ^ k))
    rw [mul_pow, map_mul]
    exact ((hu.pow k).map _).mul
      (IsLocalizedModule.map_units f (⟨_, k, rfl⟩ : Submonoid.powers a))
  · obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, e⟩ := IsLocalizedModule.surj (Submonoid.powers a) f y
    refine ⟨⟨u ^ k • x, ⟨_, k, rfl⟩⟩, ?_⟩
    simp only [Submonoid.smul_def] at e ⊢
    rw [map_smul, ← e, smul_smul, ← mul_pow]
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) (f := f) e
    refine ⟨⟨_, k, rfl⟩, ?_⟩
    simp only [Submonoid.smul_def] at hk ⊢
    rw [mul_pow, mul_smul, mul_smul, hk]

/-- The Koszul differential of commuting operators squares to zero. -/
theorem koszul_koszul {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    {τ : Type*} [LinearOrder τ] {D : τ → Module.End A M} (hD : ∀ i j, Commute (D i) (D j))
    (x : Finset τ → M) : WeylKoszul.koszul D (WeylKoszul.koszul D x) = 0 := by
  funext J
  simp only [WeylKoszul.koszul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ hp
    obtain ⟨hi, hji, hj⟩ : i ∈ J ∧ j ≠ i ∧ j ∈ J := by simpa using hp
    rw [Finset.erase_right_comm (a := j) (b := i),
      ← Module.End.mul_apply (D j) (D i), (hD j i).eq, Module.End.mul_apply, ← add_smul,
      sign_mul_sign_add hi hj hji.symm, zero_smul]
  · rintro ⟨i, j⟩ hp -
    have hji : j ≠ i := (by simpa using hp : i ∈ J ∧ j ≠ i ∧ j ∈ J).2.1
    simp [hji]
  · rintro ⟨i, j⟩ hp
    obtain ⟨hi, hji, hj⟩ : i ∈ J ∧ j ≠ i ∧ j ∈ J := by simpa using hp
    simp [hi, hj, hji.symm]

/-- Partial derivatives commute. -/
theorem commute_pderiv {R σ : Type*} [CommRing R] (i j : σ) :
    Commute ((pderiv i).toLinearMap : Module.End R (MvPolynomial σ R)) (pderiv j).toLinearMap := by
  classical
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, Derivation.coeFn_coe]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, hp, Pi.single_apply]
    split_ifs <;> simp_all [add_comm]

/-- The translation differential squares to zero. -/
theorem translationDifferential_mul_self (S : Type*) [CommRing S] (τ : Type*) [LinearOrder τ] :
    FibreKoszul.translationDifferential S τ * FibreKoszul.translationDifferential S τ = 0 :=
  LinearMap.ext fun x => koszul_koszul commute_pderiv x

variable {A : Type*} [CommRing A] {σ : Type*} [LinearOrder σ] [Fintype σ] {τ : Type*}
  [LinearOrder τ] {β : Type*} [LinearOrder β] (g : β → MvPolynomial σ A) {N : Finset β → Type*}
  [∀ J, AddCommGroup (N J)] [∀ J, Module (MvPolynomial σ A) (N J)]
  (φ : ∀ J, (Finset τ → MvPolynomial τ (MvPolynomial σ A)) →ₗ[MvPolynomial σ A] N J)
  [∀ J, IsLocalizedModule (Submonoid.powers (∏ b ∈ J, g b)) (φ J)] (e : σ ↪o β)

/-- The cochains of the members that are coordinates. -/
abbrev coordinateMap (J : Finset σ) :
    (Finset τ → MvPolynomial τ (MvPolynomial σ A)) →ₗ[MvPolynomial σ A] N (J.map e.toEmbedding) :=
  φ (J.map e.toEmbedding)

omit [Fintype σ] [LinearOrder τ] in
/-- The cochains at the coordinates localize at the products of their members. -/
theorem isLocalizedModule_coordinateMap (J : Finset σ) :
    IsLocalizedModule (Submonoid.powers (∏ i ∈ J, g (e i))) (coordinateMap φ e J) := by
  rw [show ∏ i ∈ J, g (e i) = ∏ b ∈ J.map e.toEmbedding, g b by rw [Finset.prod_map]; rfl]
  infer_instance

/-- The localization of the polynomials in the coordinates. -/
abbrev coordinateLocal (J : Finset σ) :=
  LocalizedModule.mkLinearMap (Submonoid.powers (∏ i ∈ J, (X i : MvPolynomial σ A)))
    (MvPolynomial σ A)

variable (hge : ∀ i, ∃ u : A, IsUnit u ∧ g (e i) = C u * X i)

omit [Fintype σ] in
include hge in
/-- The product of members is a unit times that of the coordinates. -/
theorem exists_prod_coordinate (J : Finset σ) :
    ∃ u : A, IsUnit u ∧ ∏ i ∈ J, g (e i) = C u * ∏ i ∈ J, (X i : MvPolynomial σ A) := by
  choose u hu hg using hge
  exact ⟨∏ i ∈ J, u i, IsUnit.prod_iff.2 fun i _ => hu i, by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hg i⟩

omit [Fintype σ] in
include hge in
/-- The polynomials in the coordinates localize at the products of the members. -/
theorem isLocalizedModule_coordinateLocal (J : Finset σ) :
    IsLocalizedModule (Submonoid.powers (∏ i ∈ J, g (e i)))
      (coordinateLocal (A := A) J) :=
  by
  obtain ⟨u, hu, h⟩ := exists_prod_coordinate g e hge J
  rw [h]
  exact isLocalizedModule_powers_mul (hu.map C) _

/-- The constant terms of a cochain on the sets of coordinates, evaluated at no translation. -/
def fibreEvaluation (x : ∀ J, N J) (J : Finset σ) :
    LocalizedModule (Submonoid.powers (∏ i ∈ J, (X i : MvPolynomial σ A))) (MvPolynomial σ A) :=
  haveI := isLocalizedModule_coordinateMap g φ e
  haveI := isLocalizedModule_coordinateLocal g e hge
  CechHomotopy.cochainMap (fun i => g (e i)) (coordinateMap φ e) coordinateLocal
    (FibreKoszul.evaluation (MvPolynomial σ A) τ) (fun K => x (K.map e.toEmbedding)) J

/-- The coefficients of the constant term of a cochain at a set of coordinates. -/
def fibreCoefficient (x : ∀ J, N J) (J : Finset σ) : (σ →₀ ℤ) →₀ A :=
  LaurentCech.coefficients coordinateLocal J (fibreEvaluation g φ e hge x J)

omit [Fintype σ] [LinearOrder τ] in
/-- The constant term of the fraction of a cochain. -/
theorem smul_pow_fibreEvaluation {x : ∀ J, N J} {J : Finset σ} {k : ℕ}
    {p : Finset τ → MvPolynomial τ (MvPolynomial σ A)}
    (h : (∏ b ∈ J.map e.toEmbedding, g b) ^ k • x (J.map e.toEmbedding) = φ _ p) :
    (∏ i ∈ J, g (e i)) ^ k • fibreEvaluation g φ e hge x J =
      coordinateLocal J (coeff 0 (p ∅)) := by
  have := isLocalizedModule_coordinateMap g φ e
  have := isLocalizedModule_coordinateLocal g e hge
  rw [Finset.prod_map] at h
  rw [fibreEvaluation, CechHomotopy.cochainMap_apply, ← map_smul]
  exact (congrArg _ h).trans
    (CechHomotopy.localHom_apply _ (coordinateMap φ e) coordinateLocal J _ p)

omit [Fintype σ] [LinearOrder τ] in
/-- Restriction of the coordinates. -/
theorem restrict_coordinateMap {I J : Finset σ} (h : I ⊆ J) (v : N (I.map e.toEmbedding)) :
    haveI := isLocalizedModule_coordinateMap g φ e
    restrict (fun i => g (e i)) (coordinateMap φ e) I J v =
      restrict g φ (I.map e.toEmbedding) (J.map e.toEmbedding) v := by
  have := isLocalizedModule_coordinateMap g φ e
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ i ∈ I, g (e i)))
    (coordinateMap φ e I) (j := restrict (fun i => g (e i)) (coordinateMap φ e) I J)
    (k := restrict g φ (I.map e.toEmbedding) (J.map e.toEmbedding))
    (isUnit_prod_of_subset _ (coordinateMap φ e) h) ?_) v
  ext m
  simp [h, coordinateMap]

omit [Fintype σ] in
/-- Both families restrict the localized polynomials in the same way. -/
theorem restrict_coordinateLocal {I J : Finset σ} (h : I ⊆ J)
    (v : LocalizedModule (Submonoid.powers (∏ i ∈ I, (X i : MvPolynomial σ A)))
      (MvPolynomial σ A)) :
    haveI := isLocalizedModule_coordinateLocal g e hge
    restrict (fun i => g (e i)) coordinateLocal I J v = restrict X coordinateLocal I J v := by
  have := isLocalizedModule_coordinateLocal g e hge
  refine LinearMap.congr_fun (IsLocalizedModule.ext
    (Submonoid.powers (∏ j ∈ I, (X j : MvPolynomial σ A))) (coordinateLocal I)
    (j := restrict (fun i => g (e i)) coordinateLocal I J)
    (k := restrict X coordinateLocal I J)
    (isUnit_prod_of_subset X coordinateLocal h) (LinearMap.ext fun m => ?_)) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, restrict_apply _ _ h, restrict_apply _ _ h]

omit [Fintype σ] [LinearOrder τ] in
/-- The differential on the sets of coordinates. -/
theorem differential_coordinateMap (d : Module.End (MvPolynomial σ A)
      (Finset τ → MvPolynomial τ (MvPolynomial σ A))) (x : ∀ J, N J) (J : Finset σ) :
    haveI := isLocalizedModule_coordinateMap g φ e
    differential (fun i => g (e i)) (coordinateMap φ e) d (fun K => x (K.map e.toEmbedding)) J =
      differential g φ d x (J.map e.toEmbedding) := by
  have := isLocalizedModule_coordinateMap g φ e
  rw [differential_apply, differential_apply, Finset.sum_map, Finset.card_map]
  congr 1
  · congr 1
    refine LinearMap.congr_fun (IsLocalizedModule.linearMap_ext
      (Submonoid.powers (∏ i ∈ J, g (e i))) (coordinateMap φ e J) (coordinateMap φ e J)
      (g := localEnd (fun i => g (e i)) (coordinateMap φ e) J d)
      (g' := localEnd g φ (J.map e.toEmbedding) d) (LinearMap.ext fun m => ?_)) _
    simp [coordinateMap]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [restrict_coordinateMap g φ e (J.erase_subset i)]
    congr 1
    · simp [sign, Finset.filter_map]
    · rw [show (J.erase i).map e.toEmbedding = (J.map e.toEmbedding).erase (e.toEmbedding i) from
        Finset.map_erase _ _ _]

omit [Fintype σ] in
/-- The constant terms commute with the differentials. -/
theorem fibreEvaluation_differential (x : ∀ J, N J) :
    fibreEvaluation g φ e hge
        (differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) x) =
      differential X coordinateLocal 0 (fibreEvaluation g φ e hge x) := by
  have := isLocalizedModule_coordinateMap g φ e
  have := isLocalizedModule_coordinateLocal g e hge
  funext J
  rw [fibreEvaluation, show (fun K => differential g φ
      (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) x (K.map e.toEmbedding)) =
      differential (fun i => g (e i)) (coordinateMap φ e)
        (FibreKoszul.translationDifferential (MvPolynomial σ A) τ)
        (fun K => x (K.map e.toEmbedding)) from
    funext fun K => (differential_coordinateMap g φ e _ x K).symm,
    ← FibreKoszul.differential_evaluation (g := fun i => g (e i))]
  rw [differential_apply, differential_apply]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg _ (restrict_coordinateLocal g e hge (J.erase_subset i) _)

variable {g φ e} {K : Type*} [Field K] [CharZero K] [Algebra K A] [Fintype τ] [Fintype β]
  (hspan : ∀ b, g b ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ A)))

variable (K) in
include K hspan in
/-- A cycle of the cover whose constant terms are a boundary is one. -/
theorem exists_boundary_of_fibreEvaluation {x : ∀ J, N J} (hx₀ : x ∅ = 0)
    (hcycle : ∀ J ∈ cover univ,
      differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) x J = 0)
    {y₀ : ∀ J : Finset σ, LocalizedModule (Submonoid.powers (∏ i ∈ J, (X i : MvPolynomial σ A)))
      (MvPolynomial σ A)}
    (hy₀ : y₀ ∅ = 0)
    (hyx : ∀ J : Finset σ, J.Nonempty →
      differential X coordinateLocal 0 y₀ J = fibreEvaluation g φ e hge x J) :
    ∃ y : ∀ J, N J, (∀ J ∉ cover univ, y J = 0) ∧ ∀ J ∈ cover univ,
      differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) y J = x J := by
  classical
  have := isLocalizedModule_coordinateMap g φ e
  have := isLocalizedModule_coordinateLocal g e hge
  let := Algebra.compHom (MvPolynomial σ A) (algebraMap K A)
  let d := FibreKoszul.translationDifferential (MvPolynomial σ A) τ
  set g' := fun i => g (e i)
  set x' : ∀ J : Finset σ, N (J.map e.toEmbedding) := fun J => x (J.map e.toEmbedding)
  obtain ⟨h, hh⟩ := FibreKoszul.exists_cechHomotopy K g' (coordinateMap φ e) coordinateLocal
  set w := CechHomotopy.cochainHomotopy g' (coordinateMap φ e) h x' +
    CechHomotopy.cochainMap g' coordinateLocal (coordinateMap φ e)
      (FibreKoszul.inclusion (MvPolynomial σ A) τ) y₀
  have hw₀ : w ∅ = 0 := by
    have hx' : x' ∅ = 0 := by
      show x (Finset.map _ ∅) = 0
      rw [Finset.map_empty]
      exact hx₀
    show (-1 : MvPolynomial σ A) ^ (∅ : Finset σ).card •
        CechHomotopy.localHom g' (coordinateMap φ e) (coordinateMap φ e) ∅ h (x' ∅) +
      CechHomotopy.cochainMap g' coordinateLocal (coordinateMap φ e)
        (FibreKoszul.inclusion (MvPolynomial σ A) τ) y₀ ∅ = 0
    rw [hx', CechHomotopy.cochainMap_apply, hy₀, map_zero, map_zero, smul_zero, add_zero]
  have hdw : ∀ J : Finset σ, J.Nonempty →
      differential g' (coordinateMap φ e) d w J = x' J := fun J hJ => by
    have hD : differential g' (coordinateMap φ e)
        (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) x' J = 0 := by
      rw [differential_coordinateMap, hcycle _ ⟨hJ.map, subset_univ _⟩]
    have h1 := congrFun (hh x') J
    simp only [Pi.sub_apply, Pi.add_apply, CechHomotopy.cochainHomotopy, hD, map_zero,
      smul_zero, add_zero] at h1
    have h2 := congrFun (FibreKoszul.differential_inclusion g' (coordinateMap φ e) coordinateLocal
      y₀) J
    have h3 : differential g' coordinateLocal 0 y₀ J =
        differential X coordinateLocal 0 y₀ J := by
      rw [differential_apply, differential_apply]
      simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_add]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg _ (restrict_coordinateLocal g e hge (J.erase_subset i) _)
    rw [CechHomotopy.cochainMap_apply, h3, hyx J hJ] at h2
    simp only [w, map_add, Pi.add_apply]
    rw [h2, ← h1]
    exact sub_add_cancel _ _
  set I₀ := (univ : Finset σ).map e.toEmbedding
  have hrange : ∀ J ⊆ I₀, ∃ J₀ : Finset σ, J = J₀.map e.toEmbedding := fun J hJ =>
    (Finset.subset_map_iff.1 hJ).imp fun _ h => h.2
  let y : ∀ J, N J := ∑ J₀ : Finset σ, Pi.single (J₀.map e.toEmbedding) (w J₀)
  have hy : ∀ J₀, y (J₀.map e.toEmbedding) = w J₀ := fun J₀ => by
    simp only [y, Finset.sum_apply]
    rw [Finset.sum_eq_single J₀ (fun J₁ _ hne => Pi.single_eq_of_ne
      (fun h => hne (Finset.map_injective _ h).symm) _) (fun h => absurd (mem_univ _) h),
      Pi.single_eq_same]
  refine isBoundary_of_subcover g φ (translationDifferential_mul_self _ τ)
    (S := ∅) (fun a ha => absurd ha (Set.notMem_empty a)) (I₀ := I₀) (subset_univ _)
    (fun b _ => Ideal.le_radical ((Ideal.span_le.2 ?_) (hspan b)))
    (fun J hJ => ?_) hcycle (y := y) (fun J hJ => ?_) fun J hJ => ?_
  · rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu, hg⟩ := hge i
    refine (Ideal.unit_mul_mem_iff_mem _ (hu.map C)).1 ?_
    rw [← hg]
    exact Ideal.subset_span (Or.inr ⟨e i, by simp [I₀], rfl⟩)
  · obtain rfl : J = ∅ := by
      simpa [cover, Finset.not_nonempty_iff_eq_empty] using hJ
    exact hx₀
  · by_cases hJs : J ⊆ I₀
    · obtain rfl : J = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun h => hJ ⟨h, hJs⟩
      rw [show (∅ : Finset β) = (∅ : Finset σ).map e.toEmbedding from (Finset.map_empty _).symm, hy]
      exact hw₀
    · simp only [y, Finset.sum_apply]
      exact Finset.sum_eq_zero fun J₀ _ => Pi.single_eq_of_ne
        (fun h => hJs (by rw [h]; exact Finset.map_subset_map.2 (subset_univ _))) _
  · obtain ⟨J₀, rfl⟩ := hrange J hJ.2
    have hne : J₀.Nonempty := Finset.map_nonempty.1 hJ.1
    rw [← differential_coordinateMap g φ e,
      show (fun J₁ : Finset σ => y (J₁.map e.toEmbedding)) = w from funext hy]
    exact hdw J₀ hne

variable {x : ∀ J, N J} (hx₀ : x ∅ = 0)
  (hcycle : ∀ J ∈ cover univ,
    differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) x J = 0)

omit [Fintype τ] in
include hcycle in
/-- The constant terms of a cycle are a cycle. -/
theorem differential_fibreEvaluation :
    ∀ J ∈ cover (univ : Finset σ),
      differential X coordinateLocal 0 (fibreEvaluation g φ e hge x) J = 0 := fun J hJ => by
  have := isLocalizedModule_coordinateMap g φ e
  have := isLocalizedModule_coordinateLocal g e hge
  rw [← fibreEvaluation_differential, fibreEvaluation, CechHomotopy.cochainMap_apply,
    hcycle _ ⟨hJ.1.map, subset_univ _⟩, map_zero]

variable (K) in
include K hspan hx₀ hcycle in
/-- **In the degrees strictly between `-|σ|` and `0`** every cycle is a boundary. -/
theorem exists_boundary_of_middle {m : ℤ} (hm₀ : m < 0) (hm : -(Fintype.card σ : ℤ) < m)
    (hdeg : ∀ J n, fibreCoefficient g φ e hge x J n ≠ 0 → ∑ i, n i = m) :
    ∃ y : ∀ J, N J, (∀ J ∉ cover univ, y J = 0) ∧ ∀ J ∈ cover univ,
      differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) y J = x J := by
  obtain ⟨y₀, hy₀, -, hy⟩ := LaurentCech.exists_boundary_of_degree coordinateLocal
    (differential_fibreEvaluation hge hcycle) hm₀ hm hdeg
  exact exists_boundary_of_fibreEvaluation hge K hspan hx₀ hcycle hy₀ fun J _ => hy J

variable (φ) in
/-- The constant `a` at the single members and no translation. -/
def constantCochain (a : A) (J : Finset β) : N J :=
  if J.card = 1 then φ J (FibreKoszul.inclusion (MvPolynomial σ A) τ (C a)) else 0

omit [LinearOrder σ] [Fintype σ] [Fintype τ] [Fintype β] in
/-- Constants are cycles of the cover. -/
theorem differential_constantCochain (a : A) :
    differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ)
      (constantCochain φ a) = 0 := by
  funext J
  rw [differential_apply, constantCochain, Pi.zero_apply]
  have hd : FibreKoszul.translationDifferential (MvPolynomial σ A) τ
      (FibreKoszul.inclusion (MvPolynomial σ A) τ (C a)) = 0 :=
    LinearMap.congr_fun FibreKoszul.translationDifferential_comp_inclusion _
  rw [show localEnd g φ J (FibreKoszul.translationDifferential (MvPolynomial σ A) τ)
      (if J.card = 1 then φ J (FibreKoszul.inclusion (MvPolynomial σ A) τ (C a)) else 0) = 0 by
    split_ifs
    · rw [localEnd_apply, hd, map_zero]
    · rw [map_zero], smul_zero, zero_add]
  by_cases h2 : J.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h2
    have ei : ({i, j} : Finset β).erase i = {j} := by simp [hij]
    have ej : ({i, j} : Finset β).erase j = {i} := by ext a; simp; grind
    rw [Finset.sum_pair hij, ei, ej]
    simp only [constantCochain, Finset.card_singleton, if_true]
    rw [restrict_apply g φ (by simp), restrict_apply g φ (by simp), ← add_smul]
    have h := sign_mul_sign_add (R := MvPolynomial σ A) (i := i) (j := j) (J := {i, j})
      (by simp) (by simp) hij
    rw [ei, ej] at h
    simp only [sign, Finset.filter_singleton, lt_irrefl, if_false, Finset.card_empty, pow_zero,
      mul_one] at h
    rw [show (sign i {i, j} : MvPolynomial σ A) + sign j {i, j} = 0 from h, zero_smul]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [constantCochain, if_neg fun h => h2 (by rw [← Finset.card_erase_add_one hi, h]), map_zero,
      smul_zero]

omit [Fintype σ] [Fintype τ] [Fintype β] in
/-- The constant terms of a constant. -/
theorem fibreEvaluation_constantCochain (a : A) (J : Finset σ) :
    fibreEvaluation g φ e hge (constantCochain φ a) J =
      if J.card = 1 then coordinateLocal J (C a) else 0 := by
  have := isLocalizedModule_coordinateMap g φ e
  have := isLocalizedModule_coordinateLocal g e hge
  rw [fibreEvaluation, CechHomotopy.cochainMap_apply, constantCochain, Finset.card_map]
  split_ifs
  · exact (CechHomotopy.localHom_apply _ (coordinateMap φ e) coordinateLocal J _ _).trans
      (congrArg _ (LinearMap.congr_fun (FibreKoszul.evaluation_comp_inclusion
        (S := MvPolynomial σ A) (τ := τ)) (C a)))
  · rw [map_zero]

variable (K) in
include K hspan hx₀ hcycle in
/-- **In degree `0`** every cycle is a constant up to a boundary. -/
theorem exists_constant_of_zero [Nonempty σ]
    (hdeg : ∀ J n, fibreCoefficient g φ e hge x J n ≠ 0 → ∑ i, n i = 0) :
    ∃ (a : A) (y : ∀ J, N J), (∀ J ∉ cover univ, y J = 0) ∧ ∀ J ∈ cover univ,
      x J = differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) y J +
        constantCochain φ a J := by
  have := isLocalizedModule_coordinateMap g φ e
  have := isLocalizedModule_coordinateLocal g e hge
  obtain ⟨y₀, a, hy₀, -, hy⟩ := LaurentCech.exists_constant_of_degree_zero coordinateLocal
    (differential_fibreEvaluation hge hcycle) hdeg
  obtain ⟨y, hy', hyx⟩ := exists_boundary_of_fibreEvaluation hge K hspan
    (x := x - constantCochain φ a)
    (by rw [Pi.sub_apply, hx₀, constantCochain, if_neg (by simp), sub_zero])
    (fun J hJ => by
      rw [map_sub, Pi.sub_apply, hcycle J hJ, differential_constantCochain, Pi.zero_apply,
        sub_zero])
    hy₀ fun J _ => by
      have hc := fibreEvaluation_constantCochain (φ := φ) hge a J
      rw [fibreEvaluation, CechHomotopy.cochainMap_apply] at hc ⊢
      rw [Pi.sub_apply, map_sub, hc]
      exact eq_sub_of_add_eq (hy J).symm
  exact ⟨a, y, hy', fun J hJ => by rw [hyx J hJ, Pi.sub_apply, sub_add_cancel]⟩

omit [Fintype σ] [Fintype τ] [Fintype β] in
include hge in
/-- A constant is a boundary only if it is zero. -/
theorem eq_zero_of_constant_eq {a : A} {y : ∀ J, N J} (hy₀ : y ∅ = 0) {i : σ}
    (h : differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) y {e i} =
      constantCochain φ a {e i}) : a = 0 := by
  have := isLocalizedModule_coordinateMap g φ e
  have := isLocalizedModule_coordinateLocal g e hge
  have h1 : differential X coordinateLocal 0 (fibreEvaluation g φ e hge y) {i} =
      coordinateLocal {i} (C a) := by
    have hc := fibreEvaluation_constantCochain (φ := φ) hge a {i}
    rw [Finset.card_singleton, if_pos rfl] at hc
    rw [← hc, ← fibreEvaluation_differential, fibreEvaluation, fibreEvaluation,
      CechHomotopy.cochainMap_apply, CechHomotopy.cochainMap_apply]
    refine congrArg _ ?_
    convert h using 2 <;> simp
  refine C_eq_zero.1 (LaurentCech.eq_zero_of_differential_eq coordinateLocal ?_ h1)
  have hy' : y ((∅ : Finset σ).map e.toEmbedding) = 0 := by
    rw [Finset.map_empty]
    exact hy₀
  rw [fibreEvaluation, CechHomotopy.cochainMap_apply, hy', map_zero]

variable (K) in
include K hspan hx₀ hcycle in
/-- **In degree `-|σ|`** a cycle is a boundary if the coefficient of the monomial with all
exponents `-1` vanishes. -/
theorem exists_boundary_of_bottom [Nonempty σ]
    (hdeg : ∀ J n, fibreCoefficient g φ e hge x J n ≠ 0 → ∑ i, n i = -(Fintype.card σ : ℤ))
    (htop : fibreCoefficient g φ e hge x univ (-LaurentCech.ones univ) = 0) :
    ∃ y : ∀ J, N J, (∀ J ∉ cover univ, y J = 0) ∧ ∀ J ∈ cover univ,
      differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) y J = x J := by
  obtain ⟨v, hv⟩ := LaurentCech.exists_coefficients_eq
    (coordinateLocal (A := A) (σ := σ)) (J := univ)
    (Finsupp.single (-LaurentCech.ones univ) 1) fun n _ i hi => absurd (mem_univ i) hi
  obtain ⟨y₀, hy₀, -, hy⟩ := LaurentCech.exists_top_of_degree coordinateLocal
    (differential_fibreEvaluation hge hcycle) hv hdeg
  refine exists_boundary_of_fibreEvaluation hge K hspan hx₀ hcycle hy₀ fun J _ => ?_
  rw [hy J, show LaurentCech.coefficients coordinateLocal univ
    (fibreEvaluation g φ e hge x univ) (-LaurentCech.ones univ) = 0 from htop]
  simp

omit [Fintype σ] [Fintype τ] [Fintype β] in
/-- Boundaries have no monomial with all exponents negative. -/
theorem fibreCoefficient_differential (y : ∀ J, N J) {n : σ →₀ ℤ} (hn : ∀ i, n i < 0)
    (J : Finset σ) :
    fibreCoefficient g φ e hge
      (differential g φ (FibreKoszul.translationDifferential (MvPolynomial σ A) τ) y) J n = 0 := by
  rw [fibreCoefficient, fibreEvaluation_differential]
  exact LaurentCech.coefficients_differential_of_neg coordinateLocal _ J hn

omit [LinearOrder τ] [Fintype τ] [Fintype β] in
/-- **The degree of the coefficients.** If the constant term of a numerator of a cochain over the
`k`-th power of the members is homogeneous of degree `m + k |J|`, the exponents at `J` have
sum `m`. -/
theorem sum_eq_of_fibreCoefficient_ne_zero {J : Finset σ} {k : ℕ} {m : ℤ} {d : ℕ}
    (hd : (d : ℤ) = m + k * J.card) {p : Finset τ → MvPolynomial τ (MvPolynomial σ A)}
    (hp : (∏ b ∈ J.map e.toEmbedding, g b) ^ k • x (J.map e.toEmbedding) = φ _ p)
    (hhom : MvPolynomial.IsHomogeneous (coeff 0 (p ∅) : MvPolynomial σ A) d) {n : σ →₀ ℤ}
    (hn : fibreCoefficient g φ e hge x J n ≠ 0) : ∑ i, n i = m := by
  obtain ⟨u, hu, hprod⟩ := exists_prod_coordinate g e hge J
  set q := coeff 0 (p ∅)
  have h : (∏ i ∈ J, (X i : MvPolynomial σ A)) ^ k • fibreEvaluation g φ e hge x J =
      coordinateLocal J (C ((↑hu.unit⁻¹ : A) ^ k) * q) := by
    rw [← smul_eq_mul, map_smul, ← smul_pow_fibreEvaluation g φ e hge hp, smul_smul, hprod,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← mul_pow, hu.val_inv_mul, one_pow, map_one,
      one_mul]
  have hc := congrArg (fun f => f (k • LaurentCech.ones J + n))
    (congrArg (LaurentCech.coefficients coordinateLocal J) h)
  rw [LaurentCech.coefficients_apply] at hc
  change (LaurentCech.toLaurent coordinateLocal J _).coeff _ = _ at hc
  rw [LaurentCech.toLaurent_smul, LaurentCech.ofPolynomial_prod_pow,
    AddMonoidAlgebra.coeff_single_mul_add, one_mul] at hc
  have hne : Finsupp.mapDomain LaurentCech.toExponent
      (AddMonoidAlgebra.coeff (C ((↑hu.unit⁻¹ : A) ^ k) * q))
      (k • LaurentCech.ones J + n) ≠ 0 := hc ▸ hn
  obtain ⟨a, ha, han⟩ : ∃ a, coeff a (C ((↑hu.unit⁻¹ : A) ^ k) * q) ≠ 0 ∧
      LaurentCech.toExponent a = k • LaurentCech.ones J + n := by
    classical
    obtain ⟨a, ha, han⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 hne))
    exact ⟨a, Finsupp.mem_support_iff.1 ha, han⟩
  rw [coeff_C_mul] at ha
  have hdeg := hhom (right_ne_zero_of_mul ha)
  have hsum : ∑ i, (a i : ℤ) = k * J.card + ∑ i, n i := by
    have e' : ∀ i, (a i : ℤ) = k • LaurentCech.ones J i + n i := fun i => by
      have := DFunLike.congr_fun han i
      simpa using this
    simp only [e', Finset.sum_add_distrib, LaurentCech.ones_apply]
    simp [mul_comm]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  have : (∑ i, (a i : ℤ)) = (d : ℤ) := by rw [← hdeg]; push_cast; rfl
  omega

end OblomkovRozansky.Markov
