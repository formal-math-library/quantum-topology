import Canon.Other.Proofs.DiagramAlgebra.KLR.Projective
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.ChangeRing
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Factor
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Change of coefficients in KLR algebras

A ring homomorphism `f : k →+* k'` that carries the parameters `P` to `P'` induces a semilinear
ring homomorphism `R(ν) → R'(ν)` that keeps generators and degrees and exhibits `R'(ν)` as the
base change of `R(ν)`: its range spans, and every semilinear map out of `R(ν)` factors through it.
On Grothendieck groups it keeps the classes of sequences of divided powers.

## Main definitions

* `Canon.KLR.coeffMap`: the map of algebras.
* `Canon.KLR.K0.coeffMap`: the map of Grothendieck groups.

## Main statements

* `Canon.KLR.exists_linearMap_coeffMap`: the universal property of base change.
-/

noncomputable section

namespace Canon.KLR

open scoped TensorProduct
open AddMonoidAlgebra (single)

universe u v w

variable {I : Type u} {D : CartanDatum I} {k : Type v} {k' : Type w} [CommRing k] [CommRing k']

section evalPair

variable {f : k →+* k'} {A B F : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k' B]
  [FunLike F A B] [RingHomClass F A B]

lemma map_evalPair_semilinear (φ : F) (hφ : ∀ (c : k) (a : A), φ (c • a) = f c • φ a)
    (p : MvPolynomial (Fin 2) k) (a b : A) :
    φ (evalPair p a b) = evalPair (p.map f) (φ a) (φ b) := by
  simp only [evalPair, map_sum, hφ, map_mul, map_pow]
  rw [Finset.sum_subset (MvPolynomial.support_map_subset f p)]
  · simp [MvPolynomial.coeff_map]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

lemma map_dividedDiff_semilinear (φ : F) (hφ : ∀ (c : k) (a : A), φ (c • a) = f c • φ a)
    (p : MvPolynomial (Fin 2) k) (a b c : A) :
    φ (dividedDiff p a b c) = dividedDiff (p.map f) (φ a) (φ b) (φ c) := by
  simp only [dividedDiff, map_sum, hφ, map_mul, map_pow]
  rw [Finset.sum_subset (MvPolynomial.support_map_subset f p)]
  · simp [MvPolynomial.coeff_map]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

end evalPair

/-- The change of coefficients on the free algebra of the generators. -/
def coeffFree (f : k →+* k') (ν : I →₀ ℕ) :
    FreeAlgebra k (Gen ν) →+* FreeAlgebra k' (Gen ν) :=
  letI := f.toAlgebra
  (FreeAlgebra.lift k (FreeAlgebra.ι k')).toRingHom

variable {f : k →+* k'} {P : KLRParameters D k} {P' : KLRParameters D k'} {ν : I →₀ ℕ}

@[simp] lemma coeffFree_ι (g : Gen ν) :
    coeffFree f ν (FreeAlgebra.ι k g) = FreeAlgebra.ι k' g := by
  let _ := f.toAlgebra
  exact FreeAlgebra.lift_ι_apply _ g

@[simp] lemma coeffFree_algebraMap (c : k) :
    coeffFree f ν (algebraMap k _ c) = algebraMap k' _ (f c) := by
  let _ := f.toAlgebra
  exact (FreeAlgebra.lift k (FreeAlgebra.ι k' (X := Gen ν))).commutes c

lemma coeffFree_smul (c : k) (a : FreeAlgebra k (Gen ν)) :
    coeffFree f ν (c • a) = f c • coeffFree f ν a := by
  rw [Algebra.smul_def, map_mul, coeffFree_algebraMap, ← Algebra.smul_def]

variable (hf : ∀ i j, MvPolynomial.map f (P.Q i j) = P'.Q i j)

include hf in
lemma rel_coeffFree {a b : FreeAlgebra k (Gen ν)} (h : Rel P ν a b) :
    Rel P' ν (coeffFree f ν a) (coeffFree f ν b) := by
  classical
  cases h <;>
    simp only [map_mul, map_sub, map_sum, map_one, map_zero, apply_ite (coeffFree f ν),
      coeffFree_ι, map_evalPair_semilinear (coeffFree f ν) coeffFree_smul,
      map_dividedDiff_semilinear (coeffFree f ν) coeffFree_smul, hf] <;>
    constructor <;> assumption

include hf in
lemma exists_rel_coeffFree {a b : FreeAlgebra k' (Gen ν)} (h : Rel P' ν a b) :
    ∃ a₀ b₀, Rel P ν a₀ b₀ ∧ coeffFree f ν a₀ = a ∧ coeffFree f ν b₀ = b := by
  classical
  have hs₁ := map_evalPair_semilinear (coeffFree f ν) coeffFree_smul
  have hs₂ := map_dividedDiff_semilinear (coeffFree f ν) coeffFree_smul
  cases h with
  | e_mul_e s t => exact ⟨_, _, .e_mul_e s t, by simp, by simp [apply_ite (coeffFree f ν)]⟩
  | sum_e => exact ⟨_, _, .sum_e, by simp, by simp⟩
  | x_out a h₁ => exact ⟨_, _, .x_out a h₁, by simp, by simp⟩
  | tau_out a h₁ => exact ⟨_, _, .tau_out a h₁, by simp, by simp⟩
  | x_mul_e a s => exact ⟨_, _, .x_mul_e a s, by simp, by simp⟩
  | tau_mul_e a s => exact ⟨_, _, .tau_mul_e a s, by simp, by simp⟩
  | x_mul_x a b => exact ⟨_, _, .x_mul_x a b, by simp, by simp⟩
  | tau_mul_tau a b h₁ => exact ⟨_, _, .tau_mul_tau a b h₁, by simp, by simp⟩
  | tau_mul_x a b h₁ h₂ => exact ⟨_, _, .tau_mul_x a b h₁ h₂, by simp, by simp⟩
  | tau_mul_x_left s l₁ l₂ i j hs => exact ⟨_, _, .tau_mul_x_left s l₁ l₂ i j hs, by simp, by simp [apply_ite (coeffFree f ν)]⟩
  | x_mul_tau_left s l₁ l₂ i j hs => exact ⟨_, _, .x_mul_tau_left s l₁ l₂ i j hs, by simp, by simp [apply_ite (coeffFree f ν)]⟩
  | tau_sq s l₁ l₂ i j hs => exact ⟨_, _, .tau_sq s l₁ l₂ i j hs, by simp, by simp [hs₁, hf]⟩
  | braid s l₁ l₂ i j l hs => exact ⟨_, _, .braid s l₁ l₂ i j l hs, by simp, by simp [hs₂, hf, apply_ite (coeffFree f ν)]⟩

variable (ν) in
/-- The change of coefficients `R(ν) → R'(ν)`: it sends generators to generators and acts on
scalars by `f`. -/
def coeffMap : KLRAlgebra P ν →+* KLRAlgebra P' ν :=
  RingQuot.lift ⟨(mk P' ν).toRingHom.comp (coeffFree f ν),
    fun _ _ h => mk_rel P' ν (rel_coeffFree hf h)⟩

lemma coeffMap_mk (a : FreeAlgebra k (Gen ν)) :
    coeffMap ν hf (mk P ν a) = mk P' ν (coeffFree f ν a) := by
  have h := RingQuot.lift_mkRingHom_apply ((mk P' ν).toRingHom.comp (coeffFree f ν))
    (fun _ _ h => mk_rel P' ν (rel_coeffFree hf h)) a
  rw [← RingQuot.mkAlgHom_coe k (Rel P ν)] at h
  exact h

@[simp] lemma coeffMap_e (s : Seq ν) : coeffMap ν hf (e P s) = e P' s := by
  simp [e, coeffMap_mk]

@[simp] lemma coeffMap_x (a : ℕ) : coeffMap ν hf (x P ν a) = x P' ν a := by
  simp [x, coeffMap_mk]

@[simp] lemma coeffMap_tau (a : ℕ) : coeffMap ν hf (tau P ν a) = tau P' ν a := by
  simp [tau, coeffMap_mk]

@[simp] lemma coeffMap_algebraMap (c : k) :
    coeffMap ν hf (algebraMap k _ c) = algebraMap k' _ (f c) := by
  rw [← (mk P ν).commutes, coeffMap_mk, coeffFree_algebraMap, AlgHom.commutes]

lemma coeffMap_smul (c : k) (a : KLRAlgebra P ν) :
    coeffMap ν hf (c • a) = f c • coeffMap ν hf a := by
  rw [Algebra.smul_def, map_mul, coeffMap_algebraMap, ← Algebra.smul_def]

/-- The change of coefficients commutes with the degree maps. -/
lemma degreeMap_coeffMap (r : KLRAlgebra P ν) :
    degreeMap P' ν (coeffMap ν hf r) =
      AddMonoidAlgebra.mapRingHom ℤ (coeffMap ν hf) (degreeMap P ν r) := by
  induction r using KLR.induction with
  | algebraMap c =>
    rw [coeffMap_algebraMap, AlgHom.commutes, AlgHom.commutes,
      AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Function.comp_apply, AddMonoidAlgebra.mapRingHom_single, coeffMap_algebraMap]
  | e s =>
    rw [coeffMap_e, e, e, degreeMap, degreeMap, lift_mk, lift_mk, degreeGen, degreeGen,
      AddMonoidAlgebra.mapRingHom_single, coeffMap_e]
  | x a =>
    rw [coeffMap_x, x, x, degreeMap, degreeMap, lift_mk, lift_mk, degreeGen, degreeGen, weighted,
      weighted, map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [AddMonoidAlgebra.mapRingHom_single, map_mul, coeffMap_x, coeffMap_e]
  | tau a =>
    rw [coeffMap_tau, tau, tau, degreeMap, degreeMap, lift_mk, lift_mk, degreeGen, degreeGen,
      weighted, weighted, map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [AddMonoidAlgebra.mapRingHom_single, map_mul, coeffMap_tau, coeffMap_e]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]

lemma coeffMap_mem_degreePiece ⦃n : ℤ⦄ ⦃a : KLRAlgebra P ν⦄ (ha : a ∈ degreePiece P ν n) :
    coeffMap ν hf a ∈ degreePiece P' ν n := by
  rw [mem_degreePiece] at ha ⊢
  rw [degreeMap_coeffMap, ha, AddMonoidAlgebra.mapRingHom_single]

/-- The image of `R(ν)` spans `R'(ν)`. -/
lemma span_range_coeffMap : Submodule.span k' (Set.range (coeffMap ν hf)) = ⊤ := by
  refine eq_top_iff.2 fun r _ => ?_
  induction r using KLR.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, map_one _⟩)
  | e s => exact Submodule.subset_span ⟨_, coeffMap_e hf s⟩
  | x a => exact Submodule.subset_span ⟨_, coeffMap_x hf a⟩
  | tau a => exact Submodule.subset_span ⟨_, coeffMap_tau hf a⟩
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | mul a b ha hb =>
    have h := Submodule.mul_mem_mul (ha trivial) (hb trivial)
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    exact ⟨p * q, map_mul _ p q⟩

/-- A semilinear ring homomorphism out of `R(ν)` extends to `R'(ν)`. -/
def coeffExtend {A : Type*} [Ring A] [Algebra k' A] (χ : KLRAlgebra P ν →+* A)
    (hχ : ∀ c : k, χ (algebraMap k _ c) = algebraMap k' A (f c)) :
    KLRAlgebra P' ν →ₐ[k'] A :=
  lift (fun g => χ (mk P ν (FreeAlgebra.ι k g))) fun a b h => by
    have key : ∀ p : FreeAlgebra k (Gen ν),
        FreeAlgebra.lift k' (fun g => χ (mk P ν (FreeAlgebra.ι k g))) (coeffFree f ν p) =
          χ (mk P ν p) := fun p => by
      induction p using FreeAlgebra.induction with
      | grade0 c => simp [hχ]
      | grade1 g => simp
      | mul p q hp hq => simp [hp, hq]
      | add p q hp hq => simp [hp, hq]
    obtain ⟨a, b, h₀, rfl, rfl⟩ := exists_rel_coeffFree hf h
    rw [key, key, mk_rel P ν h₀]

lemma coeffExtend_coeffMap {A : Type*} [Ring A] [Algebra k' A] (χ : KLRAlgebra P ν →+* A)
    (hχ : ∀ c : k, χ (algebraMap k _ c) = algebraMap k' A (f c)) (r : KLRAlgebra P ν) :
    coeffExtend hf χ hχ (coeffMap ν hf r) = χ r := by
  induction r using KLR.induction with
  | algebraMap c => rw [coeffMap_algebraMap, AlgHom.commutes, hχ]
  | e s => rw [coeffMap_e, coeffExtend, e, lift_mk]; rfl
  | x a => rw [coeffMap_x, coeffExtend, x, lift_mk]; rfl
  | tau a => rw [coeffMap_tau, coeffExtend, tau, lift_mk]; rfl
  | add a b ha hb => simp [ha, hb]
  | mul a b ha hb => simp [ha, hb]

include hf in
/-- Every `f`-semilinear map out of `R(ν)` factors through `R'(ν)`. -/
theorem exists_linearMap_coeffMap {M : Type*} [AddCommGroup M] [Module k' M]
    (g : KLRAlgebra P ν →ₛₗ[f] M) :
    ∃ G : KLRAlgebra P' ν →ₗ[k'] M, ∀ a, G (coeffMap ν hf a) = g a := by
  let _ := f.toAlgebra
  let _ : Module k M := Module.compHom M f
  have : IsScalarTower k k' M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : KLRAlgebra P ν →ₗ[k] M := ⟨⟨g, map_add g⟩, fun c a => map_smulₛₗ g c a⟩
  let χ : KLRAlgebra P ν →ₐ[k] k' ⊗[k] KLRAlgebra P ν := Algebra.TensorProduct.includeRight
  refine ⟨(g'.liftBaseChange k').comp
    (coeffExtend hf χ.toRingHom fun c => ?_).toLinearMap, fun a => ?_⟩
  · show χ (algebraMap k _ c) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k k' (k' ⊗[k] KLRAlgebra P ν)]
    rfl
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coeffExtend_coeffMap]
    simp [χ, g']

/-! ## Juxtaposition and divided powers -/

@[simp] lemma coeffMap_concatUnit (ν ν' : I →₀ ℕ) :
    coeffMap (ν + ν') hf (concatUnit P ν ν') = concatUnit P' ν ν' := by
  simp [concatUnit]

lemma coeffMap_leftPlacement (ν ν' : I →₀ ℕ) (a : KLRAlgebra P ν) :
    coeffMap (ν + ν') hf (leftPlacement P ν ν' a).val =
      (leftPlacement P' ν ν' (coeffMap ν hf a)).val := by
  induction a using KLR.induction with
  | algebraMap c =>
    rw [coeffMap_algebraMap, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Corner.val_smul, Corner.val_smul, coeffMap_smul,
      Corner.val_one, Corner.val_one, coeffMap_concatUnit]
  | e s =>
    rw [coeffMap_e, leftPlacement, leftPlacement, e, e, lift_mk, lift_mk, val_leftGen_e,
      val_leftGen_e]
    simp
  | x a =>
    rw [coeffMap_x, leftPlacement, leftPlacement, x, x, lift_mk, lift_mk]
    rcases lt_or_ge a (size ν) with h | h
    · simp [val_leftGen_x h]
    · simp [leftGen, h.not_gt]
  | tau a =>
    rw [coeffMap_tau, leftPlacement, leftPlacement, tau, tau, lift_mk, lift_mk]
    rcases lt_or_ge (a + 1) (size ν) with h | h
    · simp [val_leftGen_tau h]
    · simp [leftGen, h.not_gt]
  | add a b ha hb => simp only [map_add, Corner.val_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, Corner.val_mul, ha, hb]

lemma coeffMap_rightPlacement (ν ν' : I →₀ ℕ) (a : KLRAlgebra P ν') :
    coeffMap (ν + ν') hf (rightPlacement P ν ν' a).val =
      (rightPlacement P' ν ν' (coeffMap ν' hf a)).val := by
  induction a using KLR.induction with
  | algebraMap c =>
    rw [coeffMap_algebraMap, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Corner.val_smul, Corner.val_smul, coeffMap_smul,
      Corner.val_one, Corner.val_one, coeffMap_concatUnit]
  | e s =>
    rw [coeffMap_e, rightPlacement, rightPlacement, e, e, lift_mk, lift_mk, val_rightGen_e,
      val_rightGen_e]
    simp
  | x a =>
    rw [coeffMap_x, rightPlacement, rightPlacement, x, x, lift_mk, lift_mk]
    simp [val_rightGen_x]
  | tau a =>
    rw [coeffMap_tau, rightPlacement, rightPlacement, tau, tau, lift_mk, lift_mk]
    simp [val_rightGen_tau]
  | add a b ha hb => simp only [map_add, Corner.val_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, Corner.val_mul, ha, hb]

lemma coeffMap_juxtapose {ν ν' : I →₀ ℕ} (a : KLRAlgebra P ν) (b : KLRAlgebra P ν') :
    coeffMap (ν + ν') hf (juxtapose P ν ν' (a ⊗ₜ b)) =
      juxtapose P' ν ν' (coeffMap ν hf a ⊗ₜ coeffMap ν' hf b) := by
  rw [juxtapose_tmul, juxtapose_tmul, map_mul, coeffMap_leftPlacement, coeffMap_rightPlacement]

lemma coeffMap_dividedPowerIdempotent (i : I) (m : ℕ) :
    coeffMap _ hf (dividedPowerIdempotent P i m) = dividedPowerIdempotent P' i m := by
  have hd : ∀ j, coeffMap _ hf (descendingWord (tau P (Finsupp.single i m)) j) =
      descendingWord (tau P' (Finsupp.single i m)) j := fun j => by
    induction j with
    | zero => simp [descendingWord]
    | succ j ih => simp [descendingWord, ih]
  have hi : ∀ j, coeffMap _ hf (initialProduct (x P (Finsupp.single i m)) j) =
      initialProduct (x P' (Finsupp.single i m)) j := fun j => by
    induction j with
    | zero => simp [initialProduct]
    | succ j ih => simp [initialProduct, ih]
  have hl : ∀ n, coeffMap _ hf (longestWord (tau P (Finsupp.single i m)) n) =
      longestWord (tau P' (Finsupp.single i m)) n := fun n => by
    induction n with
    | zero => simp [longestWord]
    | succ n ih => simp [longestWord, ih, hd]
  have hs : ∀ n, coeffMap _ hf (staircase (x P (Finsupp.single i m)) n) =
      staircase (x P' (Finsupp.single i m)) n := fun n => by
    induction n with
    | zero => simp [staircase]
    | succ n ih => simp [staircase, ih, hi]
  rw [dividedPowerIdempotent, dividedPowerIdempotent, map_mul, hl, hs]

lemma coeffMap_reflectedSeqIdempotent (w : List (I × ℕ)) :
    coeffMap _ hf (reflectedSeqIdempotent P w) = reflectedSeqIdempotent P' w := by
  induction w with
  | nil => exact map_one _
  | cons p w ih =>
    show coeffMap _ hf (juxtapose P _ _ _) = juxtapose P' _ _ _
    rw [coeffMap_juxtapose, coeffMap_dividedPowerIdempotent, ih]

/-! ## Projective modules and their classes -/

variable (ν) in
/-- The change of coefficients of a projective module. -/
abbrev coeffObj (X : Proj P ν) : Proj P' ν :=
  GradedProjective.changeRingObj (coeffMap ν hf) (coeffMap_mem_degreePiece hf) X

lemma coeffObj_seqModule (w : List (I × ℕ)) :
    coeffObj (seqWeight w) hf (seqModule P w) = seqModule P' w := by
  show GradedProjective.changeRingObj _ _ (GradedProjective.ofIdempotent _ _ _ _) = _
  rw [GradedProjective.changeRingObj_ofIdempotent, seqModule]
  simp only [coeffMap_reflectedSeqIdempotent hf]

open scoped Classical in
/-- The change of coefficients `K₀(R) → K₀(R')`. -/
def K0.coeffMap : K0 P →ₗ[LaurentPolynomial ℤ] K0 P' :=
  DirectSum.toModule _ _ _ fun ν =>
    (DirectSum.lof (LaurentPolynomial ℤ) _ (fun μ => GradedProjective.K0 (degreePiece P' μ)) ν).comp
      (GradedProjective.K0.changeRing (KLR.coeffMap ν hf) (coeffMap_mem_degreePiece hf))

@[simp] lemma K0.coeffMap_of (X : Proj P ν) :
    K0.coeffMap hf (K0.of P X) = K0.of P' (coeffObj ν hf X) := by
  simp [K0.coeffMap, K0.of]

/-- The change of coefficients keeps the classes of sequences of divided powers. -/
theorem K0.coeffMap_of_seqModule (w : List (I × ℕ)) :
    K0.coeffMap hf (K0.of P (seqModule P w)) = K0.of P' (seqModule P' w) := by
  rw [K0.coeffMap_of, coeffObj_seqModule]

end Canon.KLR

end
