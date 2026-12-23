/-
The natural module of the restricted quantum group of rank one: braid elements, conjugation by
them, and the R-matrix along a word of two letters.
-/
import Canon.Lemmas.QuantumGroup.NaturalModule

/-!
# Braid elements and two-letter words on the natural module of rank one

Let `W` be the natural module of the restricted quantum group of rank one at a unit `ζ` of a
commutative ring `B`, with basis `v`, `F v` (`Canon.Lemmas.QuantumGroup.NaturalModule`), and let
`u` be a unit of `B`.

* Lusztig's braid element `T` of `W` with parameter `u` sends `v ↦ -u F v` and `F v ↦ v`; the
  formula for its inverse sends `v ↦ F v` and `F v ↦ -u⁻¹ v`
  (`Tilting.WeylModule.braidElt_natural_highestWeightVector` and the three lemmas after it).
* Conjugation by the braid element along the one-letter word sends `E ↦ -u F`, `F ↦ -u⁻¹ E` and
  fixes `1` (`Tilting.WeylModule.braidConj_natural_E`, `Tilting.WeylModule.braidConj_natural_F`,
  `Tilting.WeylModule.braidConj_natural_one`): these are Lusztig's formulas `T(E) = -F K`,
  `T(F) = -K⁻¹ E` on `W`.
* The R-matrix of `W` with itself along the word of two equal letters is
  `D (1 + (u - u⁻¹) E ⊗ F) (1 + (u - u⁻¹) F ⊗ E)`, for `D` the diagonal factor
  (`Tilting.WeylModule.rMatrix_natural_pair`): the factors stand in the order of the word and the
  second one is built from the conjugated root vectors.  Its values on the four tensors of
  basis vectors follow.
-/

namespace QuantumGroup

open TensorProduct

section TwoLetters

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {I : Type*}

/-- The R-matrix along a word of two letters `i j`: the diagonal factor, the factor of the root
vectors of `i`, and the factor of the root vectors of `j` conjugated by the braid element of
`i`, in this order. -/
theorem rMatrix_pair (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (e f : I → ℕ → A)
    (P : (I → ℤ) → A) (e' f' : I → ℕ → B) (P' : (I → ℤ) → B) (i j : I) :
    rMatrixFormula χ v e f P e' f' P' [i, j] =
      (∑ᶠ y : (I → ℤ) × (I → ℤ), χ y.1 y.2 • (P y.1 ⊗ₜ[k] P' y.2)) *
        ((∑ᶠ t : ℕ, (((v i ^ (t * (t + 1) / 2) : kˣ) : k) *
            (1 - ((v i ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial (v i) t) •
          (e i t ⊗ₜ[k] f' i t)) *
        ∑ᶠ t : ℕ, (((v j ^ (t * (t + 1) / 2) : kˣ) : k) *
            (1 - ((v j ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial (v j) t) •
          (braidConj v e f P [i] (e j t) ⊗ₜ[k] braidConj v e' f' P' [i] (f' j t))) := by
  rw [rMatrixFormula]
  simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  rfl

end TwoLetters

end QuantumGroup

namespace Tilting

namespace WeylModule

open QuantumGroup TensorProduct WeightData

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (hx : x default = 1)

include hx in
/-- Two endomorphisms of the natural module are equal when they agree on `v` and on `F v`. -/
theorem end_ext_natural {f g : Module.End B (WeylModule C B ζ x)}
    (h0 : f (WeylModule.highestWeightVector C B ζ x) = g (WeylModule.highestWeightVector C B ζ x))
    (h1 : f (lowVector C B ζ x) = g (lowVector C B ζ x)) : f = g := by
  ext w
  rw [eq_smul_add_smul C B ζ x hx w, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    h0, h1]

/-- In rank one the projection onto the vectors whose weight has coordinate `n` is the weight
projection of the weight `n`. -/
theorem coordProj_natural (i : I) (n : ℤ) :
    coordProj (naturalProj C B ζ x hx) i n = naturalProj C B ζ x hx fun _ => n := by
  have hset : {μ : I → ℤ | μ i = n} = {fun _ => n} := by
    ext μ
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      funext j
      rw [Unique.eq_default j, ← Unique.eq_default i, h]
    · rintro rfl
      rfl
  rw [coordProj, hset, finsum_mem_singleton]

/-! ### The braid element and its inverse -/

variable (u : Bˣ) (i : I)

omit [Unique I] in
/-- When the divided powers vanish from the second on, the braid element is a sum of eight
terms. -/
theorem braidElt_natural_eq_sum (e f : ℕ → Module.End B (WeylModule C B ζ x))
    (P : ℤ → Module.End B (WeylModule C B ζ x)) (he : ∀ n, 2 ≤ n → e n = 0)
    (hf : ∀ n, 2 ≤ n → f n = 0) :
    braidElt u e f P = ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
      braidTerm u e f P a b c := by
  rw [braidElt]
  refine finsum_nat3_eq_sum_range (fun y : ℕ × ℕ × ℕ => braidTerm u e f P y.1 y.2.1 y.2.2) 2 ?_
  rintro a b c (h | h | h)
  · simp [braidTerm, he a h]
  · simp [braidTerm, hf b h]
  · simp [braidTerm, he c h]

include hx in
/-- The braid element of the natural module with parameter `u` sends `v` to `-u F v`. -/
theorem braidElt_natural_highestWeightVector :
    braidElt u
        (fun n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (fun n => naturalProj C B ζ x hx fun _ => n) (WeylModule.highestWeightVector C B ζ x) =
      -(u : B) • lowVector C B ζ x := by
  rw [braidElt_natural_eq_sum C B ζ x u _ _ _ (fun n hn => action_E_of_two_le C B ζ x hx i hn)
    (fun n hn => action_F_of_two_le C B ζ x hx i hn)]
  simp [Finset.sum_range_succ, braidTerm, naturalProj_highestWeightVector,
    action_E_zero C B ζ x hx, action_F_zero C B ζ x hx, action_F_one_highestWeightVector]

include hx in
/-- The braid element of the natural module with parameter `u` sends `F v` to `v`. -/
theorem braidElt_natural_lowVector :
    braidElt u
        (fun n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (fun n => naturalProj C B ζ x hx fun _ => n) (lowVector C B ζ x) =
      WeylModule.highestWeightVector C B ζ x := by
  rw [braidElt_natural_eq_sum C B ζ x u _ _ _ (fun n hn => action_E_of_two_le C B ζ x hx i hn)
    (fun n hn => action_F_of_two_le C B ζ x hx i hn)]
  simp [Finset.sum_range_succ, braidTerm, naturalProj_lowVector,
    action_E_zero C B ζ x hx, action_F_zero C B ζ x hx, action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx]

include hx in
/-- The formula for the inverse of the braid element of the natural module, with parameter `u`,
sends `v` to `F v`. -/
theorem braidElt_inv_natural_highestWeightVector :
    braidElt u⁻¹
        (fun n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (fun n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun n => naturalProj C B ζ x hx fun _ => -n) (WeylModule.highestWeightVector C B ζ x) =
      lowVector C B ζ x := by
  rw [braidElt_natural_eq_sum C B ζ x u⁻¹ _ _ _ (fun n hn => action_F_of_two_le C B ζ x hx i hn)
    (fun n hn => action_E_of_two_le C B ζ x hx i hn)]
  simp [Finset.sum_range_succ, braidTerm, naturalProj_highestWeightVector,
    action_E_zero C B ζ x hx, action_F_zero C B ζ x hx, action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx]

include hx in
/-- The formula for the inverse of the braid element of the natural module, with parameter `u`,
sends `F v` to `-u⁻¹ v`. -/
theorem braidElt_inv_natural_lowVector :
    braidElt u⁻¹
        (fun n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (fun n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun n => naturalProj C B ζ x hx fun _ => -n) (lowVector C B ζ x) =
      -((u⁻¹ : Bˣ) : B) • WeylModule.highestWeightVector C B ζ x := by
  rw [braidElt_natural_eq_sum C B ζ x u⁻¹ _ _ _ (fun n hn => action_F_of_two_le C B ζ x hx i hn)
    (fun n hn => action_E_of_two_le C B ζ x hx i hn)]
  simp [Finset.sum_range_succ, braidTerm, naturalProj_lowVector,
    action_E_zero C B ζ x hx, action_F_zero C B ζ x hx, action_E_one_lowVector C B ζ x hx]

/-! ### Conjugation by the braid element -/

variable (v : I → Bˣ)

/-- Conjugation along the one-letter word on the natural module: the product of the braid
element, the operator and the formula for the inverse of the braid element. -/
theorem braidConj_natural (X : Module.End B (WeylModule C B ζ x)) :
    braidConj v
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (naturalProj C B ζ x hx) [i] X =
      braidElt (v i)
          (fun n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (fun n => naturalProj C B ζ x hx fun _ => n) * X *
        braidElt (v i)⁻¹
          (fun n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (fun n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun n => naturalProj C B ζ x hx fun _ => -n) := by
  rw [braidConj, List.foldr_cons, List.foldr_nil,
    funext fun n => coordProj_natural C B ζ x hx i n]

/-- On the natural module the root vector `T(E)` is `-u F`, for the braid element `T` with
parameter `u = v i`: Lusztig's formula `T(E) = -F K`. -/
theorem braidConj_natural_E :
    braidConj v
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (naturalProj C B ζ x hx) [i]
        (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1)) =
      -(v i : B) •
        WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1) := by
  rw [braidConj_natural]
  refine end_ext_natural C B ζ x hx ?_ ?_
  · rw [Module.End.mul_apply, Module.End.mul_apply,
      braidElt_inv_natural_highestWeightVector C B ζ x hx, action_E_one_lowVector C B ζ x hx,
      braidElt_natural_highestWeightVector C B ζ x hx, LinearMap.smul_apply,
      action_F_one_highestWeightVector]
  · rw [Module.End.mul_apply, Module.End.mul_apply,
      braidElt_inv_natural_lowVector C B ζ x hx, map_smul, action_E_one_highestWeightVector,
      smul_zero, map_zero, LinearMap.smul_apply, action_F_one_lowVector C B ζ x hx, smul_zero]

/-- On the natural module the root vector `T(F)` is `-u⁻¹ E`, for the braid element `T` with
parameter `u = v i`: Lusztig's formula `T(F) = -K⁻¹ E`. -/
theorem braidConj_natural_F :
    braidConj v
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (naturalProj C B ζ x hx) [i]
        (WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1)) =
      -(((v i)⁻¹ : Bˣ) : B) •
        WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1) := by
  rw [braidConj_natural]
  refine end_ext_natural C B ζ x hx ?_ ?_
  · rw [Module.End.mul_apply, Module.End.mul_apply,
      braidElt_inv_natural_highestWeightVector C B ζ x hx, action_F_one_lowVector C B ζ x hx,
      map_zero, LinearMap.smul_apply, action_E_one_highestWeightVector, smul_zero]
  · rw [Module.End.mul_apply, Module.End.mul_apply,
      braidElt_inv_natural_lowVector C B ζ x hx, map_smul, action_F_one_highestWeightVector,
      map_smul, braidElt_natural_lowVector C B ζ x hx, LinearMap.smul_apply,
      action_E_one_lowVector C B ζ x hx]

/-- On the natural module conjugation by the braid element fixes the identity: the formula for
the inverse gives the inverse. -/
theorem braidConj_natural_one :
    braidConj v
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (naturalProj C B ζ x hx) [i] 1 = 1 := by
  rw [braidConj_natural]
  refine end_ext_natural C B ζ x hx ?_ ?_
  · rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply,
      braidElt_inv_natural_highestWeightVector C B ζ x hx,
      braidElt_natural_lowVector C B ζ x hx, Module.End.one_apply]
  · rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply,
      braidElt_inv_natural_lowVector C B ζ x hx, map_smul,
      braidElt_natural_highestWeightVector C B ζ x hx, smul_smul, neg_mul_neg,
      Units.inv_mul, one_smul, Module.End.one_apply]

/-- On the natural module the sum over `t` of the terms `c t • T(E^(t)) ⊗ T(F^(t))` of the
conjugated root vectors has two terms, whatever the coefficients are: `c 0 • 1 + c 1 • F ⊗ E`,
since `T(E) ⊗ T(F) = (-u F) ⊗ (-u⁻¹ E)`. -/
theorem finsum_smul_braidConj_tmul_natural (c : ℕ → B) :
    ∑ᶠ t : ℕ, c t •
        (braidConj v
            (fun i n => WeylModule.action C B ζ x
              (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
            (fun i n => WeylModule.action C B ζ x
              (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
            (naturalProj C B ζ x hx) [i]
            (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i t)) ⊗ₜ[B]
          braidConj v
            (fun i n => WeylModule.action C B ζ x
              (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
            (fun i n => WeylModule.action C B ζ x
              (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
            (naturalProj C B ζ x hx) [i]
            (WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i t))) =
      c 0 • (1 : Module.End B (WeylModule C B ζ x) ⊗[B] Module.End B (WeylModule C B ζ x)) +
        c 1 • (WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
          WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1)) := by
  rw [finsum_nat_eq_sum_range _ 2]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, braidConj_natural_E, braidConj_natural_F,
      action_E_zero C B ζ x hx, action_F_zero C B ζ x hx, braidConj_natural_one,
      TensorProduct.smul_tmul_smul, neg_mul_neg, Units.mul_inv, one_smul,
      Algebra.TensorProduct.one_def]
  · intro t ht
    rw [action_E_of_two_le C B ζ x hx i ht, braidConj, List.foldr_cons, List.foldr_nil, mul_zero,
      zero_mul, TensorProduct.zero_tmul, smul_zero]

/-! ### The R-matrix along the word of two equal letters -/

variable (χ : (I → ℤ) → (I → ℤ) → B)

/-- The R-matrix of the natural module with itself along the word of two equal letters, for any
diagonal factor `χ` and any parameter `v`: the diagonal factor times
`(1 + (v - v⁻¹) E ⊗ F) (1 + (v - v⁻¹) F ⊗ E)`.  The second factor is that of the conjugated
root vectors `T(E) = -v F` and `T(F) = -v⁻¹ E`. -/
theorem rMatrix_natural_pair :
    rMatrixFormula χ v
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (naturalProj C B ζ x hx)
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
        (naturalProj C B ζ x hx) [i, i] =
      (χ (fun _ => 1) (fun _ => 1) •
          (naturalProj C B ζ x hx (fun _ => 1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => 1)) +
        χ (fun _ => 1) (fun _ => -1) •
          (naturalProj C B ζ x hx (fun _ => 1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => -1)) +
        (χ (fun _ => -1) (fun _ => 1) •
          (naturalProj C B ζ x hx (fun _ => -1) ⊗ₜ[B] naturalProj C B ζ x hx (fun _ => 1)) +
        χ (fun _ => -1) (fun _ => -1) •
          (naturalProj C B ζ x hx (fun _ => -1) ⊗ₜ[B]
            naturalProj C B ζ x hx (fun _ => -1)))) *
        ((1 + ((v i : B) - ((v i)⁻¹ : Bˣ)) •
          (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
            WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1))) *
        (1 + ((v i : B) - ((v i)⁻¹ : Bˣ)) •
          (WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
            WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1)))) := by
  have hc : ((v i ^ (1 * (1 + 1) / 2) : Bˣ) : B) * (1 - ((v i ^ (-2 : ℤ) : Bˣ) : B)) ^ 1 *
      qFactorial (v i) 1 = (v i : B) - ((v i)⁻¹ : Bˣ) := by
    have h := (v i).mul_inv
    simp [qFactorial, qInt]
    linear_combination (-(((v i)⁻¹ : Bˣ) : B)) * h
  rw [rMatrix_pair, finsum_naturalProj, finsum_nat_eq_sum_range _ 2, finsum_nat_eq_sum_range _ 2]
  · congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
      hc, braidConj_natural_E, braidConj_natural_F, action_E_zero C B ζ x hx,
      action_F_zero C B ζ x hx, braidConj_natural_one]
    congr 1
    · simp [qFactorial, Algebra.TensorProduct.one_def]
    · congr 1
      · simp [qFactorial, Algebra.TensorProduct.one_def]
      · rw [TensorProduct.smul_tmul_smul, neg_mul_neg, Units.mul_inv, one_smul]
  · intro t ht
    rw [action_E_of_two_le C B ζ x hx i ht, braidConj, List.foldr_cons, List.foldr_nil, mul_zero,
      zero_mul, TensorProduct.zero_tmul, smul_zero]
  · intro t ht
    rw [action_E_of_two_le C B ζ x hx i ht, TensorProduct.zero_tmul, smul_zero]

/-- The R-matrix of the natural module along the word of two equal letters on `v ⊗ v`. -/
theorem endTensorEnd_rMatrix_natural_pair_hw_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x)
        (rMatrixFormula χ v
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (naturalProj C B ζ x hx)
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (naturalProj C B ζ x hx) [i, i])
        (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x) =
      χ (fun _ => 1) (fun _ => 1) •
        (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x) := by
  rw [rMatrix_natural_pair]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_highestWeightVector, action_F_one_highestWeightVector,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_zero, add_zero]

/-- The R-matrix of the natural module along the word of two equal letters on `v ⊗ F v`: the
second factor contributes `(v - v⁻¹) F v ⊗ v`, and the first factor turns this into a multiple
of `v ⊗ F v` again. -/
theorem endTensorEnd_rMatrix_natural_pair_hw_low :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x)
        (rMatrixFormula χ v
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (naturalProj C B ζ x hx)
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (naturalProj C B ζ x hx) [i, i])
        (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) =
      (χ (fun _ => 1) (fun _ => -1) * (1 + ((v i : B) - ((v i)⁻¹ : Bˣ)) ^ 2)) •
          (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) +
        (χ (fun _ => -1) (fun _ => 1) * ((v i : B) - ((v i)⁻¹ : Bˣ))) •
          (lowVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x) := by
  rw [rMatrix_natural_pair]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_highestWeightVector, action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx, action_F_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]
  module

/-- The R-matrix of the natural module along the word of two equal letters on `F v ⊗ v`: the
second factor does not contribute. -/
theorem endTensorEnd_rMatrix_natural_pair_low_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x)
        (rMatrixFormula χ v
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (naturalProj C B ζ x hx)
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (naturalProj C B ζ x hx) [i, i])
        (lowVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x) =
      χ (fun _ => -1) (fun _ => 1) •
          (lowVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x) +
        (χ (fun _ => 1) (fun _ => -1) * ((v i : B) - ((v i)⁻¹ : Bˣ))) •
          (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) := by
  rw [rMatrix_natural_pair]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_highestWeightVector, action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx, action_F_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]
  module

/-- The R-matrix of the natural module along the word of two equal letters on `F v ⊗ F v`. -/
theorem endTensorEnd_rMatrix_natural_pair_low_low :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x)
        (rMatrixFormula χ v
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (naturalProj C B ζ x hx)
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i n))
          (fun i n => WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i n))
          (naturalProj C B ζ x hx) [i, i])
        (lowVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) =
      χ (fun _ => -1) (fun _ => -1) • (lowVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) := by
  rw [rMatrix_natural_pair]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_lowVector C B ζ x hx, action_F_one_lowVector C B ζ x hx,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]

/-! ### Products of two factors in other orders -/

/-- The diagonal factor of the natural module times `(a₀ + a₁ F ⊗ E) (b₀ + b₁ E ⊗ F)`, the two
factors of the word of two equal letters in the order opposite to that of the R-matrix, on
`v ⊗ F v`: the image is `χ(1, -1) a₀ b₀ v ⊗ F v + χ(-1, 1) a₁ b₀ F v ⊗ v`, without the square
`a₁ b₁` that the R-matrix has. -/
theorem endTensorEnd_finsum_naturalProj_mul_opposite_hw_low (a₀ a₁ b₀ b₁ : B) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x)
        ((∑ᶠ y : (I → ℤ) × (I → ℤ), χ y.1 y.2 •
            (naturalProj C B ζ x hx y.1 ⊗ₜ[B] naturalProj C B ζ x hx y.2)) *
          ((a₀ • (1 : Module.End B (WeylModule C B ζ x) ⊗[B] Module.End B (WeylModule C B ζ x)) +
              a₁ • (WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
                WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1))) *
            (b₀ • (1 : Module.End B (WeylModule C B ζ x) ⊗[B] Module.End B (WeylModule C B ζ x)) +
              b₁ • (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
                WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1)))))
        (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) =
      (χ (fun _ => 1) (fun _ => -1) * (a₀ * b₀)) •
          (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) +
        (χ (fun _ => -1) (fun _ => 1) * (a₁ * b₀)) •
          (lowVector C B ζ x ⊗ₜ[B] WeylModule.highestWeightVector C B ζ x) := by
  rw [finsum_naturalProj]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_highestWeightVector, action_F_one_highestWeightVector,
    action_E_one_lowVector C B ζ x hx, action_F_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]
  module

/-- The diagonal factor of the natural module times `(a₀ + a₁ E ⊗ F) (b₀ + b₁ E ⊗ F)`, two
factors without the conjugation by the braid element, on `v ⊗ F v`: the image is
`χ(1, -1) a₀ b₀ v ⊗ F v`. -/
theorem endTensorEnd_finsum_naturalProj_mul_same_hw_low (a₀ a₁ b₀ b₁ : B) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := WeylModule C B ζ x)
        (N := WeylModule C B ζ x)
        ((∑ᶠ y : (I → ℤ) × (I → ℤ), χ y.1 y.2 •
            (naturalProj C B ζ x hx y.1 ⊗ₜ[B] naturalProj C B ζ x hx y.2)) *
          ((a₀ • (1 : Module.End B (WeylModule C B ζ x) ⊗[B] Module.End B (WeylModule C B ζ x)) +
              a₁ • (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
                WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1))) *
            (b₀ • (1 : Module.End B (WeylModule C B ζ x) ⊗[B] Module.End B (WeylModule C B ζ x)) +
              b₁ • (WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1) ⊗ₜ[B]
                WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1)))))
        (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) =
      (χ (fun _ => 1) (fun _ => -1) * (a₀ * b₀)) •
        (WeylModule.highestWeightVector C B ζ x ⊗ₜ[B] lowVector C B ζ x) := by
  rw [finsum_naturalProj]
  simp only [map_mul, map_add, map_smul, map_one, Module.endTensorEndAlgHom_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply,
    action_E_one_highestWeightVector, action_F_one_lowVector C B ζ x hx,
    naturalProj_one_highestWeightVector, naturalProj_neg_one_highestWeightVector,
    naturalProj_one_lowVector, naturalProj_neg_one_lowVector, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, smul_zero, add_zero, zero_add]
  module

end WeylModule

end Tilting
