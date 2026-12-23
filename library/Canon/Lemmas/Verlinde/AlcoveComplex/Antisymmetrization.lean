/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.WeylMultiplicity
import Canon.Lemmas.Verlinde.AlcoveComplex.Product
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The cokernel of the complex of the star of the origin

The walls through the origin of the product of the alcoves are those of the simple roots.  Their
reflections generate the product of the Weyl groups, and the cokernel in degree zero of the
complex of these walls is embedded in the functions on the weights by antisymmetrisation,
`e^y ↦ ∑ det w • e^(w y)`.

## Main definitions

* `Verlinde.AlcoveComplex.originWalls`: the walls through the origin.
* `Verlinde.AlcoveComplex.antisymmetrization`: the antisymmetrisation.

## Main results

* `Verlinde.AlcoveComplex.ker_antisymmetrization`: its kernel is the relations of these walls.
* `Verlinde.AlcoveComplex.weylTuple_induction`: induction by simple reflections.
* `Verlinde.AlcoveComplex.sum_eq_antisymmetrization`: a sum of translates with signs factors
  through the antisymmetrisation.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

open QuantumGroup QuantumGroup.CartanDatum

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)]

/-- The walls of the product of the alcoves through the origin. -/
def originWalls : (Σ j, I j) ↪ Σ j, Option (I j) where
  toFun w := ⟨w.1, some w.2⟩
  inj' := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp h
    exact congrArg (Sigma.mk _) (Option.some_inj.mp (eq_of_heq h₂))

variable (C : ∀ j, CartanDatum (I j))

/-- The product of the signs of a tuple of elements of the Weyl groups. -/
def weylSign (w : ∀ j, (C j).weylGroup) : ℤ :=
  ∏ j, ((LinearEquiv.det (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : ℤˣ) : ℤ)

/-- A tuple of elements of the Weyl groups applied to a tuple of weights. -/
def weylApply (w : ∀ j, (C j).weylGroup) (y : ∀ j, I j → ℤ) : ∀ j, I j → ℤ :=
  fun j => (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) (y j)

/-- The antisymmetrisation `e^y ↦ ∑ det w • e^(w y)` over the product of the Weyl groups. -/
def antisymmetrization : ((∀ j, I j → ℤ) →₀ ℤ) →ₗ[ℤ] ((∀ j, I j → ℤ) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun y =>
    ∑ᶠ w : ∀ j, (C j).weylGroup, Finsupp.single (weylApply C w y) (weylSign C w)

variable {C} (hC : ∀ j, (C j).IsSimple)

include hC

omit [DecidableEq J] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] hC in
/-- The antisymmetrisation of a weight as a finite sum. -/
theorem antisymmetrization_single [Fintype (∀ j, (C j).weylGroup)] (y : ∀ j, I j → ℤ) :
    antisymmetrization C (Finsupp.single y 1) =
      ∑ w : ∀ j, (C j).weylGroup, Finsupp.single (weylApply C w y) (weylSign C w) := by
  rw [antisymmetrization, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype]

omit [∀ j, DecidableEq (I j)] in
/-- The coefficients of the antisymmetrisation of a weight are products of coefficients of the
alternants of the factors. -/
theorem antisymmetrization_single_apply (y z : ∀ j, I j → ℤ) :
    antisymmetrization C (Finsupp.single y 1) z =
      ∏ j, ((C j).weylAlternant (y j)).coeff (z j) := by
  classical
  have := fun j => (hC j).1.finite_weylGroup
  have := fun j => Fintype.ofFinite (C j).weylGroup
  simp only [antisymmetrization_single, Finsupp.finsetSum_apply, weylAlternant,
    finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : weylApply C w y = z
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun j _ => (if_pos (congrFun h j)).symm
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

/-- The antisymmetrisation changes its sign under the reflection in a wall through the origin. -/
theorem antisymmetrization_productWallMap (ℓ : J → ℤ) (w : Σ j, I j) (y : ∀ j, I j → ℤ) :
    antisymmetrization C (Finsupp.single (productWallMap C ℓ (originWalls w) y) 1) =
      -antisymmetrization C (Finsupp.single y 1) := by
  obtain ⟨j₀, i⟩ := w
  have hs : wallMap (C j₀) (ℓ j₀) (some i) (y j₀) = (C j₀).simpleReflection i (y j₀) := by
    rw [wallMap, wallRoot, toWeight_single]
    rfl
  refine Finsupp.ext fun z => ?_
  rw [Finsupp.neg_apply, antisymmetrization_single_apply hC, antisymmetrization_single_apply hC,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase (Finset.univ : Finset J) _ (Finset.mem_univ j₀), ← neg_mul]
  congr 1
  · rw [show productWallMap C ℓ (originWalls ⟨j₀, i⟩) y j₀ = (C j₀).simpleReflection i (y j₀) from
      (Function.update_self _ _ _).trans hs]
    rw [weylAlternant_simpleReflection_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [show productWallMap C ℓ (originWalls ⟨j₀, i⟩) y j = y j from
      Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]

omit [∀ j, DecidableEq (I j)] in
/-- Antisymmetrisation separates the regular dominant weights. -/
theorem antisymmetrization_single_apply_of_pos {y z : ∀ j, I j → ℤ} (hy : ∀ j i, 0 < y j i)
    (hz : ∀ j i, 0 < z j i) [Decidable (y = z)] :
    antisymmetrization C (Finsupp.single y 1) z = if y = z then 1 else 0 := by
  classical
  rw [antisymmetrization_single_apply hC]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun j _ => by
      rw [(hC j).1.coeff_weylAlternant_of_pos (hy j) (hy j), if_pos rfl]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [(hC j).1.coeff_weylAlternant_of_pos (hy j) (hz j), if_neg hj])

/-- **The kernel of the antisymmetrisation is the group of relations of the walls through the
origin.** -/
theorem ker_antisymmetrization (ℓ : J → ℤ) (hℓ : ∀ j, 0 < ℓ j) :
    LinearMap.ker (antisymmetrization C) =
      relations fun P => invariants C ℓ (P.map originWalls) := by
  classical
  have hT := isTriangular_invariants_comap hC hℓ (originWalls (I := I))
  have hle : relations (fun P => invariants C ℓ (P.map originWalls)) ≤
      LinearMap.ker (antisymmetrization C) := by
    refine iSup_le fun w g hg => ?_
    set s := productWallMap C ℓ (originWalls w)
    have hinv : Function.Involutive s := fun z => by
      simp only [s, productWallMap, Function.update_self, wallMap_wallMap (hC _),
        Function.update_idem, Function.update_eq_self]
    have hfix : g.mapDomain s = g := Finsupp.ext fun z => by
      conv_lhs => rw [← hinv z, Finsupp.mapDomain_apply hinv.injective]
      exact hg _ (Finset.mem_map_of_mem _ (Finset.mem_singleton_self w)) z
    have hlin : ∀ g : (∀ j, I j → ℤ) →₀ ℤ,
        antisymmetrization C (g.mapDomain s) = -antisymmetrization C g := fun g => by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, ha, hb, neg_add]
      | single a r =>
        rw [Finsupp.mapDomain_single, ← Finsupp.smul_single_one, map_smul,
          antisymmetrization_productWallMap hC, smul_neg, ← map_smul, Finsupp.smul_single_one]
    have hneg := hlin g
    rw [hfix] at hneg
    refine Finsupp.ext fun z => ?_
    have := DFunLike.congr_fun hneg z
    rw [Finsupp.neg_apply] at this
    rw [Finsupp.zero_apply]
    omega
  refine le_antisymm (fun f hf => ?_) hle
  let _ : LinearOrder (Σ j, I j) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hc := isCompl_supported_relations hT (s := orderSign)
    (by convert isSign_orderSign (ι := Σ j, I j))
  obtain ⟨g, hg, r, hr, rfl⟩ :=
    Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top : f ∈ _ ⊔ _)
  suffices h : g = 0 by rw [h, zero_add]; exact hr
  have hg0 : antisymmetrization C g = 0 := by
    simpa [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp (hle hr)] using hf
  have hpos : ∀ y ∈ g.support, ∀ j i, 0 < y j i := fun y hy j i => by
    have h : (outerWalls C ℓ y).preimage originWalls originWalls.injective.injOn = ∅ := hg hy
    by_contra hle'
    have : (⟨j, i⟩ : Σ j, I j) ∈
        (outerWalls C ℓ y).preimage originWalls originWalls.injective.injOn :=
      Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle'⟩)
    rw [h] at this
    simp at this
  refine Finsupp.ext fun z => by_contra fun hz => ?_
  have hsum := DFunLike.congr_fun hg0 z
  rw [← Finsupp.sum_single g, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at hsum
  rw [Finset.sum_eq_single_of_mem z (Finsupp.mem_support_iff.mpr hz)] at hsum
  · rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply,
      antisymmetrization_single_apply_of_pos hC (hpos z (Finsupp.mem_support_iff.mpr hz))
        (hpos z (Finsupp.mem_support_iff.mpr hz)), if_pos rfl, smul_eq_mul, mul_one] at hsum
    exact hz (hsum.trans Finsupp.zero_apply)
  · intro y hy hne
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply,
      antisymmetrization_single_apply_of_pos hC (hpos y hy)
        (hpos z (Finsupp.mem_support_iff.mpr hz)), if_neg hne, smul_zero]

omit [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] hC in
/-- **Induction on a product of Weyl groups** by simple reflections in the single factors. -/
theorem weylTuple_induction {p : (∀ j, (C j).weylGroup) → Prop} (one : p 1)
    (mul : ∀ (j : J) (i : I j) w, p w →
      p (Pi.mulSingle j ⟨_, (C j).simpleReflectionEquiv_mem i⟩ * w))
    (w : ∀ j, (C j).weylGroup) : p w := by
  classical
  let S : Submonoid (∀ j, (C j).weylGroup) :=
    { carrier := {v | ∀ w, p w → p (v * w)}
      one_mem' := fun w hw => by rwa [one_mul]
      mul_mem' := fun {a b} ha hb w hw => mul_assoc a b w ▸ ha _ (hb w hw) }
  have hsingle : ∀ j (v : (C j).weylGroup), Pi.mulSingle j v ∈ S := fun j v => by
    refine (C j).weylGroup_induction
      (p := fun u => ∀ hu : u ∈ (C j).weylGroup, Pi.mulSingle j ⟨u, hu⟩ ∈ S) ?_ ?_ v.2 v.2
    · intro hu
      rw [show (⟨1, hu⟩ : (C j).weylGroup) = 1 from rfl, Pi.mulSingle_one]
      exact one_mem _
    · intro i u hu ih _
      rw [show (⟨(C j).simpleReflectionEquiv i * u, _⟩ : (C j).weylGroup) =
          ⟨_, (C j).simpleReflectionEquiv_mem i⟩ * ⟨u, hu⟩ from rfl, Pi.mulSingle_mul]
      exact mul_mem (show Pi.mulSingle j (⟨_, (C j).simpleReflectionEquiv_mem i⟩ :
        (C j).weylGroup) ∈ S from fun w hw => mul j i w hw) (ih hu)
  have hw : w ∈ S := by
    rw [← Finset.noncommProd_mulSingle w]
    exact Submonoid.noncommProd_mem _ _ _ _ fun j _ => hsingle j (w j)
  simpa using hw 1 one

omit [Fintype J] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] hC in
/-- The image of a tuple of weights under a simple reflection after an element. -/
theorem weylApply_mulSingle_mul (j : J) (i : I j) (w : ∀ j, (C j).weylGroup)
    (y : ∀ j, I j → ℤ) :
    weylApply C (Pi.mulSingle j ⟨_, (C j).simpleReflectionEquiv_mem i⟩ * w) y =
      Function.update (weylApply C w y) j ((C j).simpleReflection i (weylApply C w y j)) := by
  funext j'
  rcases eq_or_ne j' j with rfl | hne
  · simp [weylApply, simpleReflectionEquiv_apply]
  · simp [weylApply, hne]

omit [∀ j, DecidableEq (I j)] hC in
/-- A simple reflection changes the sign. -/
theorem weylSign_mulSingle_mul (j : J) (i : I j) (w : ∀ j, (C j).weylGroup) :
    weylSign C (Pi.mulSingle j ⟨_, (C j).simpleReflectionEquiv_mem i⟩ * w) = -weylSign C w := by
  classical
  simp only [weylSign, Pi.mul_apply, Subgroup.coe_mul, map_mul, Units.val_mul,
    Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j) fun j' _ hne => by simp [hne]]
  simp only [Pi.mulSingle_eq_same, det_simpleReflectionEquiv, Units.val_neg, Units.val_one,
    neg_one_mul]

omit [DecidableEq J] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] hC in
/-- **A sum of translates with the signs of the Weyl groups is an antisymmetrisation.**  If `R w`
sends `f (e^y)` to `det w` times the value of `f` at `w y`, the sum of the translates of `f g` is
`f` of the antisymmetrisation of `g`. -/
theorem sum_eq_antisymmetrization {M : Type*} [AddCommGroup M]
    [Fintype (∀ j, (C j).weylGroup)] (R : (∀ j, (C j).weylGroup) → M →+ M)
    (f : ((∀ j, I j → ℤ) →₀ ℤ) →+ M)
    (h : ∀ w y, R w (f (Finsupp.single y 1)) =
      f (Finsupp.single (weylApply C w y) (weylSign C w)))
    (g : (∀ j, I j → ℤ) →₀ ℤ) :
    ∑ w, R w (f g) = f (antisymmetrization C g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
  | single y r =>
    rw [← Finsupp.smul_single_one, map_zsmul, map_smul, map_zsmul, antisymmetrization_single,
      map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [map_zsmul, h w y]

end Verlinde.AlcoveComplex
