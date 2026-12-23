/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.Components
import Canon.Lemmas.RootSystem.Freudenthal

/-!
# The Weyl characters of an orthogonal sum

The weights of an orthogonal sum of Cartan data are the families of weights of the summands, and
the coefficient of a Weyl character at a family is the product of the coefficients of the Weyl
characters of the summands.

## Main results

* `AddMonoidAlgebra.coeff_prod_mapDomain_extendByZero`: the coefficients of a product of elements
  in separate variables.
* `QuantumGroup.CartanDatum.IsFiniteType.coeff_weylCharacter_sigma`: the Weyl characters of an
  orthogonal sum.
-/

open Function
open Function.ExtendByZero (hom)

section Variables

variable {J : Type*} {I : J → Type*}

theorem extendByZero_sigmaMk_apply_same (j : J) (z : I j → ℤ) (i : I j) :
    hom ℤ (Sigma.mk j) z ⟨j, i⟩ = z i :=
  sigma_mk_injective.extend_apply _ _ _

theorem extendByZero_sigmaMk_apply_of_ne {j j' : J} (h : j' ≠ j) (z : I j → ℤ) (i : I j') :
    hom ℤ (Sigma.mk j) z ⟨j', i⟩ = 0 :=
  extend_apply' _ _ _ fun ⟨_, hi⟩ => h (congrArg Sigma.fst hi).symm

/-- The coefficient of a product of elements in separate variables is the product of the
coefficients. -/
theorem AddMonoidAlgebra.coeff_prod_mapDomain_extendByZero [Fintype J] {R : Type*}
    [CommSemiring R] (f : ∀ j, AddMonoidAlgebra R (I j → ℤ)) (z : (Σ j, I j) → ℤ) :
    (∏ j, mapDomain (hom ℤ (Sigma.mk j)) (f j)).coeff z = ∏ j, (f j).coeff fun i => z ⟨j, i⟩ := by
  classical
  have hj : ∀ j, mapDomain (hom ℤ (Sigma.mk j)) (f j) =
      ∑ a ∈ (f j).coeff.support, single (hom ℤ (Sigma.mk j) a) ((f j).coeff a) := fun j =>
    AddMonoidAlgebra.ext (by
      simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
      rfl)
  simp only [hj, Finset.prod_univ_sum, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hval : ∀ (p : ∀ j, I j → ℤ) j i, (∑ j', hom ℤ (Sigma.mk j') (p j')) ⟨j, i⟩ = p j i :=
    fun p j i => by
      rw [Finset.sum_apply, Finset.sum_eq_single j
        (fun j' _ hne => extendByZero_sigmaMk_apply_of_ne hne.symm _ _) (by simp),
        extendByZero_sigmaMk_apply_same]
  have hiff : ∀ p : ∀ j, I j → ℤ, ∑ j', hom ℤ (Sigma.mk j') (p j') = z ↔
      p = fun j i => z ⟨j, i⟩ :=
    fun p => ⟨fun h => funext fun j => funext fun i => by rw [← h, hval],
      fun h => funext fun x => by rw [h, hval]⟩
  simp only [hiff, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, not_forall, Finsupp.notMem_support_iff] at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) hj).symm

end Variables

namespace QuantumGroup.CartanDatum

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
  {C : CartanDatum (Σ j, I j)} {D : ∀ j, CartanDatum (I j)}
  (hsame : ∀ j i i', C.cartan ⟨j, i⟩ ⟨j, i'⟩ = (D j).cartan i i')
  (hother : ∀ j j' i i', j ≠ j' → C.cartan ⟨j, i⟩ ⟨j', i'⟩ = 0)

include hsame hother

omit [Fintype J] [∀ j, Fintype (I j)] in
/-- The simple reflection of a summand on the weights of the same summand. -/
theorem simpleReflection_extendByZero_same (j : J) (i : I j) (z : I j → ℤ) :
    C.simpleReflection ⟨j, i⟩ (hom ℤ (Sigma.mk j) z) =
      (hom ℤ (Sigma.mk j)) ((D j).simpleReflection i z) := by
  funext ⟨j', i'⟩
  simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply,
    extendByZero_sigmaMk_apply_same, smul_eq_mul]
  rcases eq_or_ne j' j with rfl | h
  · simp [sigma_mk_injective.extend_apply, hsame, simpleRoot]
  · simp [extendByZero_sigmaMk_apply_of_ne h, hother j' j i' i h]

omit [Fintype J] [∀ j, Fintype (I j)] hsame hother in
/-- The simple reflection of a summand fixes the weights of the others. -/
theorem simpleReflection_extendByZero_of_ne {j j' : J} (h : j' ≠ j) (i : I j') (z : I j → ℤ) :
    C.simpleReflection ⟨j', i⟩ (hom ℤ (Sigma.mk j) z) = (hom ℤ (Sigma.mk j)) z := by
  rw [simpleReflection, extendByZero_sigmaMk_apply_of_ne h, zero_smul, sub_zero]

variable (hC : C.IsFiniteType) (hD : ∀ j, (D j).IsFiniteType)
include hC hD

/-- The alternants of an orthogonal sum are the products of those of the summands. -/
theorem IsFiniteType.weylAlternant_sigma {y : ∀ j, I j → ℤ} (hy : ∀ j i, 0 < y j i) :
    C.weylAlternant (fun p => y p.1 p.2) =
      ∏ j, AddMonoidAlgebra.mapDomain (hom ℤ (Sigma.mk j)) ((D j).weylAlternant (y j)) := by
  classical
  set E := ∏ j, AddMonoidAlgebra.mapDomain (hom ℤ (Sigma.mk j)) ((D j).weylAlternant (y j))
  have hskew : ∀ p, AddMonoidAlgebra.mapDomain (C.simpleReflection p) E = -E := by
    rintro ⟨j₀, i⟩
    let s : ((Σ j, I j) → ℤ) →+ ((Σ j, I j) → ℤ) :=
      (C.simpleReflectionEquiv ⟨j₀, i⟩).toLinearMap.toAddMonoidHom
    have hs : ⇑s = C.simpleReflection ⟨j₀, i⟩ :=
      funext fun x => C.simpleReflectionEquiv_apply _ x
    rw [show AddMonoidAlgebra.mapDomain (C.simpleReflection ⟨j₀, i⟩) E =
      AddMonoidAlgebra.mapDomainRingHom ℤ s E by rw [AddMonoidAlgebra.mapDomainRingHom_apply, hs],
      map_prod]
    have hfac : ∀ j, AddMonoidAlgebra.mapDomainRingHom ℤ s
        (AddMonoidAlgebra.mapDomain (hom ℤ (Sigma.mk j)) ((D j).weylAlternant (y j))) =
        (if j = j₀ then -1 else 1) *
          AddMonoidAlgebra.mapDomain (hom ℤ (Sigma.mk j)) ((D j).weylAlternant (y j)) := by
      intro j
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, hs,
        show ∀ a, AddMonoidAlgebra.mapDomain (C.simpleReflection ⟨j₀, i⟩)
            (AddMonoidAlgebra.mapDomain (hom ℤ (Sigma.mk j)) a : AddMonoidAlgebra ℤ _) =
          AddMonoidAlgebra.mapDomain (C.simpleReflection ⟨j₀, i⟩ ∘ (hom ℤ (Sigma.mk j))) a from
        fun _ => AddMonoidAlgebra.ext Finsupp.mapDomain_comp.symm]
      split_ifs with h
      · subst h
        rw [show C.simpleReflection ⟨j, i⟩ ∘ (hom ℤ (Sigma.mk j)) =
            (hom ℤ (Sigma.mk j)) ∘ (D j).simpleReflection i from
          funext (simpleReflection_extendByZero_same hsame hother j i),
          show ∀ a, (AddMonoidAlgebra.mapDomain
              ((hom ℤ (Sigma.mk j)) ∘ (D j).simpleReflection i) a :
              AddMonoidAlgebra ℤ _) = AddMonoidAlgebra.mapDomain (hom ℤ (Sigma.mk j))
                (AddMonoidAlgebra.mapDomain ((D j).simpleReflection i) a) from
            fun _ => AddMonoidAlgebra.ext Finsupp.mapDomain_comp,
          show (D j).simpleReflection i = ⇑((D j).simpleReflectionEquiv i) from
            funext fun x => ((D j).simpleReflectionEquiv_apply i x).symm,
          mapDomain_weylAlternant (D j) ⟨_, (D j).simpleReflectionEquiv_mem i⟩,
          det_simpleReflectionEquiv, Units.val_neg, Units.val_one, neg_one_smul, neg_one_mul]
        exact map_neg (AddMonoidAlgebra.mapDomainRingHom ℤ (hom ℤ (Sigma.mk j))) _
      · rw [show C.simpleReflection ⟨j₀, i⟩ ∘ (hom ℤ (Sigma.mk j)) = ⇑(hom ℤ (Sigma.mk j))
          from
          funext (simpleReflection_extendByZero_of_ne (Ne.symm h) i), one_mul]
    rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      if_pos (Finset.mem_univ _), neg_one_mul]
  have hcoeff : ∀ ν : (Σ j, I j) → ℤ, (∀ p, 0 < ν p) →
      E.coeff ν = if (fun p => y p.1 p.2) = ν then 1 else 0 := by
    intro ν hν
    rw [AddMonoidAlgebra.coeff_prod_mapDomain_extendByZero, Finset.prod_congr rfl fun j _ =>
      (hD j).coeff_weylAlternant_of_pos (hy j) fun i => hν ⟨j, i⟩]
    rw [Finset.prod_boole]
    have hiff : (∀ j ∈ Finset.univ, y j = fun i => ν ⟨j, i⟩) ↔ (fun p => y p.1 p.2) = ν :=
      ⟨fun h => funext fun ⟨j, i⟩ => congrFun (h j (Finset.mem_univ _)) i,
        fun h j _ => funext fun i => congrFun h ⟨j, i⟩⟩
    by_cases h : (fun p => y p.1 p.2) = ν
    · rw [if_pos h, if_pos (hiff.2 h)]
    · rw [if_neg h, if_neg (hiff.not.2 h)]
  have h := hC.eq_sum_coeff_smul_weylAlternant
    (fun w => C.coeff_apply_of_skew hskew w.2) {fun p => y p.1 p.2}
    (fun ν hν p => by rw [Finset.mem_singleton] at hν; exact hν ▸ hy p.1 p.2)
    fun ν hν hne => by rw [hcoeff ν hν, if_neg fun h => hne (Finset.mem_singleton.2 h.symm)]
  rw [h, Finset.sum_singleton, hcoeff _ fun p => hy p.1 p.2, if_pos rfl, one_smul]

/-- **The Weyl characters of an orthogonal sum**: the coefficient at a family of weights is the
product of the coefficients of the summands. -/
theorem IsFiniteType.coeff_weylCharacter_sigma {x : ∀ j, I j → ℤ} (hx : ∀ j i, 0 ≤ x j i)
    (z : (Σ j, I j) → ℤ) :
    (C.weylCharacter fun p => x p.1 p.2).coeff z =
      ∏ j, ((D j).weylCharacter (x j)).coeff fun i => z ⟨j, i⟩ := by
  classical
  rw [← AddMonoidAlgebra.coeff_prod_mapDomain_extendByZero,
    C.weylCharacter_eq_of_weylAlternant_mul_eq hC.weylAlternant_rho_ne_zero
      (χ := ∏ j, AddMonoidAlgebra.mapDomain (hom ℤ (Sigma.mk j)) ((D j).weylCharacter (x j)))
      ?_]
  have hrho := hC.weylAlternant_sigma hsame hother hD (y := fun j => (D j).rho)
    fun _ _ => Int.one_pos
  have hnum := hC.weylAlternant_sigma hsame hother hD (y := fun j => x j + (D j).rho)
    fun j i => by have := hx j i; simp only [Pi.add_apply, rho]; omega
  refine (congrArg (· * _) hrho).trans (Eq.trans ?_ hnum.symm)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by
    rw [← AddMonoidAlgebra.mapDomain_mul, (hD j).weylAlternant_rho_mul_weylCharacter]

end QuantumGroup.CartanDatum
