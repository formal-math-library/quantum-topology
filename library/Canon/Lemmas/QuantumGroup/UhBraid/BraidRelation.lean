/-
Braid relations between the braid operators of the h-adic quantized enveloping algebra, in rank
two.
-/
import Canon.Lemmas.QuantumGroup.UhBraid.Inverse
import Canon.Lemmas.QuantumGroup.BraidSubstInvBraid

/-!
# Braid relations for the operators `T_i` of `U_h(𝔤)` in rank two

For a Cartan datum of finite type on two nodes `i ≠ j`, the braid operators
`T_i = UhB.braidHom k C t hC ht i` of `U_h(𝔤)` satisfy

* `T_i T_j T_i = T_j T_i T_j` when `a i j = a j i = -1` (`UhB.braidHom_braid_three`);
* `T_i T_j = T_j T_i` when `a i j = a j i = 0` (`UhB.braidHom_comm`);
* `T_i T_j (E_i) = E_j` and `T_i T_j (F_i) = F_j` when `a i j = a j i = -1`
  (`UhB.braidHom_braidHom_E`, `UhB.braidHom_braidHom_F`), in any rank.

The first relation is transferred from the quantum group `U_q(𝔤)` over the field of fractions of
`k⟦X⟧`, where it follows from the relation `Uq.braidHomConj_braid_three` between the conjugates
`σ T_i σ`; the second is checked on the generators.
-/

open PowerSeries TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I}

/-- **The braid relation** `T_i T_j T_i = T_j T_i T_j` between the braid operators of `U_q(𝔤)`,
for a Cartan datum of rank two with `a i j = a j i = -1`. -/
theorem braidHom_braid_three (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (hl : ∀ l : I, l = i ∨ l = j) (x : Uq k q (RootDatum.rootLattice C)) :
    braidHom k q hC hq i (braidHom k q hC hq j (braidHom k q hC hq i x)) =
      braidHom k q hC hq j (braidHom k q hC hq i (braidHom k q hC hq j x)) := by
  have key := DFunLike.congr_fun (braidHomConj_braid_three (k := k) hC hq hij h h' hl)
    (sigma k q _ x)
  simp only [AlgHom.comp_apply, braidHomConj_apply, sigma_sigma] at key
  have key' := congrArg (sigma k q (RootDatum.rootLattice C)) key
  rwa [sigma_sigma, sigma_sigma] at key'

/-- `T_i T_j (E_i) = E_j` in `U_q(𝔤)` when `a i j = a j i = -1`. -/
theorem braidHom_braidHom_E (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    braidHom k q hC hq i (braidHom k q hC hq j (E k q (RootDatum.rootLattice C) i)) =
      E k q (RootDatum.rootLattice C) j := by
  have key := braidHomConj_braidHomConj_E (k := k) hC hq hji h h'
  simp only [braidHomConj_apply, sigma_E, sigma_sigma] at key
  have key' := congrArg (sigma k q (RootDatum.rootLattice C)) key
  rwa [sigma_sigma, sigma_E] at key'

/-- `T_i T_j (F_i) = F_j` in `U_q(𝔤)` when `a i j = a j i = -1`. -/
theorem braidHom_braidHom_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    braidHom k q hC hq i (braidHom k q hC hq j (F k q (RootDatum.rootLattice C) i)) =
      F k q (RootDatum.rootLattice C) j := by
  have key := braidHomConj_braidHomConj_F (k := k) hC hq hji h h'
  simp only [braidHomConj_apply, sigma_F, sigma_sigma] at key
  have key' := congrArg (sigma k q (RootDatum.rootLattice C)) key
  rwa [sigma_sigma, sigma_F] at key'

end Uq

namespace UhB

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}

/-- Three braid operators of `U_h(𝔤)` applied to an element whose image in the extension of
scalars comes from `U_q(𝔤)`: the image of the result comes from the result of the three braid
operators of `U_q(𝔤)`. -/
theorem fracMk_braidHom_three (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (a b c : I)
    {x : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)} {y : UhB k C t}
    (hxy : ofUq k C t ht x = Hadic.fracMk k (UhB k C t) y) :
    Hadic.fracMk k (UhB k C t)
        (braidHom k C t hC ht a (braidHom k C t hC ht b (braidHom k C t hC ht c y))) =
      ofUq k C t ht
        (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) a
          (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) b
            (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) c x))) := by
  rw [← fracMap_braidHom_ofUq, ← fracMap_braidHom_ofUq, ← fracMap_braidHom_ofUq, hxy,
    Hadic.fracMap_fracMk, Hadic.fracMap_fracMk, Hadic.fracMap_fracMk]

/-- **The braid relation** `T_i T_j T_i = T_j T_i T_j` between the braid operators of
`U_h(𝔤)`, for a Cartan datum of rank two with `a i j = a j i = -1`. -/
theorem braidHom_braid_three (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hij : i ≠ j) (h : C.cartan i j = -1) (h' : C.cartan j i = -1)
    (hl : ∀ l : I, l = i ∨ l = j) :
    (braidHom k C t hC ht i).comp ((braidHom k C t hC ht j).comp (braidHom k C t hC ht i)) =
      (braidHom k C t hC ht j).comp ((braidHom k C t hC ht i).comp (braidHom k C t hC ht j)) := by
  refine hom_ext (fun l => ?_) (fun l => ?_) fun l => ?_
  · apply fracMk_injective hC ht
    simp only [AlgHom.comp_apply]
    rw [fracMk_braidHom_three hC ht i j i (ofUq_E ht l),
      fracMk_braidHom_three hC ht j i j (ofUq_E ht l),
      Uq.braidHom_braid_three hC (qFrac_pow_ne_one k t ht) hij h h' hl]
  · apply fracMk_injective hC ht
    simp only [AlgHom.comp_apply]
    rw [fracMk_braidHom_three hC ht i j i (ofUq_F ht l),
      fracMk_braidHom_three hC ht j i j (ofUq_F ht l),
      Uq.braidHom_braid_three hC (qFrac_pow_ne_one k t ht) hij h h' hl]
  · simp only [AlgHom.comp_apply, braidHom_H, map_sub, map_zsmul]
    rcases hl l with rfl | rfl
    · simp only [h, h', C.cartan_diag]
      module
    · simp only [h, h', C.cartan_diag]
      module

/-- `T_i (E_j) = E_j` in `U_h(𝔤)` when `a i j = 0` and `j ≠ i`. -/
theorem braidHom_E_of_cartan_eq_zero (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hj : j ≠ i) (h : C.cartan i j = 0) : braidHom k C t hC ht i (E k C t j) = E k C t j := by
  rw [braidHom_E_of_ne hC ht hj, h]
  simp [dividedPower_zero]

/-- `T_i (F_j) = F_j` in `U_h(𝔤)` when `a i j = 0` and `j ≠ i`. -/
theorem braidHom_F_of_cartan_eq_zero (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hj : j ≠ i) (h : C.cartan i j = 0) : braidHom k C t hC ht i (F k C t j) = F k C t j := by
  rw [braidHom_F_of_ne hC ht hj, h]
  simp [dividedPower_zero]

/-- `T_i (K_j) = K_j` in `U_h(𝔤)` when `a i j = 0`. -/
theorem braidHom_K_of_cartan_eq_zero (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (h : C.cartan i j = 0) :
    braidHom k C t hC ht i (K k C t j : UhB k C t) = (K k C t j : UhB k C t) := by
  rw [braidHom_K, h]
  simp

/-- `T_i (K_j⁻¹) = K_j⁻¹` in `U_h(𝔤)` when `a i j = 0`. -/
theorem braidHom_K_inv_of_cartan_eq_zero (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {i j : I} (h : C.cartan i j = 0) :
    braidHom k C t hC ht i (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [braidHom_K_inv, h]
  simp

/-- **The braid relation** `T_i T_j = T_j T_i` between the braid operators of `U_h(𝔤)`, for a
Cartan datum of rank two with `a i j = a j i = 0`. -/
theorem braidHom_comm (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hij : i ≠ j) (h : C.cartan i j = 0) (h' : C.cartan j i = 0)
    (hl : ∀ l : I, l = i ∨ l = j) :
    (braidHom k C t hC ht i).comp (braidHom k C t hC ht j) =
      (braidHom k C t hC ht j).comp (braidHom k C t hC ht i) := by
  refine hom_ext (fun l => ?_) (fun l => ?_) fun l => ?_
  · simp only [AlgHom.comp_apply]
    rcases hl l with rfl | rfl
    · rw [braidHom_E_of_cartan_eq_zero hC ht hij h', braidHom_E_self, map_neg, map_mul,
        braidHom_F_of_cartan_eq_zero hC ht hij h', braidHom_K_of_cartan_eq_zero hC ht h']
    · rw [braidHom_E_of_cartan_eq_zero hC ht hij.symm h, braidHom_E_self, map_neg, map_mul,
        braidHom_F_of_cartan_eq_zero hC ht hij.symm h, braidHom_K_of_cartan_eq_zero hC ht h]
  · simp only [AlgHom.comp_apply]
    rcases hl l with rfl | rfl
    · rw [braidHom_F_of_cartan_eq_zero hC ht hij h', braidHom_F_self, map_neg, map_mul,
        braidHom_E_of_cartan_eq_zero hC ht hij h', braidHom_K_inv_of_cartan_eq_zero hC ht h']
    · rw [braidHom_F_of_cartan_eq_zero hC ht hij.symm h, braidHom_F_self, map_neg, map_mul,
        braidHom_E_of_cartan_eq_zero hC ht hij.symm h, braidHom_K_inv_of_cartan_eq_zero hC ht h]
  · simp only [AlgHom.comp_apply, braidHom_H, map_sub, map_zsmul]
    rcases hl l with rfl | rfl
    · simp only [h, h', C.cartan_diag]
      module
    · simp only [h, h', C.cartan_diag]
      module

/-- Two braid operators of `U_h(𝔤)` applied to an element whose image in the extension of
scalars comes from `U_q(𝔤)`: the image of the result comes from the result of the two braid
operators of `U_q(𝔤)`. -/
theorem fracMk_braidHom_two (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (a b : I)
    {x : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)} {y : UhB k C t}
    (hxy : ofUq k C t ht x = Hadic.fracMk k (UhB k C t) y) :
    Hadic.fracMk k (UhB k C t) (braidHom k C t hC ht a (braidHom k C t hC ht b y)) =
      ofUq k C t ht
        (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) a
          (Uq.braidHom (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) b x)) := by
  rw [← fracMap_braidHom_ofUq, ← fracMap_braidHom_ofUq, hxy, Hadic.fracMap_fracMk,
    Hadic.fracMap_fracMk]

/-- `T_i T_j (E_i) = E_j` in `U_h(𝔤)` when `a i j = a j i = -1`. -/
theorem braidHom_braidHom_E (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hji : j ≠ i) (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    braidHom k C t hC ht i (braidHom k C t hC ht j (E k C t i)) = E k C t j := by
  apply fracMk_injective hC ht
  rw [fracMk_braidHom_two hC ht i j (ofUq_E ht i),
    Uq.braidHom_braidHom_E hC (qFrac_pow_ne_one k t ht) hji h h', ofUq_E]

/-- `T_i T_j (F_i) = F_j` in `U_h(𝔤)` when `a i j = a j i = -1`. -/
theorem braidHom_braidHom_F (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hji : j ≠ i) (h : C.cartan i j = -1) (h' : C.cartan j i = -1) :
    braidHom k C t hC ht i (braidHom k C t hC ht j (F k C t i)) = F k C t j := by
  apply fracMk_injective hC ht
  rw [fracMk_braidHom_two hC ht i j (ofUq_F ht i),
    Uq.braidHom_braidHom_F hC (qFrac_pow_ne_one k t ht) hji h h', ofUq_F]

end UhB

end QuantumGroup
