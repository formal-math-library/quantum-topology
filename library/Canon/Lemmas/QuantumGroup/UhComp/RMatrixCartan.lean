/-
The Cartan part of the universal R-matrix of the h-adic quantum group with a parameter for each
component, as the product of the Cartan parts of the components.
-/
import Canon.Lemmas.QuantumGroup.UhComp.ClassMap
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixExplicit
import Canon.Lemmas.Hadic.RMatrixProduct

/-!
# The Cartan part of the universal R-matrix of `UhComp.ofSeries`

The inverse `(c_ij)` of the matrix `(d_i a_ij)` of a Cartan datum is a block matrix: `c_ij = 0`
for nodes `i`, `j` of different components of the Dynkin diagram.  Hence the element
`exp (h • ∑_{i,j} s_i d_i c_ij d_j • H_i ⊗̂ H_j)` of `UhComp.ofSeries k C t`, the element
`QuantumGroup.UhComp.ofSeries.cartanPart k C t s`, is the product over the components `κ` of the
images under the class maps of the Cartan parts `exp (s_κ h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)` of
the algebras `UhB k C (t κ)`.

## Main results

* `QuantumGroup.UhB.rMatrix.invPairing_eq_zero_of_component_ne`: the block form of `(c_ij)`.
* `Hadic.list_prod_map_exp_smul`: an ordered product of exponentials of commuting multiples of
  `h` is the exponential of the sum.
* `QuantumGroup.UhComp.ofSeries.list_prod_map_classMap_cartan`: the product formula for the Cartan
  part.
-/

open PowerSeries

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The inverse of the symmetrized Cartan matrix is a block matrix**: the entry `c_ij` of the
inverse of `(d_i a_ij)` vanishes for nodes `i`, `j` of different components of the Dynkin
diagram. -/
theorem UhB.rMatrix.invPairing_eq_zero_of_component_ne (C : CartanDatum I) {i j : I}
    (h : C.component i ≠ C.component j) : UhB.rMatrix.invPairing C i j = 0 := by
  classical
  by_cases hM : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det
  · -- the matrix with the entries of the inverse inside the blocks and `0` outside is a right
    -- inverse
    have hzero : ∀ a l, C.component a ≠ C.component l →
        (Matrix.of fun i j => (C.pairing i j : ℚ)) a l = 0 := fun a l hal => by
      rw [Matrix.of_apply, CartanDatum.pairing, CartanDatum.cartan_eq_zero_of_component_ne hal,
        mul_zero, Int.cast_zero]
    have hMN : (Matrix.of fun i j => (C.pairing i j : ℚ)) *
        (Matrix.of fun a b => if C.component a = C.component b then
          (Matrix.of fun i j => (C.pairing i j : ℚ))⁻¹ a b else 0) = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hab : C.component a = C.component b
      · have e : ∀ l ∈ Finset.univ, (Matrix.of fun i j => (C.pairing i j : ℚ)) a l *
            (Matrix.of fun a b => if C.component a = C.component b then
              (Matrix.of fun i j => (C.pairing i j : ℚ))⁻¹ a b else 0) l b =
            (Matrix.of fun i j => (C.pairing i j : ℚ)) a l *
              (Matrix.of fun i j => (C.pairing i j : ℚ))⁻¹ l b := fun l _ => by
          by_cases hl : C.component l = C.component b
          · rw [Matrix.of_apply (f := fun a b => if C.component a = C.component b then
              (Matrix.of fun i j => (C.pairing i j : ℚ))⁻¹ a b else 0), if_pos hl]
          · rw [hzero a l fun e => hl (e.symm.trans hab), zero_mul, zero_mul]
        rw [Finset.sum_congr rfl e, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hM,
          Matrix.one_apply]
      · rw [if_neg fun e : a = b => hab (e ▸ rfl)]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : C.component l = C.component b
        · rw [hzero a l fun e => hab (e.trans hl), zero_mul]
        · rw [Matrix.of_apply (f := fun a b => if C.component a = C.component b then
            (Matrix.of fun i j => (C.pairing i j : ℚ))⁻¹ a b else 0), if_neg hl, mul_zero]
    have hN := congrFun (congrFun (Matrix.inv_eq_right_inv hMN) i) j
    rw [Matrix.of_apply, if_neg h] at hN
    exact hN
  · rw [UhB.rMatrix.invPairing, Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.zero_apply]

end QuantumGroup

/-- The ordered product of the exponentials `exp (h • z a)` of pairwise commuting elements over
a list is the exponential of `h` times their sum, in a separated and complete algebra. -/
theorem Hadic.list_prod_map_exp_smul (k : Type*) [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A]
    [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {J : Type*} (z : J → A)
    (l : List J) (h : l.Pairwise fun a b => Commute (z a) (z b)) :
    (l.map fun a => Hadic.exp k ((X : k⟦X⟧) • z a)).prod =
      Hadic.exp k ((X : k⟦X⟧) • (l.map z).sum) := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, smul_zero, Hadic.exp_zero]
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih h.2,
      Hadic.exp_smul_add k (Commute.list_sum_right _ _ fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact h.1 b hb)]

namespace QuantumGroup

namespace UhComp.ofSeries

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- **The Cartan part of `UhComp.ofSeries` is the product of the Cartan parts of the components.**
For a family `s` of power series indexed by the components, the product over a list of all
components without repetitions of the images under the class maps of the elements
`exp (s_κ h • ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j)` of the algebras `UhB k C (t κ)` is the element
`cartanPart k C t s = exp (h • ∑_{i,j} s_i d_i c_ij d_j • H_i ⊗̂ H_j)` of `UhComp.ofSeries k C t`,
`s_i` being the member of the component of `i`. -/
theorem list_prod_map_classMap_cartan (s : C.Component → k⟦X⟧) (l : List C.Component)
    (hl : l.Nodup) (hall : ∀ κ, κ ∈ l) :
    (l.map fun κ => Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.rMatrix.cartan k C (t κ) (s κ))).prod = cartanPart k C t s := by
  classical
  -- the images are exponentials of commuting elements
  have hexp : ∀ κ, Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
      (UhB.rMatrix.cartan k C (t κ) (s κ)) =
      Hadic.exp k ((X : k⟦X⟧) • Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (s κ • ∑ i, ∑ j,
          (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
            Hadic.tmul k (UhB.H k C (t κ) i) (UhB.H k C (t κ) j))) := fun κ => by
    rw [UhB.rMatrix.cartan, mul_smul, Hadic.map_exp_smul]
  rw [List.map_congr_left fun κ _ => hexp κ,
    Hadic.list_prod_map_exp_smul k _ l (hl.imp fun h =>
      Hadic.commute_completedTensorMap k _ _ _ _ (commute_classMap h) (commute_classMap h) _ _),
    cartanPart]
  refine congrArg (fun y => Hadic.exp k ((X : k⟦X⟧) • y)) ?_
  -- the sum over the components, node by node
  have hterm : ∀ κ, Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
      (s κ • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          Hadic.tmul k (UhB.H k C (t κ) i) (UhB.H k C (t κ) j)) =
      ∑ i, ∑ j,
        (s κ * PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j))) •
          Hadic.tmul k (classMap k C t κ (UhB.H k C (t κ) i))
            (classMap k C t κ (UhB.H k C (t κ) j)) := fun κ => by
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, map_smul, Hadic.completedTensorMap_tmul]
  rw [List.map_congr_left fun κ _ => hterm κ, ← List.sum_toFinset _ hl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (C.component i)]
  · rw [classMap_H_of_mem rfl]
    by_cases hj : C.component j = C.component i
    · rw [classMap_H_of_mem hj]
    · rw [classMap_H_of_not_mem hj, Hadic.tmul_zero, smul_zero,
        UhB.rMatrix.invPairing_eq_zero_of_component_ne C (Ne.symm hj), mul_zero, zero_mul,
        map_zero, map_zero, mul_zero, zero_smul]
  · intro κ _ hκ
    rw [classMap_H_of_not_mem (Ne.symm hκ), Hadic.zero_tmul, smul_zero]
  · intro h
    exact absurd (List.mem_toFinset.2 (hall _)) h

end UhComp.ofSeries

end QuantumGroup
