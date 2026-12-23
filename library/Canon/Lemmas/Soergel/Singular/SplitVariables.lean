import Canon.Lemmas.Soergel.Singular.BlockVariables

/-!
# The variables of joined slots as polynomials in those of the slots

When slots are joined along a map `f`, the polynomial of a joined slot is the product of the
polynomials of the slots over it, and its coefficients are polynomials in theirs.

## Main results

* `Soergel.Singular.mergeVar`: the variables of the joined slots.
* `Soergel.Singular.aeval_blockVar_mergeVar`: on the strands they are the variables of the joined
  blocks.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

variable (k : Type) [CommRing k] {n n' N : ℕ}

/-- The product of the generic monic polynomials of the slots over `t`. -/
def fibrePoly (f : Fin n' → Fin n) (μ' : Fin n' → ℕ) (t : Fin n) :
    (MvPolynomial (ColourVar μ') k)[X] :=
  ∏ s ∈ Finset.univ.filter (fun s => f s = t),
    monicOf fun r : Fin (μ' s) => MvPolynomial.X (⟨s, r⟩ : ColourVar μ')

/-- A variable of the joined slots as a polynomial in the variables of the slots. -/
def mergeVar (f : Fin n' → Fin n) (μ' : Fin n' → ℕ) (μ : Fin n → ℕ) (y : ColourVar μ) :
    MvPolynomial (ColourVar μ') k :=
  (fibrePoly k f μ' y.1).coeff (y.2 : ℕ)

variable {k}

/-- A product of generic monic polynomials is homogeneous of twice the sum of the degrees. -/
theorem isHomogeneousPoly_prod_monicOf_X (μ' : Fin n' → ℕ) (S : Finset (Fin n')) :
    IsHomogeneousPoly (MvPolynomial.weightedHomogeneousSubmodule k (colourWeight μ'))
      (2 * ∑ s ∈ S, (μ' s : ℤ))
      (∏ s ∈ S, monicOf fun r : Fin (μ' s) =>
        (MvPolynomial.X (⟨s, r⟩ : ColourVar μ') : MvPolynomial (ColourVar μ') k)) := by
  classical
  have : SetLike.GradedMonoid
      (MvPolynomial.weightedHomogeneousSubmodule k (colourWeight μ')) :=
    MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
  induction S using Finset.induction_on with
  | empty =>
    intro t
    rw [Finset.prod_empty, coeff_one]
    split_ifs with h
    · subst h
      exact mem_of_eq SetLike.GradedOne.one_mem (by simp)
    · exact zero_mem _
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, mul_add]
    refine IsHomogeneousPoly.mul (fun t => ?_) ih
    rw [coeff_monicOf]
    split_ifs with h h'
    · exact (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr
        (by convert MvPolynomial.isWeightedHomogeneous_X k (colourWeight μ')
              (⟨s, ⟨t, h⟩⟩ : ColourVar μ') using 1
            unfold colourWeight
            ring)
    · exact mem_of_eq SetLike.GradedOne.one_mem (by rw [h']; simp)
    · exact zero_mem _

/-- The variables of the joined slots have their degrees. -/
theorem isWeightedHomogeneous_mergeVar (f : Fin n' → Fin n) {μ' : Fin n' → ℕ} {μ : Fin n → ℕ}
    (hf : ∀ t, ∑ s ∈ Finset.univ.filter (fun s => f s = t), μ' s = μ t) (y : ColourVar μ) :
    MvPolynomial.IsWeightedHomogeneous (colourWeight μ') (mergeVar k f μ' μ y)
      (colourWeight μ y) := by
  have h := isHomogeneousPoly_prod_monicOf_X (k := k) μ'
    (Finset.univ.filter fun s => f s = y.1) (y.2 : ℕ)
  rw [← Nat.cast_sum, hf y.1, MvPolynomial.mem_weightedHomogeneousSubmodule] at h
  rw [mergeVar, fibrePoly, show colourWeight μ y = 2 * (μ y.1 : ℤ) - 2 * ((y.2 : ℕ) : ℤ) from
    mul_sub _ _ _]
  exact h

/-- The polynomial of a block has top coefficient one in the degree of its size. -/
theorem hasTop_blockPoly (c : Fin N → Fin n) {μ : Fin n → ℕ}
    (hc : ∀ t, (Finset.univ.filter fun x => c x = t).card = μ t) (t : Fin n) :
    HasTop (μ t) (blockPoly k c t) := by
  classical
  rw [← hc t, blockPoly]
  induction Finset.univ.filter fun x => c x = t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty]
    exact ⟨natDegree_one.le, coeff_one_zero⟩
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, add_comm]
    exact (hasTop_X_sub_C _).mul ih

/-- **On the strands the joined variables are the variables of the joined blocks.** -/
theorem aeval_blockVar_mergeVar (f : Fin n' → Fin n) (c' : Fin N → Fin n') {c : Fin N → Fin n}
    (hfc : ∀ x, f (c' x) = c x) {μ' : Fin n' → ℕ}
    (hc' : ∀ s, (Finset.univ.filter fun x => c' x = s).card = μ' s) (μ : Fin n → ℕ)
    (y : ColourVar μ) :
    MvPolynomial.aeval (blockVar k c' μ') (mergeVar k f μ' μ y) = blockVar k c μ y := by
  let φ := MvPolynomial.aeval (R := k) (blockVar k c' μ')
  have hmap : (fibrePoly k f μ' y.1).map φ.toRingHom = blockPoly k c y.1 := by
    unfold fibrePoly
    rw [Polynomial.map_prod]
    calc ∏ s ∈ Finset.univ.filter (fun s => f s = y.1),
          (monicOf fun r : Fin (μ' s) =>
            (MvPolynomial.X (⟨s, r⟩ : ColourVar μ') : MvPolynomial (ColourVar μ') k)).map
              φ.toRingHom
        = ∏ s ∈ Finset.univ.filter (fun s => f s = y.1), blockPoly k c' s := by
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [map_monicOf]
          simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, blockVar]
          exact monicOf_coeff (hasTop_blockPoly c' hc' s)
      _ = blockPoly k c y.1 := by
          unfold blockPoly
          rw [← Finset.prod_fiberwise_of_maps_to
            (t := Finset.univ.filter fun s => f s = y.1) (g := c') (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rw [hfc, hx])]
          refine Finset.prod_congr rfl fun s hs => ?_
          refine Finset.prod_congr ?_ fun _ _ => rfl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨by rw [← hfc, h, hs], h⟩, fun h => h.2⟩
  show φ.toRingHom ((fibrePoly k f μ' y.1).coeff (y.2 : ℕ)) = _
  rw [← coeff_map, hmap]
  rfl

end Soergel.Singular
