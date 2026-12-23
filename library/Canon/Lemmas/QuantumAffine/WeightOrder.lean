import Canon.Lemmas.QuantumAffine.Expansion
import Canon.Lemmas.QuantumAffine.ScreeningDominant
import Canon.Lemmas.RootSystem.CartanDet
import Canon.QuantumGroup.QuantumAffineAlgorithm
import Mathlib.Order.Extension.Linear

/-!
# The order of monomials by their weights

## Main statements

* `QuantumGroup.QuantumAffine.monomialBelow_of_aProduct`: dividing by a nonempty product of the
  monomials `A_{i,a}` gives a lower monomial.
* `QuantumGroup.QuantumAffine.MonomialBelow.trans`: the order of monomials is transitive.
* `QuantumGroup.QuantumAffine.exists_isWeightOrder`: in finite type the algorithm has an order of
  weights to use.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine (monomialWeight)
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The weight of a product of factors `A` is the combination of simple roots with the numbers of
factors at the nodes as coefficients. -/
theorem monomialWeight_aProduct (β : I × ℂˣ →₀ ℕ) :
    monomialWeight (aProduct C q β) =
      C.cartan *ᵥ fun i => ((β.mapDomain Prod.fst) i : ℤ) := by
  induction β using Finsupp.induction_linear with
  | zero =>
    rw [show aProduct C q 0 = 0 from Finsupp.sum_zero_index, map_zero, Finsupp.mapDomain_zero]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero]
    exact (Matrix.mulVec_zero _).symm
  | add f g hf hg =>
    rw [aProduct_add, map_add, hf, hg, ← Matrix.mulVec_add, Finsupp.mapDomain_add]
    congr 1
  | single x k =>
    rw [Finsupp.mapDomain_single, show aProduct C q (Finsupp.single x k) =
      k • aExponent C q x.1 x.2 by simp [aProduct], map_nsmul, monomialWeight_aExponent]
    funext j
    simp [Matrix.mulVec, dotProduct, Finsupp.single_apply, mul_comm]

/-- For a Cartan matrix of finite type a monomial is higher than its quotient by a nonempty
product of the `A`. -/
theorem monomialBelow_of_aProduct (hC : C.IsFiniteType) {n m : I × ℂˣ →₀ ℤ}
    {β : I × ℂˣ →₀ ℕ} (hβ : β ≠ 0) (h : n + aProduct C q β = m) : MonomialBelow C n m := by
  have hw : monomialWeight m - monomialWeight n =
      C.cartan *ᵥ fun i => ((β.mapDomain Prod.fst) i : ℤ) := by
    rw [← h, map_add, add_sub_cancel_left, monomialWeight_aProduct]
  refine ⟨fun he => hβ ?_, _, hw⟩
  rw [he, sub_self] at hw
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hC.det_cartan_pos.ne' hw.symm
  obtain ⟨x, hx⟩ | hb := (em (∃ x, β x ≠ 0))
  · exfalso
    have h1 : (β.mapDomain Prod.fst) x.1 = 0 := Int.natCast_eq_zero.1 (congrFun h0 x.1)
    have h2 : β x ≤ (β.mapDomain Prod.fst) x.1 := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply]
      refine le_of_eq_of_le (by simp) (Finset.single_le_sum (f := fun y => (Finsupp.single y.1
        (β y)) x.1) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hx))
    omega
  · ext x
    simpa using not_exists.1 hb x

/-- For a Cartan matrix of finite type the order of monomials is transitive. -/
theorem MonomialBelow.trans (hC : C.IsFiniteType) {a b c : I × ℂˣ →₀ ℤ}
    (hab : MonomialBelow C a b) (hbc : MonomialBelow C b c) : MonomialBelow C a c := by
  let := CartanMatrix.WeightLattice.partialOrder C.cartan hC.det_cartan_pos.ne'
  refine ⟨fun he => hab.1 ?_, le_trans (α := CartanMatrix.WeightLattice C.cartan) hab.2 hbc.2⟩
  exact le_antisymm (α := CartanMatrix.WeightLattice C.cartan) hab.2 (he ▸ hbc.2)

/-- For a Cartan matrix of finite type the partial order of weights extends to a total order. -/
theorem exists_isWeightOrder (hC : C.IsFiniteType) :
    ∃ r : (I → ℤ) → (I → ℤ) → Prop, IsWeightOrder C r := by
  let := CartanMatrix.WeightLattice.partialOrder C.cartan hC.det_cartan_pos.ne'
  obtain ⟨s, hs, hle⟩ := extend_partialOrder
    ((· ≤ ·) : CartanMatrix.WeightLattice C.cartan → CartanMatrix.WeightLattice C.cartan → Prop)
  refine ⟨fun μ ν => μ ≠ ν ∧ s μ ν, ?_, fun n m h => ⟨h.1, hle _ _ h.2⟩⟩
  have : IsLinearOrder (CartanMatrix.WeightLattice C.cartan) s := hs
  exact
    { trichotomous := fun μ ν h h' => by
        by_contra hne
        rcases Std.Total.total (r := s) μ ν with h1 | h1
        · exact h ⟨hne, h1⟩
        · exact h' ⟨Ne.symm hne, h1⟩
      irrefl := fun μ h => h.1 rfl
      trans := fun μ ν ρ h h' => ⟨fun he => h.1 (antisymm (r := s) h.2 (he ▸ h'.2)),
        _root_.trans (r := s) h.2 h'.2⟩ }

end QuantumGroup.QuantumAffine
