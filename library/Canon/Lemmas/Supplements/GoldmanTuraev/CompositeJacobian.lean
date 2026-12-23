/-
The transported Jacobian of a solution of the Kashiwara–Vergne problem composed with an automorphism
that fixes the sum of the letters.
-/
import Canon.Lemmas.GoldmanTuraev.Solutions.BchList
import Canon.Lemmas.GoldmanTuraev.Solutions.Iterated
import Canon.Lemmas.Supplements.GoldmanTuraev.EmptyPairs

/-!
# Composites with automorphisms that fix the sum of the letters

For a solution `exp u` of the Kashiwara–Vergne problem and an automorphism `exp g` that fixes
`x₁ + ⋯ + xₙ`, the composite solves the first equation, and its transported Jacobian is a central
series plus the transported Jacobian of `exp g`.  So the composite may carry the cobracket of loops
to the divergence cobracket on the pairs of nonempty words without doing so on all pairs.

## Main results

* `Supplements.leftJacobian_bch`: the Jacobian of a composite.
* `Supplements.exists_tuple_nonempty_pairs`: the composite.
-/

noncomputable section

namespace Supplements

open GoldmanTuraev KV GradedCompletion FreeAlgebra Finset

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- The antipode commutes with the automorphisms of tuples of Lie series. -/
theorem antipode_tanExp {u : Fin n → Ass K (Fin n)} (hu : ∀ k, u k ∈ lie K (Fin n))
    (f : Ass K (Fin n)) : Ass.antipode (tanExp u f) = tanExp u (Ass.antipode f) := by
  change Ass.antipode (Ass.sum fun m => (m.factorial : K)⁻¹ • (tupleDer u ^ m) f) =
    Ass.sum fun m => (m.factorial : K)⁻¹ • (tupleDer u ^ m) (Ass.antipode f)
  simp only [Ass.antipode_sum, map_smul, antipode_tupleDer_pow hu]

variable [CharZero K] {u g : Fin n → Ass K (Fin n)}

/-- **The Jacobian of a composite.** -/
theorem leftJacobian_bch (hu : u ∈ tder K n) (hg : g ∈ tder K n) :
    leftJacobian (bch u g) =
      leftJacobian u + Ass.cyclicClass (tanExp u (jacobianSeries g)) := by
  have hlie : ∀ {v : Fin n → Ass K (Fin n)}, v ∈ tder K n → ∀ k, v k ∈ lie K (Fin n) :=
    fun hv k => (mem_tder_iff.1 hv k).1
  have hE : tanExp (bch u g) = tanExp u * tanExp g :=
    tanExp_bch (tder_le_tupleDegGE_one n hu) (tder_le_tupleDegGE_one n hg)
  have hj : jac (bch u g) = tr.mk (jacRep u + tanExp u (jacRep g)) := by
    rw [jac_of_tanExp_eq_mul hu hg (bch_mem_tder hu hg) hE, map_add, jac_eq_mk_jacRep,
      jac_eq_mk_jacRep, tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp u)]
  have hc : Ass.cyclicClass (jacobianSeries g) = Ass.cyclicClass (-Ass.antipode (jacRep g)) := by
    rw [map_neg]
    exact leftJacobian_eq_neg_cyclicClass_antipode (hlie hg)
  rw [leftJacobian_eq_of_jac_eq (hlie (bch_mem_tder hu hg)) hj
      (by simp [coeff_nil_jacRep, coeff_tanExp]),
    leftJacobian_eq_neg_cyclicClass_antipode (hlie hu), cyclicClass_tanExp_congr u hc, map_add,
    map_add, antipode_tanExp (hlie hu), map_neg, map_neg, neg_add]

/-- The inverse of a composite. -/
theorem tanExp_neg_bch (hu : u ∈ tder K n) (hg : g ∈ tder K n) :
    tanExp (-bch u g) = tanExp (-g) * tanExp (-u) := by
  have hE : tanExp (bch u g) = tanExp u * tanExp g :=
    tanExp_bch (tder_le_tupleDegGE_one n hu) (tder_le_tupleDegGE_one n hg)
  calc tanExp (-bch u g) = tanExp (-bch u g) * (tanExp u * (tanExp g * tanExp (-g)) *
        tanExp (-u)) := by rw [tanExp_mul_tanExp_neg, mul_one, tanExp_mul_tanExp_neg, mul_one]
    _ = tanExp (-bch u g) * tanExp (bch u g) * (tanExp (-g) * tanExp (-u)) := by
        rw [hE]
        simp only [mul_assoc]
    _ = tanExp (-g) * tanExp (-u) := by rw [tanExp_neg_mul_tanExp, one_mul]

/-- **The composite.**  Let the derivation of `g` kill the sum of the letters, let the action of its
divergence on `T` have only pairs of classes with an empty word, and let its transported Jacobian
not be central.  Then some tuple of Lie series solves the first equation and carries the cobracket
of loops to the divergence cobracket on the pairs of nonempty words, but not on all pairs. -/
theorem exists_tuple_nonempty_pairs (hg : g ∈ tder K n) (hs : tupleDer g (∑ i, Ass.gen i) = 0)
    (hE : HasEmptyPairs (adjointExtra (∑ k, Ass.gen k * leftDeriv k (g k))))
    (hc : ¬∀ a, necklaceBracket a (Ass.cyclicClass (tanExp (-g) (jacobianSeries g))) = 0) :
    ∃ v : Fin n → Ass K (Fin n), (∀ i, v i ∈ lie K (Fin n)) ∧
      tanExp v (∑ i, Ass.gen i) = bchList n ∧
      (∀ x cd, cd.1.length ≠ 0 → cd.2.length ≠ 0 →
        Finsupp.linearCombination K (transPair v) (Gap.classCobracket K x) cd =
          divCobracket (transClass v x) cd) ∧
      ¬∀ x, Finsupp.linearCombination K (transPair v) (Gap.classCobracket K x) =
        divCobracket (transClass v x) := by
  obtain ⟨Φ, hΦ⟩ := exists_isDrinfeldSeries K
  obtain ⟨w, a, hw⟩ := exists_isAlekseevTorossianPair hΦ
  obtain ⟨u, hu, -, hKV⟩ := exists_isKVSolution_iteratedInverse n hw
  have hlie : ∀ {v : Fin n → Ass K (Fin n)}, v ∈ tder K n → ∀ k, v k ∈ lie K (Fin n) :=
    fun hv k => (mem_tder_iff.1 hv k).1
  obtain ⟨h, hh⟩ := (hasDufloFunction_iff (hlie hu) hKV.2.1).1 hKV.2.2
  have hv := bch_mem_tder hu hg
  have hX : tanExp (bch u g) (∑ i, Ass.gen i) = bchList n := by
    rw [tanExp_bch (tder_le_tupleDegGE_one n hu) (tder_le_tupleDegGE_one n hg),
      Module.End.mul_apply, tanExp_apply_of_tupleDer_eq_zero g hs, hKV.2.1]
  have hs0 : Ass.coeff [] (∑ i, Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have hgs : tanExp (-g) (∑ i, Ass.gen i) = ∑ i, Ass.gen i :=
    tanExp_apply_of_tupleDer_eq_zero _ (by rw [tupleDer_neg, LinearMap.neg_apply, hs, neg_zero])
  have hinv : tanExp (-u) (bchList n) = ∑ i, Ass.gen i := by
    rw [← hKV.2.1]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _
  set C : Ass K (Fin n) :=
    (∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h (∑ i, Ass.gen i) with hC
  set R := tanExp (-g) (jacobianSeries g) with hR
  have hC0 : ∀ a, necklaceBracket a (Ass.cyclicClass C) = 0 :=
    necklaceBracket_sum_evalSeries_eq_zero (fun _ => h) h
  have key : Ass.cyclicClass (tanExp (-bch u g) (jacobianSeries (bch u g))) =
      Ass.cyclicClass (C + R) := by
    have e1 : Ass.cyclicClass (jacobianSeries (bch u g)) =
        Ass.cyclicClass (((∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h (bchList n)) +
          tanExp u (jacobianSeries g)) := by
      rw [map_add, ← hh]
      exact leftJacobian_bch hu hg
    have e2 : tanExp (-u) (tanExp u (jacobianSeries g)) = jacobianSeries g :=
      LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _
    rw [cyclicClass_tanExp_congr _ e1, tanExp_neg_bch hu hg, Module.End.mul_apply, map_add, e2,
      map_add, map_add, map_add, cyclicClass_tanExp_congr (-g)
        (cyclicClass_tanExp_sum_evalSeries_sub ((tder K n).neg_mem hu) (fun _ => h) h
          (coeff_nil_bchList n) hinv),
      cyclicClass_tanExp_sum_evalSeries_sub ((tder K n).neg_mem hg) (fun _ => h) h hs0 hgs]
  refine ⟨bch u g, hlie hv, hX, fun x cd h1 h2 => ?_, fun H => hc fun a => ?_⟩
  · rw [linearCombination_classCobracket (hlie hv) hX x, Pi.add_apply, add_eq_left,
      pairClass_tupleDer_congr _ (isLinearExtra_adjointExtra _) (isLinearExtra_adjointExtra _)
        (pairClass_adjointExtra_congr key), map_add, map_add, map_add,
      pairClass_tupleDer_adjointExtra_eq_zero hC0, zero_add]
    exact (hasEmptyPairs_tanExp (hlie ((tder K n).neg_mem hg))
      (hasEmptyPairs_jacobianSeries (hlie hg) hE)).tupleDer _ (isLinearExtra_adjointExtra _) cd
        h1 h2
  · have e := (forall_linearCombination_classCobracket_iff (hlie hv) hX
      (leftJacobian_eq_cyclicClass_jacobianSeries _)).1 H a
    rwa [key, map_add, necklaceBracket_add_right, hC0, zero_add] at e

end Supplements

end
