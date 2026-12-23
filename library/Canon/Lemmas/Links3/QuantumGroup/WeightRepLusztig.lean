/-
Weight modules of Lusztig's integral form as weight representations of the quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRep
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.QuantumGroup.LusztigRep

/-!
# Weight modules of Lusztig's integral form

A weight module of Lusztig's integral form of the quantum group of a reductive group, with its
divided powers `E_i^(r)` and `F_i^(r)`, is a weight representation with the operators `E_i^(1)` and
`F_i^(1)`: `WeightRep.ofLusztig V`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- A weight module of Lusztig's integral form as a weight representation: `E_i` and `F_i` act by
the divided powers of order one. -/
def ofLusztig (V : LusztigRep G k q) : WeightRep G.coroot_root k q where
  V := V.V
  weight := V.weight
  iSupIndep_weight := V.iSupIndep_weight
  iSup_weight := V.iSup_weight
  E i := V.ρ (RestrictedUq.E G.latticeDatum k q i 1)
  F i := V.ρ (RestrictedUq.F G.latticeDatum k q i 1)
  E_mem i x v hv := by
    simpa only [one_nsmul] using V.E_mem i 1 x v hv
  F_mem i x v hv := by
    simpa only [one_nsmul] using V.F_mem i 1 x v hv
  lie_self i x v hv := by
    have e := LinearMap.congr_fun (congrArg V.ρ (RestrictedUq.E_mul_F_sub G.latticeDatum k q i)) v
    have e1 : qBinomialInt (q ^ G.cartan.d i) (G.coroot i x) 1 =
        qInt (q ^ G.cartan.d i) (G.coroot i x) := by
      rw [qBinomialInt]
      split_ifs with h0
      · rw [qBinomial_one_right, Int.toNat_of_nonneg h0]
      · rw [Nat.add_sub_cancel, qBinomial_one_right, Int.toNat_of_nonneg (by omega), qInt_neg,
          pow_one, neg_one_mul, neg_neg]
    simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply] at e
    rw [e, V.kBinomial_apply i 0 1 x v hv, add_zero, e1]
  lie_of_ne i j hij := by
    rw [← map_mul, ← map_mul, RestrictedUq.E_mul_F_comm _ _ _ hij]
  serre_E i j hij := by
    rw [← map_qSerre, RestrictedUq.qSerre_E _ _ _ hij, map_zero]
  serre_F i j hij := by
    rw [← map_qSerre, RestrictedUq.qSerre_F _ _ _ hij, map_zero]

/-- The element `K_μ` of the integral form acts by `K_μ`. -/
theorem ofLusztig_K (V : LusztigRep G k q) (μ : Λ →+ ℤ) :
    (ofLusztig V).K μ = V.ρ (RestrictedUq.K G.latticeDatum k q μ) :=
  (ofLusztig V).linearMap_ext fun x v hv =>
    ((ofLusztig V).K_apply μ hv).trans (V.K_apply μ x v hv).symm

end Published3.QuantumGroup.WeightRep

end
