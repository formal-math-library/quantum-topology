/-
Operators of the divided powers of a quantum group are the representations of Lusztig's form.
-/
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Lattice

/-!
# Operators with divided powers

`QuantumGroup.LusztigRep.OperatorRelations` lists the relations of the quantum group of a reductive
datum for operators `e i` and `g i` together with their divided powers `A i n` and `B i n`. On a
free module, at a parameter with non-zero quantum factorials, such operators are the same thing as a
representation of Lusztig's form `QuantumGroup.RestrictedUq`.

## Main statement

* `Published3.Links.QuantumGroup.operatorRelations_iff`
-/

namespace Published3.Links.QuantumGroup

open _root_.QuantumGroup

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {V : Type u} [AddCommGroup V] [Module k V]

/-- On a free module over a subring `k` of a field `L` in which `q` is the image of the variable of
`ℚ(X)`, operators `e i`, `g i` and `κ μ` with divided powers `A i n`, `B i n` are those of a
representation of Lusztig's form. -/
theorem operatorRelations_iff {L : Type*} [Field L] [Algebra k L] [FaithfulSMul k L]
    [Module.Free k V] {f : RatFunc ℚ →+* L}
    (hf : f (genericParameter ℚ : RatFunc ℚ) = algebraMap k L q) {e g : I → Module.End k V}
    {κ : (Λ →+ ℤ) → Module.End k V} {A B : I → ℕ → Module.End k V} :
    LusztigRep.OperatorRelations (G := G) (q := q) e g κ A B ↔
      (∀ i, A i 1 = e i) ∧ (∀ i, B i 1 = g i) ∧
        ∃ ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k V,
          (∀ i n, ρ (RestrictedUq.E G.latticeDatum k q i n) = A i n) ∧
          (∀ i n, ρ (RestrictedUq.F G.latticeDatum k q i n) = B i n) ∧
          ∀ μ, ρ (RestrictedUq.K G.latticeDatum k q μ) = κ μ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨ρ, hA, hB, hκ, -⟩ := LusztigRep.exists_rho hf h
    exact ⟨fun i => by simpa using (h.power_e i 1).symm, fun i => by simpa using (h.power_g i 1).symm,
      ρ, hA, hB, hκ⟩
  · rintro ⟨he, hg, ρ, hA, hB, hκ⟩
    obtain rfl : (fun i => A i 1) = e := funext he
    obtain rfl : (fun i => B i 1) = g := funext hg
    obtain rfl : (fun i n => ρ (RestrictedUq.E G.latticeDatum k q i n)) = A := funext₂ hA
    obtain rfl : (fun i n => ρ (RestrictedUq.F G.latticeDatum k q i n)) = B := funext₂ hB
    obtain rfl : (fun μ => ρ (RestrictedUq.K G.latticeDatum k q μ)) = κ := funext hκ
    exact
      { zero := by rw [RestrictedUq.K_zero, map_one]
        add := fun μ ν => by rw [← map_mul, RestrictedUq.K_mul_K]
        comm_e := fun μ i => by rw [← map_mul, RestrictedUq.K_mul_E, pow_one, map_smul, map_mul]; rfl
        comm_g := fun μ i => by rw [← map_mul, RestrictedUq.K_mul_F, pow_one, map_smul, map_mul]; rfl
        commutator := fun i => by
          have h := RestrictedUq.sub_inv_smul_kBinomial_one G.latticeDatum k q i 0
          rw [← map_mul, ← map_mul, ← map_sub, ← map_smul, RestrictedUq.E_mul_F_sub, h, ← map_sub]
          simp
        comm := fun i j hij => by rw [← map_mul, ← map_mul, RestrictedUq.E_mul_F_comm _ k q hij]
        serre_e := fun i j hij => by rw [← map_qSerre, RestrictedUq.qSerre_E _ k q hij, map_zero]
        serre_g := fun i j hij => by rw [← map_qSerre, RestrictedUq.qSerre_F _ k q hij, map_zero]
        power_e := fun i n => by rw [← map_pow, RestrictedUq.E_one_pow, map_smul]
        power_g := fun i n => by rw [← map_pow, RestrictedUq.F_one_pow, map_smul] }

end Published3.Links.QuantumGroup
