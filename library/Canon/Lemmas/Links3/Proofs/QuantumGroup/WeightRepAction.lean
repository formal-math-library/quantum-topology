import Canon.Lemmas.Links3.Proofs.QuantumGroup.Character
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Action
import Canon.Published3.QuantumGroup.WeightRepAction

/-!
# Weight representations as modules of the quantum group

Over a field, at a parameter `q` that is not a root of unity, a weight representation of the weight
lattice is a module of the quantum group, and a module of type 1 is a weight representation.  Both
passages of the proofs are the official ones, through the isomorphism `QuantumGroup.Uq.otherEquiv`
of the quantum groups; the proofs make the second one for modules of finite dimension only.

## Main results

* `action_ofCanon`: the action of the quantum group on a weight representation.
* `isTypeOne_iff`: the modules of type 1.
* `ofCanon_ofTypeOne`: the weight representation of a module of type 1.
-/

universe u

open QuantumGroup

namespace Published3.Links.WeightRepAction

variable {I : Type*} {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

/-- At a parameter that is not a root of unity, no `q_i` has square `1`. -/
theorem sq_ne_one (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) : (q ^ C.d i) ^ 2 ≠ 1 := by
  rw [← pow_mul]
  exact hq _ (Nat.mul_pos (C.d_pos i) two_pos)

/-- The exponents by which the element `K_μ` acts on the vectors of weight `x`. -/
theorem rootCoweight_apply (μ : I →₀ ℤ) (x : I → ℤ) :
    QuantumGroup.WeightRep.rootCoweight C (RootDatum.coroot C.toOther.weightLattice) μ x =
      C.toOther.weightPairing x μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν => rw [map_add, map_add, AddMonoidHom.add_apply, hμ, hν]
  | single i n =>
    rw [QuantumGroup.WeightRep.rootCoweight_single, Canon.CartanDatum.weightPairing_single]
    exact congrArg (n * ·) (nsmul_eq_mul _ _)

/-- **The action of the quantum group on a weight representation** is the official one. -/
theorem action_ofCanon (V : Canon.WeightRepresentation C.toOther.weightLattice q)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    (WeightRep.ofCanon V).action (C := C) (sq_ne_one hq) =
      (V.actionHom hq).comp (Uq.otherEquiv C q).toAlgHom := by
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
  · refine (Uq.lift_E ..).trans ((V.actionHom_E hq i).symm.trans ?_)
    exact congrArg (V.actionHom hq) (Uq.otherEquiv_E C q i).symm
  · refine (Uq.lift_F ..).trans ((V.actionHom_F hq i).symm.trans ?_)
    exact congrArg (V.actionHom hq) (Uq.otherEquiv_F C q i).symm
  · refine (Uq.lift_K ..).trans (Eq.trans ?_ ((V.actionHom_K hq μ).symm.trans ?_))
    · exact (WeightRep.ofCanon V).linearMap_ext fun x v hv =>
        ((WeightRep.ofCanon V).K_apply _ hv).trans <|
          (congrArg (fun n : ℤ => ((q ^ n : kˣ) : k) • v) (rootCoweight_apply μ x)).trans
            (V.KOp_apply μ hv).symm
    · exact congrArg (V.actionHom hq) (Uq.otherEquiv_K C q μ).symm

variable {V : Type u} [AddCommGroup V] [Module k V]
  [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
  [Module (Canon.QuantumGroup C.toOther.rootLattice q) V]
  [IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) V]
  (h : ∀ (u : Uq k q (RootDatum.rootLattice C)) (v : V), Uq.otherEquiv C q u • v = u • v)

include h

/-- On a space on which the two forms of the quantum group act alike, the modules of type 1 are the
same. -/
theorem isTypeOne_iff : Canon.QuantumGroup.IsTypeOne C.toOther q V ↔
    IsTypeOne q (RootDatum.rootLattice C) V := by
  have key : ⨆ x, Canon.QuantumGroup.weightSpace C.toOther q V x =
      Submodule.span k {v : V | ∃ wt : (I →₀ ℤ) →+ ℤ,
        (∀ i, (C.d i : ℤ) ∣ wt ((RootDatum.rootLattice C).root i)) ∧
          v ∈ weightSpace q (RootDatum.rootLattice C) V wt} := by
    refine le_antisymm (iSup_le fun x v hv => ?_) (Submodule.span_le.2 ?_)
    · rw [weightSpace_eq C q h] at hv
      exact Submodule.subset_span ⟨C.weight x, fun i => by simp, hv⟩
    · rintro v ⟨wt, hwt, hv⟩
      obtain ⟨x, rfl⟩ := C.exists_weight_eq hwt
      exact Submodule.mem_iSup_of_mem x ((weightSpace_eq C q h x).symm ▸ hv)
  rw [Canon.QuantumGroup.IsTypeOne, key, IsTypeOne]

/-- **The weight representation of a module of type 1** is the official one. -/
theorem ofCanon_ofTypeOne [FiniteDimensional k V] (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hV : Canon.QuantumGroup.IsTypeOne C.toOther q V) :
    WeightRep.ofCanon (Canon.WeightRepresentation.ofTypeOne V hq hV) =
      Published3.QuantumGroup.WeightRep.ofTypeOne (fun n hn => hq n (Nat.pos_of_ne_zero hn)) V
        ((isTypeOne_iff h).1 hV) := by
  have hw : Canon.QuantumGroup.weightSpace C.toOther q V =
      fun x => weightSpace q (RootDatum.rootLattice C) V (C.weight x) :=
    funext (weightSpace_eq C q h)
  have hE (i) : Canon.QuantumGroup.actBy C.toOther q V (Canon.QuantumGroup.E i) =
      Algebra.lsmul k k V (Uq.E k q (RootDatum.rootLattice C) i) :=
    LinearMap.ext fun v => by simp [← h]
  have hF (i) : Canon.QuantumGroup.actBy C.toOther q V (Canon.QuantumGroup.F i) =
      Algebra.lsmul k k V (Uq.F k q (RootDatum.rootLattice C) i) :=
    LinearMap.ext fun v => by simp [← h]
  unfold WeightRep.ofCanon Published3.QuantumGroup.WeightRep.ofTypeOne
  congr
  · exact funext hE
  · exact funext hF

end Published3.Links.WeightRepAction
