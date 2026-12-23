import Canon.Published3.QuantumGroup.VermaRep
import Canon.Lemmas.Links3.Proofs.QuantumGroup.VermaModule

/-!
# The action on a Verma module and maps out of it

`Canon.QuantumGroup.vermaRep` lets the quantum group of the root lattice act on the algebra
presented by the quantum Serre relations, by explicit operators.  This algebra is the official
negative part, and the action is the official one of the Verma module with the same weight.  The
maps out of the Verma module that vectors of highest weight give are the same, too.

## Main results

* `halfEquiv`, `coe_halfHom_theta`: the negative part.
* `halfEquiv_vermaRep`: the action on the Verma module.
* `desc_eq_vermaLift`: maps out of the Verma module.
-/

noncomputable section

open QuantumGroup Canon.RootDatum.TriangularModel

namespace Published3.Links.VermaRep

variable {I : Type*} {k : Type*} [Field k] (C : CartanDatum I) (q : kˣ)

/-- The homomorphism `θ_i ↦ F_i` from the half of the proofs to the official negative part. -/
def halfHom : Pos C.toOther q →ₐ[k] Uq.negPart k q (RootDatum.rootLattice C) :=
  ((Uq.otherEquiv C q).symm.toAlgHom.comp (Canon.QuantumGroup.negHom C.toOther q)).codRestrict _
    fun x => by
      induction x using Pos.induction with
      | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
      | theta i =>
        refine Algebra.subset_adjoin ⟨i, ?_⟩
        rw [AlgHom.comp_apply, Canon.QuantumGroup.negHom_theta, ← Uq.otherEquiv_F]
        exact ((Uq.otherEquiv C q).symm_apply_apply _).symm
      | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
      | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The element `θ_i` goes to `F_i`. -/
theorem coe_halfHom_theta (i : I) :
    (halfHom C q (theta C.toOther q i) : Uq k q (RootDatum.rootLattice C)) =
      Uq.F k q (RootDatum.rootLattice C) i := by
  change (Uq.otherEquiv C q).symm (Canon.QuantumGroup.negHom C.toOther q _) = _
  rw [Canon.QuantumGroup.negHom_theta, ← Uq.otherEquiv_F, AlgEquiv.symm_apply_apply]

/-- The element `x` of the half moves the highest weight vector of the Verma module of the proofs to
the vector `x`. -/
theorem otherEquiv_halfHom_smul (l : I → ℤ) (x : Pos C.toOther q) :
    Uq.otherEquiv C q (halfHom C q x) • Canon.QuantumGroup.Verma.mk C.toOther q l 1 =
      Canon.QuantumGroup.Verma.mk C.toOther q l x := by
  have h : Uq.otherEquiv C q (halfHom C q x) = Canon.QuantumGroup.negHom C.toOther q x :=
    (Uq.otherEquiv C q).apply_symm_apply _
  rw [h, Canon.QuantumGroup.Verma.negHom_smul, mul_one]

/-- **The negative part.**  The half of the quantum group of the proofs is the official negative
part. -/
def halfEquiv : Pos C.toOther q ≃ₐ[k] Uq.negPart k q (RootDatum.rootLattice C) :=
  AlgEquiv.ofBijective (halfHom C q) ⟨fun x y h => by
    have hx := otherEquiv_halfHom_smul C q 0 x
    rw [h, otherEquiv_halfHom_smul] at hx
    exact hx.symm, fun y => by
    obtain ⟨y, hy⟩ := y
    have key : y ∈ (halfHom C q).range.map (Uq.negPart k q (RootDatum.rootLattice C)).val := by
      refine Algebra.adjoin_le ?_ hy
      rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨theta C.toOther q i, rfl⟩, coe_halfHom_theta C q i⟩
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := key
    exact ⟨x, Subtype.ext h⟩⟩

/-- The vector of the Verma module that an element of the half gives. -/
theorem negPartEquiv_halfEquiv (l : I → ℤ) (x : Pos C.toOther q) :
    QuantumGroup.negPartEquiv q (RootDatum.rootLattice C) (C.weight l) (halfEquiv C q x) =
      (halfHom C q x : Uq k q (RootDatum.rootLattice C)) •
        vermaVac q (RootDatum.rootLattice C) (C.weight l) :=
  rfl

/-- **The action on the Verma module.**  The isomorphism of the halves carries the action of the
proofs with weight `l` to the official action with the same weight. -/
theorem halfEquiv_vermaRep (l : I → ℤ) (u : Uq k q (RootDatum.rootLattice C))
    (x : Pos C.toOther q) :
    halfEquiv C q (Canon.QuantumGroup.vermaRep C.toOther q l (Uq.otherEquiv C q u) x) =
      QuantumGroup.vermaRep q (RootDatum.rootLattice C) (C.weight l) u (halfEquiv C q x) := by
  obtain ⟨e, he, hv⟩ := VermaModule.exists_equiv C q l
  let f := QuantumGroup.negPartEquiv q (RootDatum.rootLattice C) (C.weight l)
  have key : ∀ x, e (f (halfEquiv C q x)) = Canon.QuantumGroup.Verma.mk C.toOther q l x :=
    fun x => by rw [negPartEquiv_halfEquiv, he, hv, otherEquiv_halfHom_smul]
  refine f.injective (e.injective ?_)
  rw [key, ← Canon.QuantumGroup.Verma.smul_mk, ← key, ← he]
  exact congrArg e (f.apply_symm_apply _).symm

section Desc

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
  [Module (Canon.QuantumGroup C.toOther.rootLattice q) V]
  [IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) V]
  (hV : ∀ (u : Uq k q (RootDatum.rootLattice C)) (v : V), Uq.otherEquiv C q u • v = u • v)

include hV in
/-- A vector of weight `l` that is killed by every `E i` is one in the official sense. -/
theorem isHighestWeightVector {l : I → ℤ} {v : V}
    (hv : v ∈ Canon.QuantumGroup.weightSpace C.toOther q V l)
    (hE : ∀ i, (Canon.QuantumGroup.E i : Canon.QuantumGroup C.toOther.rootLattice q) • v = 0) :
    v ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight l) ∧
      ∀ i, Uq.E k q (RootDatum.rootLattice C) i • v = 0 := by
  refine ⟨fun γ => ?_, fun i => ?_⟩
  · rw [← hV, Uq.otherEquiv_K, VermaModule.weight_eq]
    exact Canon.QuantumGroup.K_smul_of_mem_weightSpace hv γ
  · rw [← hV, Uq.otherEquiv_E, hE]

/-- **Maps out of the Verma module.**  Let `V` be a module of the quantum group in both forms, and
`v` a vector of `V` of weight `l` that is killed by every `E i`.  The maps out of the Verma module
that send the highest weight vector to `v` agree. -/
theorem desc_eq_vermaLift {l : I → ℤ} {v : V}
    (hv : v ∈ Canon.QuantumGroup.weightSpace C.toOther q V l)
    (hE : ∀ i, (Canon.QuantumGroup.E i : Canon.QuantumGroup C.toOther.rootLattice q) • v = 0)
    (x : Pos C.toOther q) :
    Canon.QuantumGroup.Verma.desc hv hE (Canon.QuantumGroup.Verma.mk C.toOther q l x) =
      QuantumGroup.vermaLift q (RootDatum.rootLattice C) V (C.weight l)
        ⟨v, isHighestWeightVector C q hV hv hE⟩
        (QuantumGroup.negPartEquiv q (RootDatum.rootLattice C) (C.weight l)
          (halfEquiv C q x)) := by
  have h : Uq.otherEquiv C q (halfHom C q x) = Canon.QuantumGroup.negHom C.toOther q x :=
    (Uq.otherEquiv C q).apply_symm_apply _
  have h1 : QuantumGroup.vermaLift q (RootDatum.rootLattice C) V (C.weight l)
      ⟨v, isHighestWeightVector C q hV hv hE⟩
      (vermaVac q (RootDatum.rootLattice C) (C.weight l)) = v :=
    congrArg Subtype.val ((QuantumGroup.vermaLift q _ V _).symm_apply_apply _)
  rw [Canon.QuantumGroup.Verma.desc_mk, ← h, hV, negPartEquiv_halfEquiv, map_smul, h1]

end Desc

end Published3.Links.VermaRep
