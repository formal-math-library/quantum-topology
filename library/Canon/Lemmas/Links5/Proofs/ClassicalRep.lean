/-
The classical representations of a reductive group at `q = 1`, as defined and as used in the proofs.
-/
import Canon.Lemmas.Links5.Proofs.GroupRootDatum
import Canon.Published5.ClassicalRep

/-!
# The classical representations, as defined and as used in the proofs

`Published5.IsRootDatumOf.classicalRep` makes a module of the Lie algebra of a reductive group an
object of `Rep_q(G)` at `q = 1`. The proofs about the Drinfeld category use
`Bridge.FormalRep.IsGroupMatch.classicalRep`, which makes it a weight representation, given by the
operators of the simple root vectors alone, and takes finite-dimensional modules only. For the same
root datum and a finite-dimensional module the two have the same vector space, the same weight
spaces and the same operators.

## Main results

* `Links5.isWeightDiagonal_iff`: the two conditions on the weights agree.
* `Links5.classicalRep_eq`: the two representations agree.
-/

noncomputable section

open LinearAlgebraicGroup QuantumGroup Bridge.FormalRep

open Canon.SerreAlgebra (genE genF)

namespace Links5

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {D : ReductiveDatum I Λ}
  {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {b : Λ →+ Λ →+ ℂ} {C : Canon.CartanDatum I} {R : Canon.RootDatum C Λ} {B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℂ}
  {Ψ : C.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule (lieAlgebra G) V]
  [LieModule ℂ (lieAlgebra G) V]

omit [DecidableEq I] in
/-- The torus acts diagonally with weights in the lattice exactly when its weight spaces at the
characters span. -/
theorem isWeightDiagonal_iff (h : Published5.IsRootDatumOf G T κ D d φ b) :
    IsWeightDiagonal d (LieModule.toEnd ℂ (lieAlgebra G) V) ↔
      ⨆ l ∈ characterLattice G T, LieModule.weightSpace V l = ⊤ := by
  have e : (⨆ l ∈ characterLattice G T, LieModule.weightSpace V l).toSubmodule =
      ⨆ x, weightEigen d (LieModule.toEnd ℂ (lieAlgebra G) V) x := by
    rw [← h.range_weight]
    refine (congrArg _ (iSup_range (f := d))).trans ?_
    exact LieSubmodule.iSup_toSubmodule _
  rw [IsWeightDiagonal, ← e, LieSubmodule.toSubmodule_eq_top]

omit [LieModule ℂ (lieAlgebra G) V] in
/-- A finite-dimensional module is locally finite-dimensional. -/
theorem exists_finite_lieSubmodule [Module.Finite ℂ V] (v : V) :
    ∃ N : LieSubmodule ℂ (lieAlgebra G) V, v ∈ N ∧ Module.Finite ℂ N :=
  ⟨⊤, LieSubmodule.mem_top v, (inferInstance : Module.Finite ℂ (⊤ : Submodule ℂ V))⟩

/-- **The classical representations agree.** They have the same weight spaces, and the operators of
the simple root vectors are the first divided powers. -/
theorem classicalRep_eq [Module.Finite ℂ V] (h : Published5.IsRootDatumOf G T κ D d φ b)
    (hm : IsGroupMatch G T κ R B d Ψ)
    (hE : ∀ i, Ψ (genE ℂ (Matrix.of C.a) i) = φ (ReductiveDatum.lieAlgebra.e D ℂ i))
    (hF : ∀ i, Ψ (genF ℂ (Matrix.of C.a) i) = φ (ReductiveDatum.lieAlgebra.f D ℂ i))
    (hV : ⨆ l ∈ characterLattice G T, LieModule.weightSpace V l = ⊤) :
    let W := hm.classicalRep _ ((isWeightDiagonal_iff h).2 hV)
    let W' := h.classicalRep V exists_finite_lieSubmodule hV
    W.weightSpace = W'.weight ∧ (∀ i, W.E i = W'.ρ (RestrictedUq.E D.latticeDatum ℂ 1 i 1)) ∧
      ∀ i, W.F i = W'.ρ (RestrictedUq.F D.latticeDatum ℂ 1 i 1) := by
  have hι : ∀ x, LieModule.toEnd ℂ (lieAlgebra G) V (φ x) =
      Published5.envelopingAction φ V (UniversalEnvelopingAlgebra.ι ℂ x) := fun x =>
    (UniversalEnvelopingAlgebra.lift_ι_apply ℂ ((LieModule.toEnd ℂ (lieAlgebra G) V).comp φ) x).symm
  refine ⟨rfl, fun i => ?_, fun i => ?_⟩
  · refine (congrArg (LieModule.toEnd ℂ (lieAlgebra G) V) (hE i)).trans ((hι _).trans ?_)
    refine (congrArg (Published5.envelopingAction φ V) ?_).symm
    exact (ReductiveDatum.quantumFrobenius_one_E i 1).trans
      (ReductiveDatum.envelopingAlgebra.E_one D ℂ i)
  · refine (congrArg (LieModule.toEnd ℂ (lieAlgebra G) V) (hF i)).trans ((hι _).trans ?_)
    refine (congrArg (Published5.envelopingAction φ V) ?_).symm
    exact (ReductiveDatum.quantumFrobenius_one_F i 1).trans
      (ReductiveDatum.envelopingAlgebra.F_one D ℂ i)

end Links5
