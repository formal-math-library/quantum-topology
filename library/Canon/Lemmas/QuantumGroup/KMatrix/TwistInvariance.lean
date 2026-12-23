/-
Invariance of the universal R-matrix under diagram automorphisms.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Coproduct
import Canon.Lemmas.QuantumGroup.KMatrix.Hexagon

/-!
# Twists of the universal R-matrix

Twisting both factors by the same diagram automorphism that preserves the symmetrizers fixes the
universal R-matrix.

## Main statements

* `QuantumGroup.OIntRep.IsBasicRMatrix.apply_twist`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- **`(φ ⊗ φ) R = R`**: twisting both factors by the same diagram automorphism fixes the
universal R-matrix. -/
theorem IsBasicRMatrix.apply_twist {R : completionTwo C (s ^ C.index)} (hR : IsBasicRMatrix R)
    {σ : Equiv.Perm I} (hσ : C.IsFormAutomorphism σ) (M N : OIntRep C (s ^ C.index)) :
    (R.1 (M.twist (hσ.equiv k _)) (N.twist (hσ.equiv k _)) : Module.End k (M.V ⊗[k] N.V)) =
      R.1 M N := by
  set M' := M.twist (hσ.equiv k _)
  set N' := N.twist (hσ.equiv k _)
  let f : Module.End k (M.V ⊗[k] N.V) := R.1 M' N'
  have hrep : ∀ u, Hopf.tensorRep M'.ρ N'.ρ u =
      Hopf.tensorRep M.ρ N.ρ (Uq.diagramHom k (s ^ C.index) σ hσ.toIsDiagramAutomorphism
        hσ.d_apply u) := fun u => by
    refine LinearMap.ext fun z => (TensorProduct.comm k M.V N.V).injective ?_
    refine (LinearMap.congr_fun (comm_comp_tensorRep M' N' u) z).trans
      (Eq.trans ?_ (LinearMap.congr_fun (comm_comp_tensorRep M N _) z).symm)
    exact LinearMap.congr_fun (tensorRho_twist N M hσ u) _
  refine ext_highest_left (Fact.out : C.IsFiniteType) (f := f) (g := R.1 M N)
    (fun i => Hopf.tensorRep M.ρ N.ρ (Uq.F k _ (RootDatum.rootLattice C) i))
    (fun i => ?_) (fun i => hR.2 M N _) fun x v hv hE w => ?_
  · have h := hR.2 M' N' (Uq.F k _ (RootDatum.rootLattice C) (σ.symm i))
    rw [tensorRho_twist M N hσ, hrep, Uq.diagramHom_F, Equiv.apply_symm_apply] at h
    exact h
  refine LinearMap.congr_fun (f := f ∘ₗ TensorProduct.mk k M.V N.V v)
    (g := R.1 M N ∘ₗ TensorProduct.mk k M.V N.V v) (ext_weightPiece fun y w hw => ?_) w
  have hwt : ∀ (P : OIntRep C (s ^ C.index)) (x : I → ℤ) (p : P.V), p ∈ P.weightPiece x →
      (p : (P.twist (hσ.equiv k _)).V) ∈ (P.twist (hσ.equiv k _)).weightPiece (x ∘ σ) :=
    fun P x p hp => mem_weightPiece.2 fun μ => by
      change P.ρ (Uq.diagramHom k _ σ hσ.toIsDiagramAutomorphism hσ.d_apply (Uq.K k _ _ μ)) p = _
      rw [Uq.diagramHom_K, hσ.weight_comp]
      exact mem_weightPiece.1 hp _
  have hE' : ∀ i, M'.ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0 := fun i => by
    change M.ρ (Uq.diagramHom k _ σ hσ.toIsDiagramAutomorphism hσ.d_apply _) v = 0
    rw [Uq.diagramHom_E]
    exact hE (σ i)
  have h := hR.apply_tmul_of_highest (hwt M x v hv) hE' (hwt N y w hw)
  rw [hσ.scaledWeightForm_comp_comp] at h
  exact h.trans (hR.apply_tmul_of_highest hv hE hw).symm

end QuantumGroup.OIntRep
