import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.RootVectors
import Canon.Published3.QuantumGroup.HalfEmbedding

/-!
# The two embeddings of the positive half

Some proofs map the algebra presented by the quantum Serre relations to the quantum group of a root
datum by `θ_i ↦ E_i` (`Canon.QuantumGroup.posImage`) and by `θ_i ↦ F_i`
(`Canon.QuantumGroup.negImage`). These are the official embeddings `x ↦ x⁺` and `x ↦ x⁻`.

## Main results

* `quantumGroupEquiv_posImage`, `quantumGroupEquiv_negImage`
-/

namespace Published3.Links

open Canon.RootDatum.TriangularModel Published3.QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)
  {k : Type*} [Field k] (q : kˣ)

/-- **The map `x ↦ x⁺`.** The isomorphisms of the positive halves and of the quantum groups carry
`Canon.QuantumGroup.posImage` to the official embedding with `θ_i ↦ E_i`. -/
theorem quantumGroupEquiv_posImage (x : Pos (k := k) D q) :
    RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.posImage R q x) =
      PositiveHalf.toPos k q (RootDatum.latticeDatum R) (positiveHalfEquiv D q x) := by
  refine AlgHom.congr_fun (φ₁ := (RootDatum.quantumGroupEquiv R q).toAlgHom.comp
    (Canon.QuantumGroup.posImage R q)) (φ₂ := (PositiveHalf.toPos k q _).comp
      (positiveHalfEquiv D q).toAlgHom) (Pos.hom_ext fun i => ?_) x
  exact ((congrArg _ (Canon.QuantumGroup.posImage_theta i)).trans
    (RootDatum.quantumGroupEquiv_E R q i)).trans ((congrArg _ (positiveHalfEquiv_theta D q i)).trans
      (QuantumGroup.Uq.serreToE_serreGen k q _ i)).symm

/-- **The map `x ↦ x⁻`.** The isomorphisms of the positive halves and of the quantum groups carry
`Canon.QuantumGroup.negImage` to the official embedding with `θ_i ↦ F_i`. -/
theorem quantumGroupEquiv_negImage (x : Pos (k := k) D q) :
    RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.negImage R q x) =
      PositiveHalf.toNeg k q (RootDatum.latticeDatum R) (positiveHalfEquiv D q x) := by
  refine AlgHom.congr_fun (φ₁ := (RootDatum.quantumGroupEquiv R q).toAlgHom.comp
    (Canon.QuantumGroup.negImage R q)) (φ₂ := (PositiveHalf.toNeg k q _).comp
      (positiveHalfEquiv D q).toAlgHom) (Pos.hom_ext fun i => ?_) x
  exact ((congrArg _ (Canon.QuantumGroup.negImage_theta i)).trans
    (RootDatum.quantumGroupEquiv_F R q i)).trans ((congrArg _ (positiveHalfEquiv_theta D q i)).trans
      (QuantumGroup.Uq.serreToF_serreGen k q _ i)).symm

end Published3.Links
