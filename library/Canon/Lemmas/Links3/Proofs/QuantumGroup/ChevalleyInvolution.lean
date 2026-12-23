import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries
import Canon.Published3.QuantumGroup.ChevalleyInvolution

/-!
# The Chevalley involution of a quantum group

The proofs on the braid group action use the map `Canon.QuantumGroup.flipHom`, which exchanges
`E_i` and `F_i` and inverts the `K_γ`. Along the isomorphism of the quantum groups that keeps the
generators, it is the official Chevalley involution.
-/

namespace Published3.Links

open _root_.QuantumGroup

/-- **The Chevalley involution.** For every root datum `R`, field and unit `q`, the isomorphism of
the quantum group of the proofs with the official one carries the map that exchanges `E_i` and `F_i`
to the official involution. -/
theorem chevalleyInvolution_agreement {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I}
    (R : Canon.RootDatum D X) {k : Type*} [Field k] (q : kˣ) (x : Canon.QuantumGroup R q) :
    RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.flipHom R q x) =
      chevalleyInvolution k q (RootDatum.latticeDatum R) (RootDatum.quantumGroupEquiv R q x) := by
  refine AlgHom.congr_fun
    (φ₁ := (RootDatum.quantumGroupEquiv R q).toAlgHom.comp (Canon.QuantumGroup.flipHom R q))
    (φ₂ := (chevalleyInvolution k q (RootDatum.latticeDatum R)).toAlgHom.comp
      (RootDatum.quantumGroupEquiv R q).toAlgHom)
    (Canon.QuantumGroup.algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_) x
  · show RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.flipHom R q (Canon.QuantumGroup.E i)) =
      Uq.chevalleyHom k q _ (RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.E i))
    rw [Canon.QuantumGroup.flipHom_E, RootDatum.quantumGroupEquiv_F, RootDatum.quantumGroupEquiv_E,
      Uq.chevalleyHom_E]
  · show RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.flipHom R q (Canon.QuantumGroup.F i)) =
      Uq.chevalleyHom k q _ (RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.F i))
    rw [Canon.QuantumGroup.flipHom_F, RootDatum.quantumGroupEquiv_E, RootDatum.quantumGroupEquiv_F,
      Uq.chevalleyHom_F]
  · show RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.flipHom R q (Canon.QuantumGroup.K γ)) =
      Uq.chevalleyHom k q _ (RootDatum.quantumGroupEquiv R q (Canon.QuantumGroup.K γ))
    rw [Canon.QuantumGroup.flipHom_K, RootDatum.quantumGroupEquiv_K, RootDatum.quantumGroupEquiv_K,
      Uq.chevalleyHom_K]

end Published3.Links
