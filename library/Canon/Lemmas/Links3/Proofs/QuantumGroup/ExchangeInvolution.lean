import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.Lemmas.QuantumGroup.BinomialElements
import Canon.Published3.QuantumGroup.ChevalleyInvolution

/-!
# The Chevalley involution

`Canon.QuantumGroup.exchange` is the endomorphism of the quantum group of a root datum at the
generic parameter that exchanges `E_i` and `F_i` and inverts the `K_γ`.  Along the isomorphism with
the official quantum group that keeps the generators it is the official Chevalley involution.

## Main result

* `Published3.Links.RootDatum.quantumGroupEquiv_exchange`.
-/

namespace Published3.Links.RootDatum

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-- **The Chevalley involution.**  The isomorphism with the official quantum group carries
`Canon.QuantumGroup.exchange` to the official Chevalley involution. -/
theorem quantumGroupEquiv_exchange (u : Canon.QuantumGroup R Canon.qVar) :
    quantumGroupEquiv R Canon.qVar (Canon.QuantumGroup.exchange u) =
      chevalleyInvolution (RatFunc ℚ) Canon.qVar (latticeDatum R)
        (quantumGroupEquiv R Canon.qVar u) := by
  refine DFunLike.congr_fun
    (f := (quantumGroupEquiv R Canon.qVar).toAlgHom.comp Canon.QuantumGroup.exchange)
    (g := (chevalleyInvolution (RatFunc ℚ) Canon.qVar (latticeDatum R)).toAlgHom.comp
      (quantumGroupEquiv R Canon.qVar).toAlgHom)
    (Canon.QuantumGroup.algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_) u
  · change quantumGroupEquiv R Canon.qVar (Canon.QuantumGroup.exchange _) =
      QuantumGroup.Uq.chevalleyHom _ _ _ (quantumGroupEquiv R Canon.qVar _)
    simp [Canon.QuantumGroup.exchange]
  · change quantumGroupEquiv R Canon.qVar (Canon.QuantumGroup.exchange _) =
      QuantumGroup.Uq.chevalleyHom _ _ _ (quantumGroupEquiv R Canon.qVar _)
    simp [Canon.QuantumGroup.exchange]
  · change quantumGroupEquiv R Canon.qVar (Canon.QuantumGroup.exchange _) =
      QuantumGroup.Uq.chevalleyHom _ _ _ (quantumGroupEquiv R Canon.qVar _)
    simp [Canon.QuantumGroup.exchange]

end Published3.Links.RootDatum
