import Canon.Lemmas.Links.QuantumGroup.PlusMinus
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Lemmas.Links3.Proofs.QuantumGroup.NegativeHalf
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Embedding

/-!
# The embedding of Lusztig's algebra in a quantum group

The proofs map the algebra presented by the quantum Serre relations to the quantum group of a root
datum by `θ_i ↦ F_i`. This is the map `x ↦ x⁻` on Lusztig's algebra `f`.

## Main result

* `Published3.Links.quantumGroupEquiv_toQuantumGroup`
-/

namespace Published3.Links

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I}

/-- **The embedding of `f`.** The isomorphisms of the two versions of `f` and of the quantum groups
carry the map of the proofs to the official map `x ↦ x⁻`. -/
theorem quantumGroupEquiv_toQuantumGroup (R : Canon.RootDatum D X) (x : Canon.NegativeHalf D) :
    RootDatum.quantumGroupEquiv R Canon.qVar (Canon.NegativeHalf.toQuantumGroup R x) =
      Published.QuantumGroup.minusHom (Or.inl rfl) (RootDatum.latticeDatum R)
        (NegativeHalf.lusztigEquiv D x) := by
  refine AlgHom.congr_fun (φ₁ := (RootDatum.quantumGroupEquiv R Canon.qVar).toAlgHom.comp
    (Canon.NegativeHalf.toQuantumGroup R))
    (φ₂ := (Published.QuantumGroup.minusHom (Or.inl rfl) _).comp
      (NegativeHalf.lusztigEquiv D).toAlgHom) (Canon.NegativeHalf.algHom_ext fun i => ?_) x
  exact ((congrArg _ (Canon.NegativeHalf.toQuantumGroup_theta R i)).trans
    (RootDatum.quantumGroupEquiv_F R Canon.qVar i)).trans
      ((congrArg _ (NegativeHalf.lusztigEquiv_theta D i)).trans
        (Published.QuantumGroup.minusHom_theta (Or.inl rfl) _ i)).symm

end Published3.Links
