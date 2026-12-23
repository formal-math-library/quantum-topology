import Canon.Bridge.Proofs.QuantumGroup.Datum

/-!
# Cartan data and root data as official ones

`Canon.CartanDatum` and `QuantumGroup.CartanDatum` have the same fields, and a `Canon.RootDatum` is
a pair of families of simple roots and simple coroots.  `QuantumGroup.CartanDatum.toOther` and
`QuantumGroup.CartanDatum.rootDatum` go back, and by definition both ways compose to the identity.

## Main definitions and results

* `cartanDatum`, `cartanDatumEquiv`: the Cartan datum.
* `coroot`, `coroot_root`: the simple coroots.
-/

namespace Published3.Links.RootDatum

open QuantumGroup

variable {I X : Type*} [AddCommGroup X]

/-- The official Cartan datum with the same Cartan matrix and symmetrizers. -/
@[simps]
def cartanDatum (D : Canon.CartanDatum I) : CartanDatum I where
  cartan := D.a
  d := D.d
  cartan_diag := D.a_self
  cartan_nonpos _ _ h := D.a_nonpos h
  d_pos := D.d_pos
  symm := D.symmetrizable

/-- The Cartan data on `I` are the official Cartan data on `I`. -/
@[simps]
def cartanDatumEquiv : Canon.CartanDatum I ≃ CartanDatum I where
  toFun := cartanDatum
  invFun := CartanDatum.toOther
  left_inv _ := rfl
  right_inv _ := rfl

variable {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-- The simple coroots of a root datum as additive maps. -/
def coroot (i : I) : X →+ ℤ := (R.coroot i).toAddMonoidHom

/-- The simple coroots and the simple roots pair to the Cartan matrix. -/
theorem coroot_root (i j : I) : coroot R i (R.root j) = (cartanDatum D).cartan i j :=
  R.coroot_root i j

/-- The root datum of the simple roots and simple coroots is the given one. -/
theorem rootDatum_eq : (cartanDatum D).rootDatum R.root (coroot R) (coroot_root R) = R := rfl

end Published3.Links.RootDatum
