import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.ComponentDatum
import Canon.Published3.QuantumGroup.ComponentDatum

/-!
# Cartan data of connected components

The components of the Dynkin diagram of a Cartan datum `D`, as the proofs take them, are those of
the official datum with the same Cartan matrix and symmetrizers. The restrictions of the two data to
corresponding components have the same vertices, Cartan matrices and symmetrizers.

## Main results

* `Published3.Links.ComponentDatum.componentEquiv`
* `Published3.Links.ComponentDatum.componentDatum_eq`
-/

namespace Published3.Links.ComponentDatum

open RootDatum

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The components of the two versions of a Cartan datum: the component of a vertex goes to the
component of that vertex. -/
def componentEquiv : D.Component ≃ (cartanDatum D).Component where
  toFun := Quotient.lift (cartanDatum D).component fun _ _ h => Quot.eqvGen_sound h
  invFun := Quot.lift D.component fun _ _ h => D.component_eq h
  left_inv := Quotient.ind fun _ => rfl
  right_inv := Quot.ind fun _ => rfl

/-- The vertices of corresponding components are the same. -/
def indexEquiv (c : D.Component) :
    D.ComponentIndex c ≃ {i : I // (cartanDatum D).component i = componentEquiv D c} :=
  Equiv.subtypeEquivRight fun _ => (componentEquiv D).injective.eq_iff.symm

@[simp]
theorem coe_indexEquiv (c : D.Component) (i : D.ComponentIndex c) :
    (indexEquiv D c i : I) = i := rfl

/-- The Cartan data of corresponding components have the same Cartan matrix and the same
symmetrizers. -/
theorem componentDatum_eq (c : D.Component) :
    ((componentDatum (cartanDatum D) (componentEquiv D c)).cartan.submatrix (indexEquiv D c)
        (indexEquiv D c) = (D.componentDatum c).a) ∧
      (componentDatum (cartanDatum D) (componentEquiv D c)).d ∘ indexEquiv D c =
        (D.componentDatum c).d :=
  ⟨rfl, rfl⟩

end Published3.Links.ComponentDatum
