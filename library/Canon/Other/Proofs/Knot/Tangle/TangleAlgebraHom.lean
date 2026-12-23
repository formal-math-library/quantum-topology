import Canon.Other.Proofs.Knot.Tangle.PlanarAlgebra

/-!
# Morphisms out of the planar algebras of tangles

A family of values of tangle diagrams in a family of sets with operations of planar arc diagrams
gives a morphism of oriented planar algebras when these operations form a planar algebra and the
values descend to a morphism on the tangles with each string of in and out symbols, orientations
being forgotten in the target.

## Main definitions

* `Canon.IsTangleAlgebraHom`: values of planar tangle codes give such a morphism.
-/

namespace Canon

/-- A morphism of oriented planar algebras from the tangles to the planar algebra of classes of
`r`, given by its values `Φ` on diagrams: the operations make the classes of the equivalence `r` a
planar algebra, and some morphism from the tangles with the operations of arc diagrams to these
classes sends the tangle of each diagram to the class of that diagram's value.



-/
def IsTangleAlgebraHom {Q : ℕ → Type*} (r : ∀ n, Q n → Q n → Prop)
    (op : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ}, PlanarArcDiagram k l → (∀ i, Q (k i)) → Q l)
    (Φ : ∀ {b : ℕ} (D : VirtualTangleDiagram b), D.IsPlanar → Q b) : Prop :=
  IsPlanarAlgebra r op ∧ ∃ Ψ : ∀ (n : ℕ) (s : Fin n → Bool),
      VirtualTangleDiagram.OfString s → Q n,
    IsOrientedPlanarAlgebraHom (P := fun _ s => VirtualTangleDiagram.OfString s)
      (Q := fun n _ => Q n) (fun _ _ => Eq) (fun n _ => r n) (fun D T => D.act T)
      (fun D x => op D.toPlanarArcDiagram x) Ψ ∧
    ∀ (n : ℕ) (s : Fin n → Bool) (T : VirtualTangleDiagram.LabelledDiagram s),
      r n (Ψ n s (Quotient.mk _ T)) (Φ T.code T.isPlanar_code)

end Canon
