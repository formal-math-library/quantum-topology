import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BasePoint
import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient

/-!
# The quotient stack of a point is algebraic
-/

open AlgebraicGeometry CategoryTheory Limits

namespace WebsterWilliamson.QuotientStack

variable (k : Type) [Field k]

/-- The point is the quotient of a variety. -/
instance : (basePoint k).IsAlgebraic := by
  let X : Over (Spec (.of k)) := Over.mk (𝟙 _)
  have h : IsTerminal X := Over.mkIdTerminal
  let e : (Functor.const _).obj PUnit ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X :=
    NatIso.ofComponents (fun A ↦ Equiv.toIso
      ⟨fun _ ↦ h.from _, fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ h.hom_ext _ _⟩)
      fun _ ↦ by ext; exact h.hom_ext _ _
  exact ⟨⟨X, inferInstanceAs (IsAffine (Spec _)), inferInstanceAs (Smooth (𝟙 _)), ⟨e⟩⟩,
    ⟨X, inferInstanceAs (LocallyOfFiniteType (𝟙 _)), inferInstanceAs (QuasiCompact (𝟙 _)),
      inferInstanceAs (IsSeparated (𝟙 _)), ⟨e⟩⟩⟩

end WebsterWilliamson.QuotientStack
