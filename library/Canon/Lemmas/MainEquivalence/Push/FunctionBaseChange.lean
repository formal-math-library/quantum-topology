import Canon.Lemmas.MainEquivalence.Push.TypeMaps
import Canon.MainEquivalence.PushBaseChange

/-!
# Functions of pushes and base change

A function on the bundles of one type has an inverse image on the bundles of a type `V`, if the
first type is the push of `V` along a section of a line. Base changes of `V` keep it.

## Main results

* `MainEquivalence.TypePush.IsPullbackFunction.baseChange`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {V V₀ V' : BunPoint X M} {c' : Contraction M}

/-- **Base changes of a type** keep the inverse images of functions along the push. -/
theorem TypePush.IsPullbackFunction.baseChange {t : TypePush c' V V₀} {c : Contraction P}
    {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra} (h : t.IsPullbackFunction c ψ ψ₀) (n : V ⟶ V')
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op V'.algebra))}
    (y : MapOver (X ◁ (algSpec (.of k)).map n.map.op) L t.line) {s : SectionOfLine L}
    (hs : y.hom ≫ t.sec.toFun = s.toFun) :
    (t.baseChange n y hs).IsPullbackFunction c (fun E => ψ ((StructuredArrow.map n).obj E)) ψ₀ := by
  intro E E₀ p
  obtain ⟨p', hp⟩ := exists_push_of_map n rfl y hs rfl p
  exact (h _ _ p').trans (congrArg (fun f => f (ψ₀ E₀)) hp)

end MainEquivalence
