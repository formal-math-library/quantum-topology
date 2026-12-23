import Canon.Lemmas.InfinityCat.PrLExchange.AdjointableArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.ModulePoints

/-!
# The action of an object on a family of modules

Let `S₀` be a small monoidal infinity-category and let `L` be a family of modules over its
presheaves.  An object of `S₀` is given by an operation `w` without inputs.  Its action on `L` is
the insertion of `w` in the word `(S, L)`, followed by the map to `L`.

## Main definitions

* `Supplements.IsObjectInsertion`, `Supplements.IsObjectAction`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.HomotopyAction

noncomputable section

namespace Supplements

/-- Families over `Δ¹`. -/
abbrev arrowFamilies (V : SSet.{1}) : SSet.{1} := (ihom (Δ[1] : SSet.{1})).obj V

/-- The constant families. -/
abbrev constFamily (V : SSet.{1}) : V ⟶ arrowFamilies V := MonoidalClosed.curry (snd _ _)

/-- The values of a family of algebras at the words, as families. -/
abbrev wordFamily {V : SSet.{1}} (Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ V) :
    NDelta.over.{1} DeltaN.two ⟶ arrowFamilies V :=
  MonoidalClosed.curry ((β_ _ _).hom ≫ Φ)

/-- The value of a family of algebras at an arrow of words. -/
abbrev wordFamilyEdge {V : SSet.{1}} (Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ V)
    {x y : (Over (DeltaN.of.{1} DeltaN.two))ᵒᵖ} (f : x ⟶ y) : (arrowFamilies V) _⦋1⦌ :=
  (wordFamily Φ).app _ (nerve.edgeMk f).edge

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)
  (N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0})
  (Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V)

/-- The arrow `e`, from the family of the letter `L` to that of the word `(S, L)`, is the
*insertion* of `w`: it is the identity on the last letter and constant with value `w` on the other
one. -/
structure IsObjectInsertion (w : CatInftyTimes.{0} _⦋1⦌) (e : (arrowFamilies S.V) _⦋1⦌) : Prop where
  source : CatInftyTimes.proj.app _ (CatInftyTimes.{0}.δ 1 w) = NFin.pt 0
  target : CatInftyTimes.{0}.δ 0 w = (nerveMap algebraWords ≫ N₀).app _ (NDelta.corolla 1)
  exists_last : ∃ t : (arrowFamilies S.V) _⦋2⦌, (arrowFamilies S.V).δ 2 t = e ∧
    (arrowFamilies S.V).δ 0 t = wordFamilyEdge Φ (moduleWords.map (vertexHom 1 1)) ∧
      (arrowFamilies S.V).δ 1 t = (arrowFamilies S.V).σ 0 ((arrowFamilies S.V).δ 1 e)
  exists_other : ∃ t t' : (arrowFamilies S.V) _⦋2⦌, (arrowFamilies S.V).δ 2 t = e ∧
    (arrowFamilies S.V).δ 0 t = wordFamilyEdge Φ (moduleToAlgebra.app (ordinal 1)) ∧
      (arrowFamilies S.V).δ 1 t = (arrowFamilies S.V).δ 1 t' ∧
        (arrowFamilies S.V).δ 0 t' = (constFamily S.V).app _ (F.functor.app _ w)

/-- The arrow `u` is the *action* of `w`: the insertion of `w`, followed by the map of the word
`(S, L)` to `L`. -/
def IsObjectAction (w : CatInftyTimes.{0} _⦋1⦌)
    (u : (arrowFamilies (underlying S.proj : SSet.{1})) _⦋1⦌) : Prop :=
  ∃ e, IsObjectInsertion F N₀ Φ w e ∧ ∃ t : (arrowFamilies S.V) _⦋2⦌,
    (arrowFamilies S.V).δ 2 t = e ∧
      (arrowFamilies S.V).δ 0 t = wordFamilyEdge Φ (moduleWords.map (vertexHom 1 0)) ∧
      (arrowFamilies S.V).δ 1 t = ((ihom (Δ[1] : SSet.{1})).map (underlying S.proj).ι).app _ u

end Supplements

end
