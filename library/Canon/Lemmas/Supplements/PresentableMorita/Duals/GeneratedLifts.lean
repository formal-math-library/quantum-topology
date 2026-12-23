import Canon.InfinityCat.Colimit
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Fibrations over a symmetric monoidal infinity-category whose objects are generated

Let the objects of a symmetric monoidal infinity-category `q` be sent to those of an
infinity-category `V`, over which a coCartesian fibration `w` is given: small categories with a
point, say, and their objects.  In good cases the fibre over a family is the product of the fibres
over its members, every object over a tensor product comes from one over the family of the factors,
and every object over a colimit comes from one over a member of the diagram.

## Main definitions

* `Supplements.HasGeneratedLifts`: these conditions.
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace Supplements

variable {X V W : SSet.{u}}

/-- The fibres of `w` over the values of `f` are products over families, and their objects are
generated under tensor products and colimits. -/
structure HasGeneratedLifts (q : X ⟶ NFin.{u}) (f : X ⟶ V) (w : W ⟶ V) : Prop where
  isCoCartesianFibration : IsCoCartesianFibration w
  /-- The fibre over a family is the product of the fibres over its members. -/
  isEquivalence_pi {n : ℕ} {x : X _⦋0⦌} (hx : q.app _ x = NFin.pt n) {y : Fin n → X _⦋0⦌}
    (e : ∀ i, Edge x (y i)) :
    (∀ i, IsCoCartesianEdge q (e i).edge) → (∀ i, q.app _ (e i).edge = (NFin.rho n i).edge) →
    ∀ T : ∀ i, (fibre w (f.app _ x) : SSet.{u}) ⟶ fibre w (f.app _ (y i)),
      (∀ i, IsAssociatedFunctor w ((e i).map f) (T i)) → IsEquivalence (Limits.Pi.lift T)
  /-- The objects over a tensor product come from the family of its factors. -/
  exists_of_isCoCartesianEdge {e : X _⦋1⦌} (he : IsCoCartesianEdge q e) {y : W _⦋0⦌}
    (hy : w.app _ y = f.app _ (X.δ 0 e)) :
    ∃ ε : W _⦋1⦌, IsCoCartesianEdge w ε ∧ w.app _ ε = f.app _ e ∧ W.δ 0 ε = y
  /-- The objects over a colimit come from the members of the diagram. -/
  exists_of_isColimitCocone {K : SSet.{u}} (k₀ : K _⦋0⦌)
    {h : K ⊗ Δ[1] ⟶ (fibre q (NFin.pt 1) : SSet.{u})} {x : (fibre q (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    (hx : IsColimitCocone h x) {y : W _⦋0⦌} (hy : w.app _ y = f.app _ x.1) :
    ∃ (k : K _⦋0⦌) (ε : W _⦋1⦌), IsCoCartesianEdge w ε ∧
      w.app _ ε = f.app _ ((SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)).1) ∧ W.δ 0 ε = y

end Supplements

end
