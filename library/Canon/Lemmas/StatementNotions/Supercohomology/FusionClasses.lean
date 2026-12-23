/-
The groups of supercohomology classes of finite supergroups are the classes of fermionic strongly
fusion 2-categories.
-/
import Canon.Lemmas.StatementNotions.Supercohomology.FermionicFusion

/-!
# The groups of supercohomology classes and fermionic strongly fusion 2-categories

## Main definitions

* `StatementNotions.AreFermionicFusionClasses F`: the elements of the groups `F (B(G, ε))` are the
  fermionic strongly fusion 2-categories.

## Main results

* `StatementNotions.areFermionicFusionClasses`: so are the supercohomology classes of degree four.
-/

open CategoryTheory Bicategory MonoidalCategory Opposite HigherFusion FurtherNotions
open FurtherProofs.EmergentFermions

namespace StatementNotions

/-- The groups `F (B(G, ε))`, for finite supergroups `(G, ε)` with `ε ≠ 1`, **are the classes of
fermionic strongly fusion 2-categories** if every element of them has such a 2-category, so that
* all of them arise, up to monoidal equivalence;
* two elements have equivalent 2-categories exactly when an isomorphism of the supergroups carries
  one element to the other;
* a homomorphism of supergroups gives a functor from the 2-category of the restricted element;
* the point particles of the Drinfeld centre are the representations of `(G, ε)`. -/
def AreFermionicFusionClasses (F : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{0}) : Prop :=
  ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → F.obj (op (classifyingSuperspace S)) →
      FermionicFusionTwoCategory,
    (∀ C : FermionicFusionTwoCategory, ∃ S hS ω,
      AreMonoidallyEquivalent ℂ C.monoidal (Φ S hS ω).monoidal) ∧
    (∀ S hS ω T hT ω', AreMonoidallyEquivalent ℂ (Φ S hS ω).monoidal (Φ T hT ω').monoidal ↔
      ∃ e : FiniteSupergroup.Iso S T, (F.map (classifyingMap e.toHom).op).hom ω' = ω) ∧
    (∀ S hS T hT (p : FiniteSupergroup.Hom S T) ω, ∃ L : MonoidalHomomorphism
      (Φ S hS ((F.map (classifyingMap p).op).hom ω)).monoidal (Φ T hT ω).monoidal,
      L.toPseudofunctor.IsLinear ℂ) ∧
    ∀ S hS ω (A : TopologicalOrder), IsLinearDrinfeldCentre A.braiding ℂ (Φ S hS ω).monoidal →
      HasPointParticles ℂ A.monoidal S

/-- **The supercohomology classes of degree four are the classes of fermionic strongly fusion
2-categories.** -/
theorem areFermionicFusionClasses : AreFermionicFusionClasses supercohomologyFour :=
  classifiesFermionicFusion

end StatementNotions
