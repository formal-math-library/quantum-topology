import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.SplitSheaves
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourObjects

/-!
# Retracts of objects over tuples

An object over a tuple in a family of sheaves on spaces over the operations is a retract of another
one as soon as its sheaf at each colour is a retract of that of the other.

## Main results

* `SatakeTheory.IsRetractOfClass.of_pullback`: retracts and equivalences of stacks.
* `SatakeTheory.nonempty_retract_of_colourClass`: retracts from those at the colours.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  LanglandsTheory SatakeTheory.Tori

noncomputable section

namespace SatakeTheory

/-- Retracts of the values of a fully faithful functor are values of retracts. -/
theorem nonempty_retract_of_map {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E) [F.Full]
    [F.Faithful] {A B : C} (r : Retract (F.obj A) (F.obj B)) : Nonempty (Retract A B) :=
  ⟨⟨F.preimage r.i, F.preimage r.r, F.map_injective (by simp)⟩⟩

variable {k : Type u} [Field k] [CharZero k]

/-- Retracts may be checked after pullback along an equivalence. -/
theorem IsRetractOfClass.of_pullback {V W : Prestack k} {φ : V ⟶ W} (hφ : IsPointwiseEquivalence φ)
    {M : sheafColours W} {b : SheafClasses W}
    (h : IsRetractOfClass ((colourPullback φ).obj M) (pullbackClass φ b)) :
    IsRetractOfClass M b := by
  have := isEquivalence_colourPullback hφ
  obtain ⟨N, rfl⟩ : ∃ N : sheafColours W, toSkeleton N = b := Quotient.exists_rep b
  rw [← toSkeleton_colourPullback, isRetractOfClass_toSkeleton] at h
  exact isRetractOfClass_toSkeleton.2 (nonempty_retract_of_map (colourPullback φ) h.some)

variable {V : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
  {a : V ⟶ animatedAlgebras k} [InnerFibration (sheafFamily.proj ω a)]
  (hV : leftFibrations (lift ω a)) {Y : FactorisationOperad.{u + 1}}

/-- The sheaf at a colour of an object over a tuple, in the monoidal homotopy category. -/
def sheafAtColour (x : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌)
    (i : Fin Y.index.card) : sheafColours (colourPrestack hV Y i) :=
  (toSheafColours _).obj (hoObj ((colourSheaf hV Y i).app _ x))

/-- The class at a colour is that of the sheaf. -/
theorem toSkeleton_sheafAtColour
    (x : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌)
    (i : Fin Y.index.card) : toSkeleton (sheafAtColour hV x i) = colourClass hV x i :=
  rfl

/-- **Retracts over a tuple** from retracts at the colours. -/
theorem nonempty_retract_of_colourClass
    {x y : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ i, IsRetractOfClass (sheafAtColour hV y i) (colourClass hV x i)) :
    Nonempty (Retract (hoObj y) (hoObj x)) := by
  let F := Functor.pi' fun i => (hoFunctor.map (colourSheaf hV Y i)).toFunctor
  have : F.IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  have hs : ∀ i, (toSheafColours (colourPrestack hV Y i)).IsEquivalence := fun i =>
    Operators.isEquivalence_underlyingToColours (sheafTensor (colourPrestack hV Y i))
  let r := fun i => ((isRetractOfClass_toSkeleton.1 (h i)).elim
    (nonempty_retract_of_map (toSheafColours _))).some
  exact nonempty_retract_of_map F
    ⟨fun i => (r i).i, fun i => (r i).r, funext fun i => (r i).retract⟩

end SatakeTheory
