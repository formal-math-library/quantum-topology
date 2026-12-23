import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.HomSpaceNerve
import Mathlib.Data.Countable.Small

/-!
# Mapping spaces of the nerve of a preorder are small

For two elements `a`, `b` of a preorder the mapping space `Map(a, b)` of the nerve is a point when
`a ≤ b` and has no simplex otherwise.  In both cases it receives a weak equivalence, in fact an
isomorphism, from a simplicial set whose sets of simplices are small in every universe
(`SSet.exists_small_isWeakEquivalence_homSpace_nerve`): the nerve of a preorder is locally small.
-/

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

/-- In the nerve of a preorder every mapping space receives a weak equivalence from a simplicial
set with small sets of simplices: from the point when the mapping space is inhabited, and from
itself when it is empty. -/
theorem exists_small_isWeakEquivalence_homSpace_nerve {P : Type u} [Preorder P]
    (a b : (nerve P) _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (f : Y ⟶ homSpace (nerve P) a b),
      IsWeakEquivalence f := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  by_cases h : a ≤ b
  · exact ⟨Δ[0], fun _ => Countable.toSmall _,
      (IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ (isTerminalHomSpaceNerveOfLE h)).hom,
      isWeakEquivalence_of_isIso _⟩
  · have h0 : IsEmpty ((homSpace (nerve P) (nerveEquiv.symm a) (nerveEquiv.symm b)) _⦋0⦌) :=
      ⟨fun x => h (le_of_hom_homSpace_nerve (yonedaEquiv.symm x))⟩
    exact ⟨_, fun n => have := isEmpty_obj_of_isEmpty_vertices h0 n; Countable.toSmall _, 𝟙 _,
      isWeakEquivalence_of_isIso _⟩

end SSet
