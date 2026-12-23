/-
The braid group action by twists, given their relations.
-/
import Canon.Lemmas.Zigzag.Faithful.Faithfulness
import Canon.Lemmas.Zigzag.Faithful.WordAction

/-!
# The action of the braid group by twists

Once the twists commute when far apart and satisfy the braid relation, equivalences with these
functors give a faithful action of the braid group by words.

## Main results

* `ZigzagAlgebra.wordFunctor_faithful_of_relations`: concatenation, well-definedness, faithfulness.
-/

universe u

open CategoryTheory

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

/-- Equivalences with the twists as functors act faithfully through words, provided the twists
satisfy the braid relations up to isomorphism. -/
theorem wordFunctor_faithful_of_relations (hm : 1 ≤ m)
    (hcomm : ∀ i j : Fin m, (i : ℕ) + 2 ≤ j →
      Nonempty (twist (k := k) i ⋙ twist j ≅ twist j ⋙ twist i))
    (hbraid : ∀ i j : Fin m, (i : ℕ) + 1 = j →
      Nonempty (twist (k := k) i ⋙ twist j ⋙ twist i ≅ twist j ⋙ twist i ⋙ twist j))
    (E : Fin m → (BoundedDerived k m ≌ BoundedDerived k m))
    (hE : ∀ i, Nonempty ((E i).functor ≅ twist i)) :
    (∀ w w', Nonempty (wordFunctor E (w ++ w') ≅ wordFunctor E w' ⋙ wordFunctor E w)) ∧
    (∀ w w', Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) =
        Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w') →
      Nonempty (wordFunctor E w ≅ wordFunctor E w')) ∧
    (∀ w, Nonempty (wordFunctor E w ≅ 𝟭 (BoundedDerived k m)) →
      Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) = 1) := by
  have h2 := nonempty_wordFunctor_iso_of_relations E
    (fun i j hij => by
      obtain ⟨a⟩ := hE i
      obtain ⟨b⟩ := hE j
      exact (hcomm i j hij).map fun α => NatIso.hcomp a b ≪≫ α ≪≫ (NatIso.hcomp b a).symm)
    (fun i j hij => by
      obtain ⟨a⟩ := hE i
      obtain ⟨b⟩ := hE j
      exact (hbraid i j hij).map fun α =>
        NatIso.hcomp a (NatIso.hcomp b a) ≪≫ α ≪≫ (NatIso.hcomp b (NatIso.hcomp a b)).symm)
  exact ⟨nonempty_wordFunctor_append E, h2,
    fun w hw => mk_eq_one_of_wordFunctor_iso hm hE h2 w hw⟩

end ZigzagAlgebra
