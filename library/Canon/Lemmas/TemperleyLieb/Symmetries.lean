/-
The dagger and the left-right reflection of the Temperley–Lieb diagram algebras, stated for
composition of combinations of diagrams.
-/
import Canon.Lemmas.TemperleyLieb.LoopSign

/-!
# The dagger and the reflection automorphism of composition of Temperley–Lieb diagrams

For the bilinear composition `TemperleyLiebB.compose δ` of combinations of diagrams on `n`
strands:

* `compose_flipLin_antiautomorphism`: reflection in a horizontal line (`flipLin`, the dagger) is
  an involution that reverses composition and fixes the identity diagram and every generator;
* `compose_mirrorLin_automorphism`: the left-right reflection (`mirrorLin`) is an involution that
  preserves composition, fixes the identity diagram and exchanges the generators with the
  indices `i` and `n - 2 - i` (numbered from `0`).

The isomorphism between the loop values `δ` and `-δ` is
`TemperleyLiebB.exists_linearEquiv_compose_neg`.
-/

namespace TemperleyLiebB

variable {k : Type*} [CommRing k] {n : ℕ}

/-- **The dagger.** Reflection in a horizontal line is an involutive anti-automorphism of the
diagram algebra on `n` strands with any loop value: it is an involution, it reverses composition,
and it fixes the identity diagram and every generator. -/
theorem compose_flipLin_antiautomorphism (δ : k) :
    (∀ x : Diagram n n →₀ k, flipLin (flipLin x) = x) ∧
      (∀ x y : Diagram n n →₀ k, flipLin (compose δ x y) = compose δ (flipLin y) (flipLin x)) ∧
      flipLin (Finsupp.single (Diagram.id n) (1 : k)) = Finsupp.single (Diagram.id n) 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < n), flipLin (Finsupp.single (Diagram.cupCap i hi) (1 : k)) =
        Finsupp.single (Diagram.cupCap i hi) 1 := by
  refine ⟨flipLin_flipLin, flipLin_compose δ, ?_, fun i hi => ?_⟩
  · rw [flipLin_single, Diagram.flip_id]
  · rw [flipLin_single, Diagram.flip_cupCap]

/-- **The reflection automorphism** `uᵢ ↦ u_{n-i}` of Ridout and Saint-Aubin. The left-right
reflection is an involutive automorphism of the diagram algebra on `n` strands with any loop
value: it is an involution, it preserves composition, it fixes the identity diagram, and it
sends the generator with index `i` to the generator with index `n - 2 - i` (indices from `0`). -/
theorem compose_mirrorLin_automorphism (δ : k) :
    (∀ x : Diagram n n →₀ k, mirrorLin rfl rfl (mirrorLin (k := k) rfl rfl x) = x) ∧
      (∀ x y : Diagram n n →₀ k, mirrorLin rfl rfl (compose δ x y) =
        compose δ (mirrorLin rfl rfl x) (mirrorLin rfl rfl y)) ∧
      mirrorLin rfl rfl (Finsupp.single (Diagram.id n) (1 : k)) =
        Finsupp.single (Diagram.id n) 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < n),
        mirrorLin rfl rfl (Finsupp.single (Diagram.cupCap i hi) (1 : k)) =
          Finsupp.single (Diagram.cupCap (n - 2 - i) (by omega)) 1 := by
  refine ⟨fun x => mirrorLin_mirrorLin rfl rfl x, fun x y => mirrorLin_compose δ rfl rfl rfl x y,
    ?_, fun i hi => mirrorLin_single_cupCap i hi 1⟩
  rw [mirrorLin_single, Diagram.mirrorCast_id]

end TemperleyLiebB
