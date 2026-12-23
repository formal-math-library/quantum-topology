import Canon.Vassiliev.Symbol
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.Vassiliev.Cube
import Canon.Lemmas.Vassiliev.PositiveFace

/-!
# The symbol of a constant invariant, and the symbol at the diagram without chords

Two elementary facts on the relation `Vassiliev.IsSymbolAt`.

* `Vassiliev.isSymbolAt_const_zero`: the symbol of a constant function is `0` at every chord
  diagram with at least one chord.
* `Vassiliev.IsSymbolAt.apply_eq_of_empty`: a function whose symbol has the value `r` at the
  chord diagram without chords is the constant function `r`.
-/

open scoped Manifold

namespace Vassiliev

open Knot ChordDiagram

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- The symbol of a constant function is `0` at every chord diagram with at least one chord: the
alternating sum of a constant over the vertices of a cube of positive dimension vanishes. -/
theorem isSymbolAt_const_zero (c : A) {D : OnCircles n} (hD : 0 < D.order) :
    IsSymbolAt (fun _ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n => c)
      D 0 := by
  refine ⟨⟨fun _ _ _ => rfl, fun k _ _ hk _ => ?_⟩, fun k K T hK _ => ?_⟩
  · have : Nonempty (Fin k) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) hk⟩⟩
    exact Cube.sum_const_eq_zero c
  have hk : 0 < k := by
    rw [← MarkedSingularLink.order_chordDiagram K, hK]
    exact hD
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Cube.sum_const_eq_zero c

/-- If the symbol of `v` has the value `r` at the chord diagram without chords, then `v` is the
constant function `r`: a link is a singular link without double points and is its own positive
resolution. -/
theorem IsSymbolAt.apply_eq_of_empty
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A} {r : A}
    {h : IsCode fun _ : Fin n => ([] : List ℕ)}
    (hs : IsSymbolAt v (OnCircles.mk (fun _ => []) h) r)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : v L = r := by
  have hD : ofEndpoints (fun j : Fin 0 => j.elim0 : Fin 0 → Bool → Fin n × ℝ) =
      OnCircles.mk (fun _ => []) h := by
    unfold ofEndpoints
    congr 1
  rw [← hD] at hs
  exact apply_eq_of_isSymbolAt_of_isEmpty v _ r hs L

end Vassiliev
