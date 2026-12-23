import Canon.Lemmas.StrandChord.Chords
import Canon.Published5.StrandReversal

/-!
# Rules for the reversal of all the strands

The reversal `Published5.reverseStrands` of all the strands of chord diagrams on the class of a
diagram, and on products, whose factors it exchanges.

## Main results

* `Published5.reverseStrands_of`: the value on the class of a diagram.
* `Published5.reverseStrands_eq_glue`: the reversal as a gluing of every strand to itself.
* `Published5.reverseStrands_of_chord`: a chord between two strands is fixed.
* `Published5.reverseStrands_mul`, `Published5.reverseStrands_prod`: products are reversed.
-/

namespace Published5

open StrandChord

variable (R : Type*) [CommRing R] {X : Type*} [DecidableEq X]

/-- The reversal of all the strands on the class of a diagram. -/
theorem reverseStrands_of (D : Diagram X) :
    reverseStrands R X (ChordAlgebra.of R X D) =
      ChordAlgebra.of R X (reverseStrands.diagram D) :=
  ChordAlgebra.liftLinear_of R _ _ D

/-- The reversal of all the strands glues every strand to itself upside down. -/
theorem reverseStrands_eq_glue (x : ChordAlgebra R X) :
    reverseStrands R X x = ChordAlgebra.glue R (fun s : X => (s, 0)) (fun _ => true) x := by
  have hp : Function.Injective fun s : X => (s, 0) := fun _ _ e => (Prod.mk.inj e).1
  refine LinearMap.congr_fun (f := (reverseStrands R X).toLinearMap)
    (LinearMap.ext_on (ChordAlgebra.span_range_of R) ?_) x
  rintro _ ⟨D, rfl⟩
  rw [LinearEquiv.coe_coe, reverseStrands_of, ChordAlgebra.glue_of R hp,
    reverseStrands.of_diagram_eq_glue]

/-- The reversal of all the strands exchanges the factors of a product. -/
theorem reverseStrands_mul (x y : ChordAlgebra R X) :
    reverseStrands R X (x * y) = reverseStrands R X y * reverseStrands R X x := by
  have hp : Function.Injective fun s : X => (s, 0) := fun _ _ e => (Prod.mk.inj e).1
  rw [reverseStrands_eq_glue, reverseStrands_eq_glue, reverseStrands_eq_glue]
  exact ChordAlgebra.glue_mul_of_last_turned hp (S := Set.univ)
    (fun b _ => ⟨rfl, fun a hne hab => absurd hab hne⟩) x (ChordAlgebra.mem_supportedOn_univ y)

/-- The reversal of all the strands reverses the product of a list. -/
theorem reverseStrands_prod (l : List (ChordAlgebra R X)) :
    reverseStrands R X l.prod = (l.map (reverseStrands R X)).reverse.prod := by
  induction l with
  | nil =>
    rw [reverseStrands_eq_glue]
    exact ChordAlgebra.glue_one (fun _ _ e => (Prod.mk.inj e).1) _
  | cons x l ih => simp [reverseStrands_mul, ih]

/-- A single chord between two strands is fixed by the reversal of all the strands. -/
theorem reverseStrands_of_chord {i j : X} (h : i ≠ j) :
    reverseStrands R X (ChordAlgebra.of R X (Diagram.chord i j)) =
      ChordAlgebra.of R X (Diagram.chord i j) := by
  rw [reverseStrands_of, reverseStrands.diagram, Diagram.chords_chord h, Finset.image_singleton,
    Sym2.map_mk, Diagram.count_chord h, Diagram.count_chord h, if_pos (Or.inl rfl),
    if_pos (Or.inr rfl), Diagram.chord_eq_ofRaw h]
  rfl

end Published5
