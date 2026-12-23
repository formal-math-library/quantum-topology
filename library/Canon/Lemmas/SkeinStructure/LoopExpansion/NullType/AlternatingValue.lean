import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.AlternatingInsertion
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowDegreeOne

/-!
# Alternating sums of chord series with windows

A group-like series of chords on strands has factors inserted, each in two forms with one term of
degree one and without chords at a marked strand.  When the series has excess zero over the
marked strand, the alternating sums over the forms have as diagrams on intervals an excess at
least the number of the varied factors.

## Main results

* `SkeinStructure.NullType.alternating_strandClass_mem_eulerSpan`
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Jacobi.TangleSpace GradedCompletion StrandChord LoopExpansion

variable {k : Type*} [Field k] [CharZero k] {S : Type} [Fintype S] [DecidableEq S]

/-- **Alternating sums with windows.**  A series `G` of excess zero over the strand `s`, and
group-like series `W i b` without chords at `s`, the two forms of each having one term of degree
one: the alternating sum over the forms of the factors in `U` has excess at least the number of
these factors. -/
theorem alternating_strandClass_mem_eulerSpan {m : ℕ} {s : S}
    {G : CompletedChordAlgebra k S}
    (hG : ∀ d, component _ d (strandSeries k S G) ∈ eulerSpan k _ {s} 0)
    {W : Fin m → Bool → CompletedChordAlgebra k S}
    (hW0 : ∀ i b, component (ChordAlgebra.degreePart k S) 0 (W i b) = 1)
    (hW : ∀ i b, CompletedChordAlgebra.IsComulSquare k (W i b))
    (hW1 : ∀ i, component (ChordAlgebra.degreePart k S) 1 (W i true) =
      component (ChordAlgebra.degreePart k S) 1 (W i false))
    {A : Fin m → Set S} (hs : ∀ i, s ∉ A i)
    (hWA : ∀ i b, CompletedChordAlgebra.SupportedOn k (A i) (W i b))
    (U : Finset (Fin m)) (d : ℕ) :
    ∑ J ∈ U.powerset, (-1 : k) ^ J.card • strandClassHom k S
        (component (ChordAlgebra.degreePart k S) d
          (G * (List.ofFn fun i => W i (decide (i ∈ J))).prod)) ∈
      eulerSpan k _ {s} U.card := by
  let : Fact (∀ t : S, (fun _ : S => SiteKind.interval) t = SiteKind.interval ∨
      (fun _ : S => SiteKind.interval) t = SiteKind.asterisk) := ⟨fun _ => Or.inl rfl⟩
  convert alternating_insertion_mem_eulerSpan hG (fun i b => strandSeries k S (W i b))
    (fun i b => component_strandSeries_mem_eulerSpan_of_supportedOn (hWA i b) (hs i))
    (fun i => component_strandSeries_sub_mem_eulerSpan_one (hW0 i true) (hW0 i false) (hW i true)
      (hW i false) (hW1 i) (hWA i true) (hWA i false) (hs i)) U d using 2 with J _
  rw [← component_strandSeries, map_mul, map_list_prod, List.map_ofFn]
  rfl

end SkeinStructure.NullType

end
