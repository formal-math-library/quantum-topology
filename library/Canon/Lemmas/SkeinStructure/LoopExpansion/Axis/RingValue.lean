import Canon.Lemmas.SkeinStructure.LoopExpansion.RingCircle

/-!
# The value at a ring

The value on circles of a product at a ring, between series without ends at the ring, is the
product beside the colour of the ring of these series with the series at the colour, symmetrized
at the colour and joined to circles.

## Main statements

* `SkeinStructure.LoopExpansion.edgesValue_ring`: term by term.
* `SkeinStructure.LoopExpansion.edgesValue_pull_ring`: for series cabled from the other pieces.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace StrandChord GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {ι T : Type} [Fintype ι] [DecidableEq ι]
  [Fintype T] [DecidableEq T] {m : ℕ} {u : ι → Bool} {comp : ι → Fin (m + 1)}
  {o : Fin (m + 1) → List ι} {e : T → ι} {p : ι → Option T} {x : Fin (m + 1)}

/-- **The value at a ring**, by the degrees of the three factors. -/
theorem edgesValue_ring (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (h : IsRingPieces e p (o x)) {A B Y : CompletedChordAlgebra k ι}
    (hA : CompletedChordAlgebra.SupportedOn k {s | comp s ≠ x} A)
    (hB : CompletedChordAlgebra.SupportedOn k {s | comp s ≠ x} B)
    (K : ℕ → TangleSpace k (besideColour T))
    (hY : ∀ d, TangleSpace.join k _ _ (ringPieces e (o x)) h.isJoining
        (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
          (fun _ => by decide) (strandClassHom k ι (component (ChordAlgebra.degreePart k ι) d Y))) -
      colourToStrand (K d) ∈ rotationDefects k (fun _ : Option T => SiteKind.interval) none)
    (d : ℕ) :
    edgesValue u comp o d (A * Y * B) =
      joinColours k (IsColouredJoining.of_isJoining (isJoining_circlePieces hc h))
        (colourToStrand (reverseOffRing e u
          (∑ q ∈ Finset.antidiagonal d, ∑ r ∈ Finset.antidiagonal q.1,
            besideColourHom k T (TangleSpace.restrictSites k (fun _ : T => SiteKind.interval) _
                h.partialInv.injective (fun _ => rfl)
                (strandClassHom k ι (component (ChordAlgebra.degreePart k ι) r.1 A))) * K r.2 *
              besideColourHom k T (TangleSpace.restrictSites k (fun _ : T => SiteKind.interval) _
                h.partialInv.injective (fun _ => rfl)
                (strandClassHom k ι (component (ChordAlgebra.degreePart k ι) q.2 B)))))) := by
  have hoff : {s | comp s ≠ x} = {s | s ∉ o x} :=
    Set.ext fun s => not_congr (mem_ring_iff hc ho s).symm
  rw [hoff] at hA hB
  rw [edgesValue, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    CompletedChordAlgebra.component_glue]
  simp only [component_mul, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
    circleClass_closures_glue_ring hc ho h (hA r.1) (hB q.2) (hY r.2)

/-- The value at a ring between series cabled from the other pieces is the product beside the
colour. -/
theorem edgesValue_pull_ring (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (h : IsRingPieces e p (o x)) (A B : CompletedChordAlgebra k T) {Y : CompletedChordAlgebra k ι}
    (K : GradedCompletion (degreePart k (besideColour T)))
    (hY : ∀ d, TangleSpace.join k _ _ (ringPieces e (o x)) h.isJoining
        (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
          (fun _ => by decide) (strandClassHom k ι (component (ChordAlgebra.degreePart k ι) d Y))) -
      colourToStrand (component (degreePart k (besideColour T)) d K) ∈
        rotationDefects k (fun _ : Option T => SiteKind.interval) none)
    (d : ℕ) :
    edgesValue u comp o d
        (CompletedChordAlgebra.pull k p A * Y * CompletedChordAlgebra.pull k p B) =
      joinColours k (IsColouredJoining.of_isJoining (isJoining_circlePieces hc h))
        (colourToStrand (reverseOffRing e u (component (degreePart k (besideColour T)) d
          (besideColourSeries A * K * besideColourSeries B)))) := by
  have hsub : {s | p s ≠ none} ⊆ {s | comp s ≠ x} := fun s hs e' =>
    hs ((h.mem_iff s).1 ((mem_ring_iff hc ho s).2 e'))
  rw [edgesValue_ring hc ho h ((CompletedChordAlgebra.supportedOn_pull p A).mono hsub)
    ((CompletedChordAlgebra.supportedOn_pull p B).mono hsub) _ hY d]
  refine congrArg (fun f => joinColours k _ (colourToStrand (reverseOffRing e u f))) ?_
  simp only [component_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull,
    restrictSites_strandClassHom_pull h, restrictSites_strandClassHom_pull h,
    component_besideColourSeries, component_besideColourSeries]

end SkeinStructure.LoopExpansion

end
