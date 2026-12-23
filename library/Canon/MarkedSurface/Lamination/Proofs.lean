/-
Thurston's bangles, bands and bracelets are bases of the skein algebra of a marked surface: proof.
-/
import Canon.MarkedSurface.Lamination.Statements
import Canon.Lemmas.MarkedSurface.Basis.Assembly
import Canon.Lemmas.MarkedSurface.Basis.Bangle
import Canon.Lemmas.MarkedSurface.DiskTangle.Main
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.MarkedSurface.Moves.Invariance
import Canon.Lemmas.MarkedSurface.Parallel.Main
import Canon.Lemmas.MarkedSurface.StateSum.Exists
import Canon.Lemmas.MarkedSurface.StateSum.SimpleReduction

/-!
# The three bases of the skein algebra of a marked surface: proof

The irreducible diagrams span the skein algebra because reductions terminate
(`MarkedSurface.span_mk_isIrreducible`), and each of them is the bangle of an integer lamination
(`MarkedSurface.IsIrreducible.exists_isIntegerLamination_bangle_eq`).  The bangles are linearly
independent because the relations, read as reductions, give every diagram exactly one value in
the free module on the classes of irreducible diagrams (`MarkedSurface.exists_isStateSum`), and
this value is multiplicative on transverse unions (`MarkedSurface.IsStateSum.exists_linearMap`).
The bands and the bracelets differ from the bangles by a unitriangular change
(`MarkedSurface.unitriangular_transfer`).
-/

open scoped Manifold ContDiff

namespace MarkedSurface

/-- Let `(S, M)` be a marked surface, with `S` compact and oriented, no connected component of
which is a sphere with exactly one marked point.  Each of the three families labelled by the
integer laminations, the bangles, the bands and the bracelets, is linearly independent over `ℤ`
and spans the skein algebra, and two integer laminations label the same element exactly when
they are isotopic; proved.

Route: the source proves the statement for the bangles by its Proposition 3.8 (the irreducible
diagrams form a basis of the skein algebra: they span because reductions terminate, and they are
independent by the diamond lemma, two reductions of one diagram having a common reduct) and adds
that the bands and the bracelets are triangular with respect to the bangles.  The same three
steps are taken here.

(1) Span.  The classes of the irreducible diagrams span (`span_mk_isIrreducible`; the
termination of reductions, Lemma 3.7 of the source, is `IsCurveDiagram.induction_reduction`),
and an irreducible diagram is the bangle of an integer lamination
(`IsIrreducible.exists_isIntegerLamination_bangle_eq`: it is a union of simple curves, each of
them irreducible, `IsIrreducible.of_subset`, and the class of the union is the product of the
classes of the curves).

(2) Independence.  The diamond lemma takes the form of a state sum (`exists_isStateSum`): a
function on diagrams with values in the free module on the ambient isotopy classes of
irreducible diagrams which satisfies the relations and is the class on irreducible diagrams.
Its value is read off along reductions (`IsStateValue`); two rules that apply to one diagram
commute, so that the value is unique (`IsStateValue.unique`); the one clash, a loop that bounds
both a disc without marked points and a disc with exactly one, happens only on a sphere
component with exactly one marked point (`IsLoopRemoval.false_of_empty_of_singleton`), which is
where the hypothesis on spheres is used.

Departure: in the source the skein algebra is the module on diagrams modulo the relations, with
the product induced by the union of diagrams (its Proposition 3.4), and isotopies are generated
by Reidemeister moves (its Proposition 3.3).  Here a diagram is a subset of the surface with
topological charts, an isotopy is an ambient isotopy, and the skein algebra is the commutative
ring presented by the classes of the diagrams with the relations and `⟨K ∪ L⟩ = ⟨K⟩ ⟨L⟩` for
transverse diagrams.  The state sum is therefore shown to respect products
(`IsStateSum.exists_linearMap`): the product of `K` and `L` has the value of `K ∪ L'` for a
diagram `L'` ambient isotopic to `L` and in general position with `K`
(`exists_ambientIsotopic_inGeneralPosition`).  This value does not depend on `L'`:
`IsStateSum.union_eq_of_forall_simple` reduces the claim to simple diagrams, and
`IsStateSum.union_eq_of_simple` breaks the isotopy into moves of one arc across a disc and moves
of the arcs at a marked point.  Where the source moves the second diagram off the disc of a
reduction by an ambient isotopy, and computes (P) directly, the disc may here be crossed by the
other diagram, and the relations (U), (P), (M) are proved in that generality
(`IsStateSum.union_loop`, `IsStateSum.union_puncture`, `IsStateSum.union_monogon`, from
`IsStateSum.loop_of_crosses`, `IsStateSum.puncture_of_crosses`,
`IsStateSum.monogon_of_crosses`).  All of this rests on the invariance of a state sum when an
arc of the diagram is swept across a lens that the rest of the diagram crosses
(`IsStateSum.sweep`): the crossings inside the lens are resolved, innermost loops are removed,
outermost arcs are pushed out by the second Reidemeister move
(`IsDiskTangle.exists_bigon_move`, from (C) and (U)), and the remaining strands are slid
(`IsSweep.ambientIsotopic`); the rays at a marked corner are passed one at a time
(`IsStateSum.star`, where one resolution has a monogon).  The third Reidemeister move is not
used, the crossings inside a lens being resolved first.  The bangle of a lamination is the class
of its diagram of parallel copies (`exists_parallelDiagram`; the orientation gives the collars
of the curves), whose value is a basis vector, and laminations that are not isotopic have
different basis vectors (`IsStateSum.bangle_basis`).

(3) Triangularity.  The band and the bracelet of `μ` are the bangle of `μ` plus a combination of
bangles of laminations of smaller total weight, the Chebyshev polynomials being monic
(`band_sub_bangle_mem_span`, `bracelet_sub_bangle_mem_span`), and such a change of family keeps
the three properties (`unitriangular_transfer`). -/
theorem bangles_bands_bracelets_basis_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∀ F ∈ ({bangle M, band M, bracelet M} : Set ((Set S →₀ ℕ) → SkeinAlgebra M)),
      LinearIndepOn ℤ id (F '' {μ | IsIntegerLamination M μ}) ∧
        Submodule.span ℤ (F '' {μ | IsIntegerLamination M μ}) = ⊤ ∧
        ∀ μ ν : Set S →₀ ℕ, IsIntegerLamination M μ → IsIntegerLamination M ν →
          (F μ = F ν ↔ LaminationIsotopic M μ ν) := by
  obtain ⟨N, hN⟩ := exists_isStateSum hSM hS
  obtain ⟨D, hD, hDiso⟩ := exists_parallelDiagram o hSM
  have hM : M.Finite := hSM.finite
  refine hN.bangles_bands_bracelets_basis hM.isClosed
    (fun K L hK hL => ?_) (fun K L L' hK hL hLL' hKL hKL' hu hu' => ?_)
    (fun K L L' hK _ hL' hKL hu h => hN.union_loop hSM hK hL' hKL hu h)
    (fun K L L' p hK _ hL' hKL hu h => hN.union_puncture hSM hK hL' hKL hu h)
    (fun K L hK _ hKL hu h => hN.union_monogon hSM hK hKL hu h)
    (fun K hK => hK.exists_isIntegerLamination_bangle_eq hSM) hD hDiso
  · obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hM hK hL
    exact ⟨L', hLL', hKL'.1, hKL'.2⟩
  · exact hN.union_eq_of_forall_simple hM
      (fun K L L' hK hL hLL' hKL hKL' => hN.union_eq_of_simple hM hK hL hLL' hKL hKL')
      hK hL hLL' ⟨hKL, hu⟩ ⟨hKL', hu'⟩

end MarkedSurface
