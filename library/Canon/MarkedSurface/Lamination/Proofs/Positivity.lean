/-
Thurston's theorem that the bracelets are a positive natural basis: proof.
-/
import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Bridge.Proofs.MarkedSkein.PositiveNatural
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel
import Canon.MarkedSurface.Lamination.Statements

/-!
# The bracelets are a positive natural basis: proof

For two given integer laminations the curves are put in mutual general position, the surface
gets a smooth structure in which these finitely many curves are smooth
(`Canon.MarkedSurface.exists_smoothModel`), and the positivity of the products in the skein
algebra of the parametrised diagrams is carried over by the homomorphism that sends a diagram
to the class of its image.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

/-- Let `(S, M)` be a marked surface, with `S` compact and oriented, no connected component of
which is a sphere with exactly one marked point.  The skein algebra is free over `ℤ`, the
bracelets of the integer laminations are a positive basis of it, the mapping class group acts on
it by automorphisms that map bracelets to bracelets, and so does every homeomorphism that
preserves the marked points; proved.

Route: the source deduces the theorem from its Proposition 4.10 (the bracelets are a basis),
from the product of diagrams by union (Propositions 3.3 and 3.4, Lemma 2.9) and from Theorem 2
(a diagram is a combination of bracelets with coefficients of one sign), which rests on Lemma
5.2 (a crossing whose two resolutions are again positive), on Proposition 4.4 (the bracelets of a
loop are its Chebyshev polynomials) and on the theorem of Hass and Scott (Theorem 2.10).

(1) Basis: `bangles_bands_bracelets_basis_proved`, which gives freeness as well.

(2) Positivity: `Canon.MarkedSurface.bracelet_mul_bracelet_mem_closure_of_model`.  The curves of
the two laminations are put in general position (`exists_transverse_families`), so that the
product is one diagram.  Proposition 3.4, the product by union, is a defining relation of the
skein algebra here (`SkeinAlgebra.mk_union_of_transverse`).  Departure: a diagram here is
topological, whereas the resolution of crossings is done on smooth diagrams.  A smooth structure
is chosen in which all the curves in question are smooth diagrams
(`Canon.MarkedSurface.exists_smoothModel`), isotopic smooth diagrams are ambient isotopic
(`Canon.MarkedSurface.CurveDiagram.IsIsotopic.ambientIsotopic`), so the smooth skein algebra maps
to ours (`Canon.MarkedSurface.exists_classicalHom`), bracelets to sums of bracelets
(`Canon.MarkedSurface.map_bracelet_mem_closure`); the two algebras are not shown to be isomorphic.

On smooth diagrams positivity is `Canon.MarkedSurface.bracelets_positive_natural_proved`.

* Theorem 2 is `Canon.MarkedSurface.CurveDiagram.mk_mem_closure_of_hasNoNullSegment`: a diagram
  without null chains is a sum of bracelets.  Departure: this is all that products of bracelets
  need; other diagrams, whose expansions may have a sign, are not treated.
* Lemma 2.9 is replaced by
  `Canon.MarkedSurface.IntegerLamination.bracelet_mul_bracelet_mem_closure`: the product of two
  bracelets is the class of one diagram without null chains.
* Theorem 2.10 is replaced by `Canon.MarkedSurface.CurveDiagram.exists_deforms_minimal`: the
  diagram is deformed to one with fewest crossings, and for the Reidemeister moves of Proposition
  3.3 stands `Canon.MarkedSurface.CurveDiagram.Deforms.signedClass_eq`.  Departure: null chains and
  crossings are recognised in the fundamental group, not by Hass and Scott's theorem.
* Lemma 5.2 is replaced by `Canon.MarkedSurface.CurveDiagram.exists_crossing_good` and
  `Canon.MarkedSurface.CurveDiagram.exists_good_resolution`.  A diagram with no such crossing has as
  loops powers of disjoint simple loops
  (`Canon.MarkedSurface.CurveDiagram.HasNoNullSegment.exists_roots`).
* Proposition 4.4 is `Canon.MarkedSurface.CurveDiagram.HasNoNullSegment.mk_single_eq_chebyshev` for
  these powers, whose products are sums of bracelets by
  `Canon.MarkedSurface.CurveDiagram.IsCrossingless.prod_chebyshev_mem_closure`.

(3) Naturality, which the source takes as evident: `exists_algEquiv_image_bracelet` for one
homeomorphism, `exists_mod_action_bracelet` for the mapping class group. -/
theorem bracelets_positive_and_natural_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    Module.Free ℤ (SkeinAlgebra M) ∧
      Algebra.IsPositiveBasis ℤ
        (fun b : ↥(bracelet M '' {μ | IsIntegerLamination M μ}) => (b : SkeinAlgebra M)) ∧
      (∃ ρ : Surface.Mod o M →* (SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M),
        (∀ (f : Surface.diffeoGroup o M) (K : Set S), IsCurveDiagram M K →
          ρ (QuotientGroup.mk f) (SkeinAlgebra.mk M K) =
            SkeinAlgebra.mk M ((f : S ≃ₜ S) '' K)) ∧
        ∀ φ : Surface.Mod o M, ∀ b ∈ bracelet M '' {μ | IsIntegerLamination M μ},
          ρ φ b ∈ bracelet M '' {μ | IsIntegerLamination M μ}) ∧
      ∀ f : S ≃ₜ S, f '' M = M → ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
        (∀ K : Set S, IsCurveDiagram M K →
          φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
        ∀ b ∈ bracelet M '' {μ | IsIntegerLamination M μ},
          φ b ∈ bracelet M '' {μ | IsIntegerLamination M μ} :=
  Canon.MarkedSurface.bracelets_positive_and_natural_of_model o hSM hS
    (fun C hC hT hK => Canon.MarkedSurface.exists_smoothModel o hSM C hC hT hK)
    fun _ _ _ h => h.ambientIsotopic

end MarkedSurface
