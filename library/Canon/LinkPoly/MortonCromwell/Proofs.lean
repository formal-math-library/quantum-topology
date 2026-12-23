/-
Proof of the theorem of Morton and Cromwell on 3-parallels.
-/
import Canon.Lemmas.Homfly.PolynomialSymmetry
import Canon.Lemmas.Knot.ConwayKnotMutant
import Canon.Lemmas.Knot.ParallelExistence
import Canon.Lemmas.LinkPoly.MortonCromwell.ClosedWords
import Canon.Lemmas.LinkPoly.MortonCromwell.Knots
import Canon.Lemmas.LinkPoly.MortonCromwell.ParallelDiagram
import Canon.Lemmas.LinkPoly.MortonCromwell.Separation
import Canon.LinkPoly.MortonCromwell.Statements

/-!
# The 3-parallels of the Conway and Kinoshita–Terasaka knots

* `LinkPoly.homfly_threeParallel_ne_proved`: their HOMFLY-PT polynomials differ.

Route: the mirror images of the two knots are closures of 4-strand braids, so zero-framed
3-parallels of these are closures of the cabled 12-strand words.  The value of the HOMFLY-PT
polynomial at `s = 2`, `v = s⁻⁴` modulo `101` is a state sum of the `sl(4)` R-matrix, computed
colour by colour, and differs for the two words
(`LinkPoly.MortonCromwell.threeCable_polynomial_ne`).
Reversal keeps the polynomial and mirroring is an endomorphism of the ring, which gives both
clauses.
-/

open scoped Manifold

namespace LinkPoly

open MortonCromwell Braid

/-- If the closure of a word is a diagram of the mirror image of a knot or of the reverse of this
image, then, with some directions, it is a diagram of the mirror image. -/
private theorem exists_isDiagramOfSphere_mirror {w : List (Fin (4 - 1) × Bool)}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : ∃ K', (K' = K.sphereMirror ∨ K' = K.sphereMirror.reverse) ∧
      (closureDiagram w).IsDiagramOfSphere (closureOrientation w) K') :
    ∃ o : (closureDiagram w).Orientation,
      (closureDiagram w).IsDiagramOfSphere o K.sphereMirror := by
  obtain ⟨K', rfl | rfl, hd⟩ := h
  · exact ⟨_, hd⟩
  · obtain ⟨o', ho'⟩ := (closureOrientation w).exists_reverse
    have h2 := hd.reverse ho'
    rw [Knot.Link.reverse_reverse] at h2
    exact ⟨o', h2⟩

/-- The closure of a cabled word is a diagram of a link with the polynomial of a parallel of the
mirrored knot. -/
private theorem exists_cable_polynomial_eq {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) {o : (closureDiagram w).Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : (closureDiagram w).IsDiagramOfSphere o K.sphereMirror)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3) :
    (Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 K L →
      ∃ X : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
        Homfly.polynomial X = Homfly.polynomial L.sphereMirror ∧
        (closureDiagram (threeCable w)).IsDiagramOfSphere (closureOrientation (threeCable w)) X) ∧
    (Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 K.sphereMirror L →
      ∃ X : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
        Homfly.polynomial X = Homfly.polynomial L ∧
        (closureDiagram (threeCable w)).IsDiagramOfSphere (closureOrientation (threeCable w))
          X) := by
  constructor
  · intro hL
    rcases isDiagramOfSphere_threeCable_sphereMirror_of_isParallelLink hw h hL with hX | hX
    · exact ⟨_, rfl, hX⟩
    · exact ⟨_, Homfly.polynomial_sphereMirror_eq (Homfly.polynomial_reverse L), hX⟩
  · intro hL
    rcases isDiagramOfSphere_threeCable_of_isParallelLink hw h hL with hX | hX
    · exact ⟨_, rfl, hX⟩
    · exact ⟨_, Homfly.polynomial_reverse L, hX⟩

/-- **The theorem of Morton and Cromwell.**  The zero-framed 3-parallels of the Conway knot and
of the Kinoshita–Terasaka knot, and those of their mirror images, exist and have different
HOMFLY-PT polynomials.

Route: `Knot.exists_isParallelLink` for existence, by the copies in a zero-framed tube;
`exists_closureDiagram_of_isConwayKnot` and
`exists_closureDiagram_of_isKinoshitaTerasakaKnot` for the 4-braids of the mirrored knots, the
cabled words for their 3-parallels, and `LinkPoly.MortonCromwell.threeCable_polynomial_ne` for the
computed values of the polynomial; `Homfly.polynomial_reverse` and
`Homfly.polynomial_sphereMirror_eq` give the reversed and mirrored clauses.  The knots exist by
`LinkPoly.MortonCromwell.exists_conwayKnot_kinoshitaTerasakaKnot` and are mutants by
`Knot.IsConwayKnot.isMutant_or_isMutant_reverse`.  Departure: the page only cites Morton and
Cromwell, whose computation of the whole polynomials is replaced by their values at one point modulo
a prime. -/
theorem homfly_threeParallel_ne_proved :
    (∃ C KT : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsConwayKnot C ∧ Knot.IsKinoshitaTerasakaKnot KT) ∧
      ∀ C KT : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Knot.IsConwayKnot C → Knot.IsKinoshitaTerasakaKnot KT →
          (C.IsMutant KT ∨ C.IsMutant KT.reverse) ∧
          ((∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 C L) ∧
            (∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 KT L) ∧
            (∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 C.sphereMirror L) ∧
            ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 KT.sphereMirror L) ∧
          ∀ L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
            (Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 C L →
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 KT L' →
                Homfly.polynomial L ≠ Homfly.polynomial L') ∧
            (Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 C.sphereMirror L →
              Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 KT.sphereMirror L' →
                Homfly.polynomial L ≠ Homfly.polynomial L') := by
  refine ⟨exists_conwayKnot_kinoshitaTerasakaKnot, fun C KT hC hKT =>
    ⟨hC.isMutant_or_isMutant_reverse hKT, ⟨Knot.exists_isParallelLink _ C 3 0,
      Knot.exists_isParallelLink _ KT 3 0, Knot.exists_isParallelLink _ C.sphereMirror 3 0,
      Knot.exists_isParallelLink _ KT.sphereMirror 3 0⟩, fun L L' => ?_⟩⟩
  obtain ⟨o, ho⟩ := exists_isDiagramOfSphere_mirror (exists_closureDiagram_of_isConwayKnot hC)
  obtain ⟨o', ho'⟩ :=
    exists_isDiagramOfSphere_mirror (exists_closureDiagram_of_isKinoshitaTerasakaKnot hKT)
  have hX := exists_cable_polynomial_eq (.inl rfl) ho L
  have hX' := exists_cable_polynomial_eq (.inr rfl) ho' L'
  constructor <;> intro hL hL' heq
  · obtain ⟨X, eX, dX⟩ := hX.1 hL
    obtain ⟨X', eX', dX'⟩ := hX'.1 hL'
    exact threeCable_polynomial_ne dX dX'
      (eX.trans ((Homfly.polynomial_sphereMirror_eq heq).trans eX'.symm))
  · obtain ⟨X, eX, dX⟩ := hX.2 hL
    obtain ⟨X', eX', dX'⟩ := hX'.2 hL'
    exact threeCable_polynomial_ne dX dX' (eX.trans (heq.trans eX'.symm))

end LinkPoly
