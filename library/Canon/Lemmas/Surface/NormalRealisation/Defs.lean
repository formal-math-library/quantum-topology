/-
The vocabulary of the realisation of corner numbers by a normal curve system.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Chord patterns and arc systems

A normal curve system of an ideal triangulation with given corner numbers is constructed in
three steps, which meet in the two notions of this file.

* A *chord pattern* is a finite family of straight chords in the triangles of the faces, each
  joining two different sides, pairwise disjoint in every triangle, whose ends are mated in pairs
  across the edges: mated ends lie on the two sides of an edge and are glued to each other.  It
  is combinatorial data.
* An *arc system* is a family of smooth regular curves `α p : ℝ → S` of the surface, each of which
  runs through a face between the parameters `0` and `1`, from a side to a different side, and
  continues beyond its two ends as the mated arcs run from their mated ends.  The arcs are
  pairwise disjoint up to the identification of mated ends.

A chord pattern is rounded at the edges to an arc system, and the arcs of an arc system are
joined at their mated ends to the closed curves of a normal curve system.

## Main definitions

* `Surface.IdealTriangulation.IsChordPattern lam face a b σ τ mate`: a chord pattern.
* `Surface.IdealTriangulation.IsArcSystem lam α face y a b mate ρ`: an arc system.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {P : Type*}

/-- The side of a face on which an end of a chord lies: the chord `p` lies in the face `face p`
and runs from the side `a p`, its end `(p, false)`, to the side `b p`, its end `(p, true)`. -/
def chordSide (face : P → F) (a b : P → Fin 3) (q : P × Bool) : F × Fin 3 :=
  (face q.1, if q.2 then b q.1 else a q.1)

/-- The parameter on its side of an end of a chord: `σ p` for the end `(p, false)` and `τ p` for
the end `(p, true)`. -/
def chordParam (σ τ : P → ℝ) (q : P × Bool) : ℝ :=
  if q.2 then τ q.1 else σ q.1

/-- The chords `p : P` form a *chord pattern* of the ideal triangulation `lam`.  The chord `p` is
the segment in the triangle of the face `face p` from the point of the side `a p` with the
parameter `σ p` to the point of the side `b p` with the parameter `τ p`.  The two sides are
different, the chords in one triangle are pairwise disjoint, and the ends of the chords are mated
in pairs: mated ends lie on two different sides of faces which are the same edge, at parameters
`t` and `1 - t`, so that they are the same point of the surface; and two ends on the same side
have different parameters. -/
structure IsChordPattern (lam : IdealTriangulation S F E) (face : P → F) (a b : P → Fin 3)
    (σ τ : P → ℝ) (mate : P × Bool → P × Bool) : Prop where
  /-- A chord joins two different sides. -/
  side_ne : ∀ p, a p ≠ b p
  /-- The ends are points of the open sides. -/
  chordParam_mem : ∀ q, chordParam σ τ q ∈ Ioo (0 : ℝ) 1
  /-- Two chords in one triangle are disjoint. -/
  disjoint : ∀ p p', p ≠ p' → face p = face p' →
    Disjoint (segment ℝ (sideAt (a p) (σ p)) (sideAt (b p) (τ p)))
      (segment ℝ (sideAt (a p') (σ p')) (sideAt (b p') (τ p')))
  /-- Mating is an involution. -/
  mate_mate : ∀ q, mate (mate q) = q
  /-- Mated ends lie on different sides of faces. -/
  chordSide_mate_ne : ∀ q, chordSide face a b (mate q) ≠ chordSide face a b q
  /-- The sides of mated ends are the same edge. -/
  side_mate : ∀ q, lam.side (chordSide face a b (mate q)).1 (chordSide face a b (mate q)).2 =
    lam.side (chordSide face a b q).1 (chordSide face a b q).2
  /-- Mated ends are glued to each other. -/
  chordParam_mate : ∀ q, chordParam σ τ (mate q) = 1 - chordParam σ τ q
  /-- Two ends on the same side have different parameters. -/
  eq_of_chordParam_eq : ∀ q q', chordSide face a b q = chordSide face a b q' →
    chordParam σ τ q = chordParam σ τ q' → q = q'

/-- An arc read from one of its ends, inwards: from its first end `(p, false)` as it is, from its
second end `(p, true)` backwards. -/
def arcEnd (α : P → ℝ → S) (q : P × Bool) (x : ℝ) : S :=
  α q.1 (if q.2 then 1 - x else x)

/-- The curves `α p : ℝ → S` form an *arc system* of the ideal triangulation `lam`, with the
margin `ρ`.  They are smooth regular curves which cross the edges transversally.  Between the
parameters `0` and `1` the arc `α p` is the image under the characteristic map of the face
`face p` of the path `y p` of the triangle, which starts on the side `a p`, ends on the side
`b p`, a different side, and runs in the open triangle in between.  The ends of the arcs are
mated in pairs, and an arc continues beyond an end as the mated arc, read from the mated end:
the two arcs read from two mated ends are, within the margin, reverse to each other.  Two points
of the arcs with parameters in `[0, 1]` coincide only at mated ends. -/
structure IsArcSystem (lam : IdealTriangulation S F E) (α : P → ℝ → S) (face : P → F)
    (y : P → ℝ → Fin 3 → ℝ) (a b : P → Fin 3) (mate : P × Bool → P × Bool) (ρ : ℝ) : Prop where
  /-- The margin is positive. -/
  rho_pos : 0 < ρ
  /-- The margin is shorter than the arcs. -/
  rho_lt : ρ < 1
  /-- The arcs are smooth. -/
  contMDiff : ∀ p, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α p)
  /-- The velocity of an arc vanishes nowhere. -/
  mfderiv_ne_zero : ∀ p s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α p) s ≠ 0
  /-- The arcs cross the edges transversally. -/
  isEdgeTransverse : ∀ p, lam.IsEdgeTransverse (α p)
  /-- The lifts are continuous. -/
  continuousOn : ∀ p, ContinuousOn (y p) (Icc 0 1)
  /-- Between `0` and `1` an arc is the image of its lift. -/
  lift : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1,
    ∃ h : y p s ∈ idealTriangle, lam.faceMap (face p) ⟨y p s, h⟩ = α p s
  /-- Between its ends a lift runs in the open triangle. -/
  pos : ∀ p, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y p s i
  /-- A lift starts on the side `a p`. -/
  start : ∀ p, y p 0 (a p + 2) = 0
  /-- A lift ends on the side `b p`. -/
  finish : ∀ p, y p 1 (b p + 2) = 0
  /-- An arc joins two different sides. -/
  side_ne : ∀ p, a p ≠ b p
  /-- No end is its own mate. -/
  mate_ne : ∀ q, mate q ≠ q
  /-- Mating is an involution. -/
  mate_mate : ∀ q, mate (mate q) = q
  /-- Read from two mated ends, the arcs are reverse to each other within the margin. -/
  join : ∀ q x, |x| < ρ → arcEnd α (mate q) x = arcEnd α q (-x)
  /-- Two points of the arcs coincide only at mated ends. -/
  inj : ∀ p p', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, α p x = α p' x' →
    (p = p' ∧ x = x') ∨ ∃ β β', mate (p, β) = (p', β') ∧ x = (if β then 1 else 0) ∧
      x' = (if β' then 1 else 0)

end IdealTriangulation

end Surface
