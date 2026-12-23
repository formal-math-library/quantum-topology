/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Moves
import Canon.Lemmas.NormalSurfaces.Pattern.EndMove

/-!
# Good bands and bigons

A band runs between two arcs of one face that face each other across one uncoloured region.  It
is good when the arcs lie on one curve of the tetrahedron or in different components of the
surface.  A bigon is a gap with both ends in one region of a face, so it is short.

* `NormalSurfaces.State.IsBandBy`, `Joinable`, `IsGoodBand`: good bands.
* `NormalSurfaces.State.IsBigon`: bigons.
* `NormalSurfaces.State.Similar`: good bands of either side and moves of ends.

This file contains lemmas and auxiliary definitions only.
-/

open StateCircles

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- `R` arises from `Q` by the band between the arcs at two crossings of one face that face each
other. -/
structure IsBandBy (Q R : State g N) (φ ψ : Q.Crossing) : Prop where
  /-- The crossings lie in one tetrahedron. -/
  tetrahedron_eq : ψ.tetrahedron = φ.tetrahedron
  /-- The crossings lie in one face. -/
  face_eq : ψ.face = φ.face
  /-- The uncoloured points lie in one region of the other side. -/
  facing : Q.dualRel (φ.tetrahedron, φ.face) φ.far ψ.far
  /-- The regions of the coloured points are joined. -/
  band : IsBandAt Q R (φ.tetrahedron, φ.face) φ.near ψ.near

/-- Two crossings can be joined keeping spheres: they lie on one curve or in different
components. -/
def Joinable (φ ψ : Q.Crossing) : Prop :=
  circleSetoid Q.endPerm Q.sidePerm φ ψ ∨ ¬ Q.componentSetoid φ ψ

/-- A band between crossings that can be joined keeping spheres. -/
def IsGoodBand (Q R : State g N) : Prop :=
  ∃ φ ψ, IsBandBy Q R φ ψ ∧ Joinable φ ψ

/-- States that differ by a good band of either side or by moving ends of runs. -/
def Similar (Q R : State g N) : Prop :=
  Q.IsGoodBand R ∨ Q.dual.IsGoodBand R.dual ∨
    ∃ (P : τ → Set (Point N)) (h : Q.IsEndMove P), R = Q.fill P h.1

/-- A bigon: a gap on an edge of a face whose ends lie in one region of the face. -/
structure IsBigon (Q : State g N) (f : τ × Fin 4) (p r : Point N) : Prop where
  /-- The ends make a gap. -/
  isGap : Q.IsGap f.1 p r
  /-- The ends lie in one region. -/
  rel : Q.rel f p r

/-- A bigon is short. -/
theorem IsBigon.isShort {f : τ × Fin 4} {p r : Point N} (h : Q.IsBigon f p r) :
    Q.IsShort f.1 p r :=
  ⟨h.isGap, Q.conn_of_rel (a := f.2) h.rel⟩

/-- A bigon may be read from its other end. -/
theorem IsBigon.symm {f : τ × Fin 4} {p r : Point N} (h : Q.IsBigon f p r) : Q.IsBigon f r p :=
  ⟨h.isGap.symm, Q.rel_symm f p r h.rel⟩

/-- A gap depends only on the coloured points. -/
theorem IsGap.congr (hpts : R.pts = Q.pts) {t : τ} {p r : Point N} (h : Q.IsGap t p r) :
    R.IsGap t p r :=
  ⟨hpts ▸ h.left_mem, hpts ▸ h.right_mem, h.exists_between,
    fun q hq => hpts ▸ h.notMem_of_between q hq⟩

/-- Joining regions keeps short gaps short. -/
theorem IsShort.of_le (hpts : R.pts = Q.pts) (hle : Q ≤ R) {t : τ} {p r : Point N}
    (h : Q.IsShort t p r) : R.IsShort t p r :=
  ⟨h.1.congr hpts, h.2.mono hle⟩

/-- Joining regions keeps bigons. -/
theorem IsBigon.of_le (hpts : R.pts = Q.pts) (hle : Q ≤ R) {f : τ × Fin 4} {p r : Point N}
    (h : Q.IsBigon f p r) : R.IsBigon f p r :=
  ⟨h.isGap.congr hpts, hle.2 f p r h.rel⟩

end State

end NormalSurfaces
