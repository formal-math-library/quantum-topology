import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Places
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchWindow
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# The model of a block

The ten arcs of a block lie in a box under the height `45/2` and leave it upwards as five fingers,
each of four parallel vertical strands. A finger ends in a cone, and round an arc runs a tube whose
cross sections are spanned by the left normal of its shadow and the direction of the eye. A block
picture carries a space onto the three-sphere less the five cones and the tubes cut at their tops.

## Main definitions

* `Canon.CraneYetter.fingerPoint`: the coordinates at the end of a finger;
* `Canon.CraneYetter.ribbonTube`: the tube along a curve;
* `Canon.CraneYetter.BlockArcs`: arcs in the box that leave along the fingers;
* `Canon.CraneYetter.BlockPicture`: a picture in the complement of cones and cut tubes.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point with the coordinates of an arch at the end of the `k`-th finger of a block: the unit
disc has radius `3/40`, and a unit along the finger is `1/16` upwards. -/
def fingerPoint (k : Fin 5) (x : ℂ × ℝ) : E :=
  !₂[16 * (k : ℕ) + 3 / 40 * x.1.re, 24 + x.2 / 16, 3 / 40 * x.1.im]

/-- The radius of the tube of a strand. -/
def tubeRadius : ℝ := 1 / 250

/-- The mirror image across the plane of a leg of the coordinates at the end of a finger. -/
def fingerMirror (x : ℂ × ℝ) : ℂ × ℝ := (-(starRingEnd ℂ) x.1, x.2)

/-- The place in the cross section of an upright strand of a point of its tube: the real direction
is to the left of a strand that rises and to the right of one that descends. -/
def strandShift (up : Bool) (e : ℂ) : ℝ × ℝ :=
  ((if up then -1 else 1) * (tubeRadius * e.re), tubeRadius * e.im)

/-- The unit normal to the left of the shadow of a velocity. -/
def shadowNormal (w : E) : E :=
  (√(w 0 ^ 2 + w 1 ^ 2))⁻¹ • !₂[-w 1, w 0, 0]

/-- The tube along a curve whose shadow is regular: the real direction of a cross section is to the
left of the shadow, the imaginary one towards the eye. -/
def ribbonTube (γ : ℝ → E) (p : ℝ × ℂ) : E :=
  γ p.1 + (tubeRadius * p.2.re) • shadowNormal (deriv γ p.1) +
    (tubeRadius * p.2.im) • !₂[0, 0, 1]

/-- Ten arcs in the box of a block, continued by vertical lines along the fingers. The parameter
`0` is at the first end and `1` at the last. -/
structure BlockArcs where
  /-- The arcs. -/
  arc : Fin 10 → ℝ → E
  /-- The finger and the strand of an end, the first at `false`. -/
  endAt : Fin 10 → Bool → Fin 5 × Fin 4
  bijective_endAt : Function.Bijective fun p : Fin 10 × Bool => endAt p.1 p.2
  contDiff_arc : ∀ j, ContDiff ℝ ∞ (arc j)
  shadow_regular : ∀ j s, deriv (arc j) s 0 ≠ 0 ∨ deriv (arc j) s 1 ≠ 0
  arc_before : ∀ j s, s ≤ (0 : ℝ) → arc j s =
    !₂[16 * ((endAt j false).1 : ℕ) + (strandPlace (endAt j false).2).1, 45 / 2 - s,
      (strandPlace (endAt j false).2).2]
  arc_after : ∀ j s, (1 : ℝ) ≤ s → arc j s =
    !₂[16 * ((endAt j true).1 : ℕ) + (strandPlace (endAt j true).2).1, 45 / 2 + (s - 1),
      (strandPlace (endAt j true).2).2]
  arc_mem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
    arc j s 0 ∈ Icc (-5) 69 ∧ arc j s 1 ∈ Icc (-19) (45 / 2) ∧ arc j s 2 ∈ Icc (-19) 19
  ribbonTube_inj : ∀ j j' p p', ‖p.2‖ ≤ 3 / 2 → ‖p'.2‖ ≤ 3 / 2 →
    ribbonTube (arc j) p = ribbonTube (arc j') p' → j = j' ∧ p = p'
  deriv_bijective_ribbonTube : ∀ j p, ‖p.2‖ ≤ 3 / 2 →
    Function.Bijective (fderiv ℝ (ribbonTube (arc j)) p)

/-- The open cone at the end of a finger, in space. -/
def modelCone (k : Fin 5) : Set E :=
  fingerPoint k '' openConeModel false

/-- The boundary of the cone at the end of a finger, in space. -/
def modelConeBoundary (k : Fin 5) : Set E :=
  fingerPoint k '' coneBoundaryModel false

namespace BlockArcs

variable (B : BlockArcs)

/-- The open tubes of the arcs up to the tops of the cones. -/
def cutTubes : Set E :=
  {x | x 1 ≤ 24 - 1 / 16 ∧ ∃ j p, ‖p.2‖ < 1 ∧ ribbonTube (B.arc j) p = x}

end BlockArcs

/-- A picture of a space in the complement of the cones and cut tubes of a block: its five faces
go to the cones in given coordinates, its ten rims to the tubes in given angles. -/
structure BlockPicture (B : BlockArcs) {X : Type*} [TopologicalSpace X] (R : Set X)
    (face : Fin 5 → Set X) (faceCoord : Fin 5 → X → ℂ × ℝ) (rim : Fin 10 → Set X)
    (angle : Fin 10 → X → Circle) where
  /-- The picture. -/
  picture : X → SphereThree
  continuousOn_picture : ContinuousOn picture R
  injOn_picture : InjOn picture R
  image_picture : picture '' R = (toSphereThree '' ((⋃ k, modelCone k) ∪ B.cutTubes))ᶜ
  mem_face_iff : ∀ k, ∀ y ∈ R, y ∈ face k ↔ picture y ∈ toSphereThree '' modelConeBoundary k
  picture_face : ∀ k, ∀ y ∈ R ∩ face k,
    picture y = toSphereThree (fingerPoint k (faceCoord k y))
  mem_rim_iff : ∀ j, ∀ y ∈ R, y ∈ rim j ↔ ∃ p : ℝ × ℂ, ‖p.2‖ = 1 ∧
    ribbonTube (B.arc j) p 1 ≤ 24 - 1 / 16 ∧ picture y = toSphereThree (ribbonTube (B.arc j) p)
  picture_rim : ∀ j, ∀ y ∈ R ∩ rim j, ∃ s : ℝ,
    picture y = toSphereThree (ribbonTube (B.arc j) (s, (angle j y : ℂ)))

end Canon.CraneYetter

end
