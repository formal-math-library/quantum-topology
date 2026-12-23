/-
The normalised traces of the great circle of the 3-sphere.
-/
import Canon.WRT.LinkTrace
import Canon.Lemmas.WRT.TracePresentation
import Canon.Lemmas.WRT.Crossingless
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# The normalised traces of the great circle of the 3-sphere

The 3-sphere is presented by the empty surgery link, and the great circle with a band of
framing `f` by a circle without crossings.  This gives a value of the normalised trace of the
great circle with any colour, at every level `p = 2r ≥ 4` and at every root of the `2p`-th
cyclotomic polynomial in a commutative ring.

## Main results

* `WRT.traceBracket_of_numCrossings_eq_zero`: the bracket of a presentation without crossings is
  a product over its circles.
* `WRT.isColouredLinkTrace_greatCircle`: the number `μ_{n-1}^f ⟨e_{n-1}⟩` is a value of the trace
  of the great circle with the band of framing `f` and the colour `n`.
* `WRT.isLinkTrace_greatCircle_zero`: the number `-A ^ 2 - A ^ (-2)` is a value of the trace of
  the great circle with its band of framing `0`.
-/

open scoped Manifold ContDiff

namespace WRT

open Metric Polynomial

/-- The bracket of a framed diagram without crossings is a product over its circles: a circle of
the surgery link with framing `a` contributes the value of the Kirby colour on the unknot with
framing `a`, and a circle of the banded link with colour `n` and framing `a` contributes
`μ_{n-1}^a ⟨e_{n-1}⟩`. -/
theorem traceBracket_of_numCrossings_eq_zero {R : Type*} [CommRing R] (A : Rˣ) (r : ℕ)
    (D : Diagram.PD) (o : D.Orientation) (n k : ℕ) (lab : D.Component → Fin (n + k))
    (f : Fin (n + k) → ℤ) (c : Fin k → ℕ) (h : D.numCrossings = 0) :
    traceBracket A r D o lab f c = ∏ s, Fin.addCases (motive := fun _ => R)
      (fun _ => colouredStabilizer A (Finset.range (r - 1)) (f (lab s)))
      (fun j => ((twistFactor A (c j - 1) ^ f (lab s) : Rˣ) : R) *
        (Chebyshev.S R ((c j : ℤ) - 1)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)))
      (lab s) := by
  have hδ : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  unfold traceBracket
  rw [LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D h]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [linking_of_numCrossings_eq_zero D o h, sub_zero]
  generalize lab s = x
  induction x using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left, Fin.addCases_left]
    unfold colouredStabilizer
    rw [hδ]
  | right j =>
    rw [Fin.addCases_right, Fin.addCases_right]
    unfold bandColor
    rw [eval_mul, eval_C, hδ]

/-- The great circle of the 3-sphere with the band of framing `f`, coloured by `n`: the number
`μ_{n-1}^f ⟨e_{n-1}⟩` is a value of its trace, at every level.  The presentation has no surgery
component, and the diagram is a circle without crossings. -/
theorem isColouredLinkTrace_greatCircle {F : Type*} [CommRing F] (A : Fˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : (cyclotomic (4 * r) F).IsRoot (A : F)) (f : ℤ) (n : ℕ) :
    IsColouredLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube f)
      (fun _ => n)
      (((twistFactor A (n - 1) ^ f : Fˣ) : F) *
        (Chebyshev.S F ((n : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ))) := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + 1) :=
    ⟨Knot.SphereTube.greatCircle, fun _ => f⟩
  let T : Knot.Tube L.toLink := Knot.SphereTube.tube f
  obtain ⟨lab, hlab⟩ := (Diagram.PD.isDiagramOfSphere_greatCircle
    (LinkPoly.HomflyExample.loops 1) (LinkPoly.HomflyExample.loopsO 1) rfl rfl).exists_labelling
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (Kirby.attachingMap (T.sublink (Fin.castAddEmb 1)))
  have hsub : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
  have hcard : Fintype.card (LinkPoly.HomflyExample.loops 1).Component = 1 :=
    (Fintype.card_congr (Equiv.ofBijective lab hlab.1)).trans (Fintype.card_fin 1)
  have key : ∀ c : Fin 1 → ℕ, traceBracket A r (LinkPoly.HomflyExample.loops 1)
      (LinkPoly.HomflyExample.loopsO 1) (n := 0) (k := 1) lab L.framing c =
        ((twistFactor A (c 0 - 1) ^ f : Fˣ) : F) *
          (Chebyshev.S F ((c 0 : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) := by
    intro c
    rw [traceBracket_of_numCrossings_eq_zero A r _ _ 0 1 lab L.framing c rfl]
    have hfac : ∀ s : (LinkPoly.HomflyExample.loops 1).Component,
        Fin.addCases (motive := fun _ => F)
          (fun _ => colouredStabilizer A (Finset.range (r - 1)) (L.framing (lab s)))
          (fun j => ((twistFactor A (c j - 1) ^ L.framing (lab s) : Fˣ) : F) *
            (Chebyshev.S F ((c j : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)))
          (lab s) =
        ((twistFactor A (c 0 - 1) ^ f : Fˣ) : F) *
          (Chebyshev.S F ((c 0 : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) := by
      intro s
      have hs : lab s = Fin.natAdd 0 (0 : Fin 1) := Subsingleton.elim _ _
      rw [hs, Fin.addCases_right]
    rw [Finset.prod_congr rfl fun s _ => hfac s, Finset.prod_const, Finset.card_univ, hcard,
      pow_one]
  have key1 : traceBracket A r (LinkPoly.HomflyExample.loops 1)
      (LinkPoly.HomflyExample.loopsO 1) (n := 0) (k := 1) lab L.framing (fun _ => 1) = 1 := by
    rw [key]
    simp [twistFactor_zero]
  refine ⟨hr, hA, 0, L, T, id, LinkPoly.HomflyExample.loops 1, LinkPoly.HomflyExample.loopsO 1,
    lab, ?_,
    ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
    ?_, hlab, ?_, ?_⟩
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    exact Knot.SphereTube.sphereLinkingNumber_corePair_tube f
  · intro j s w _
    have hj : (Fin.natAdd 0 j : Fin (0 + 1)) = j := Subsingleton.elim _ _
    show Knot.SphereTube.tube f (Fin.natAdd 0 j) (s, w) = Knot.SphereTube.tube f j (s, w)
    rw [hj]
  · rw [key1]
    exact isUnit_one
  · rw [key1, key, mul_one]

/-- The great circle of the 3-sphere with its band of framing `0` and the usual colour has the
trace `-A ^ 2 - A ^ (-2)`, at every level. -/
theorem isLinkTrace_greatCircle_zero {F : Type*} [CommRing F] (A : Fˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : (cyclotomic (4 * r) F).IsRoot (A : F)) :
    IsLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
      (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) := by
  have h := isColouredLinkTrace_greatCircle A hr hA 0 2
  have h2 : (Chebyshev.S F (((2 : ℕ) : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) =
      -((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ) := by
    norm_num
  rw [h2, zpow_zero, Units.val_one, one_mul] at h
  exact h

end WRT
