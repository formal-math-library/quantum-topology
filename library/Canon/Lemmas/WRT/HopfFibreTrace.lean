/-
The trace of the circle fibre of the product of a circle and a sphere, at every level.
-/
import Canon.WRT.LinkTrace
import Canon.Lemmas.LinkPoly.HopfCable
import Canon.Lemmas.Kirby.HopfSurgery
import Canon.Lemmas.Kirby.HopfDiagram
import Canon.Lemmas.WRT.WittenValue
import Canon.Lemmas.WRT.ChebyshevSum
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# The circle fibre of `S¹ × S²`

The product `S¹ × S²` is obtained from the 3-sphere by surgery with framing `0` on one component
of the Hopf link, and the other component becomes a circle fibre `S¹ × {x}`.  On this surgery
presentation the normalised trace of the fibre, with its product band and the usual colour, is
computed at every level: the Kirby colour on the surgery component kills the strand that passes
through it, so the trace is `0`.

## Main results

* `WRT.traceBracket_hopf_two`, `WRT.traceBracket_hopf_one`: the two brackets of the presentation
  at every level.
* `WRT.eval_twistedColor_zero_eq_zero`: the Kirby colour vanishes at `-A ^ 4 - A ^ (-4)`.
* `WRT.exists_isLinkTrace_circle_prod_sphere_fibre`: the circle fibre of `S¹ × S²` has the trace
  `0` at every level `p = 2r ≥ 6`.
-/

open scoped Manifold ContDiff
open Metric Polynomial

namespace WRT

open LinkPoly.HomflyExample

section

variable {R : Type*} [CommRing R]

/-- The standard code of the Hopf link as a presentation with one surgery component, the one
through the dart `0` of the first crossing, and one banded component with the usual colour `2`,
at every level: the bracket is the value of the Kirby colour, with the twists of the framing `a`
of the surgery component, at `-A ^ 4 - A ^ (-4)`, times `μ ^ b δ`, where `b` is the framing of
the banded component, `δ = -A ^ 2 - A ^ (-2)` and `μ = -A ^ 3`. -/
theorem traceBracket_hopf_two (A : Rˣ) (r : ℕ) (lab : hopf.Component → Fin (1 + 1))
    (f : Fin (1 + 1) → ℤ) (h0 : lab (hopf.componentOf (hopfCrossing 0, 0)) = 0)
    (h1 : lab (hopf.componentOf (hopfCrossing 0, 1)) = 1) :
    traceBracket A r hopf Kirby.flatHopfOrientation lab f (fun _ => 2) =
      (twistedColor A (Finset.range (r - 1)) (f 0)).eval
          (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) *
        (((twistFactor A 1 ^ f 1 : Rˣ) : R) * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) := by
  have hc0 : ∀ F G : Fin 1 → R[X],
      Fin.addCases (motive := fun _ : Fin (1 + 1) => R[X]) F G 0 = F 0 :=
    fun F G => Fin.addCases_left (0 : Fin 1)
  have hc1 : ∀ F G : Fin 1 → R[X],
      Fin.addCases (motive := fun _ : Fin (1 + 1) => R[X]) F G 1 = G 0 :=
    fun F G => Fin.addCases_right (0 : Fin 1)
  have hb2 : ∀ k : ℤ, bandColor A 2 k = C ((twistFactor A 1 ^ k : Rˣ) : R) * X := by
    intro k
    unfold bandColor
    norm_num
  unfold traceBracket
  rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one]
  · rw [h0, h1, hc0, hc1, Kirby.linking_flatHopfOrientation,
      Kirby.linking_flatHopfOrientation, if_pos rfl, if_pos rfl, sub_zero, sub_zero, hb2,
      eval_mul, eval_C, eval_X]
  · rw [h1, hc1, Kirby.linking_flatHopfOrientation, if_pos rfl, sub_zero, hb2,
      C_mul_X_eq_monomial]
    exact support_monomial_subset 1 _

/-- The same presentation with the trivial colour `1` on the banded component, which removes it:
the bracket is the value of the Kirby colour on the unknot with the framing of the surgery
component. -/
theorem traceBracket_hopf_one (A : Rˣ) (r : ℕ) (lab : hopf.Component → Fin (1 + 1))
    (f : Fin (1 + 1) → ℤ) (h0 : lab (hopf.componentOf (hopfCrossing 0, 0)) = 0)
    (h1 : lab (hopf.componentOf (hopfCrossing 0, 1)) = 1) :
    traceBracket A r hopf Kirby.flatHopfOrientation lab f (fun _ => 1) =
      colouredStabilizer A (Finset.range (r - 1)) (f 0) := by
  have hc0 : ∀ F G : Fin 1 → R[X],
      Fin.addCases (motive := fun _ : Fin (1 + 1) => R[X]) F G 0 = F 0 :=
    fun F G => Fin.addCases_left (0 : Fin 1)
  have hc1 : ∀ F G : Fin 1 → R[X],
      Fin.addCases (motive := fun _ : Fin (1 + 1) => R[X]) F G 1 = G 0 :=
    fun F G => Fin.addCases_right (0 : Fin 1)
  have hb1 : ∀ k : ℤ, bandColor A 1 k = C (1 : R) := by
    intro k
    unfold bandColor
    simp [twistFactor]
  unfold traceBracket
  rw [LinkPoly.multiBracketAt_hopf_of_support_subset_zero]
  · rw [h0, h1, hc0, hc1, Kirby.linking_flatHopfOrientation,
      Kirby.linking_flatHopfOrientation, if_pos rfl, if_pos rfl, sub_zero, sub_zero, hb1,
      eval_C, mul_one, ← neg_sq_sub_inv_sq]
    rfl
  · rw [h1, hc1, Kirby.linking_flatHopfOrientation, if_pos rfl, sub_zero, hb1]
    exact support_C_subset _

end

section

variable {F : Type*} [Field F]

/-- At a primitive `4r`-th root of unity, `r ≥ 3`, the Kirby colour vanishes at
`-A ^ 4 - A ^ (-4)`: a strand with the usual colour that passes through a surgery component with
framing `0` is killed. -/
theorem eval_twistedColor_zero_eq_zero (A : Fˣ) {r : ℕ} (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : F) (4 * r)) :
    (twistedColor A (Finset.range (r - 1)) 0).eval (-(A : F) ^ 4 - ((A⁻¹ : Fˣ) : F) ^ 4) = 0 := by
  have key := sum_eval_S_mul_eval_S_eq_zero hA (Units.mul_inv A) (j := 1) le_rfl (by omega)
  unfold twistedColor
  rw [eval_finsetSum, ← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, zpow_zero, Units.val_one, mul_one, neg_sq_sub_inv_sq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The circle fibre of `S¹ × S²` has the trace `0` at every level.**  For every oriented
3-manifold `(M, o)` with a diffeomorphism `φ` onto `S¹ × S²` there is a knot `K` of `M` with a
tube `TK` which `φ` carries to a product, the point with the circle coordinate `t` and the disc
coordinate `w` going to `(e^{it}, ψ w)`, and whose trace is `0` at every level `p = 2r ≥ 6` and
every primitive `2p`-th root of unity `A` of a field.  The presentation is the Hopf link: surgery
with framing `0` on one component gives `S¹ × S²`, and the other component becomes the fibre; the
Kirby colour on the first component kills the second. -/
theorem exists_isLinkTrace_circle_prod_sphere_fibre (o : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
      (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
        ∀ (F : Type) [Field F] (A : Fˣ) (r : ℕ), 3 ≤ r → IsPrimitiveRoot (A : F) (4 * r) →
          IsLinkTrace A r o TK 0 := by
  let T : Knot.Tube Kirby.complexHopf := Kirby.hopfTube 0
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1) :=
    ⟨Kirby.complexHopf, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨g, K, TK, ψ, hsurg, hTK, hψ⟩ := Kirby.exists_surgery_circle_prod_sphere_hopfTube
    (T.sublink (Fin.castAddEmb 1)) (fun p => rfl) o φ
  have hf0 : L.framing 0 = 0 := by
    show (T.corePair 0).sphereLinkingNumber 0 1 = 0
    rw [Kirby.corePair_hopfTube, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  refine ⟨K, TK, ψ, hψ, fun F _ A r hr hA => ?_⟩
  have hnum := traceBracket_hopf_two A r (Kirby.hopfLabel : _ → Fin (1 + 1)) L.framing
    (if_pos rfl) (if_neg LinkPoly.HomflyExample.hopf_component.1.symm)
  have hden := traceBracket_hopf_one A r (Kirby.hopfLabel : _ → Fin (1 + 1)) L.framing
    (if_pos rfl) (if_neg LinkPoly.HomflyExample.hopf_component.1.symm)
  rw [hf0, eval_twistedColor_zero_eq_zero A hr hA, zero_mul] at hnum
  rw [hf0] at hden
  refine ⟨by omega, hA.isRoot_cyclotomic (by omega), 1, L, T, g, LinkPoly.HomflyExample.hopf,
    Kirby.flatHopfOrientation,
    Kirby.hopfLabel, fun i => rfl, hsurg, ?_, ⟨Kirby.hopfLabel_bijective, Kirby.flatHopf,
      Kirby.flatHopfDiagram, Kirby.flatHopfComp, Kirby.flatHopfPar,
      Kirby.isotopic_complexHopf_flatHopf, Kirby.flatHopfDiagram_isProjectionOf,
      Kirby.isMarking_hopf, Kirby.hopfLabel_componentOf⟩, ?_, ?_⟩
  · intro j s w _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hTK (s, w)
  · rw [hden]
    exact isUnit_iff_ne_zero.2 (colouredStabilizer_zero_ne_zero A (by omega) hA)
  · rw [hnum, zero_mul]

end

end WRT
