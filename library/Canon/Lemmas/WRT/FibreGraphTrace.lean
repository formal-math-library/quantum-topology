/-
The circle fibre of the product of a sphere and a circle as a banded knot of the trivial element,
with its traces for the trivial and the usual colour.
-/
import Canon.Lemmas.WRT.HopfFibreTrace
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Knot.LoopGraph

/-!
# The circle fibre of `S² × S¹` and its traces

In a 3-manifold with a diffeomorphism `φ` onto `S¹ × S²`, read as `S² × S¹` by exchanging the
coordinates, a circle fibre with a product band is a banded knot of the trivial element of the
fundamental group of the sphere.  On the surgery presentation by the Hopf link its normalised
trace is `1` for the trivial colour, at every level `p = 2r ≥ 4`, and `0` for the usual colour,
at every level `p = 2r ≥ 6`.

## Main results

* `WRT.tube_isGraphOf_fibre`: a product band around a circle fibre is a banded knot of the
  trivial element, at every base point.
* `WRT.exists_isColouredLinkTrace_circle_prod_sphere_fibre`: a circle fibre with a product band
  and its traces for the colours `1` and `2`.
* `WRT.exists_tube_isGraphOf_fibre_isColouredLinkTrace`: the same as a banded knot of the trivial
  element.
* `WRT.isColouredLinkTrace_zero_of_isColouredLinkTrace`: with the colour `0` the trace is `0`.
-/

open scoped Manifold ContDiff
open Metric Polynomial

namespace WRT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Any two points of the 2-sphere are joined by a path. -/
theorem joined_sphere_two (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Joined x y := by
  have h : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one
  have := isPathConnected_iff_pathConnectedSpace.1 h
  exact PathConnectedSpace.joined x y

/-- A product band around a circle fibre, the point with the circle coordinate `t` and the disc
coordinate `w` going to `(e^{it}, ψ w)`, is a banded knot of the trivial element of the
fundamental group of the sphere at any base point `x`, for the identification with `S² × S¹`
that exchanges the two coordinates. -/
theorem tube_isGraphOf_fibre
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {K : Knot.Link (𝓡 3) M 1} (TK : Knot.Tube K)
    (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hψ : ∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TK.IsGraphOf (𝓡 2) (Prod.swap ∘ φ)
      (1 : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) :=
  ⟨⟨φ.trans (Diffeomorph.prodComm (𝓡 1) (𝓡 2) Circle
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞), rfl⟩,
    ContinuousMap.const Circle (ψ 0),
    (FundamentalGroup.representsLoop_const_iff (ψ 0)).2 ⟨joined_sphere_two x (ψ 0), rfl⟩,
    fun t => by
      rw [← TK.core 0 t, Function.comp_apply, hψ t 0, Prod.swap_prod_mk]
      rfl⟩

variable [IsManifold (𝓡 3) ∞ M]

/-- **The circle fibre of `S¹ × S²` with the trivial and the usual colour.**  For every oriented
3-manifold `(M, o)` with a diffeomorphism `φ` onto `S¹ × S²` there is a knot `K` of `M` with a
tube `TK` which `φ` carries to a product, the point with the circle coordinate `t` and the disc
coordinate `w` going to `(e^{it}, ψ w)`, and whose trace at a primitive `2p`-th root of unity `A`
of a field, `p = 2r`, is `1` for the colour `1`, if `r ≥ 2`, and `0` for the colour `2`, if
`r ≥ 3`. -/
theorem exists_isColouredLinkTrace_circle_prod_sphere_fibre (o : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
      (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
        ∀ (F : Type) [Field F] (A : Fˣ) (r : ℕ), IsPrimitiveRoot (A : F) (4 * r) →
          (2 ≤ r → IsColouredLinkTrace A r o TK (fun _ => 1) 1) ∧
            (3 ≤ r → IsColouredLinkTrace A r o TK (fun _ => 2) 0) := by
  let T : Knot.Tube Kirby.complexHopf := Kirby.hopfTube 0
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1) :=
    ⟨Kirby.complexHopf, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨g, K, TK, ψ, hsurg, hTK, hψ⟩ := Kirby.exists_surgery_circle_prod_sphere_hopfTube
    (T.sublink (Fin.castAddEmb 1)) (fun p => rfl) o φ
  have hf0 : L.framing 0 = 0 := by
    show (T.corePair 0).sphereLinkingNumber 0 1 = 0
    rw [Kirby.corePair_hopfTube, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  refine ⟨K, TK, ψ, hψ, fun F _ A r hA => ?_⟩
  have hden := traceBracket_hopf_one A r (Kirby.hopfLabel : _ → Fin (1 + 1)) L.framing
    (if_pos rfl) (if_neg LinkPoly.HomflyExample.hopf_component.1.symm)
  rw [hf0] at hden
  have hTK' : ∀ (j : Fin 1) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd 1 j) (s, w)) = TK j (s, w) := by
    intro j s w _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hTK (s, w)
  constructor
  · intro hr
    refine ⟨hr, hA.isRoot_cyclotomic (by omega), 1, L, T, g, LinkPoly.HomflyExample.hopf,
      Kirby.flatHopfOrientation,
      Kirby.hopfLabel, fun i => rfl, hsurg, hTK', ⟨Kirby.hopfLabel_bijective, Kirby.flatHopf,
        Kirby.flatHopfDiagram, Kirby.flatHopfComp, Kirby.flatHopfPar,
        Kirby.isotopic_complexHopf_flatHopf, Kirby.flatHopfDiagram_isProjectionOf,
        Kirby.isMarking_hopf, Kirby.hopfLabel_componentOf⟩, ?_, one_mul _⟩
    rw [hden]
    exact isUnit_iff_ne_zero.2 (colouredStabilizer_zero_ne_zero A hr hA)
  · intro hr
    have hnum := traceBracket_hopf_two A r (Kirby.hopfLabel : _ → Fin (1 + 1)) L.framing
      (if_pos rfl) (if_neg LinkPoly.HomflyExample.hopf_component.1.symm)
    rw [hf0, eval_twistedColor_zero_eq_zero A hr hA, zero_mul] at hnum
    refine ⟨by omega, hA.isRoot_cyclotomic (by omega), 1, L, T, g, LinkPoly.HomflyExample.hopf,
      Kirby.flatHopfOrientation,
      Kirby.hopfLabel, fun i => rfl, hsurg, hTK', ⟨Kirby.hopfLabel_bijective, Kirby.flatHopf,
        Kirby.flatHopfDiagram, Kirby.flatHopfComp, Kirby.flatHopfPar,
        Kirby.isotopic_complexHopf_flatHopf, Kirby.flatHopfDiagram_isProjectionOf,
        Kirby.isMarking_hopf, Kirby.hopfLabel_componentOf⟩, ?_, ?_⟩
    · rw [hden]
      exact isUnit_iff_ne_zero.2 (colouredStabilizer_zero_ne_zero A (by omega) hA)
    · rw [hnum, zero_mul]

/-- The circle fibre of `S¹ × S²` as a banded knot of the trivial element, with its traces: for
every oriented 3-manifold `(M, o)` with a diffeomorphism `φ` onto `S¹ × S²` there is a banded
knot of `M` which, for the identification with `S² × S¹` that exchanges the coordinates, is a
banded knot of the trivial element of the fundamental group of the sphere at every base point,
and whose trace at a primitive `2p`-th root of unity `A` of a field, `p = 2r`, is `1` for the
colour `1`, if `r ≥ 2`, and `0` for the colour `2`, if `r ≥ 3`. -/
theorem exists_tube_isGraphOf_fibre_isColouredLinkTrace (o : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K),
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TK.IsGraphOf (𝓡 2) (Prod.swap ∘ φ)
        (1 : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x)) ∧
        ∀ (F : Type) [Field F] (A : Fˣ) (r : ℕ), IsPrimitiveRoot (A : F) (4 * r) →
          (2 ≤ r → IsColouredLinkTrace A r o TK (fun _ => 1) 1) ∧
            (3 ≤ r → IsColouredLinkTrace A r o TK (fun _ => 2) 0) := by
  obtain ⟨K, TK, ψ, hψ, h⟩ := exists_isColouredLinkTrace_circle_prod_sphere_fibre o φ
  exact ⟨K, TK, tube_isGraphOf_fibre φ TK ψ hψ, h⟩

/-- A banded knot that has a trace has the trace `0` when it carries the colour `0`: the colour
`0` is the zero polynomial. -/
theorem isColouredLinkTrace_zero_of_isColouredLinkTrace {F : Type*} [CommRing F] {A : Fˣ}
    {r : ℕ} {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K}
    {c : Fin 1 → ℕ} {t : F} (h : IsColouredLinkTrace A r o TK c t) :
    IsColouredLinkTrace A r o TK (fun _ => 0) 0 := by
  obtain ⟨hr, hA, n, L, T, g, D, oD, lab, h1, h2, h3, hlab, hden, -⟩ := h
  refine ⟨hr, hA, n, L, T, g, D, oD, lab, h1, h2, h3, hlab, hden, ?_⟩
  obtain ⟨s, hs⟩ := hlab.1.2 (Fin.natAdd n 0)
  rw [zero_mul]
  symm
  unfold traceBracket
  refine LinkPoly.multiBracketAt_eq_zero_of_eq_zero A D _ s ?_
  rw [hs, Fin.addCases_right]
  unfold bandColor
  simp

end WRT
