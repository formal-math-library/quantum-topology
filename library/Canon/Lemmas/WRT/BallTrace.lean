/-
The normalised traces of an unknot in a ball of `S¹ × S²`.
-/
import Canon.WRT.LinkTrace
import Canon.Lemmas.WRT.GreatCircleTrace
import Canon.Lemmas.Kirby.BallUnknot

/-!
# The normalised traces of an unknot in a ball of `S¹ × S²`

The manifold `S¹ × S²` is presented by the great circle of the 3-sphere with framing `0`, and a
round circle far from the great circle becomes a knot in a ball of `S¹ × S²`
(`Kirby.exists_surgery_circle_prod_sphere_farTube`).  The presentation is a trivial link of two
components with framings `0`, whose diagram has no crossings, so that the brackets are products:
the Kirby colour on the surgery circle contributes the same factor to the numerator and to the
denominator of the trace, and the banded knot has the traces of the unknot in the 3-sphere.

## Main result

* `WRT.exists_isColouredLinkTrace_circle_prod_sphere_ball`: in every oriented 3-manifold
  diffeomorphic to `S¹ × S²` there is a banded knot in a ball whose trace with the colour `n` is
  `⟨e_{n-1}⟩`, at every level `p = 2r ≥ 4` and every root of the `2p`-th cyclotomic polynomial at
  which the value of the Kirby colour on the unknot with framing `0` is invertible.
-/

open scoped Manifold ContDiff

namespace WRT

open Metric Polynomial

/-- **An unknot in a ball of `S¹ × S²` has the traces of the unknot.**  Let `(M, o)` be an
oriented 3-manifold with a diffeomorphism `φ` onto `S¹ × S²`.  There are a knot `K` of `M` with a
tube `TK`, which `φ` carries into the open ball `(S¹ ∖ {1}) × (S² ∖ {v})`, such that at every level
`r ≥ 2` and for every root `A` of the `4r`-th cyclotomic polynomial in a commutative ring at which
the value of the Kirby colour on the unknot with framing `0` is invertible, the number
`⟨e_{n-1}⟩` is a value of the trace of the banded knot with the colour `n`.  The presentation is
the trivial link of two components with framings `0`: surgery on the great circle gives
`S¹ × S²`, and the other circle becomes the knot. -/
theorem exists_isColouredLinkTrace_circle_prod_sphere_ball.{u} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
      (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ p, (φ (TK 0 p)).1 ≠ 1 ∧ (φ (TK 0 p)).2 ≠ v) ∧
        ∀ (F : Type u) [CommRing F] (A : Fˣ) (r : ℕ), 2 ≤ r →
          (cyclotomic (4 * r) F).IsRoot (A : F) →
          IsUnit (colouredStabilizer A (Finset.range (r - 1)) 0) → ∀ n : ℕ,
            IsColouredLinkTrace A r o TK (fun _ => n)
              ((Chebyshev.S F ((n : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ))) := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1) :=
    ⟨Kirby.farPair, fun _ => 0⟩
  let T : Knot.Tube L.toLink := Kirby.farPairTube
  obtain ⟨g, K, TK, v, hsurg, hTK, hball⟩ := Kirby.exists_surgery_circle_prod_sphere_farTube
    (T.sublink (Fin.castAddEmb 1)) (fun p => rfl) o φ
  obtain ⟨lab, hlab⟩ := ((Diagram.PD.isDiagramOfSphere_unlink_of_loops_eq
    (LinkPoly.HomflyExample.loops 2) (LinkPoly.HomflyExample.loopsO 2) rfl (n := 1 + 1)
      rfl).of_isotopic
      Kirby.isotopic_unlink_two_farPair).exists_labelling
  refine ⟨K, TK, v, hball, fun F _ A r hr hA hΩ n => ?_⟩
  have key : ∀ c : Fin 1 → ℕ, traceBracket A r (LinkPoly.HomflyExample.loops 2)
      (LinkPoly.HomflyExample.loopsO 2) (n := 1) (k := 1) lab L.framing c =
        colouredStabilizer A (Finset.range (r - 1)) 0 *
          (Chebyshev.S F ((c 0 : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) := by
    intro c
    rw [traceBracket_of_numCrossings_eq_zero A r _ _ 1 1 lab L.framing c rfl,
      Fintype.prod_bijective lab hlab.1 _ (fun x : Fin (1 + 1) =>
        Fin.addCases (motive := fun _ => F)
          (fun _ => colouredStabilizer A (Finset.range (r - 1)) (L.framing x))
          (fun j => ((twistFactor A (c j - 1) ^ L.framing x : Fˣ) : F) *
            (Chebyshev.S F ((c j : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ))) x)
        (fun s => rfl), Fin.prod_univ_add, Fin.prod_univ_one, Fin.prod_univ_one,
      Fin.addCases_left, Fin.addCases_right]
    show colouredStabilizer A (Finset.range (r - 1)) 0 *
      (((twistFactor A (c 0 - 1) ^ (0 : ℤ) : Fˣ) : F) * _) = _
    rw [zpow_zero, Units.val_one, one_mul]
  have key1 : traceBracket A r (LinkPoly.HomflyExample.loops 2)
      (LinkPoly.HomflyExample.loopsO 2) (n := 1) (k := 1) lab L.framing (fun _ => 1) =
        colouredStabilizer A (Finset.range (r - 1)) 0 := by
    rw [key]
    simp
  refine ⟨hr, hA, 1, L, T, g, LinkPoly.HomflyExample.loops 2, LinkPoly.HomflyExample.loopsO 2, lab,
    Fin.forall_fin_two.2 ⟨Kirby.sphereLinkingNumber_corePair_farPairTube_zero,
      Kirby.sphereLinkingNumber_corePair_farPairTube_one⟩, hsurg, ?_, hlab, ?_, ?_⟩
  · intro j s w _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hTK (s, w)
  · rw [key1]
    exact hΩ
  · rw [key1, key, mul_comm]

end WRT
