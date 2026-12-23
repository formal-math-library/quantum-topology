/-
The standard code of the Hopf link as a presentation of `S¹ × S²` with a circle fibre.
-/
import Canon.WRT.Pair
import Canon.WRT.LinkTrace
import Canon.Lemmas.Kirby.HopfSurgery
import Canon.Lemmas.Kirby.HopfDiagram
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Skein.TubeBand
import Canon.Lemmas.Kirby.TubeTrace

/-!
# The Hopf link as a presentation of `S¹ × S²` with a circle fibre

Surgery with framing `0` on one component of the Hopf link gives `S¹ × S²`, and the other
component becomes a circle fibre.

* `WRT.exists_isPairDiagram_circle_prod_sphere_fibre`: the standard code of the Hopf link, with
  the component through the dart `0` of the first crossing as a surgery component carrying the
  integer `0`, presents an oriented 3-manifold diffeomorphic to `S¹ × S²` together with the band
  of a product tube around a circle fibre, in the sense of `WRT.IsPairDiagram`.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

/-- Let `(M, o)` be an oriented 3-manifold with a diffeomorphism `φ` onto `S¹ × S²`.  There are a
knot in `M` with a tube `TK` which `φ` carries to a product, the point with the circle coordinate
`t` and the disc coordinate `w` going to `(e^{it}, ψ w)`, and integers `f` on the two components
of the standard code of the Hopf link, with `0` on the component through the dart `0` of the
first crossing, such that the code presents `M` with the band of the tube: surgery on the first
component gives `M`, and the other component becomes the circle fibre. -/
theorem exists_isPairDiagram_circle_prod_sphere_fibre (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
      (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (f : LinkPoly.HomflyExample.hopf.Component → ℤ),
      (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
        f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0 ∧
        IsPairDiagram LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
          (fun a => decide
            (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) M o
          (TK.band (Function.Embedding.refl (Fin 1))) := by
  let T : Knot.Tube Kirby.complexHopf := Kirby.hopfTube 0
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1) :=
    ⟨Kirby.complexHopf, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  have key := Kirby.exists_surgery_circle_prod_sphere_hopfTube
    (T.sublink (Fin.castAddEmb 1)) (fun p => rfl) o φ
  obtain ⟨g, K, TK, ψ, hsurg, hTK, hψ⟩ := key
  have hf0 : L.framing 0 = 0 := by
    show (T.corePair 0).sphereLinkingNumber 0 1 = 0
    rw [Kirby.corePair_hopfTube, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  refine ⟨K, TK, ψ, fun a => L.framing (Kirby.hopfLabel a), hψ, ?_, 1, 1, L, T, Kirby.hopfLabel,
    g, fun i => rfl,
    ⟨Kirby.hopfLabel_bijective, Kirby.flatHopf, Kirby.flatHopfDiagram, Kirby.flatHopfComp,
      Kirby.flatHopfPar, Kirby.isotopic_complexHopf_flatHopf,
      Kirby.flatHopfDiagram_isProjectionOf, Kirby.isMarking_hopf, Kirby.hopfLabel_componentOf,
      fun s => rfl⟩, fun a => ?_, hsurg, ?_⟩
  · show L.framing (Kirby.hopfLabel _) = 0
    rw [Kirby.hopfLabel, if_pos rfl]
    exact hf0
  · rw [decide_eq_true_iff]
    constructor
    · intro h
      exact ⟨0, by rw [Kirby.hopfLabel, if_pos h]; rfl⟩
    · rintro ⟨i, hi⟩
      by_contra hne
      rw [Kirby.hopfLabel, if_neg hne] at hi
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact absurd hi (by decide)
  · ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨T 1 (s, (t : ℂ)), ⟨0, s, t, ht, rfl⟩, hTK (s, (t : ℂ))⟩
    · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨0, s, t, ht, (hTK (s, (t : ℂ))).symm⟩

end WRT
