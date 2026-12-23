/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bracket.Triple
import Canon.Lemmas.Skein.Bracket.Value
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Lemmas.Skein.ModuleLift

/-!
# The Kauffman bracket on the skein module of `ℝ³`

The Kauffman bracket of framed links of `ℝ³` (`Skein.FramedLink.bracket`) satisfies the skein
relation `⟨L₊⟩ = A ⟨L₀⟩ + A⁻¹ ⟨L∞⟩` for every skein triple, so it descends to a linear form on
the Kauffman bracket skein module of `ℝ³`.

## Main results

* `Skein.IsSkeinTriple.bracket_eq`: the skein relation for the Kauffman bracket.
* `Skein.SkeinModule.bracket`: the Kauffman bracket as a linear form on the skein module of
  `ℝ³`, with `Skein.SkeinModule.bracket_mk`.
-/

open scoped Manifold ContDiff

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

open KauffmanSphere

variable {R : Type*} [CommRing R]

/-- **The skein relation for the Kauffman bracket.**  For a skein triple `(L₊, L₀, L∞)` of framed
links of `ℝ³`, the Kauffman brackets satisfy `⟨L₊⟩ = A ⟨L₀⟩ + A⁻¹ ⟨L∞⟩`. -/
theorem IsSkeinTriple.bracket_eq (A : Rˣ) {Lp L0 Li : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    (Lp.bracket A : R) = (A : R) * L0.bracket A + ((A⁻¹ : Rˣ) : R) * Li.bracket A := by
  obtain ⟨P, c, cp, c0, ci, e0, ei⟩ := exists_isCode_of_isSkeinTriple h
  have hres : bracketAt A P = (A : R) * bracketAt A (P.resolve c false) +
      ((A⁻¹ : Rˣ) : R) * bracketAt A (P.resolve c true) :=
    P.sum_state_resolve (A : R) ((A⁻¹ : Rˣ) : R)
      (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k) c
  rw [FramedLink.bracket_eq_of_isCode A cp, FramedLink.bracket_eq_of_isCode A c0,
    FramedLink.bracket_eq_of_isCode A ci, e0, ei, hres]
  ring

namespace SkeinModule

/-- **The Kauffman bracket on the skein module of `ℝ³`.**  The linear form on the Kauffman
bracket skein module of `ℝ³` which sends the class of every framed link to its Kauffman
bracket. -/
def bracket (A : Rˣ) : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] R :=
  lift (Manifold.Orientation.euclidean 3) R A (fun L => L.bracket A)
    (fun _ _ h => h.bracket_eq A)
    (fun _ _ _ h => h.bracket_eq A)
    (fun L L' h => by
      show (L'.bracket A : R) = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
        L.bracket A)
      rw [h.bracket_eq A]
      ring)

/-- The Kauffman bracket of the class of a framed link of `ℝ³`. -/
@[simp]
theorem bracket_mk (A : Rˣ) (L : FramedLink 𝓘(ℝ, E3) E3) :
    bracket A (mk (Manifold.Orientation.euclidean 3) R A L) = L.bracket A :=
  lift_mk _ _ _ _ _ _ _ L

end SkeinModule

end Skein
