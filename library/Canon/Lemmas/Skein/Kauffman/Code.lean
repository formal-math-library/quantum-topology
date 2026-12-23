/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Kauffman
import Canon.Lemmas.Skein.FramedCurve
import Canon.Diagram.Presents
import Canon.Lemmas.Skein.Kauffman.Code.Basic

/-!
# Codes of framed links of Euclidean 3-space

A framed link of `ℝ³` is a union of bands; the cores of the bands form a link, and a code of the
framed link is a code of a diagram of this link of cores.  It does not record the framing, which
need not be that of the plane of the diagram.  The Kauffman polynomial of a framed link is read off
such a code and the framing.

## Main definitions

* `Skein.KauffmanSphere.coreLink`: the link of the cores of a family of bands of `ℝ³`.
* `Skein.KauffmanSphere.IsCode`: a code is a diagram of the cores of a framed link of `ℝ³`.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The link of the cores `θ ↦ b i (θ / 2π, 0)` of a family of bands of `ℝ³`. -/
def coreLink {n : ℕ} (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b) :
    Knot.Link 𝓘(ℝ, E3) E3 n :=
  (Knot.FramedLink.ofBands b hb).toLink

/-- The code `P` is a diagram of the cores of the framed link `L` of `ℝ³`: with some direction of
its components, it is a diagram of the link of the cores of some family of bands sweeping out `L`.
Nothing is asked of the framing: links that differ by twists of their bands have the same codes. -/
def IsCode (L : FramedLink 𝓘(ℝ, E3) E3) (P : PD) : Prop :=
  ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b) (o : P.Orientation),
    (L : Set E3) = bandSet b ∧ P.IsDiagramOf o (coreLink b hb)

end KauffmanSphere

end Skein
