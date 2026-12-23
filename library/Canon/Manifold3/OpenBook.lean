/-
Open books of oriented three-manifolds, their isotopy and their positive stabilisations.
-/
import Canon.Manifold.CompactIsotopy
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.Contact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Open books and positive stabilisation

An open book of an oriented three-manifold is a binding link and a fibration of its complement
over the circle that is the angle of the disc coordinate near the binding.  A positive
stabilisation plumbs a positive Hopf band onto a page: a band is attached at two places on the
edge of the page so that its core and an arc of the page bound a disc that the page meets in
that arc alone, the twist being that of the positive Hopf band.

## Main definitions

* `Manifold3.OpenBook o`: open books of `(M, o)`.
* `Manifold3.OpenBook.IsIsotopic B B'`: an isotopy of `M` carries `B` to `B'`.
* `Manifold3.OpenBook.IsPositiveStabilisation B B'`: `B'` is a positive stabilisation of `B`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- An *open book decomposition* of the oriented three-manifold `(M, o)`: a link, its binding,
that is not empty, and a map `proj` to the unit circle that fibres the complement of the binding
and is the angle of the disc coordinate in positively oriented tubes about the components.

See more: standard textbooks
Convention: fibration and tubes as in `Manifold3.IsSupportingOpenBook`; `proj` means nothing on the binding; the binding may be numbered and parametrised in any way along its orientation as boundary of the pages, only its image being used; on a disconnected manifold only the whole binding must be non-empty. -/
structure OpenBook (o : Manifold.Orientation (𝓡 3) M) where
  /-- The number of components of the binding. -/
  numBinding : ℕ
  /-- There is a binding. -/
  numBinding_pos : 0 < numBinding
  /-- The binding. -/
  binding : Knot.Link (𝓡 3) M numBinding
  /-- The angle, as a complex number of norm one off the binding. -/
  proj : M → ℂ
  /-- The angle fibres the complement of the binding and is standard near it. -/
  isOpenBook : IsSupportingOpenBook.IsOpenBook o binding proj

namespace OpenBook

variable {o : Manifold.Orientation (𝓡 3) M}

/-- The closed page of angle zero: the binding and the points of angle zero off it. -/
def page (B : OpenBook o) : Set M := B.binding.carrier ∪ {x | B.proj x = 1}

/-- The open books `B` and `B'` are *isotopic*: an isotopy of `M` ends in a diffeomorphism that
carries the binding of `B` onto that of `B'` and each page of `B` onto the page of `B'` of the
same angle.

See more: standard textbooks
Convention: isotopies are smooth and compactly supported, on a closed manifold just smooth isotopies; that the angles agree exactly, not only up to reparametrising the circle, costs nothing, as both angles are those of disc coordinates near the bindings. -/
def IsIsotopic (B B' : OpenBook o) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
    ψ 1 '' B.binding.carrier = B'.binding.carrier ∧
    ∀ x ∉ B.binding.carrier, B'.proj (ψ 1 x) = B.proj x

/-- The positive Hopf band in three-space: its core `τ = 0` is the unit circle of the plane
`y = 0`, and it is the stereographic image of a page of the open book of the positive Hopf link,
the edges being `τ = π / 4` and `τ = -π / 4`. -/
def IsPositiveStabilisation.hopfBand (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Real.sin p.2 * Real.cos p.1)⁻¹ •
    !₂[Real.cos p.2 * Real.cos p.1, Real.sin p.2 * Real.sin p.1, Real.cos p.2 * Real.sin p.1]

/-- The flat disc bounded by the core of the Hopf band. -/
def IsPositiveStabilisation.coreDisc : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 1 = 0 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 1}

/-- The map `h` keeps the sides of the page of angle zero of `B`: next to a point of the page,
the angle of `B` is just above zero exactly where that of `B'` is at the image. -/
def IsPositiveStabilisation.KeepsSides (B B' : OpenBook o) (h : M → M) : Prop :=
  ∀ x ∉ B.binding.carrier, B.proj x = 1 →
    ∀ᶠ y in 𝓝 x, (0 < (B.proj y).im ↔ 0 < (B'.proj (h y)).im)

/-- The open book `B'` is a *positive stabilisation* of `B`: up to isotopy, its page is that of
`B` with a positive Hopf band plumbed on.  In detail, an isotopy carries the page of `B` onto a
set `R`, keeping the side to which the angle grows; in a positively oriented ball the band over
`[-π/4, 5π/4]` meets `R` in its two ends and makes with it the page of `B'`, the rest of the Hopf
band lies in `R`, and `R` meets the disc bounded by the core only in the core's arc in `R`.

See more: standard textbooks
Convention: Stallings plumbing along any properly embedded arc of a page, to either side; as the plumbed surface has corners, the isotopy carrying the page is by homeomorphisms, in dimension three the same classes as smooth isotopy; an open book is determined up to isotopy by one page with its side. -/
def IsPositiveStabilisation (B B' : OpenBook o) : Prop :=
  ∃ (ψ : ℝ → M ≃ₜ M) (Φ : EuclideanSpace ℝ (Fin 3) → M),
    (Continuous fun p : ℝ × M => ψ p.1 p.2) ∧ ψ 0 = Homeomorph.refl M ∧
    Topology.IsOpenEmbedding Φ ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ Φ ∧
    (Manifold.Orientation.euclidean 3).Preserves o Φ ∧
    IsPositiveStabilisation.KeepsSides B B' (ψ 1) ∧
    let R := ψ 1 '' B.page
    let width := Icc (-(Real.pi / 4)) (Real.pi / 4)
    let band := Icc (-(Real.pi / 4)) (5 * Real.pi / 4)
    B'.page = R ∪ Φ '' (IsPositiveStabilisation.hopfBand '' (band ×ˢ width)) ∧
    R ∩ Φ '' (IsPositiveStabilisation.hopfBand '' (band ×ˢ width)) =
      Φ '' (IsPositiveStabilisation.hopfBand '' ({-(Real.pi / 4), 5 * Real.pi / 4} ×ˢ width)) ∧
    Φ '' (IsPositiveStabilisation.hopfBand ''
      (Icc (5 * Real.pi / 4) (7 * Real.pi / 4) ×ˢ width)) ⊆ R ∧
    Φ ⁻¹' R ∩ IsPositiveStabilisation.coreDisc =
      IsPositiveStabilisation.hopfBand ''
        (Icc (5 * Real.pi / 4) (7 * Real.pi / 4) ×ˢ ({0} : Set ℝ))

end OpenBook

end Manifold3
