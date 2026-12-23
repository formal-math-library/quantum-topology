/-
Thurston's theorems on the bangles, bands and bracelets bases of the skein algebra of a marked
surface at `q = 1`.
-/
import Canon.MarkedSurface.Lamination
import Canon.MarkedSurface.LaminationIsotopy
import Canon.Algebra.PositiveBasis
import Canon.Surface.MappingClassGroup
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The three bases of the skein algebra of a marked surface

Let `Σ = (S, M)` be a compact oriented marked surface: a compact oriented surface `S` with a
finite set `M` of marked points, and `Sk(Σ)` its skein algebra at `q = 1`.  The integer laminations `μ` of `Σ` label the bangles
`Bang(μ)`, the bands `Band(μ)` and the bracelets `Brac(μ)`.  Laminations that differ by an
isotopy label the same elements, so each of the three bases is taken as a set of elements of
`Sk(Σ)`: the image of the set of integer laminations.

* `MarkedSurface.bangles_bands_bracelets_basis`: each of the three sets is a basis of `Sk(Σ)`
  over `ℤ`, and two laminations label the same element exactly when one isotopy of the marked
  surface carries the first onto the second (Thurston, Proposition 4.10).
* `MarkedSurface.bracelets_positive_and_natural`: the bracelets form a positive basis, stable
  under the action of the mapping class group and under every homeomorphism of the marked
  surface (Thurston, Theorem 1).
-/

open scoped Manifold ContDiff

namespace MarkedSurface

/-- **Bangles, bands and bracelets bases** (Thurston, Proposition 4.10).  Let `(S, M)` be a
marked surface, with `S` compact and with an orientation `o`, such that no connected component
of `S` is a sphere containing exactly one marked point.  Let `F` be one of the three labellings
of elements of the skein algebra `Sk(S, M)` by integer laminations: the bangles `Bang(μ)`, the
bands `Band(μ)` or the bracelets `Brac(μ)`.  Then the family of the `F(μ)`, indexed by the
integer laminations `μ` up to isotopy, is a basis of `Sk(S, M)` over `ℤ`:

* the set of the `F(μ)` is linearly independent over `ℤ`;
* it spans `Sk(S, M)`;
* two integer laminations `μ`, `ν` label the same element, `F(μ) = F(ν)`, if and only if they
  are isotopic: one isotopy of the marked surface carries the curves of `μ` onto the curves of
  `ν`, with the same weights.

Convention: the three families are indexed by the integer laminations up to isotopy of the whole lamination: each set of elements is a basis, and two laminations label the same element exactly when they are isotopic. The surface need not be connected; a sphere with exactly one marked point is excluded component by component.
Catalogue: qt-prop-bangles-bands-and-bracelets-each-form-a-basis
First proved or stated (we believe): Thurston (2014), A positive basis for surface skein algebras; Musiker, Schiffler, Williams (2013), Bases for cluster algebras from surfaces [bangles and bracelets, unpunctured surfaces]. -/
theorem bangles_bands_bracelets_basis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∀ F ∈ ({bangle M, band M, bracelet M} : Set ((Set S →₀ ℕ) → SkeinAlgebra M)),
      LinearIndepOn ℤ id (F '' {μ | IsIntegerLamination M μ}) ∧
        Submodule.span ℤ (F '' {μ | IsIntegerLamination M μ}) = ⊤ ∧
        ∀ μ ν : Set S →₀ ℕ, IsIntegerLamination M μ → IsIntegerLamination M ν →
          (F μ = F ν ↔ LaminationIsotopic M μ ν) :=
  sorry

/-- **Positivity and naturality of the bracelets basis** (Thurston, Theorem 1).  Let `(S, M)`
be a marked surface, with `S` compact and with an orientation `o`, such that no connected
component of `S` is a sphere containing exactly one marked point.  Let `B` be the set of the
bracelets `Brac(μ)` of the integer laminations `μ`.

* The skein algebra `Sk(S, M)` is free as a `ℤ`-module.
* `B` is a positive basis of `Sk(S, M)`: it is a basis over `ℤ`, and every product of two of its
  members is a combination of members of `B` with nonnegative integer coefficients.
* `B` is natural: the mapping class group of `(S, M)` acts on `Sk(S, M)` by algebra
  automorphisms, the class of a diffeomorphism `f` sending the class of each curve diagram `K`
  to the class of its image `f '' K`, and every mapping class maps `B` into `B`.
* More generally, every homeomorphism `f` of `S` onto itself that maps `M` onto `M` induces an
  algebra automorphism of `Sk(S, M)`, sending the class of each curve diagram `K` to the class
  of `f '' K`, and this automorphism maps `B` into `B`.

Convention: a component that is a sphere with exactly one marked point is excluded: there a simple loop equals both `-2` and `2`, so `4 = 0` and `Sk` has no basis over `ℤ`. Mapping classes fix the boundary pointwise; the last clause covers every homeomorphism that preserves the marked points.
Catalogue: qt-thm-positivity-and-naturality-of-the-bracelets-basis
First proved or stated (we believe): Thurston (2014), A positive basis for surface skein algebras; Fock, Goncharov (2006), Moduli spaces of local systems and higher Teichmüller theory [conjectured, proved for canonical functions]. -/
theorem bracelets_positive_and_natural
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    Module.Free ℤ (SkeinAlgebra M) ∧
      Algebra.IsPositiveBasis ℤ
        (fun b : ↥(bracelet M '' {μ | IsIntegerLamination M μ}) => (b : SkeinAlgebra M)) ∧
      (∃ ρ : Surface.Mod o M →* (SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M),
        (∀ (f : Surface.diffeoGroup o M) (K : Set S), IsCurveDiagram M K →
          ρ (QuotientGroup.mk f) (SkeinAlgebra.mk M K) =
            SkeinAlgebra.mk M ((f : S ≃ₜ S) '' K)) ∧
        ∀ φ : Surface.Mod o M, ∀ b ∈ bracelet M '' {μ | IsIntegerLamination M μ},
          ρ φ b ∈ bracelet M '' {μ | IsIntegerLamination M μ}) ∧
      ∀ f : S ≃ₜ S, f '' M = M → ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
        (∀ K : Set S, IsCurveDiagram M K →
          φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
        ∀ b ∈ bracelet M '' {μ | IsIntegerLamination M μ},
          φ b ∈ bracelet M '' {μ | IsIntegerLamination M μ} :=
  sorry

end MarkedSurface
