import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# Homotopy invariance of concordance classes of field theories of dimension `1|1`

Pullbacks of a field theory along smoothly homotopic maps are concordant, and pullbacks of
concordant field theories are concordant.  So concordance classes are a functor of the smooth
homotopy category.

## Main definitions

* `Supermanifold.LineFieldTheory.comap Φ g`: the pullback, for twists over the point.

## Main results

* `Supermanifold.LineFieldTheory.isConcordant_comap_of_homotopy`: homotopic maps give concordant
  pullbacks.
* `Supermanifold.LineFieldTheory.IsConcordant.comap`: concordant theories have concordant pullbacks.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.LineFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless] {Y : Type u}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y] [SecondCountableTopology Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {G' : Type*}
  [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {𝕜 : Type} [RCLike 𝕜]

variable {T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}}

/-- The pullback of a field theory twisted by a twist over the point. -/
abbrev comap (Φ : LineFieldTheory T I X (𝕜 := 𝕜)) (g : C^∞⟮J, Y; I, X⟯) :
    LineFieldTheory T J Y (𝕜 := 𝕜) :=
  Φ.pullback g

/-- Pullbacks of field theories compose. -/
theorem comap_comap (Φ : LineFieldTheory T I X (𝕜 := 𝕜)) (g : C^∞⟮J, Y; I, X⟯)
    (h : C^∞⟮K, Z; J, Y⟯) : (Φ.comap g).comap h = Φ.comap (g.comp h) :=
  rfl

/-- Isomorphic field theories have isomorphic pullbacks. -/
theorem nonempty_iso_comap {Φ Ψ : LineFieldTheory T I X (𝕜 := 𝕜)} (h : Nonempty (Iso Φ Ψ))
    (g : C^∞⟮J, Y; I, X⟯) : Nonempty (Iso (Φ.comap g) (Ψ.comap g)) :=
  h.map fun e => (pullbackFunctor g).map e

/-- Pullbacks of a field theory along smoothly homotopic maps are concordant. -/
theorem isConcordant_comap_of_homotopy (Φ : LineFieldTheory T I X (𝕜 := 𝕜))
    (K : C^∞⟮J.prod 𝓘(ℝ), Y × ℝ; I, X⟯) {g₀ g₁ : C^∞⟮J, Y; I, X⟯}
    (h₀ : ∀ y, K (y, 0) = g₀ y) (h₁ : ∀ y, K (y, 1) = g₁ y) :
    (Φ.comap g₀).IsConcordant (Φ.comap g₁) := by
  obtain rfl : K.comp (EuclideanFieldTheory.slice J Y 0) = g₀ := ContMDiffMap.ext h₀
  obtain rfl : K.comp (EuclideanFieldTheory.slice J Y 1) = g₁ := ContMDiffMap.ext h₁
  exact ⟨Φ.comap K, ⟨.refl _⟩, ⟨.refl _⟩⟩

/-- A map of manifolds times the line. -/
def cylinderMap (g : C^∞⟮J, Y; I, X⟯) : C^∞⟮J.prod 𝓘(ℝ), Y × ℝ; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun p => (g p.1, p.2), (g.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd⟩

/-- Concordant field theories pull back to concordant ones. -/
theorem IsConcordant.comap {Φ Ψ : LineFieldTheory T I X (𝕜 := 𝕜)} (h : Φ.IsConcordant Ψ)
    (g : C^∞⟮J, Y; I, X⟯) : (Φ.comap g).IsConcordant (Ψ.comap g) :=
  let ⟨Θ, e₀, e₁⟩ := h
  ⟨Θ.comap (cylinderMap g), nonempty_iso_comap e₀ g, nonempty_iso_comap e₁ g⟩

end Supermanifold.LineFieldTheory

end
