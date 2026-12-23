/-
The splitting homomorphism of a smoothly triangulated surface stays injective after tensoring
with any module of coefficients.
-/
import Canon.Lemmas.QuantumTrace.Naturality.FlatModelTensor
import Canon.Lemmas.Skein.Closure.CutDecomposition
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Surface.EdgeGluingTriangulation
import Canon.Lemmas.QuantumTrace.StatedTraceExists

/-!
# The splitting homomorphism of a triangulated surface

Let `pr : S₀ → S` glue two boundary edges of a surface `S₀` with a smooth ideal triangulation,
and let `θ` be the splitting homomorphism of the stated skein algebras, from `S` to `S₀`
(`Skein.IsSplittingHom`).  The surfaces `S₀` and `S` have smooth ideal triangulations with the
same triangles, whose faces correspond under `pr` and in which the seam is an interior edge
(`Surface.IsEdgeGluing.exists_idealTriangulation_isSmooth`).  Cutting the stated skein algebra
of `S` into these triangles is cutting along the seam first, by `θ`, and cutting `S₀` into the
triangles afterwards.  The cutting of `S` into triangles stays injective after tensoring with
any module (`Skein.IsTriangularDecomposition.rTensor_injective_of_comp_eq`); hence so does `θ`.

## Main statement

* `Skein.IsSplittingHom.injective_rTensor_of_isSmooth`: the splitting homomorphism of a smoothly
  triangulated surface, tensored with a module, is injective.
-/

open scoped Manifold ContDiff TensorProduct
open Function Set

universe u v w

namespace Skein

open Surface Surface.IdealTriangulation

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type v} [CommRing R] {r : Rˣ} {a b : Set S₀}
  {pr : S₀ → S}

/-- **The splitting homomorphism of a triangulated surface is injective, with coefficients.**
Let `pr` glue the boundary edges `a` and `b` of a surface `S₀` which has a smooth ideal
triangulation, and let `θ` be the splitting homomorphism.  Then `θ`, tensored with any
`R`-module `L`, is injective. -/
theorem IsSplittingHom.injective_rTensor_of_isSmooth {F : Type*} {E₀ : Type*}
    {lam₀ : Surface.IdealTriangulation S₀ F E₀} (hlam₀ : lam₀.IsSmooth (𝓡∂ 2) o₀)
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (hθ : IsSplittingHom a b pr θ)
    (L : Type w) [AddCommGroup L] [Module R L] :
    Function.Injective (θ.toLinearMap.rTensor L) := by
  obtain ⟨hpr, hsum⟩ := hθ
  -- triangulations of the two surfaces with the same triangles, the seam an interior edge
  obtain ⟨E', lam₁, lam, e, h₁, h, hface, he, hW⟩ :=
    hpr.exists_idealTriangulation_isSmooth lam₀ hlam₀
  have := hpr.t2Space
  have := hpr.secondCountableTopology
  have := hpr.t2Space_source
  have := lam.finite_faces
  have := Fintype.ofFinite F
  -- the cuttings of the two stated skein algebras into the triangles
  obtain ⟨ρ, hρ⟩ := exists_isTriangularDecomposition_of_isSmooth R r
    ModelTriangle.isSmooth_triangulation.{u} h
  obtain ⟨ρ₁, hρ₁⟩ := exists_isTriangularDecomposition_of_isSmooth R r
    ModelTriangle.isSmooth_triangulation.{u} h₁
  obtain ⟨χ₁, hχ₁⟩ := lam₁.exists_isFaceMapFamily ModelTriangle.triangulation.{u}
  have hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} (fun f d => pr (χ₁ f d)) :=
    fun f x => by
      change pr (χ₁ f (ModelTriangle.triangulation.{u}.faceMap () x)) = lam.faceMap f x
      rw [hχ₁ f x, hface]
  have hw : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S,
      T.IsWallTransverse (pr '' a) ↔ T.IsVerticallyTransverse (pr '' a) :=
    StatedTangle.isWallTransverse_iff hpr.isPreconnected_image
  -- cutting `S` into the triangles is `θ` followed by cutting `S₀` into the triangles
  have key : ∀ z, ρ z = ρ₁.toLinearMap (θ.toLinearMap z) := fun z =>
    hρ.apply_eq_apply_of_isCutMap hρ₁ hχ hχ₁ hpr.isCutMap (fun _ _ => rfl) (A := {e})
      (fun e' he' => by rw [mem_singleton_iff.1 he']; exact he)
      (by rw [hW]; simp) (θ := θ.toLinearMap)
      (fun T hT => hsum T ((hw T).1 hT)) z
  exact hρ.rTensor_injective_of_comp_eq key L

end Skein
