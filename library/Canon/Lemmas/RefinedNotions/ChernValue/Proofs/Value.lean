/-
The value of the first Chern class on the surface dual to a map to the circle.
-/
import Canon.Lemmas.RefinedNotions.ChernValue.Degree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernDegree
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# The value of the first Chern class on a fibre

The first Chern class of a spin-c structure is that of a field of planes transverse to a vector
field of its class, an integral class of the manifold.  The number of `MonopoleFloer.HasChernValue`
is its value on the fibre of a map to the circle.  The planes exist for every field
(`RefinedNotions.isPlaneField_orthogonalPlane`), and the fibres over regular values are surfaces
(`RefinedNotions.exists_isOrientedFibre`).

## Main results

* `RefinedNotions.hasChernValue_iff`.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle Manifold Module MonopoleFloer Set
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {V : Y → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)] [∀ y, TopologicalSpace (V y)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  {o : Manifold.Orientation (𝓡 3) Y} {oS : Manifold.Orientation (𝓡 2) S}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Φ : ∀ y, V y →ₗ[ℝ] TangentSpace (𝓡 3) y}
  {φ : singularCocyclesB ℤ Y ℤ 2} {θ : Y → ℂ} {ζ : ℂ} {j : C(S, Y)} {z : singularChain S 2}

/-- **The value of the first Chern class.**  Let `V` be a field of planes transverse to a field `u`
of the spin-c structure `s`, so that the class of the cocycle `φ` is the first Chern class of `s`.
Let `z` be a fundamental cycle of the fibre `S` of `θ`.  Then the number that belongs to `s` and `θ`
is the value of `φ` on the image of `z`. -/
theorem hasChernValue_iff [ConnectedSpace Y] {s : VectorFieldClass (𝓡 3) Y}
    {hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u} (hs : VectorFieldClass.mk u hu = s)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hΦ : IsPlaneField o u Φ) (hφ : IsChernClass ℂ V 1 (Submodule.Quotient.mk φ))
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1)
    (hj : IsOrientedFibre o oS θ ζ j) (hz : IsFundamentalCycle oS z) {k : ℤ} :
    HasChernValue o s θ k ↔ Finsupp.linearCombination ℤ φ.1 (singularChainPush 2 j z) = k := by
  obtain ⟨e⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  have h := two_mul_degree_eq e.isFrame e.positive hus hu.2.1 hΦ hφ hθ h1 hj hz
  constructor
  · intro hk
    exact_mod_cast h.symm.trans (FurtherProofs.MonopoleKnot.hasChernValue_eq_degree hk e.isFrame
      e.positive hu hs hus).symm
  · rintro rfl
    exact ⟨e.toFun, e.isFrame, u, hu, e.positive, hs, hus, hθ, h1, h.symm⟩

end RefinedNotions
