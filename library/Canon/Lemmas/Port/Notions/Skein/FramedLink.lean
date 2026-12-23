import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Real.Basic

/-!
# Framed links in a manifold

A framed link is given by finitely many closed curves, each carrying a vector field along it that
is nowhere tangent to it. A component is stored as one map from the line to the tangent bundle:
the base point runs along the curve and the vector is the framing.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Port

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a curve in a manifold. -/
def curveVelocity (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ) I γ t (1 : ℝ)

variable [IsManifold I ∞ M]

/-- The conditions on the components of a framed link: each is a smooth map of period one into
the tangent bundle; the underlying curves are jointly injective modulo the period; and at each
point the velocity and the framing vector are linearly independent.
-/
structure IsFramedLinkBand {n : ℕ} (band : Fin n → ℝ → TangentBundle I M) : Prop where
  smooth : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ (band i)
  periodic : ∀ i, Function.Periodic (band i) 1
  injective : ∀ i j s t, (band i s).proj = (band j t).proj → i = j ∧ ∃ k : ℤ, t = s + k
  independent : ∀ i t,
    LinearIndependent ℝ ![curveVelocity I (fun u => (band i u).proj) t, (band i t).2]

lemma IsFramedLinkBand.append {m n : ℕ} {b₁ : Fin m → ℝ → TangentBundle I M}
    {b₂ : Fin n → ℝ → TangentBundle I M} (h₁ : IsFramedLinkBand b₁) (h₂ : IsFramedLinkBand b₂)
    (h : ∀ i j s t, (b₁ i s).proj ≠ (b₂ j t).proj) : IsFramedLinkBand (Fin.append b₁ b₂) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j s t hst => ?_, fun i t => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using h₁.smooth i
    | right i => simpa using h₂.smooth i
  · induction i using Fin.addCases with
    | left i => simpa using h₁.periodic i
    | right i => simpa using h₂.periodic i
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at hst
        exact ⟨congrArg _ (h₁.injective i j s t hst).1, (h₁.injective i j s t hst).2⟩
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at hst
        exact absurd hst (h i j s t)
    | right i => induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at hst
        exact absurd hst.symm (h j i t s)
      | right j =>
        simp only [Fin.append_right] at hst
        exact ⟨congrArg _ (h₂.injective i j s t hst).1, (h₂.injective i j s t hst).2⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact h₁.independent i t
    | right i =>
      rw [Fin.append_right]
      exact h₂.independent i t

variable (I M) in
/-- A framed link in a manifold: finitely many, possibly no, disjoint smoothly embedded circles,
each with a smooth vector field along it that is nowhere tangent to it.

-/
structure FramedLink where
  /-- The number of components. -/
  numComponents : ℕ
  /-- Each component, as its point together with the framing vector there. -/
  band : Fin numComponents → ℝ → TangentBundle I M
  isFramedLinkBand : IsFramedLinkBand band

namespace FramedLink

/-- The underlying curve of a component.
-/
def curve (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) : M := (L.band i t).proj

/-- The set of framed points of a link. -/
def support (L : FramedLink I M) : Set (TangentBundle I M) := ⋃ i, Set.range (L.band i)

/-- The subset of the manifold covered by a link. -/
def image (L : FramedLink I M) : Set M := Bundle.TotalSpace.proj '' L.support

end FramedLink

namespace FramedLink

lemma mem_image {L : FramedLink I M} {x : M} :
    x ∈ L.image ↔ ∃ i t, (L.band i t).proj = x := by
  simp [image, support]

end FramedLink

end Port
