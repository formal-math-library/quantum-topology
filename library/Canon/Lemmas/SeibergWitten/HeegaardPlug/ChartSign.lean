/-
A smooth chart of a Riemann surface has one sign.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart

/-!
# The sign of a chart

The differential of a smooth chart of a Riemann surface on a connected set has a determinant of one
sign, because the changes of holomorphic coordinates keep the orientation.

## Main result

* `SeibergWitten.HeegaardPlug.det_neg_or_det_pos`
-/

open Manifold Module Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A chart of a Riemann surface** on a connected set has one sign. -/
theorem det_neg_or_det_pos [IsManifold 𝓘(ℂ) ω S] {A : OpenPartialHomeomorph ℂ S}
    (hA : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A) (hs : IsPreconnected A.source) :
    (∀ ζ ∈ A.source, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A ζ).det < 0) ∨
      ∀ ζ ∈ A.source, 0 < (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A ζ).det := by
  obtain ⟨oS, hS⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  obtain ⟨o, ho⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation ℂ
  have hl (ζ : ℂ) (hζ : ζ ∈ A.source) := hA.isLocalDiffeomorphAt hζ
  have hf (ζ : ℂ) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) ζ) :=
    inferInstanceAs (FiniteDimensional ℝ ℂ)
  -- the sign tells whether the orientation is preserved
  have h1 {ζ : ℂ} (h : o.PreservesAt oS A ζ) :
      0 < (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A ζ).det := by
    obtain ⟨B, hB, h⟩ := h
    rw [ho, hS] at h
    refine ((Orientation.PreservesAt.reindex_map_eq_self_iff B B.finrank_eq _).1 h).trans_eq ?_
    exact congrArg LinearMap.det (LinearMap.ext hB)
  have h2 {ζ : ℂ} (h : o.PreservesAt (-oS) A ζ) :
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A ζ).det < 0 := by
    obtain ⟨B, hB, h⟩ := h
    rw [ho, Orientation.neg_toFun, hS] at h
    refine ((Orientation.PreservesAt.reindex_map_eq_neg_iff B B.finrank_eq _).1 h).trans_eq' ?_
    exact congrArg LinearMap.det (LinearMap.ext hB)
  obtain h0 | ⟨ζ₀, hζ₀⟩ := A.source.eq_empty_or_nonempty
  · exact .inl fun ζ hζ => (h0.le hζ).elim
  · obtain h | h := Orientation.preservesAt_or_neg o oS
      ((hl ζ₀ hζ₀).mfderivToContinuousLinearEquiv (by simp)).bijective
    · exact .inr fun ζ hζ => h1 (h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hs hl hζ₀ hζ)
    · exact .inl fun ζ hζ => h2 (h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hs hl hζ₀ hζ)

end SeibergWitten.HeegaardPlug
