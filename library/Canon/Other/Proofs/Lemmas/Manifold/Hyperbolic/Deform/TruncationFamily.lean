import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedFilling
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ExistsFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.MeridianHoroballs
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationInterior

/-!
# Deformed structures on truncations

A neighbourhood of `(∞, …, ∞)` consists of coefficients of deformed structures of a horoball
truncation, and their completions are hyperbolic structures on its fillings.

## Main results

* `Canon.IsHoroballTruncationBy.exists_nhds_forall_isCompletedBy`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups OnePoint

namespace Canon

open UpperHalfSpace3 DeformedEnd CoefficientMap CoreCover

variable {ι : Type} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {a b : ι → ℂ} {M : Type} [TopologicalSpace M]
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

namespace IsHoroballTruncationBy

/-- Near `(∞, …, ∞)` every coefficient is that of a deformed structure, which is completed by the
fillings with these coefficients when they are primitive. -/
theorem exists_nhds_forall_isCompletedBy [Finite ι] (H : IsHoroballTruncationBy Γ g h a b j e)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩) :
    ∃ W ∈ 𝓝 (fun _ : ι => (∞ : OnePoint (ℝ × ℝ))), ∀ d ∈ W, AdmitsDeformedStructure e φ d ∧
      ∀ d' : ι → PrimitiveSurgeryCoefficient, (∀ i, d i = (d' i).toReal) →
        ∀ (N : Type) [TopologicalSpace N], IsDehnFillingWithPrimitiveCoefficients e d' N →
          ∃ (D : HyperbolicDevelopingPair Γ) (κ : C(manifoldInterior 3 M, N)),
            IsCompletedBy φ D κ := by
  have := Fintype.ofFinite ι
  have hh : ∀ i, h i ≤ ‖b i‖ * (h i / ‖b i‖) := fun i =>
    (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  have hD := H.isCuspData hh
  obtain ⟨-, -, -, ε₁, F, k, T, -, -, hε₁, -, -, -, -, hF, -, hT, -, hlen, -, -⟩ :=
    hD.exists_deformedStructures H.isUniformizingGroup (𝕜 := ℝ) actsLinearly_real
  obtain ⟨ε₂, hε₂, hchart⟩ := exists_coefficientChart (τ := fun i u => T u i)
    (fun i => hT i 0 (mem_ball_self hε₁))
    (fun i => hF.modulus_im_ne_zero 0 (mem_ball_self hε₁) i)
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨-, hemb, -⟩ := hchart ε hε (min_le_right _ _)
  have hF' := hF.mono isOpen_ball (mem_ball_self hε) (ball_subset_ball (min_le_left _ _))
  refine ⟨range fun u : ball (0 : ι → ℂ) ε => fun i => coefficient (T u i) (u.1 i),
    hemb.isOpen_range.mem_nhds ⟨⟨0, mem_ball_self hε⟩, funext fun i => coefficient_zero _⟩, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  refine ⟨hF'.admitsDeformedStructure hD (H.cuspRegion_meridianFrame_mem_nhdsSet φ hφ)
    (H.isPeripheralPair φ hφ) (fun u hu => hlen u (ball_subset_ball (min_le_left _ _) hu)) hu
    fun d' hd' => ?_, fun d' hd' N _ hN => ?_⟩
  · obtain ⟨N, instN, jN, f, hf⟩ := H.exists_isDehnFillingWithPrimitiveCoefficients d'
    obtain ⟨κ, hκ, hh⟩ :=
      hF'.exists_isCompletedBy H φ hφ hu hd' ⟨jN, hf.isClosedEmbedding.continuous⟩ hf
    exact ⟨N, instN, ⟨jN, hf.isClosedEmbedding.continuous⟩, f, κ, hf, hκ, hh⟩
  · obtain ⟨jN, f, hf⟩ := hN
    obtain ⟨κ, hκ, -⟩ :=
      hF'.exists_isCompletedBy H φ hφ hu hd' ⟨jN, hf.isClosedEmbedding.continuous⟩ hf
    exact ⟨F u, κ, hκ⟩

end IsHoroballTruncationBy

end Canon

end
