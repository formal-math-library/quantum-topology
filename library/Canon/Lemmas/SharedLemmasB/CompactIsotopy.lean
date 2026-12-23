import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Manifold.CompactIsotopy
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compactly supported isotopies of a vector space

On a finite-dimensional vector space the families of maps of `CompactFamily.IsIsotopy` are the
families of diffeomorphisms of `Manifold.IsCompactlySupportedIsotopy`: a smooth bijection with
nonzero Jacobian has a smooth inverse, and the Jacobians of an isotopy are positive since they are
at the start.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A family of maps of a finite-dimensional vector space is an isotopy supported in the compact set
`C` exactly when it is a compactly supported isotopy of diffeomorphisms that fix the points
outside `C`. -/
theorem isIsotopy_iff {C : Set F} {φ : ℝ → F → F} :
    CompactFamily.IsIsotopy C φ ↔ IsCompact C ∧ ∃ ψ : ℝ → F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F,
      (∀ t, ⇑(ψ t) = φ t) ∧ Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, F) ψ ∧
        ∀ t, ∀ x ∉ C, ψ t x = x := by
  constructor
  · intro h
    have h' := h.inverse
    refine ⟨h.isCompact, fun t =>
      { toFun := φ t
        invFun := Function.invFun (φ t)
        left_inv := Function.leftInverse_invFun (h.bijective t).1
        right_inv := Function.rightInverse_invFun (h.bijective t).2
        contMDiff_toFun := (h.contDiff_apply t).contMDiff
        contMDiff_invFun := (h'.contDiff_apply t).contMDiff }, fun _ => rfl,
      ⟨?_, Diffeomorph.ext h.zero, C, h.isCompact, h.eq_self⟩, h.eq_self⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contDiff.contMDiff
  · rintro ⟨hC, ψ, hψ, ⟨hs, h0, -⟩, hfix⟩
    obtain rfl : (fun t => ⇑(ψ t)) = φ := funext hψ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hs
    have hs' : ContDiff ℝ ∞ fun q : ℝ × F => ψ q.1 q.2 := hs.contDiff
    refine ⟨hs', fun p => by rw [h0]; rfl, hC, hfix, fun t => (ψ t).bijective, fun t p => ?_⟩
    have hc : Continuous fun s => (fderiv ℝ (ψ s) p).det :=
      ContinuousLinearMap.continuous_det.comp
        (ContDiff.fderiv (n := 0) (m := ∞) (f := fun s => ψ s) (g := fun _ : ℝ => p) hs'
          contDiff_const (by simp)).continuous
    have hne : ∀ s, (fderiv ℝ (ψ s) p).det ≠ 0 := fun s => by
      have h1 : Differentiable ℝ (ψ s) := (ψ s).contMDiff.contDiff.differentiable (by simp)
      have h2 : Differentiable ℝ (ψ s).symm :=
        (ψ s).symm.contMDiff.contDiff.differentiable (by simp)
      have h3 : (ψ s).symm ∘ ψ s = id := funext (ψ s).symm_apply_apply
      have h4 := fderiv_comp p (h2 (ψ s p)) (h1 p)
      rw [h3, fderiv_id] at h4
      have h5 := congrArg (fun A : F →L[ℝ] F => LinearMap.det (A : F →ₗ[ℝ] F)) h4
      simp only [ContinuousLinearMap.coe_id, LinearMap.det_id,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h5
      intro h6
      rw [ContinuousLinearMap.det] at h6
      rw [h6, mul_zero] at h5
      exact one_ne_zero h5
    have hz : 0 < (fderiv ℝ (ψ 0) p).det := by
      rw [h0, show ⇑(Diffeomorph.refl 𝓘(ℝ, F) F ∞) = id from rfl, fderiv_id]
      simp [ContinuousLinearMap.det]
    by_contra hn
    obtain ⟨s, hs0⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 hn⟩ ⟨0, hz.le⟩
    exact hne s hs0

end SharedLemmasB
