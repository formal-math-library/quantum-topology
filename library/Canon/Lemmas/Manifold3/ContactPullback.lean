/-
The pull-backs of a contact form along an isotopy of a closed three-manifold.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold.DeRhamHomotopy
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold.DifferentialForm.SliceIntegral
import Canon.Manifold.CompactIsotopy

/-!
# Contact forms pulled back along isotopies

This is the easy half of Gray's theorem, whose other half is in
`Canon.Lemmas.Manifold3.GrayStability`.

## Main results

* `Manifold3.isContactIsotopic_pullback`: an isotopy of a closed three-manifold carries a contact
  structure to isotopic ones.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A contact form is isotopic to its pull-back along the end of an isotopy. -/
theorem isContactIsotopic_pullback [T2Space M] [CompactSpace M] {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α) :
    IsContactIsotopic o α (Manifold.pullback (𝓡 3) (𝓡 3) (ψ 1) α) := by
  have hs : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : M × ℝ => ψ p.2 p.1 :=
    hψ.1.comp (contMDiff_snd.prodMk contMDiff_fst)
  refine ⟨inferInstance, inferInstance, fun t => Manifold.pullback (𝓡 3) (𝓡 3) (ψ t) α,
    fun x₀ => ?_, fun t => GaugeAnalysis.ContactExistence.isContactForm_pullback hα (ψ t).contMDiff
      (o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 t), ?_, rfl⟩
  · have hswap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.swap : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ) :=
      contMDiff_snd.prodMk contMDiff_fst
    have h := (Manifold.contMDiffOn_formInChartB_slice' (hα.1.pullback hs) x₀).comp
      (hswap.contMDiffOn (s := univ ×ˢ (extChartAt (𝓡 3) x₀).target))
      fun p hp => ⟨hp.2, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    refine (contMDiffOn_iff_contDiffOn.1 h).congr fun p _ => ?_
    have hp : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ fun x : M => (x, p.1) :=
      contMDiff_id.prodMk contMDiff_const
    exact congrArg (fun β => Manifold.formInChartB (𝓡 3) x₀ β p.2)
      (Manifold.pullback_comp' (hs.mdifferentiable (by simp)) (hp.mdifferentiable (by simp)) α)
  · show Manifold.pullback (𝓡 3) (𝓡 3) (ψ 0) α = α
    rw [hψ.2.1]
    exact Manifold.pullback_id' α

end Manifold3
