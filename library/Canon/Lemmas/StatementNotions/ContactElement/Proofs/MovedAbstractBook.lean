/-
An isotopy of the manifold of an abstract open book moves its diagrams.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedDiagram
import Canon.StatementNotions.ContactElement.AbstractBook

/-!
# Moved diagrams of an abstract open book

The image of a diagram of an abstract open book under an isotopy of the manifold is a diagram of the
same book for the same contact structure.

## Main results

* `StatementNotions.AbstractOpenBook.IsDiagram.pushforwardDiagram`
-/

open Set Function HeegaardFloer FurtherProofs.ContactClass
open scoped Manifold unitInterval ContDiff

noncomputable section

namespace StatementNotions.AbstractOpenBook

variable {B : AbstractOpenBook} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- An isotopy of the manifold moves the presentation by an abstract open book. -/
theorem Supports.comp_isotopy {q : B.Page × I → M} (h : B.Supports o α q)
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) : B.Supports o α (ψ 1 ∘ q) := by
  obtain ⟨hq, hB, hqs, hqi, hqo, n, L, ρ, hLρ, hL, hρ⟩ := h
  have hd : MDifferentiable (𝓡 3) (𝓡 3) (ψ 1) := (ψ 1).contMDiff.mdifferentiable (by simp)
  have hqd : MDifferentiable ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) q := hqs.mdifferentiable (by simp)
  refine ⟨(ψ 1).toHomeomorph.isQuotientMap.comp hq, fun y y' => ?_, (ψ 1).contMDiff.comp hqs,
    fun x t => ?_, fun x hx t => ?_, n, L.mapDiffeo (ψ 1), ρ ∘ (ψ 1).symm,
    isSupportingOpenBook_mapDiffeo hψ hLρ, fun x t => ?_, fun x hx t => ?_⟩
  · rw [← hB]
    exact (ψ 1).injective.eq_iff
  · have hx : MDifferentiableAt (𝓡∂ 2) (𝓡 3) (fun x => q (x, t)) x :=
      (hqs.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x
    rw [show (fun x => (ψ 1 ∘ q) (x, t)) = ψ 1 ∘ fun x => q (x, t) from rfl,
      mfderiv_comp x (hd _) hx]
    exact (((ψ 1).mfderivToContinuousLinearEquiv (by simp) _).injective).comp (hqi x t)
  · exact (o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1 _).comp (hqo x hx t) (hd _) (hqd _)
  · rw [mem_iUnion_range_mapDiffeo]
    exact (iff_of_eq (congrArg _ ((ψ 1).symm_apply_apply _))).trans (hL x t)
  · exact (congrArg ρ ((ψ 1).symm_apply_apply _)).trans (hρ x hx t)

/-- **Moved diagrams.**  The image of a diagram of an abstract open book under an isotopy is a
diagram of it. -/
theorem IsDiagram.pushforwardDiagram (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ)
    (hΦ : (-o).Preserves (-o) (ψ 1)) {D : AnalyticDiagram (-o)} {x : D.Generator}
    (h : B.IsDiagram o α D x) :
    B.IsDiagram o α (FloerAnalysis.pushforwardDiagram D (ψ 1) hΦ) x := by
  obtain ⟨q, a, b, R, p, hq, hB, hup, hlo, hupc, hloc, hz, hp, hx⟩ := h
  have hupc' : ∀ i, range ((ψ 1 ∘ D.inclusion) ∘ D.upper i) =
      (ψ 1 ∘ q) '' {y | y.1 ∈ a i ∧ (y.2 = 0 ∨ (y.2 : ℝ) = 1 / 2)} := fun i => by
    rw [image_comp, ← hupc, ← range_comp, comp_assoc]
  have hloc' : ∀ i, range ((ψ 1 ∘ D.inclusion) ∘ D.lower i) =
      (ψ 1 ∘ q) '' {y | y.1 ∈ b i ∧ ((y.2 : ℝ) = 1 / 2 ∨ y.2 = 1)} := fun i => by
    rw [image_comp, ← hloc, ← range_comp, comp_assoc]
  refine ⟨ψ 1 ∘ q, a, b, R, p, hq.comp_isotopy hψ, hB, ?_, ?_, hupc', hloc', ?_, fun i => ?_, hx⟩
  · exact (congrArg (ψ 1 '' ·) hup).trans (image_comp _ _ _).symm
  · exact (congrArg (ψ 1 '' ·) hlo).trans (image_comp _ _ _).symm
  · rw [image_comp]
    exact mem_image_of_mem _ hz
  · rw [image_comp]
    exact mem_image_of_mem _ (hp i)

end StatementNotions.AbstractOpenBook
