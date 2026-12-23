/-
Heegaard diagrams of unions of two open handlebodies.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.Manifold3.HandlebodyUnion
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.FurtherNotions.SpinAdmissible.WoundDiagram

/-!
# The Heegaard diagram of a union of two open handlebodies

## Main result

* `Manifold3.IsHandlebodyUnion.isComplexHeegaardDiagram`: the circles of the two handlebodies are a
  Heegaard diagram of their union.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {V₁ V₂ : Type} [TopologicalSpace V₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₁]
  [IsManifold (𝓡 3) ∞ V₁] [TopologicalSpace V₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₂]
  [IsManifold (𝓡 3) ∞ V₂] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV₁ : Manifold.Orientation (𝓡 3) V₁}
  {oV₂ : Manifold.Orientation (𝓡 3) V₂} {o : Manifold.Orientation (𝓡 3) M}
  {a b : Fin d → Circle → S} {z : S} {k₁ : S × ℝ → V₁} {k₂ : S × ℝ → V₂} {u : V₁ → M} {v : V₂ → M}

/-- The part of the first handlebody at the times up to zero is a handlebody, and its boundary is
the surface in which it meets the second one. -/
private theorem exists_homeomorph (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v)
    (h₁ : IsOpenHandlebody oS oV₁ a k₁) (h₂ : Injective k₂) :
    ∃ e : ↥(u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ) ≃ₜ handlebody d,
      ∀ x : ↥(u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ),
        (x : M) ∈ v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody d) := by
  obtain ⟨e, he⟩ := h₁.exists_homeomorph
  let E := h.isEmbedding.homeomorphImage (k₁ '' (univ ×ˢ Ioi 0))ᶜ
  refine ⟨E.symm.trans e, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := E.surjective x
  rw [Homeomorph.trans_apply, E.symm_apply_apply, ← he]
  exact h.mem_image_iff h₁.injective h₂ y.2

/-- The circles of the first handlebody bound discs in it. -/
private theorem exists_disc (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v)
    (h₁ : IsOpenHandlebody oS oV₁ a k₁) (h₂ : Injective k₂) (i : Fin d) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧
      range F ⊆ u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ ∧
      (∀ w : Metric.closedBall (0 : ℂ) 1,
        F w ∈ v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ ↔ ‖(w : ℂ)‖ = 1) ∧
      ∀ (w : Metric.closedBall (0 : ℂ) 1) (t : Circle), (w : ℂ) = t → F w = u (k₁ (a i t, 0)) := by
  obtain ⟨F, hF, hFr, hb, hc⟩ := h₁.exists_disc i
  refine ⟨u ∘ F, h.isEmbedding.comp hF, ?_, fun w => ?_, fun w t hw => congrArg u (hc w t hw)⟩
  · rw [range_comp]
    exact image_mono hFr
  · rw [← hb]
    exact h.mem_image_iff h₁.injective h₂ (hFr ⟨w, rfl⟩)

/-- **The Heegaard diagram of a union of two open handlebodies.**  The attaching circles of the two
handlebodies, placed on their common boundary surface, are a pointed Heegaard diagram of the closed
three-manifold glued from them. -/
theorem IsHandlebodyUnion.isComplexHeegaardDiagram [T2Space M]
    (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v)
    (h₁ : IsOpenHandlebody oS oV₁ a k₁) (h₂ : IsOpenHandlebody oS oV₂ b k₂)
    (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    (ha : FloerAnalysis.IsAttachingFamily a z) (hb : FloerAnalysis.IsAttachingFamily b z)
    (hab : FloerAnalysis.IsTransversePair a b) :
    HeegaardFloer.IsComplexHeegaardDiagram o d 1 (u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ)
      (v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ) (fun i => (fun p => u (k₁ (p, 0))) ∘ a i)
      (fun i => (fun p => u (k₁ (p, 0))) ∘ b i) (fun _ => u (k₁ (z, 0)))
      fun p => u (k₁ (p, 0)) := by
  have hsurf : HeegaardFloer.IsSurfaceComplexStructure o d (u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ)
      (v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ) fun p => u (k₁ (p, 0)) := by
    refine FloerAnalysis.Diag.isSurfaceComplexStructure_of_collar (C := u ∘ k₁) o
      (oR := FloerAnalysis.Diag.lineOrientation)
      (fun p => (hoS p).trans (Complex.basisOneI.orientation_reindex _).symm) (fun _ => rfl)
      (fun q => (h₁.isLocalDiffeomorph q).comp (𝓡 3) M (h.isLocalDiffeomorph_fst _))
      (h.injective_fst.comp h₁.injective) (fun q => (h.preserves_fst _).comp (h₁.preserves q)
        (h.isLocalDiffeomorph_fst.contMDiff.mdifferentiable (by simp) _)
        (h₁.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _))
      ⟨h.union_eq_univ h₁.injective h₂.injective, exists_homeomorph h h₁ h₂.injective,
        exists_homeomorph h.symm h₂ h₁.injective⟩ ?_ ?_ ?_
    · exact fun p t => (h.injective_fst.mem_set_image).trans
        (mem_compl_image_Ioi_iff h₁.injective p t)
    · intro p t
      rw [comp_apply, h.apply_end, h.injective_snd.mem_set_image,
        mem_compl_image_Ioi_iff h₂.injective, neg_nonpos]
    · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
      obtain ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩ := (h.mem_image_iff h₁.injective h₂.injective hx).1 hx'
      exact ⟨p, rfl⟩
  have hc {c : Fin d → Circle → S} (hc : FloerAnalysis.IsAttachingFamily c z) (x : S)
      (hx : x ∉ circleSet c) : ∃! _ : Fin 1, z ∈ connectedComponentIn (circleSet c)ᶜ x :=
    ⟨0, hc.2.2.1.subset_connectedComponentIn hx subset_rfl hc.2.2.2, fun _ _ =>
      Subsingleton.elim _ _⟩
  refine hsurf.isComplexHeegaardDiagram (k := 1) (w := fun _ => z) ha.1 ha.2.1 hb.1 hb.2.1
    (fun i j s t hst h0 => hab i j s t hst ?_) (exists_disc h h₁ h₂.injective) (fun i => ?_)
    one_pos (injective_of_subsingleton _) (fun _ hz => hz.elim ha.2.2.2 hb.2.2.2) (hc ha) (hc hb)
  · rw [FloerAnalysis.crossingSign, h0]
    simp
  · simpa only [h.apply_end, neg_zero] using exists_disc h.symm h₂ h₁.injective i

end Manifold3
