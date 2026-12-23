/-
Complete systems of circles carried along diffeomorphisms.
-/
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Sutured.Slides.Systems

/-!
# Systems of circles and diffeomorphisms

A diffeomorphism of surfaces carries complete systems and the steps between them to complete
systems and steps.  A step only depends on the circles of its start as sets.

## Main results

* `Sutured.Slides.IsCompleteSystem.map`, `Sutured.Slides.IsSystemStep.map`.
* `Sutured.Slides.IsSystemStep.congr_left`.
* `Sutured.Slides.IsCompleteSystem.isotoped`: systems moved by an isotopy of the surface.
-/

open Set Topology Function FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ Y] {n : ℕ}
  {γ γ' : Fin n → Circle → X}

/-- A diffeomorphism carries complete systems to complete systems. -/
theorem IsCompleteSystem.map (h : IsCompleteSystem γ) (e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) :
    IsCompleteSystem fun i => e ∘ γ i := by
  have hU : (⋃ i, range (e ∘ γ i)) = e.toHomeomorph '' ⋃ i, range (γ i) := by
    simp only [image_iUnion, range_comp]
    rfl
  refine ⟨fun i => (h.isSmoothEmbedding i).diffeomorph_comp e, fun i j hij => ?_, fun p hp => ?_⟩
  · show Disjoint (range (e ∘ γ i)) (range (e ∘ γ j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff e.injective).2 (h.disjoint hij)
  · obtain ⟨p, rfl⟩ := e.toHomeomorph.surjective p
    rw [hU, e.toHomeomorph.injective.mem_set_image] at hp
    rw [hU, ← image_compl_eq e.toHomeomorph.bijective,
      ← e.toHomeomorph.image_connectedComponentIn hp, ← e.toHomeomorph.image_closure,
      e.toHomeomorph.isCompact_image]
    exact h.reaches p hp

/-- A diffeomorphism carries steps to steps. -/
theorem IsSystemStep.map (h : IsSystemStep γ γ') (e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) :
    IsSystemStep (fun i => e ∘ γ i) fun i => e ∘ γ' i := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have himg : ∀ {k : ℕ} {f : Fin k → Circle → X} {g : Fin k → Circle → X},
      (range fun i => range (f i)) = (range fun i => range (g i)) →
        (range fun i => range (e ∘ f i)) = range fun i => range (e ∘ g i) := fun {k f g} hfg => by
    have h := congrArg (fun S : Set (Set X) => (fun T => e '' T) '' S) hfg
    simpa only [← range_comp, comp_def] using h
  refine ⟨h₁.map e, h₂.map e, ?_⟩
  rcases h₃ with ⟨F, hF, h0, h1, ht⟩ | ⟨τ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, -, hdis,
    hbd⟩
  · refine Or.inl ⟨fun i => e ∘ F i, fun i => e.contMDiff.comp (hF i), himg h0, himg h1,
      fun t hmem => ⟨fun i => ⟨((ht t hmem).1 i).1.diffeomorph_comp e, disjoint_empty _⟩,
        fun i j hij => ?_⟩⟩
    show Disjoint (range (e ∘ fun u => F i (t, u))) (range (e ∘ fun u => F j (t, u)))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff e.injective).2 ((ht t hmem).2 hij)
  · refine Or.inr ⟨τ, i, j, hij, fun l hlj => by rw [range_comp, range_comp, hl l hlj], U, e ∘ P,
      hU, hsub, e.injective.comp_injOn hinj, e.contMDiff.comp_contMDiffOn hP, fun ζ hζ => ?_,
      disjoint_empty _, fun l hli hlj => ?_, ?_⟩
    · rw [mfderiv_comp ζ ((e.contMDiff _).mdifferentiableAt (by simp))
        (((hP ζ hζ).contMDiffAt (hU.mem_nhds hζ)).mdifferentiableAt (by simp))]
      exact (e.mfderivToContinuousLinearEquiv (by simp) (P ζ)).injective.comp (hdiff ζ hζ)
    · rw [range_comp, image_comp]
      exact (disjoint_image_iff e.injective).2 (hdis l hli hlj)
    · have h := congrArg (fun S : Set (Set X) => (fun T => e '' T) '' S) hbd
      simpa only [image_insert_eq, image_singleton, ← range_comp, ← image_comp] using h

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- A step starts as well from any complete system with the same circles. -/
theorem IsSystemStep.congr_left {γ₁ : Fin n → Circle → X} (h : IsSystemStep γ γ')
    (h₁ : IsCompleteSystem γ₁) (he : ∀ i, range (γ₁ i) = range (γ i)) :
    IsSystemStep γ₁ γ' := by
  obtain ⟨-, h₂, h₃⟩ := h
  have hr : range (range ∘ γ₁) = range (range ∘ γ) := congrArg range (funext he)
  refine ⟨h₁, h₂, ?_⟩
  rcases h₃ with ⟨F, hF, h0, h1, ht⟩ | ⟨τ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, havoid,
    hdis, hbd⟩
  · exact Or.inl ⟨F, hF, h0.trans hr.symm, h1, ht⟩
  · exact Or.inr ⟨τ, i, j, hij, fun l hlj => (hl l hlj).trans (he l).symm, U, P, hU, hsub, hinj,
      hP, hdiff, havoid, fun l hli hlj => (he l).symm ▸ hdis l hli hlj,
      by rw [he i, he j]; exact hbd⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- A complete system may be replaced by any smooth circles with the same images. -/
theorem IsCompleteSystem.of_range_eq {δ : Fin n → Circle → X} (h : IsCompleteSystem γ)
    (hδ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ i))
    (he : ∀ i, range (δ i) = range (γ i)) : IsCompleteSystem δ := by
  refine ⟨hδ, fun i j hij => ?_, fun p hp => ?_⟩
  · show Disjoint (range (δ i)) (range (δ j))
    rw [he, he]
    exact h.disjoint hij
  · simp only [he] at hp ⊢
    exact h.reaches p hp

/-- An isotopy of the surface moves a complete system to a complete system one step away, and
each of the two kills the circles of the other. -/
theorem IsCompleteSystem.isotoped {δ : Fin n → Circle → X} (h : IsCompleteSystem γ)
    (A : ℝ → X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × X => A p.1 p.2)
    (h0 : ∀ x, A 0 x = x) (hδ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ i))
    (he : ∀ i, range (δ i) = A 1 '' range (γ i)) :
    IsCompleteSystem δ ∧ IsSystemStep γ δ ∧
      (∀ i, IsKilledBy (fun l => range (γ l)) (range (δ i))) ∧
      ∀ i, IsKilledBy (fun l => range (δ l)) (range (γ i)) := by
  have hδc : IsCompleteSystem δ :=
    (h.map (A 1)).of_range_eq hδ fun i => (he i).trans (range_comp _ _).symm
  have h0' : ∀ i, range (fun z => A 0 (γ i z)) = range (γ i) := fun i => by simp [h0]
  have h1' : ∀ i, range (fun z => A 1 (γ i z)) = range (δ i) := fun i =>
    (range_comp (A 1) (γ i)).trans (he i).symm
  refine ⟨hδc, ⟨h, hδc, Or.inl ⟨fun i p => A p.1 (γ i p.2), fun i => hA.comp
    (contMDiff_fst.prodMk ((h.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)),
    congrArg range (funext h0'), congrArg range (funext h1'), fun t _ => ⟨fun i =>
      ⟨(h.isSmoothEmbedding i).diffeomorph_comp (A t), disjoint_empty _⟩, fun i j hij => ?_⟩⟩⟩,
    fun i G _ φ hφ hk => ?_, fun i G _ φ hφ hk => ?_⟩
  · show Disjoint (range (A t ∘ γ i)) (range (A t ∘ γ j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff (A t).injective).2 (h.disjoint hij)
  · rw [← h1' i]
    refine Killed.of_homotopy hφ (K := fun q : unitInterval × Circle => A q.1 (γ i q.2))
      (hA.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((h.isSmoothEmbedding i).contMDiff.continuous.comp continuous_snd))) ?_ ?_
    · exact ((A 1).toHomeomorph.isEmbedding.comp (h.isSmoothEmbedding i).isEmbedding)
    · simpa [h0] using hk i
  · rw [← h0' i]
    have := Killed.of_homotopy hφ
      (K := fun q : unitInterval × Circle => A (1 - q.1) (γ i q.2))
      (hA.continuous.comp ((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).prodMk ((h.isSmoothEmbedding i).contMDiff.continuous.comp
          continuous_snd)))
      (by simpa [h0] using (h.isSmoothEmbedding i).isEmbedding)
      (by simpa [h1' i] using hk i)
    simpa using this

end Sutured.Slides

end
