/-
Cutting diffeomorphic decorated cobordisms along spheres.
-/
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.Published5.SphereCutFigure
import Canon.Published5.SphereCut

/-!
# Cutting along spheres and diffeomorphisms

Whether one decorated cobordism is cut along a sphere to another one depends on their diffeomorphism
classes only.

* `Published5.DecoratedCobordism.IsSphereCut.congr_left`,
  `Published5.DecoratedCobordism.IsSphereCut.congr_right`
-/

open AlgebraicTopology CGP Metric QuantumGroup.UnrolledSl2 RibbonGraphB Set
open CGP.DecoratedCobordism (image_support_of_isSame)
open Published5.IsSphereSum
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.DecoratedCobordism

variable {r : ℕ}

/-- Points of the half-line near its end have small coordinates. -/
theorem eventually_apply_zero_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : EuclideanHalfSpace 1), t.1 0 < ε :=
  ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    |>.tendsto (0 : EuclideanHalfSpace 1)).eventually_lt_const hε

/-- The class of a decorated cobordism, restricted to a smaller set. -/
theorem exists_isPullbackOn_id [NeZero r] {S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
    (K : Set M.toBordismB.carrier) : ∃ c : relativeCohomology ℤ ↥(M.graph.support ∪ K)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' (M.toBordismB.inEnd '' range S.base ∪
        M.toBordismB.outEnd '' range S'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id c
        M.cohomologyClass := by
  let κ : C(↥(M.graph.support ∪ K)ᶜ, ↥(M.graph.support)ᶜ) :=
    ⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩
  exact ⟨_, κ, fun x hx => hx, fun _ => rfl, rfl⟩

variable [NeZero r] {S S' : DecoratedSurface r} {M M' N N' : DecoratedCobordism S S'} {α : ℂ}

/-- A decorated cobordism which is cut may be replaced by a diffeomorphic one. -/
theorem IsSphereCut.congr_left (h : IsSphereCut α M M') (hM : M.IsDiffeomorphic N) :
    IsSphereCut α N M' := by
  obtain ⟨i₁, i₂, f, p, v, hg, hcol, hc₁, hc₂, hfig, ⟨c, hc, hc'⟩, hw⟩ := h
  obtain ⟨χ, hχ, hχf, hχc, hχw⟩ := hM
  have hd : ∀ x ∉ i₁ '' ball 0 1 ∪ i₂ '' ball 0 1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f x := fun x hx =>
    (hg.2.2.2.1 ⟨x, fun h => hx (h.imp (fun h => ⟨0, by simp, h.symm⟩) fun h =>
      ⟨0, by simp, (mem_singleton_iff.1 h).symm⟩)⟩).mdifferentiableAt (by simp)
  refine ⟨i₁, i₂, χ ∘ f, p, v, ?_, ?_, hc₁, hc₂, ?_, ⟨c, hc, hc'.trans hχc⟩, hχw.symm.trans hw⟩
  · exact hg.map (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) χ hχ.1
  · obtain ⟨-, ⟨ε, hε, hin⟩, ε', hε', hout⟩ := hχ
    filter_upwards [hcol, eventually_apply_zero_lt hε, eventually_apply_zero_lt hε'] with t h ht ht'
    exact ⟨fun x => (congrArg χ (h.1 x)).trans (hin (t, x) ht),
      fun x => (congrArg χ (h.2 x)).trans (hout (t, x) ht')⟩
  · rw [← map_outside hd (χ.mdifferentiable (by simp))]
    exact (hfig.map χ).trans hχf

/-- The result of cutting a decorated cobordism may be replaced by a diffeomorphic one. -/
theorem IsSphereCut.congr_right (h : IsSphereCut α M M') (hM' : M'.IsDiffeomorphic N') :
    IsSphereCut α M N' := by
  obtain ⟨i₁, i₂, f, p, v, hg, hcol, hc₁, hc₂, hfig, ⟨c, hc, hc'⟩, hw⟩ := h
  obtain ⟨χ, hχ, hχf, hχc, hχw⟩ := hM'
  have hfχ : (f ∘ χ.symm) ∘ χ = f := funext fun x => congrArg f (χ.symm_apply_apply x)
  have hglue : IsSelfSum.IsGluing N'.toBordismB.orientation M.toBordismB.orientation (χ ∘ i₁)
      (χ ∘ i₂) (f ∘ χ.symm) :=
    hg.map χ hχ.1 (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
  have hd : ∀ x ∉ i₁ '' ball 0 1 ∪ i₂ '' ball 0 1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (f ∘ χ.symm) (χ x) := fun x hx =>
    (hglue.2.2.2.1 ⟨χ x, fun h => hx (h.imp (fun h => ⟨0, by simp, (χ.injective h).symm⟩) fun h =>
      ⟨0, by simp, (χ.injective (mem_singleton_iff.1 h)).symm⟩)⟩).mdifferentiableAt (by simp)
  have hK : (χ ∘ i₁) '' ball 0 1 ∪ (χ ∘ i₂) '' ball 0 1 =
      χ '' (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) := by
    rw [image_union, ← image_comp, ← image_comp]
  refine ⟨χ ∘ i₁, χ ∘ i₂, f ∘ χ.symm, p, v, hglue, ?_,
    (hc₁.map hg.1.1 χ.isLocalDiffeomorph χ.injective).of_isSame hχf,
    (hc₂.map hg.2.1.1 χ.isLocalDiffeomorph χ.injective).of_isSame hχf, ?_, ?_, hw.trans hχw⟩
  · obtain ⟨-, ⟨ε, hε, hin⟩, ε', hε', hout⟩ := hχ
    filter_upwards [hcol, eventually_apply_zero_lt hε, eventually_apply_zero_lt hε'] with t h ht ht'
    exact ⟨fun x => (congrArg (f ∘ χ.symm) (hin (t, x) ht)).symm.trans
        ((congrFun hfχ _).trans (h.1 x)),
      fun x => (congrArg (f ∘ χ.symm) (hout (t, x) ht')).symm.trans
        ((congrFun hfχ _).trans (h.2 x))⟩
  · rw [hK]
    refine (outside_isSame hχf.symm _ _).trans ?_
    rw [outside_map (χ.mdifferentiable (by simp)) χ.injective hd, hfχ]
    exact hfig
  · obtain ⟨c₂, hc₂⟩ := exists_isPullbackOn_id N' ((χ ∘ i₁) '' ball 0 1 ∪ (χ ∘ i₂) '' ball 0 1)
    have hP : ∀ x, χ x ∈ N'.graph.support ∪ ((χ ∘ i₁) '' ball 0 1 ∪ (χ ∘ i₂) '' ball 0 1) ↔
        x ∈ M'.graph.support ∪ (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) := fun x => by
      rw [hK, ← image_support_of_isSame hχ hχf, ← image_union]
      exact χ.injective.mem_set_image
    have hB : ∀ x, χ x ∈ N'.toBordismB.inEnd '' range S.base ∪
          N'.toBordismB.outEnd '' range S'.base ↔ x ∈ M'.toBordismB.inEnd '' range S.base ∪
            M'.toBordismB.outEnd '' range S'.base := fun x => by
      rw [show N'.toBordismB.inEnd = χ ∘ M'.toBordismB.inEnd from (funext hχ.apply_inEnd).symm,
        show N'.toBordismB.outEnd = χ ∘ M'.toBordismB.outEnd from (funext hχ.apply_outEnd).symm,
        image_comp, image_comp, ← image_union]
      exact χ.injective.mem_set_image
    have hs : ∀ y, χ (χ.symm y) = y := χ.apply_symm_apply
    have h₁ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 χ c c₂ :=
      (hc.trans hχc).of_comp hc₂ (fun _ _ => rfl) χ.continuous (fun x hx h => hx ((hP x).1 h))
        fun x hx => (hB x).2 hx
    exact ⟨c₂, hc₂, (h₁.symm χ.symm.continuous hs (fun y hy h => hy (hs y ▸ (hP _).2 h))
      fun y hy => (hB _).1 ((hs y).symm ▸ hy)).trans hc'⟩

end Published5.DecoratedCobordism
