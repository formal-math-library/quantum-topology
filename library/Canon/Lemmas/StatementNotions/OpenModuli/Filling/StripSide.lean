/-
The sides of the lifts of strips that preserve orientation.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.OpenClosedTFT.Boundary.Surface
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.OrderPreserved
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripLifts
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripSign

/-!
# The sides of oriented strips

The circular order of the cusps of the universal cover of an oriented surface tells which cusps are
on the left side of a lift of a strip that preserves orientation.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.exists_mem_cusp_iff`.
-/

open Filter Topology Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

open OpenClosedTFT

variable {S W E X G C : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]

/-- A thin half-annulus is a part of the half-annulus, up to scale. -/
theorem stripPoint_one_mul (δ : I) {z : ℝ × ℝ} (hz : z.1 ∈ Icc (-1 : ℝ) 1) :
    stripPoint 1 (δ * z.1, z.2) = stripPoint δ z := by
  have h : δ * z.1 ∈ Icc (-1 : ℝ) 1 := by
    have := δ.2
    constructor <;> nlinarith [hz.1, hz.2, this.1, this.2]
  refine Subtype.ext (Subtype.ext ?_)
  simp [stripPoint, projIcc_of_mem _ h, projIcc_of_mem _ hz]

/-- Strips that preserve orientation have one local sign in the coordinates. -/
theorem exists_hasLocalSign_strip (o : Manifold.Orientation (𝓡∂ 2) W) :
    ∃ s : ℤ, ∀ (κ : Strip W) (δ : I), δ ≠ 0 →
      (planeOrientation.restrictOpens halfAnnulus).Preserves o κ.toFun → ∀ s' : ℤ,
      o.HasLocalSign (fun y => κ.toFun (stripPoint δ (-(planeToComplex y).im,
        (planeToComplex y).re))) (planeToComplex.symm (1 / 2)) s' ↔ s' = s := by
  set R : ℂ → ℝ × ℝ := fun w => (-w.im, w.re) with hR
  have hRc : Continuous R := by fun_prop
  set y₀ := planeToComplex.symm (1 / 2) with hy₀
  let A : I → EuclideanSpace ℝ (Fin 2) → halfAnnulus := fun δ y =>
    stripPoint δ (R (planeToComplex y))
  set U := planeToComplex ⁻¹' (R ⁻¹' stripSquare) with hU
  have hUo : IsOpen U := (isOpen_stripSquare.preimage hRc).preimage planeToComplex.continuous
  have hAc : ∀ δ, Continuous (A δ) := fun δ =>
    (continuous_stripPoint δ).comp (hRc.comp planeToComplex.continuous)
  have hsq : stripSquare ⊆ Icc (-1) 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hAi : ∀ δ ≠ 0, InjOn (A δ) U := fun δ hδ y hy z hz h => by
    have h1 := injOn_stripPoint hδ (hsq hy) (hsq hz) h
    rw [hR, Prod.mk.injEq, neg_inj] at h1
    exact planeToComplex.injective (Complex.ext h1.2 h1.1)
  have hy : y₀ ∈ U := by
    rw [hU, mem_preimage, hy₀, planeToComplex.apply_symm_apply]
    refine ⟨?_, ?_⟩ <;> norm_num [hR]
  obtain ⟨s, hs⟩ := Orientation.exists_hasLocalSign le_rfl
    (planeOrientation.restrictOpens halfAnnulus) hUo (hAc 1).continuousOn (hAi 1 one_ne_zero) hy
  refine ⟨s, fun κ δ hδ hκ => ?_⟩
  have h1 : (planeOrientation.restrictOpens halfAnnulus).HasLocalSign (A δ) y₀ s := by
    have hδ' : (0 : ℝ) < δ := unitInterval.pos_iff_ne_zero.2 hδ
    -- a thinner strip is a part of the strip, up to scale
    let L : ℂ → ℂ := fun w => ⟨w.re, δ * w.im⟩
    have hLc : Continuous L := by
      have h : L = fun w => Complex.equivRealProdCLM.symm (w.re, δ * w.im) := rfl
      rw [h]
      fun_prop
    have hLi : Function.Injective L := fun w w' h =>
      Complex.ext (show (L w).re = (L w').re from congrArg _ h)
        (mul_left_cancel₀ hδ'.ne' (show (L w).im = (L w').im from congrArg _ h))
    have hL : IsOrientationPreservingAt L (1 / 2) :=
      MarkedSurface.isOrientationPreservingAt_of_axis isOpen_univ hLc.continuousOn hLi.injOn
        (mem_univ _) (by simp) (fun z _ => by simp [L, hδ'.ne']) (fun _ _ _ _ _ _ h => h) one_pos
        fun z _ _ hz => mul_pos hδ' hz
    have h2 : (planeOrientation.restrictOpens halfAnnulus).HasLocalSign (A 1)
        ((planeToComplex.symm ∘ L ∘ planeToComplex) y₀) s := by
      have h3 : L (1 / 2) = 1 / 2 := by apply Complex.ext <;> simp [L]
      show Orientation.HasLocalSign _ _ (planeToComplex.symm (L (planeToComplex y₀))) s
      rwa [hy₀, planeToComplex.apply_symm_apply, h3]
    refine (h2.comp_isOrientationPreservingAt
      (hL.conj planeToComplex.symm.toContinuousLinearEquiv)).congr ?_
    filter_upwards [hUo.mem_nhds hy] with y hy
    refine Eq.trans ?_ (stripPoint_one_mul δ (Ioo_subset_Icc_self hy.1))
    show stripPoint 1 (R (planeToComplex (planeToComplex.symm (L (planeToComplex y))))) = _
    rw [planeToComplex.apply_symm_apply]
    simp [R, L]
  have h2 := h1.comp_preservesAt hUo (hAc δ).continuousOn (hAi δ hδ) hy (κ.isLocalDiffeomorph _)
    (hκ _)
  intro s'
  exact ⟨fun h => h.unique hUo (κ.isLocalDiffeomorph.contMDiff.continuous.comp (hAc δ)).continuousOn
    (κ.injective.comp_injOn (hAi δ hδ)) hy h2, fun h => h ▸ h2⟩

variable [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E] [MulAction G X]
  {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W} {cusp : C → Filter E}
  {k : X → C}

/-- **The side of an oriented strip.** Which cusps are on the left side of a lift of a strip that
preserves orientation is read off from the circular order, in the same way for all strips. -/
theorem IsCuspedCover.exists_mem_cusp_iff (h : IsCuspedCover (G := G) p q e j cusp k)
    [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] {ι' : Type*}
    (T : IdealTriangulation G p cusp ι') [T2Space W] [SecondCountableTopology W] [T2Space S]
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (o : Manifold.Orientation (𝓡∂ 2) W) :
    ∃ s₀ : Bool, ∀ (κ : Strip S) (δ : I) (f : C(ℝ × ℝ, X)), δ ≠ 0 →
      (∀ z, q (f z) = j (κ.toFun (stripPoint δ z))) →
      (planeOrientation.restrictOpens halfAnnulus).Preserves o (j ∘ κ.toFun) →
      k (f (0, 0)) ≠ k (f (0, 1)) → ∀ s s' : Set E, IsOpen s → IsOpen s' → Disjoint s s' →
      s ∪ s' = (midLine (Function.invFun e ∘ f))ᶜ →
      (∀ z ∈ stripSquare, z.1 < 0 → Function.invFun e (f z) ∈ s) →
      (∀ z ∈ stripSquare, 0 < z.1 → Function.invFun e (f z) ∈ s') →
      ∀ x, x ≠ k (f (0, 0)) → x ≠ k (f (0, 1)) →
        (s ∈ cusp x ↔ (sbtw (k (f (0, 0))) x (k (f (0, 1))) ↔ s₀ = true)) := by
  have hP : IsOpen Pᶜ := by
    rw [← h.isQuotientCoveringMap.toIsQuotientMap.isOpen_preimage, ← h.range_eq]
    exact h.isOpenEmbedding.isOpen_range
  have hp := T.isQuotientCoveringMap.isCoveringMap
  obtain ⟨d, θ, hd, hdi, hlt, hlim, hθ⟩ := T.exists_disc
  obtain ⟨s₁, hs₁⟩ := exists_localSign_iff (q := fun v => (p v : W)) o
    (hP.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hp.isLocalHomeomorph) hd hdi
  obtain ⟨s₂, hs₂⟩ := exists_hasLocalSign_strip o
  refine ⟨decide (s₁ ≠ s₂), fun κ δ f hδ hf hκ hne s s' hs hs' hss hun hl hr x hxa hxb => ?_⟩
  have hW := h.isWallFamily (κ := fun _ : Unit => κ) hp.continuous hδ fun _ _ _ _ => rfl
  let l : StripLift q j (fun _ : Unit => κ) δ := ⟨(), f, hf⟩
  rw [mem_cusp_iff_of_localSign hd hdi hlt hlim hθ T.cusp_neBot (hW.continuousOn l) (hW.injOn l)
    (fun e => hne (angle_injective_of_sbtw_iff hθ T.exists_three e)) hxa hxb (hW.tendsto_left l)
    (hW.tendsto_right l) hs hs' hss hun hl hr, decide_eq_true_iff]
  have hR : Continuous fun w : ℂ => ((-w.im, w.re) : ℝ × ℝ) := by fun_prop
  have hmem : (1 / 2 : ℂ) ∈ (fun w : ℂ => ((-w.im, w.re) : ℝ × ℝ)) ⁻¹' stripSquare := by
    refine ⟨?_, ?_⟩ <;> norm_num
  have key := hs₁ (fun w => l.toCover e (-w.im, w.re)) _ (isOpen_stripSquare.preimage hR)
    ((hW.continuousOn l).comp hR.continuousOn fun w hw => hw) (fun w hw w' hw' h => by
      have h1 := hW.injOn l hw hw' h
      rw [Prod.mk.injEq, neg_inj] at h1
      exact Complex.ext h1.2 h1.1) _ hmem
  rw [ne_eq, ne_eq, key, ← hs₂ (κ.map hj h.isOpenEmbedding_surface.injective) δ hδ hκ s₁]
  have hev : (fun y => ((p (l.toCover e (-(planeToComplex y).im, (planeToComplex y).re))).1)) =ᶠ[
      𝓝 (planeToComplex.symm (1 / 2))] fun y => (κ.map hj h.isOpenEmbedding_surface.injective).toFun
        (stripPoint δ (-(planeToComplex y).im, (planeToComplex y).re)) := by
    filter_upwards [((isOpen_stripSquare.preimage hR).preimage planeToComplex.continuous).mem_nhds
      (by rwa [mem_preimage, planeToComplex.apply_symm_apply])] with y hy
    rw [← h.proj_eq, h.toCover_eq l hy]
    exact hf _
  rw [show o.HasLocalSign _ _ s₁ ↔ o.HasLocalSign _ _ s₁ from
    ⟨fun h => h.congr hev, fun h => h.congr hev.symm⟩]

end StatementNotions.OpenModuli
