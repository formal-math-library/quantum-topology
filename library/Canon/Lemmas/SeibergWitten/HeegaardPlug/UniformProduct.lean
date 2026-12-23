/-
Fields of the plug with thin handles are products between the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# Products between the handles

Let the handles of fields of the plug shrink to points. Then the almost complex structures are
products at all points of the pages whose times are not near those of the handles, if the handles
are small. Near the basepoint this follows from the structure outside the plug.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsProductAt.comp`: products in other holomorphic
  coordinates.
* `SeibergWitten.HeegaardPlug.IsThinning.eventually_isProductAt`: products between the handles.
-/

open Complex EmbeddedContact.Flat Filter Manifold Metric SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M}

namespace ExactField.IsProductAt

variable {F G : ExactField o} {h : S → ℝ} {f : S × ℝ → M} {q : S × ℝ}

/-- The structure at a point depends on the field and its frame at this point. -/
theorem congr (hF : F.IsProductAt h f q) (hG : G.form = F.form)
    (he : ∀ k, G.frame k (f q) = F.frame k (f q)) : G.IsProductAt h f q where
  contMDiffAt := hF.contMDiffAt
  mfderiv_apply := by
    simp only [hF.mfderiv_apply, vector, he, field_eq hG he]
  leftMul_apply w := (DFunLike.congr_fun (leftMul_congr he (field_eq hG he)) _).trans
    (hF.leftMul_apply w)

/-- **Products in other holomorphic coordinates.** -/
theorem comp {h' : ℂ → ℝ} {f' : ℂ × ℝ → M} {φ : S → ℂ} (hF : F.IsProductAt h' f' (φ q.1, q.2))
    (hf' : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f' (φ q.1, q.2))
    (hφ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ φ q.1) (hh : h =ᶠ[𝓝 q.1] h' ∘ φ)
    (hf : f =ᶠ[𝓝 q] fun p => f' (φ p.1, p.2)) : F.IsProductAt h f q := by
  obtain ⟨A, hA⟩ := exists_hasMFDerivAt (hφ.mdifferentiableAt (by simp))
  have hφ' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ q.1 := ⟨hφ.1, hφ.2.restrict_scalars ℝ⟩
  have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (Prod.map φ id) q
      ((A.restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
    have h1 := hA.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) q.2)
    rw [hA.mfderiv, mfderiv_id] at h1
    exact h1
  have h2 := (hf'.hasMFDerivAt.comp q h1).congr_of_eventuallyEq hf
  have h3 := ((hF.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp q.1
    hA).congr_of_eventuallyEq hh
  refine ⟨(hF.contMDiffAt.comp q.1 hφ').congr_of_eventuallyEq hh, ?_, fun w => ?_⟩
  · rw [h2.mfderiv, hf.self_of_nhds, ← hF.mfderiv_apply]
    exact congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f' (φ q.1, q.2))
      (Prod.ext (map_zero A) rfl)
  · have h4 := hF.leftMul_apply (A w)
    have h5 : A (I * w) = I * A w := A.map_smul I w
    rw [h2.mfderiv, h3.mfderiv, hf.self_of_nhds]
    refine h4.trans ?_
    rw [← h5]
    rfl

end ExactField.IsProductAt

variable {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}

/-- Near the basepoint the fields of the plug are products. -/
theorem PlugField.isProductAt_symm {thin : Set (S × ℝ)} {T L : ℝ} (F : PlugField o ι a b c thin T L)
    (hT : 6 < T) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ < 1) {t : ℝ} (ht : t ∈ Ioo 1 2) :
    F.IsProductAt F.height F.page (c.symm w, t) := by
  have h1 : w ∈ c.target := hct (mem_closedBall_zero_iff.2 (hw.le.trans one_le_two))
  have hcw : c (c.symm w) = w := c.right_inv h1
  have h2 : c.source ∈ 𝓝 (c.symm w) := c.open_source.mem_nhds (c.map_target h1)
  have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ c (c.symm w) :=
    ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt h2).of_le (by simp)
  have h4 : ∀ᶠ p in 𝓝 (c.symm w), c.symm (c p) = p ∧ c p ≠ 0 ∧ ‖c p‖ < 1 := by
    have h4 : ContinuousAt c (c.symm w) := h3.continuousAt
    filter_upwards [h2, h4.eventually_ne (hcw.symm ▸ h0),
      h4.norm.eventually_lt continuousAt_const (by rwa [hcw])] with p h5 h6 h7
      using ⟨c.left_inv h5, h6, h7⟩
  have h5 : (w⁻¹, t) ∈ F.back.source :=
    F.mem_back_source h0 hw ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h6 : ((c (c.symm w))⁻¹, t) ∈ F.back.source := by rwa [hcw]
  refine .comp (φ := fun p => (c p)⁻¹) (F.isProductAt_back _ h6)
    (F.isSmoothChart_back.mdifferentiable.mdifferentiableAt h6)
    ((contDiffAt_inv ℂ (hcw.symm ▸ h0)).contMDiffAt.comp _ h3) ?_ ?_
  · filter_upwards [h4] with p ⟨h7, h8, h9⟩
    have h10 : c (c.symm 0) = 0 := c.right_inv (hct (mem_closedBall_self zero_le_two))
    have h11 := F.height_symm hT h8 h9 (t := 3 / 2) (mem_page_source_of_mem_Ioo
      (fun h => h8 ((congrArg c (h7.symm.trans h)).trans h10)) ⟨by norm_num, by norm_num⟩)
    rwa [h7] at h11
  · filter_upwards [continuousAt_fst.eventually h4, continuousAt_snd.eventually
      (Ioo_mem_nhds ht.1 ht.2)] with p ⟨h7, h8, h9⟩ h10
    have h11 := F.page_eq_back _ h8 h9 p.2 ⟨by linarith [h10.1], by linarith [h10.2]⟩
    rwa [h7] at h11

variable [CompactSpace S] {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L}

/-- Between the handles the fields are products for large `n`. -/
theorem IsThinning.eventually_isProductAt_of_subset (hF : IsThinning F) (hT : 6 < T)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      (F n).IsProductAt (F 0).height (F 0).page q := by
  -- the points off a disc about the basepoint
  set K : Set (S × ℝ) := (c.symm '' ball 0 1)ᶜ ×ˢ Icc (1 + ε) (2 - ε)
  have hK : IsCompact K := (c.symm.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_ball one_le_two).trans (ball_subset_closedBall.trans
      hct))).isClosed_compl.isCompact.prod isCompact_Icc
  have h1 (q : S × ℝ) (hq : q ∈ K) : ∀ᶠ r in atTop ×ˢ 𝓝 q,
      (F r.1).IsProductAt (F 0).height (F 0).page r.2 := by
    have hqs : q ∈ (F 0).page.source := PlugField.mem_page_source_of_mem_Ioo
      (fun h => hq.1 ⟨0, by simp, h.symm⟩) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    obtain ⟨N, hN⟩ := hF.exists_frame_eq _ (.inl (.inl ((F 0).page.map_source hqs)))
    obtain ⟨m, hm, hmN⟩ := ((hF.eventually_notMem q hqs).and (eventually_ge_atTop N)).exists
    filter_upwards [(eventually_ge_atTop N).prod_mk ((((F 0).page.continuousAt hqs).eventually
      hN).and (inter_mem hm ((F 0).page.open_source.mem_nhds hqs)))] with r ⟨h2, h3, h4, h5⟩
    have h6 := (F m).isProductAt_page r.2 (by rwa [hF.page_eq]) h4
    rw [hF.page_eq, hF.height_eq] at h6
    exact h6.congr (by rw [hF.form_eq, hF.form_eq m]) fun k =>
      (h3 r.1 h2 k).trans (h3 m hmN k).symm
  have h2 : ∀ᶠ r in atTop ×ˢ 𝓝ˢ K, (F r.1).IsProductAt (F 0).height (F 0).page r.2 :=
    hK.mem_prod_nhdsSet_of_forall h1
  filter_upwards [h2.curry] with n hn q hq ht
  by_cases hqc : q.1 ∈ c.symm '' ball 0 1
  · obtain ⟨w, hw, hwq⟩ := hqc
    rw [(F 0).page_source] at hq
    have h3 := (F n).isProductAt_symm hT hc hct (t := q.2) (fun h => hq.1 (by rw [← hwq, h]; rfl))
      (mem_ball_zero_iff.1 hw) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [hwq, hF.page_eq, hF.height_eq] at h3
  · exact hn.self_of_nhdsSet q ⟨hqc, Ioo_subset_Icc_self ht⟩

/-- **Between the handles** the fields of a Heegaard diagram are products for large `n`. -/
theorem IsThinning.eventually_isProductAt (hF : IsThinning F) (hD : IsPlugDiagram a b c T) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      (F n).IsProductAt (F 0).height (F 0).page q :=
  hF.eventually_isProductAt_of_subset hD.lt hD.mem_maximalAtlas hD.closedBall_subset hε

end SeibergWitten.HeegaardPlug
