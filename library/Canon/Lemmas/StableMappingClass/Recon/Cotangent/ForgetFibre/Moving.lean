/-
Moving one point of a stable curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PointMove
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Descent
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CoordinateSystem

/-!
# Moving one point

A nearly conformal diffeomorphism of the normalisations which carries the node pairs and the
marked points is a deformation.  A point off a finite set of a surface is carried to each nearby
point by such a diffeomorphism that fixes the finite set.

## Main results

* `StableMappingClass.Recon.isDeformationWithin_of_diffeomorphism`: the deformation.
* `StableMappingClass.Recon.exists_movingPoint`: the diffeomorphisms.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- A nearly conformal diffeomorphism carrying nodes and marks is a deformation. -/
theorem isDeformationWithin_of_diffeomorphism {C D : StableNodalCurve g n}
    (e : C.carrier ≃ₜ D.carrier) (he : Sym2.map e '' C.nodePairs = D.nodePairs)
    (hm : ∀ i, D.mark i = e (C.mark i)) {ε : ℝ} {K : Set C.carrier}
    (hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e) (hd : HasDilatationLE e K ε) :
    C.IsDeformationWithin K ε D := by
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_homeomorph_glued e he
  refine ⟨(Φ.symm : C(D.Glued, C.Glued)), Φ.symm.surjective, fun i => ?_, fun q hq => ?_,
    Φ.symm.injective.injOn, fun p hp => ?_, univ, e, isOpen_univ, subset_univ _, hc.contMDiffOn,
    fun x _ => ?_, fun x hx L hL => hd x hx L hL⟩
  · show Φ.symm (D.toGlued (D.mark i)) = _
    rw [Φ.symm_apply_eq, hΦ, hm]
  · obtain ⟨p, hp, rfl⟩ := hΦn.symm.subset hq
    show Φ.symm (Φ p) ∈ C.nodeSet
    rwa [Φ.symm_apply_apply]
  · refine Or.inl ⟨Φ p, hΦn.subset (mem_image_of_mem _ hp), ?_⟩
    ext q
    exact Φ.symm_apply_eq
  · show Φ.symm (D.toGlued (e x)) = C.toGlued x
    rw [Φ.symm_apply_eq, hΦ]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **Moving a point**: near a point off a finite set all points are its images under nearly
conformal diffeomorphisms fixing the set. -/
theorem exists_movingPoint {S : Set X} (hS : S.Finite) {x : X} (hx : x ∉ S) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 x, ∃ H : X ≃ₜ X, H x = u ∧ (∀ s ∈ S, H s = s) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H ∧ HasDilatationLE H univ ε := by
  classical
  have := hS.to_subtype
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem (p := fun o : Option S => o.elim x Subtype.val)
    (by
      rintro (_ | a) (_ | b) h
      exacts [rfl, absurd b.2 (fun hb => hx (by rw [show x = b.1 from h]; exact hb)),
        absurd a.2 (fun ha => hx (by rw [← show a.1 = x from h]; exact ha)),
        congrArg some (Subtype.ext h)])
  obtain ⟨hmax, hxs, hx0, hT⟩ := hz.1 none
  change x ∈ (z none).source at hxs
  change z none x = 0 at hx0
  set c := z none
  obtain ⟨T, hTm⟩ := exists_pointMove (fun _ : Unit => (0 : ℂ)) (η := 1 / 4) (by norm_num)
    Subsingleton.pairwise
  obtain ⟨δ, hδ, hmove⟩ := hTm ε hε
  have hev : ∀ᶠ u in 𝓝 x, u ∈ c.source ∧ ‖c u‖ ≤ δ := by
    filter_upwards [c.open_source.mem_nhds hxs,
      (c.continuousAt hxs).preimage_mem_nhds (closedBall_mem_nhds (c x) hδ)] with u hu hu'
    exact ⟨hu, by simpa [hx0] using hu'⟩
  filter_upwards [hev] with u ⟨hus, huδ⟩
  obtain ⟨τ, -, hτd, hτε, hτtr, hτid, -⟩ := hmove (fun _ => c u) fun _ => by simpa using huδ
  have hτ0 : τ 0 = c u := by
    simpa using hτtr () 0 (mem_closedBall_self (by norm_num))
  have hτid' : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → τ w = w := fun w hw => hτid w fun _ => by
    norm_num at hw ⊢
    exact hw
  have hτball : ∀ w, ‖w‖ < 1 / 2 → ‖τ w‖ < 1 / 2 := fun w hw => by
    by_contra! h
    have := τ.injective (hτid' _ h)
    rw [this] at h
    linarith
  -- the disc and the map
  set B := c.symm '' ball 0 1 with hB
  set A := c.symm '' closedBall 0 (1 / 2) with hA
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ c.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hT
  have hBo : IsOpen B :=
    c.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hT)
  have hAc : IsClosed A := ((isCompact_closedBall _ _).image_of_continuousOn
    (c.symm.continuousOn.mono hsub)).isClosed
  have hAB : A ⊆ B := image_mono (closedBall_subset_ball (by norm_num))
  have hmaps : ∀ (σ : ℂ ≃ₜ ℂ), (∀ w, 1 / 2 ≤ ‖w‖ → σ w = w) → ∀ w, ‖w‖ < 1 → ‖σ w‖ < 1 := by
    intro σ hσ w hw
    by_contra! h
    have := σ.injective (hσ _ (le_trans (by norm_num) h))
    rw [this] at h
    linarith
  let ext' : (ℂ ≃ₜ ℂ) → X → X := fun σ y => if y ∈ B then c.symm (σ (c y)) else y
  have hBmem : ∀ y, y ∈ B → y ∈ c.source ∧ ‖c y‖ < 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' := hT (ball_subset_closedBall hw)
    exact ⟨c.map_target hw', by rw [c.right_inv hw']; exact mem_ball_zero_iff.1 hw⟩
  have hoff : ∀ (σ : ℂ ≃ₜ ℂ), (∀ w, 1 / 2 ≤ ‖w‖ → σ w = w) → ∀ y ∉ A, ext' σ y = y := by
    intro σ hσ y hy
    by_cases hyB : y ∈ B
    · obtain ⟨hys, -⟩ := hBmem y hyB
      have h2 : 1 / 2 ≤ ‖c y‖ := by
        by_contra! h
        exact hy ⟨c y, mem_closedBall_zero_iff.2 h.le, c.left_inv hys⟩
      simp only [ext', if_pos hyB, hσ _ h2, c.left_inv hys]
    · exact if_neg hyB
  have hcomp : ∀ (σ σ' : ℂ ≃ₜ ℂ), (∀ w, 1 / 2 ≤ ‖w‖ → σ w = w) → (∀ w, σ' (σ w) = w) → ∀ y,
      ext' σ' (ext' σ y) = y := by
    intro σ σ' hσ hσ' y
    by_cases hyB : y ∈ B
    · obtain ⟨hys, hy1⟩ := hBmem y hyB
      have h1 := hmaps σ hσ _ hy1
      have hmem : c.symm (σ (c y)) ∈ B := mem_image_of_mem _ (mem_ball_zero_iff.2 h1)
      simp only [ext', if_pos hyB, if_pos hmem,
        c.right_inv (hT (mem_closedBall_zero_iff.2 h1.le)), hσ', c.left_inv hys]
    · simp only [ext', if_neg hyB]
  have hcont : ∀ (σ : ℂ ≃ₜ ℂ), (∀ w, 1 / 2 ≤ ‖w‖ → σ w = w) → Continuous (ext' σ) := by
    intro σ hσ
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hyA : y ∈ A
    · have hyB := hAB hyA
      obtain ⟨hys, hy1⟩ := hBmem y hyB
      refine ContinuousAt.congr (f := fun w => c.symm (σ (c w))) ?_
        (eventually_of_mem (hBo.mem_nhds hyB) fun w hw => (if_pos hw).symm)
      exact ContinuousAt.comp' (c.continuousAt_symm (hT (mem_closedBall_zero_iff.2
        (hmaps σ hσ _ hy1).le))) (ContinuousAt.comp' σ.continuous.continuousAt (c.continuousAt hys))
    · exact continuousAt_id.congr
        (eventually_of_mem (hAc.isOpen_compl.mem_nhds hyA) fun w hw => (hoff σ hσ w hw).symm)
  have hinv : ∀ w, 1 / 2 ≤ ‖w‖ → τ.symm w = w := fun w hw =>
    τ.symm_apply_eq.2 (hτid' w hw).symm
  let H : X ≃ₜ X :=
    { toFun := ext' τ
      invFun := ext' τ.symm
      left_inv := hcomp τ τ.symm hτid' τ.symm_apply_apply
      right_inv := hcomp τ.symm τ hinv τ.apply_symm_apply
      continuous_toFun := hcont τ hτid'
      continuous_invFun := hcont τ.symm hinv }
  have hH : ⇑H = ext' τ := rfl
  have hc' := contMDiffOn_of_mem_maximalAtlas hmax
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas hmax
  have hcR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c c.source :=
    (contMDiffOn_real_of_mdifferentiableOn c.open_source
      (hc'.mdifferentiableOn (by simp))).of_le (by exact_mod_cast le_top)
  have hcsR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm c.target :=
    (contMDiffOn_real_of_mdifferentiableOn c.open_target
      (hcs.mdifferentiableOn (by simp))).of_le (by exact_mod_cast le_top)
  have hτR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 τ :=
    contMDiff_iff_contDiff.2 (hτd.of_le (by exact_mod_cast le_top))
  refine ⟨H, ?_, fun s hs => ?_, fun y => ?_, ?_⟩
  · have hxB : x ∈ B := hAB ⟨0, mem_closedBall_self (by norm_num), by rw [← hx0, c.left_inv hxs]⟩
    rw [hH]
    simp only [ext', if_pos hxB, hx0, hτ0, c.left_inv hus]
  · refine hoff τ hτid' s fun hsA => disjoint_left.1 (hz.2 (Option.some_ne_none ⟨s, hs⟩).symm)
      (image_mono (closedBall_subset_closedBall (by norm_num)) hsA) ?_
    exact ⟨0, mem_closedBall_self zero_le_one,
      by rw [← (hz.1 (some ⟨s, hs⟩)).2.2.1, (z _).left_inv (hz.1 _).2.1]; rfl⟩
  · by_cases hyA : y ∈ A
    · have hyB := hAB hyA
      obtain ⟨hys, hy1⟩ := hBmem y hyB
      refine ContMDiffAt.congr_of_eventuallyEq ?_
        (eventually_of_mem (hBo.mem_nhds hyB) fun w hw => (if_pos hw : ext' τ w = _))
      exact (hcsR.contMDiffAt (c.open_target.mem_nhds (hT (mem_closedBall_zero_iff.2
        (hmaps τ hτid' _ hy1).le)))).comp y
          ((hτR _).comp y (hcR.contMDiffAt (c.open_source.mem_nhds hys)))
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (eventually_of_mem (hAc.isOpen_compl.mem_nhds hyA) fun w hw => hoff τ hτid' w hw)
  · intro y _ L hL
    by_cases hyA : y ∈ A
    · have hyB := hAB hyA
      obtain ⟨hys, hy1⟩ := hBmem y hyB
      have hτy : τ (c y) ∈ c.target := hT (mem_closedBall_zero_iff.2 (hmaps τ hτid' _ hy1).le)
      have d1 : HasDilatationLE c {y} 0 := hasDilatationLE_of_leftInverse le_rfl
        (fun w hw => by
          rw [mem_singleton_iff.1 hw]
          exact (hc'.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_source.mem_nhds hys))
        (fun w hw => by
          rw [mem_singleton_iff.1 hw]
          exact (hcs.mdifferentiableOn (by simp)).mdifferentiableAt
            (c.open_target.mem_nhds (c.map_source hys)))
        fun w hw => by
          rw [mem_singleton_iff.1 hw]
          exact eventually_of_mem (c.open_source.mem_nhds hys) fun v hv => c.left_inv hv
      have d3 : HasDilatationLE c.symm {τ (c y)} 0 := hasDilatationLE_of_leftInverse le_rfl
        (fun w hw => by
          rw [mem_singleton_iff.1 hw]
          exact (hcs.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_target.mem_nhds hτy))
        (fun w hw => by
          rw [mem_singleton_iff.1 hw]
          exact (hc'.mdifferentiableOn (by simp)).mdifferentiableAt
            (c.open_source.mem_nhds (c.map_target hτy)))
        fun w hw => by
          rw [mem_singleton_iff.1 hw]
          exact eventually_of_mem (c.open_target.mem_nhds hτy) fun v hv => c.right_inv hv
      have dc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c y :=
        (hcR.contMDiffAt (c.open_source.mem_nhds hys)).mdifferentiableAt one_ne_zero
      have dτ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ (c y) :=
        (hτR _).mdifferentiableAt one_ne_zero
      have d12 : HasDilatationLE (τ ∘ c) {y} ε := by
        simpa using (hτε.mono (subset_univ _) le_rfl : HasDilatationLE τ (c '' {y}) ε).comp d1
          (fun w hw => by rw [mem_singleton_iff.1 hw]; exact dc)
          (fun w hw => by rw [mem_singleton_iff.1 hw]; exact dτ) (by simp)
      have d123 : HasDilatationLE (c.symm ∘ τ ∘ c) {y} ε := by
        simpa using (d3.mono (by simp) le_rfl :
          HasDilatationLE c.symm ((τ ∘ c) '' {y}) 0).comp d12
          (fun w hw => by rw [mem_singleton_iff.1 hw]; exact dτ.comp y dc)
          (fun w hw => by
            rw [mem_singleton_iff.1 hw]
            exact (hcsR.contMDiffAt (c.open_target.mem_nhds hτy)).mdifferentiableAt one_ne_zero)
          (by simp)
      refine d123 y rfl L (hL.trans ?_)
      exact Filter.EventuallyEq.mfderiv_eq
        (eventually_of_mem (hBo.mem_nhds hyB) fun w hw => (if_pos hw : ext' τ w = _))
    · have d : HasDilatationLE (id : X → X) {y} ε :=
        hasDilatationLE_of_isOpenEmbedding mdifferentiable_id IsOpenEmbedding.id _ hε.le
      refine d y rfl L (hL.trans ?_)
      exact Filter.EventuallyEq.mfderiv_eq
        (eventually_of_mem (hAc.isOpen_compl.mem_nhds hyA) fun w hw => hoff τ hτid' w hw)

end StableMappingClass.Recon
