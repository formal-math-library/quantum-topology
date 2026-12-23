/-
The pull-back of an angular form by an immersion near a point of the diagonal.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.Manifold.AngularForm.Normalisation
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.GaugeFixing

/-!
# The angular pull-back at radius zero

At pairs which tend to an interior point of the diagonal with differences of size `r` and of
limiting direction `d`, the pull-back of the angular form by the immersion, times `r ^ n`, tends to
the polar extension at radius zero in the direction `d`.  For a radial weight and a vanishing
section this is odd or even in `d` as the round form, so the mean with the transpose has the same
limit.

## Main results

* `QuantisationTheory.BVBFV.tendsto_scaled_angularPullback`: the limit.
* `QuantisationTheory.BVBFV.tendsto_scaled_meanPullback`: the limit of the mean.
-/

open Set Filter Asymptotics
open scoped Manifold ContDiff Topology
open AngularForm BVBFV
open FieldTheoryResults.BVBFV (angularPullback mapDifference transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {N : ℕ} (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- **The limit at radius zero.** -/
theorem tendsto_scaled_angularPullback {σ : P.M} (hσ : (𝓡∂ (n + 1)).IsInteriorPoint σ)
    {T : Type*} {l : Filter T} {r : T → ℝ} (hr : ∀ᶠ a in l, 0 < r a) (hr0 : Tendsto r l (𝓝 0))
    {z w : T → (EuclideanSpace ℝ (Fin (n + 1)))}
    (hz : Tendsto z l (𝓝 (extChartAt (𝓡∂ (n + 1)) σ σ)))
    (hw : Tendsto w l (𝓝 (extChartAt (𝓡∂ (n + 1)) σ σ)))
    {d : (EuclideanSpace ℝ (Fin (n + 1)))} (hd : d ≠ 0)
    (hzw : Tendsto (fun a => (r a)⁻¹ • (z a - w a)) l (𝓝 d))
    {v : T → Fin n → (EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1)))}
    {v₀ : Fin n → (EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1)))}
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a => r a ^ n * Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ)
        (angularPullback A A.e A.e) (z a, w a) (v a)) l
      (𝓝 (A.polar σ
        ((0 : ℝ), extChartAt (𝓡∂ (n + 1)) σ σ, derivAt (𝓡∂ (n + 1)) A.e σ d)
        fun i => ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin (n + 1)))),
          derivAt (𝓡∂ (n + 1)) A.e σ ((v₀ i).1 - (v₀ i).2)))) := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I σ with hφ
  set G : (EuclideanSpace ℝ (Fin (n + 1))) → EuclideanSpace ℝ (Fin N) := A.e ∘ φ.symm with hG
  set L := derivAt I A.e σ with hL
  -- the immersion in the chart
  have hint : interior φ.target ∈ 𝓝 (φ σ) := interior_mem_nhds.2 (by
    have h := extChartAt_target_mem_nhdsWithin (I := I) σ
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hσ)] at h)
  have hGs : ContDiffOn ℝ ∞ G φ.target :=
    (A.contMDiff_e.comp_contMDiffOn (contMDiffOn_extChartAt_symm σ)).contDiffOn
  have hGd : HasFDerivAt G L (φ σ) :=
    ((A.contMDiff_e.mdifferentiableAt (by simp) : MDifferentiableAt I _ A.e σ).hasMFDerivAt.2
      ).hasFDerivAt (mem_interior_iff_mem_nhds.1 hσ)
  have hGat : ∀ {x}, x ∈ interior φ.target → ContDiffAt ℝ ∞ G x := fun hx =>
    hGs.contDiffAt (mem_interior_iff_mem_nhds.1 hx)
  have hstrict : HasStrictFDerivAt G L (φ σ) :=
    (hGat (mem_of_mem_nhds hint)).hasStrictFDerivAt' hGd (by simp)
  set W : T → EuclideanSpace ℝ (Fin N) := fun a => (r a)⁻¹ • (G (z a) - G (w a))
  have hW : Tendsto W l (𝓝 (L d)) := by
    have ho := (hstrict.isLittleO).comp_tendsto (hz.prodMk_nhds hw)
    have hO : (fun a => z a - w a) =O[l] r := by
      refine ((isBigO_refl r l).smul (hzw.isBigO_one ℝ)).congr' ?_ (by simp)
      filter_upwards [hr] with a ha
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have h0 : Tendsto (fun a => (r a)⁻¹ • (G (z a) - G (w a) - L (z a - w a))) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (ho.trans_isBigO hO).norm_left.tendsto_div_nhds_zero
      filter_upwards [hr] with a ha
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, ← div_eq_inv_mul]
      rfl
    have := h0.add ((L.continuous.tendsto d).comp hzw)
    simpa only [zero_add, W, Function.comp_def, map_smul, ← smul_add, sub_add_cancel] using this
  -- the point and the vectors of the polar extension
  set p : T → ℝ × ((EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin N)) := fun a =>
      (r a, w a, W a)
  set u : T → Fin n → ℝ × ((EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin N)) := fun a i
      =>
    (0, r a • (v a i).2, fderiv ℝ G (z a) (v a i).1 - fderiv ℝ G (w a) (v a i).2)
  have hp : Tendsto p l (𝓝 ((0 : ℝ), φ σ, L d)) := hr0.prodMk_nhds (hw.prodMk_nhds hW)
  have hfd : Tendsto (fderiv ℝ G) (𝓝 (φ σ)) (𝓝 L) := by
    rw [← hGd.fderiv]
    exact ((hGat (mem_of_mem_nhds hint)).fderiv_right (m := ∞) (by simp)).continuousAt
  have hu : Tendsto u l (𝓝 fun i => ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin (n + 1)))), L
      ((v₀ i).1 - (v₀ i).2))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
    · simpa using hr0.smul ((tendsto_pi_nhds.1 hv i).snd_nhds)
    · rw [map_sub]
      exact (((continuous_fst.clm_apply continuous_snd).tendsto (L, (v₀ i).1)).comp
        ((hfd.comp hz).prodMk_nhds (tendsto_pi_nhds.1 hv i).fst_nhds)).sub
          (((continuous_fst.clm_apply continuous_snd).tendsto (L, (v₀ i).2)).comp
            ((hfd.comp hw).prodMk_nhds (tendsto_pi_nhds.1 hv i).snd_nhds))
  have hdom0 : ((0 : ℝ), φ σ, L d) ∈ A.polarDomain σ := by
    refine ⟨φ.map_source (mem_extChartAt_source σ), ?_⟩
    show A.proj (φ.symm (φ σ)) (L d) ≠ 0
    rw [φ.left_inv (mem_extChartAt_source σ), hL, A.proj_mfderiv]
    exact (map_ne_zero_iff _ (A.injective_mfderiv σ)).2 hd
  have hopen : ∀ᶠ a in l, p a ∈ A.polarDomain σ := by
    have hc : ContinuousWithinAt (fun q : ℝ × ((EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ
        (Fin N)) =>
        A.proj (φ.symm q.2.1) q.2.2) {q | q.2.1 ∈ φ.target} ((0 : ℝ), φ σ, L d) := by
      refine ((A.contMDiff_proj.continuous.comp_continuousOn (continuousOn_extChartAt_symm σ)).comp
          (continuous_fst.comp continuous_snd).continuousOn
        (fun q hq => hq)).clm_apply (continuous_snd.comp continuous_snd).continuousOn _ hdom0.1
    have ht : ∀ᶠ a in l, p a ∈ {q : ℝ × ((EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ
        (Fin N)) | q.2.1 ∈ φ.target} :=
      (hw.eventually hint).mono fun a ha => show w a ∈ φ.target from interior_subset ha
    exact ht.and ((hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, ht⟩)).eventually
      (isOpen_ne.mem_nhds hdom0.2))
  have hlim : Tendsto (fun a => A.polar σ (p a) (u a)) l
      (𝓝 (A.polar σ ((0 : ℝ), φ σ, L d) fun i => ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin (n + 1)))), L
          ((v₀ i).1 - (v₀ i).2)))) :=
    (((A.contDiffOn_polar σ).continuousOn _ hdom0).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hp, hopen⟩)).eval hu
  refine hlim.congr' ?_
  filter_upwards [hopen, hr, hz.eventually hint, hw.eventually hint] with a hdom ha hza hwa
  set II := I.prod I
  have htgt : (z a, w a) ∈ (extChartAt II (σ, σ)).target := by
    rw [extChartAt_prod, PartialEquiv.prod_target]
    exact ⟨interior_subset hza, interior_subset hwa⟩
  have hs : (extChartAt II (σ, σ)).symm (z a, w a) = (φ.symm (z a), φ.symm (w a)) := by
    rw [extChartAt_prod]
    rfl
  have hmd : MDifferentiableAt II (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference A.e A.e)
      ((extChartAt II (σ, σ)).symm (z a, w a)) :=
    (FieldTheoryResults.BVBFV.contMDiff_mapDifference A.contMDiff_e A.contMDiff_e _).mdifferentiableAt
      (by simp)
  have hsrc : mapDifference A.e A.e ((extChartAt II (σ, σ)).symm (z a, w a)) ∈
      (extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (σ, 0)).source := by
    rw [extChartAt_prod, PartialEquiv.prod_source, hs]
    exact ⟨φ.map_target (interior_subset hwa), by simp [chartAt_self_eq]⟩
  rw [angularPullback, formInChartB_pullback_apply_eq htgt hsrc hmd,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, A.polar_eq σ hdom ha 0,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  set K : (EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1))) →
      (EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin N) := fun q => (q.2, G q.1 - G q.2)
  have hK : HasFDerivAt K ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))).prod
      ((fderiv ℝ G (z a)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1)))) -
        (fderiv ℝ G (w a)).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace ℝ (Fin (n + 1)))))) (z a, w a) :=
    by
    have h1 : HasFDerivAt G (fderiv ℝ G (z a)) (z a) :=
      ((hGat hza).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt G (fderiv ℝ G (w a)) (w a) :=
      ((hGat hwa).differentiableAt (by simp)).hasFDerivAt
    exact (hasFDerivAt_snd (p := (z a, w a))).prodMk
      ((HasFDerivAt.comp (f := Prod.fst) (z a, w a) h1 hasFDerivAt_fst).fun_sub
        (HasFDerivAt.comp (f := Prod.snd) (z a, w a) h2 hasFDerivAt_snd))
  have hev : (extChartAt (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (σ, 0) ∘ mapDifference A.e A.e ∘
      (extChartAt II (σ, σ)).symm) =ᶠ[𝓝 (z a, w a)] K := by
    filter_upwards [(continuous_snd.continuousAt (x := (z a, w a))).preimage_mem_nhds
      (isOpen_interior.mem_nhds hwa)] with q hq
    simp only [Function.comp_apply, extChartAt_prod, mapDifference, PartialEquiv.prod_coe,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, K, G]
    exact Prod.ext (φ.right_inv (interior_subset hq)) rfl
  have hrange : range II ∈ 𝓝 (z a, w a) := by
    refine mem_of_superset (prod_mem_nhds (isOpen_interior.mem_nhds hza)
      (isOpen_interior.mem_nhds hwa)) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [show range II = range I ×ˢ range I from I.range_prod]
    exact ⟨extChartAt_target_subset_range σ (interior_subset hx),
      extChartAt_target_subset_range σ (interior_subset hy)⟩
  rw [fderivWithin_of_mem_nhds hrange, hev.fderiv_eq, hK.fderiv, hev.self_of_nhds,
    show r a • W a = G (z a) - G (w a) by simp [W, smul_smul, ha.ne']]
  set F := Manifold.formInChartB (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (σ, 0) A.angular
    (w a, G (z a) - G (w a))
  have hvec : ∀ i, fderiv ℝ (fun q : ℝ × ((EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ
      (Fin N)) => (q.2.1, q.1 • q.2.2))
      (p a) (u a i) = r a • ((v a i).2,
        fderiv ℝ G (z a) (v a i).1 - fderiv ℝ G (w a) (v a i).2) := fun i => by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := p a)).fst.prodMk
      ((hasFDerivAt_fst (p := p a)).fun_smul (hasFDerivAt_snd (p := p a)).snd)
    rw [h.fderiv]
    simp [u, p]
  refine (congrArg F (funext hvec)).trans (((F.toAlternatingMap.map_smul_univ (fun _ => r a)
    fun i => ((v a i).2, fderiv ℝ G (z a) (v a i).1 - fderiv ℝ G (w a) (v a i).2))).trans ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

/-- The transpose read in a chart. -/
theorem formInChartB_transposeForm {k : ℕ} (α : P.PairForm k) (σ : P.M)
    {z w : (EuclideanSpace ℝ (Fin (n + 1)))} (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) σ).target)
    (hw : w ∈ (extChartAt (𝓡∂ (n + 1)) σ).target)
    (v : Fin k → (EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1)))) :
    Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ) (transposeForm α) (z, w) v =
      Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ) α (w, z)
        fun i => (v i).swap := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set Sw : (EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1))) :=
    (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)
  have ht : (z, w) ∈ (extChartAt II (σ, σ)).target := by
    rw [extChartAt_prod, PartialEquiv.prod_target]
    exact ⟨hz, hw⟩
  have hr : (z, w) ∈ range II := extChartAt_target_subset_range _ ht
  have hev : (extChartAt II (σ, σ) ∘ Prod.swap ∘ (extChartAt II (σ, σ)).symm)
      =ᶠ[𝓝[range II] (z, w)] Sw := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem ht] with p hp
    simp only [II, extChartAt_prod] at hp ⊢
    exact Prod.ext ((extChartAt (𝓡∂ (n + 1)) σ).right_inv hp.2)
      ((extChartAt (𝓡∂ (n + 1)) σ).right_inv hp.1)
  have hs : Prod.swap ((extChartAt II (σ, σ)).symm (z, w)) ∈ (extChartAt II (σ, σ)).source := by
    simp only [II, extChartAt_prod]
    exact ⟨(extChartAt (𝓡∂ (n + 1)) σ).map_target hw, (extChartAt (𝓡∂ (n + 1)) σ).map_target hz⟩
  rw [transposeForm, formInChartB_pullback_apply_eq (y₀ := (σ, σ)) ht hs
      ((FieldTheoryResults.BVBFV.contMDiff_swap _).mdifferentiableAt (by simp)) α,
    hev.fderivWithin_eq_of_mem hr, Sw.differentiableAt.fderivWithin (II.uniqueDiffOn _ hr),
    ContinuousLinearMap.fderiv, hev.self_of_nhdsWithin hr]
  rfl

/-- At radius zero the polar extension of a radial weight without section is odd or even as the
round form. -/
theorem polar_zero_neg {y : P.M} (hs : A.s y = 0) (hg : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)
    {d : (EuclideanSpace ℝ (Fin (n + 1)))} (hd : d ≠ 0)
        (η : Fin n → (EuclideanSpace ℝ (Fin (n + 1)))) :
    A.polar y ((0 : ℝ), extChartAt (𝓡∂ (n + 1)) y y, derivAt (𝓡∂ (n + 1)) A.e y (-d))
        (fun i => ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin (n + 1)))),
          derivAt (𝓡∂ (n + 1)) A.e y (-η i))) =
      (-1 : ℝ) ^ (n + 1) *
        A.polar y ((0 : ℝ), extChartAt (𝓡∂ (n + 1)) y y, derivAt (𝓡∂ (n + 1)) A.e y d)
          fun i => ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin (n + 1)))),
            derivAt (𝓡∂ (n + 1)) A.e y (η i)) := by
  rw [A.polar_zero_apply y (neg_ne_zero.2 hd) fun i => -η i, A.polar_zero_apply y hd η]
  have hdens : ∀ b, A.density y (-b) = A.density y b := fun b => by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [weight]
    congr 1
    refine hg _ _ ?_
    rw [show (A.jet y).2.2.1 = 0 from hs, map_neg, sub_zero, sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h0 : inner ℝ (derivAt (𝓡∂ (n + 1)) A.e y b) (normalPart (A.jet y) x) = 0 :=
      (real_inner_comm _ _).trans (inner_sub_rangeProj (A.derivAt_mem_immersive y) x b)
    rw [norm_add_sq_real, norm_add_sq_real, inner_neg_left, h0, norm_neg, neg_zero]
  have hcons : (Fin.cons (-d) fun i => -η i : Fin (n + 1) → (EuclideanSpace ℝ (Fin (n + 1)))) =
      fun i => (-1 : ℝ) • (Fin.cons d η : Fin (n + 1) → (EuclideanSpace ℝ (Fin (n + 1)))) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  simp only [smul_neg, hdens]
  rw [hcons, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- **The limit of the mean at radius zero.** -/
theorem tendsto_scaled_meanPullback {σ : P.M} (hσ : (𝓡∂ (n + 1)).IsInteriorPoint σ)
    (hs : A.s σ = 0) (hg : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)
    {T : Type*} {l : Filter T} {r : T → ℝ} (hr : ∀ᶠ a in l, 0 < r a) (hr0 : Tendsto r l (𝓝 0))
    {z w : T → (EuclideanSpace ℝ (Fin (n + 1)))}
    (hz : Tendsto z l (𝓝 (extChartAt (𝓡∂ (n + 1)) σ σ)))
    (hw : Tendsto w l (𝓝 (extChartAt (𝓡∂ (n + 1)) σ σ)))
    {d : (EuclideanSpace ℝ (Fin (n + 1)))} (hd : d ≠ 0)
    (hzw : Tendsto (fun a => (r a)⁻¹ • (z a - w a)) l (𝓝 d))
    {v : T → Fin n → (EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1)))}
    {v₀ : Fin n → (EuclideanSpace ℝ (Fin (n + 1))) × (EuclideanSpace ℝ (Fin (n + 1)))}
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a => r a ^ n * Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (σ, σ)
        (meanPullback A A.e A.e) (z a, w a) (v a)) l
      (𝓝 (A.polar σ
        ((0 : ℝ), extChartAt (𝓡∂ (n + 1)) σ σ, derivAt (𝓡∂ (n + 1)) A.e σ d)
        fun i => ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin (n + 1)))),
          derivAt (𝓡∂ (n + 1)) A.e σ ((v₀ i).1 - (v₀ i).2)))) := by
  have h1 := tendsto_scaled_angularPullback A hσ hr hr0 hz hw hd hzw hv
  have h2 := tendsto_scaled_angularPullback A hσ hr hr0 hw hz (neg_ne_zero.2 hd)
    (by simpa only [← neg_sub (z _) (w _), smul_neg] using hzw.neg)
    (tendsto_pi_nhds.2 fun i =>
      (continuous_swap.tendsto _).comp (tendsto_pi_nhds.1 hv i) :
      Tendsto (fun a i => (v a i).swap) l (𝓝 fun i => (v₀ i).swap))
  simp only [Prod.fst_swap, Prod.snd_swap] at h2
  have hη : (fun i => ((0 : ℝ), (0 : (EuclideanSpace ℝ (Fin (n + 1)))),
      derivAt (𝓡∂ (n + 1)) A.e σ ((v₀ i).2 - (v₀ i).1))) = fun i => ((0 : ℝ),
        (0 : (EuclideanSpace ℝ (Fin (n + 1)))),
        derivAt (𝓡∂ (n + 1)) A.e σ (-((v₀ i).1 - (v₀ i).2))) :=
    funext fun i => by rw [neg_sub]
  rw [hη, polar_zero_neg A hs hg hd] at h2
  have hint : interior (extChartAt (𝓡∂ (n + 1)) σ).target ∈
      𝓝 (extChartAt (𝓡∂ (n + 1)) σ σ) := interior_mem_nhds.2 (by
    have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) σ
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hσ)] at h)
  have hsq : ((-1 : ℝ) ^ (n + 1)) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  have h := (h1.add (h2.const_mul ((-1 : ℝ) ^ (n + 1)))).const_mul (2⁻¹ : ℝ)
  rw [← mul_assoc ((-1 : ℝ) ^ (n + 1)), hsq, one_mul] at h
  have hlim : ∀ x : ℝ, 2⁻¹ * (x + x) = x := fun x => by ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [hz.eventually hint, hw.eventually hint] with a hza hwa
  have ht := formInChartB_transposeForm (angularPullback A A.e A.e) σ
    (show z a ∈ _ from interior_subset hza) (show w a ∈ _ from interior_subset hwa) (v a)
  rw [← ht]
  show _ = r a ^ n * (2⁻¹ * (_ + (-1) ^ (n + 1) * _))
  ring!

end QuantisationTheory.BVBFV

end
