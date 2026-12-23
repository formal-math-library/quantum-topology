import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles

/-!
# Collar charts at handles

The chart about a handle of a filling, read back in the piece: a partial diffeomorphism from part
of the box into the manifold of the piece in which the piece is the outside of the unit cylinder,
its edge the cylinder and the suture function has the sign of the level there.

## Main definitions

* `Canon.Sutured.IsCollarChart`

## Main results

* `Canon.Sutured.IsFilling.exists_collarCharts`
* `Canon.Sutured.IsCollarChart.exists_deriv_sign_pos`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- `E` is the part of the handle chart `e` about the filled suture through `x` over the domain of
`ι`, pulled back to `N`. -/
structure IsCollarChart (ι : N → M) (P : Piece N) (x : N) (e : ℂ × ℝ → M)
    (E : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ E E.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ E.symm E.target
  apply_eq : ∀ p ∈ E.source, ι (E p) = e p
  mem_side : ∀ p ∈ E.source, E p ∈ P.side ↔ 1 ≤ ‖p.1‖
  mem_edge : ∀ p ∈ E.source, E p ∈ P.edge ↔ ‖p.1‖ = 1
  sign : ∀ p ∈ E.source, ‖p.1‖ = 1 →
    (0 < P.sign (E p) ↔ 0 < p.2) ∧ (P.sign (E p) = 0 ↔ p.2 = 0)
  mem_source : ∀ p ∈ handleBox, 1 ≤ ‖p.1‖ → p ∈ E.source
  circle : E '' (sphere 0 1 ×ˢ {0}) = connectedComponentIn P.filled x

namespace IsCollarChart

variable {ι : N → M} {P : Piece N} {x : N} {e : ℂ × ℝ → M}
  {E : OpenPartialHomeomorph (ℂ × ℝ) N}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The cylinder is in the domain. -/
theorem mem_source_of_norm_eq_one (h : IsCollarChart ι P x e E) {p : ℂ × ℝ} (h1 : ‖p.1‖ = 1)
    (h2 : p.2 ∈ Ioo (-2 : ℝ) 2) : p ∈ E.source :=
  h.mem_source p ⟨mem_ball_zero_iff.2 (by rw [h1]; norm_num), h2⟩ h1.ge

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The suture function climbs strictly with the level on the middle of the cylinder. -/
theorem exists_deriv_sign_pos (h : IsCollarChart ι P x e E) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ w ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-η) η,
      0 < fderiv ℝ (P.sign ∘ E) (w, t) (0, 1) := by
  set S : ℂ × ℝ → ℝ := P.sign ∘ E
  set H : ℂ × ℝ → ℝ := P.height ∘ E
  have hsm : ∀ {F : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F → ∀ p ∈ E.source,
      ContDiffAt ℝ ∞ (F ∘ E) p := fun hF p hp => contMDiffAt_iff_contDiffAt.1
    ((hF _).comp p (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)))
  have hcont : ContinuousOn (fun p => fderiv ℝ S p (0, 1)) E.source :=
    (ContDiffOn.continuousOn_fderiv_of_isOpen
      (fun p hp => (hsm P.contMDiff_sign p hp).contDiffWithinAt) E.open_source
        (by simp)).clm_apply continuousOn_const
  have hzero : ∀ w ∈ sphere (0 : ℂ) 1, 0 < fderiv ℝ S (w, 0) (0, 1) := fun w hw => by
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have hp : (w, (0 : ℝ)) ∈ E.source := h.mem_source_of_norm_eq_one hw1 (by norm_num)
    have hH : DifferentiableAt ℝ H (w, 0) :=
      (hsm P.isCompactSide.contMDiff _ hp).differentiableAt (by simp)
    have hS : DifferentiableAt ℝ S (w, 0) :=
      (hsm P.contMDiff_sign _ hp).differentiableAt (by simp)
    have hedge : P.height (E (w, 0)) = 0 := (h.mem_edge _ hp).2 hw1
    have hs0 : P.sign (E (w, 0)) = 0 := ((h.sign _ hp hw1).2).2 rfl
    -- the level lines in the cylinder and its circle
    have hline : HasDerivAt (fun t => S (w, t)) (fderiv ℝ S (w, 0) (0, 1)) 0 :=
      hS.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 w).prodMk (hasDerivAt_id' 0))
    have hnonneg : 0 ≤ fderiv ℝ S (w, 0) (0, 1) := by
      refine ge_of_tendsto (hline.tendsto_slope_zero_right) ?_
      filter_upwards [Ioo_mem_nhdsGT two_pos] with t ht
      have hq := h.mem_source_of_norm_eq_one (p := (w, t)) hw1 ⟨by linarith [ht.1], ht.2⟩
      simp only [zero_add, S, comp_apply, hs0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht.1.le) ((h.sign _ hq hw1).1.2 ht.1).le
    refine hnonneg.lt_of_ne fun h0 => ?_
    have hHt : fderiv ℝ H (w, 0) (0, 1) = 0 := by
      have hl : HasDerivAt (fun t => H (w, t)) (fderiv ℝ H (w, 0) (0, 1)) 0 :=
        hH.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 w).prodMk (hasDerivAt_id' 0))
      refine hl.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0) two_pos] with t ht
      exact (h.mem_edge _ (h.mem_source_of_norm_eq_one (p := (w, t)) hw1 ht)).2 hw1
    have htan : ∀ F : ℂ × ℝ → ℝ, DifferentiableAt ℝ F (w, 0) →
        (∀ a : ℝ, F (w * Complex.exp (a * Complex.I), 0) = 0) →
          fderiv ℝ F (w, 0) (w * Complex.I, 0) = 0 := fun F hF hFc => by
      have hd : HasDerivAt (fun a : ℝ => (w * Complex.exp (a * Complex.I), (0 : ℝ)))
          (w * Complex.I, 0) 0 := by
        have hexp :
          HasDerivAt (fun a : ℝ => w * Complex.exp (a * Complex.I)) (w * Complex.I) 0 := by
          have := (((hasDerivAt_id' (0 : ℂ)).mul_const Complex.I).cexp.const_mul w).comp_ofReal
            (z := (0 : ℝ))
          simpa using this
        exact hexp.prodMk (hasDerivAt_const _ _)
      refine (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).unique
        ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_))
      exact hFc a
    have hmem : ∀ a : ℝ, ‖w * Complex.exp (a * Complex.I)‖ = 1 := fun a => by
      rw [norm_mul, hw1, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hHc : fderiv ℝ H (w, 0) (w * Complex.I, 0) = 0 := htan H hH fun a =>
      (h.mem_edge _ (h.mem_source_of_norm_eq_one (hmem a) (by norm_num))).2 (hmem a)
    have hSc : fderiv ℝ S (w, 0) (w * Complex.I, 0) = 0 := htan S hS fun a =>
      ((h.sign _ (h.mem_source_of_norm_eq_one (hmem a) (by norm_num)) (hmem a)).2).2 rfl
    -- the differentials of height and sign span two dimensions
    set L : ℂ × ℝ →L[ℝ] ℝ × ℝ := (fderiv ℝ H (w, 0)).prod (fderiv ℝ S (w, 0))
    have hdec : ∀ v : ℂ × ℝ, v = (v.1 / w).re • ((w, 0) : ℂ × ℝ) +
        (v.1 / w).im • ((w * Complex.I, 0) : ℂ × ℝ) + v.2 • ((0, 1) : ℂ × ℝ) := fun v => by
      have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw1]; norm_num)
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Complex.real_smul]
      linear_combination (-w) * Complex.re_add_im (v.1 / w) - div_mul_cancel₀ v.1 hw0
    have hL : ∀ v, L v = (v.1 / w).re • L (w, 0) := fun v => by
      have hI : L (w * Complex.I, 0) = 0 := Prod.ext hHc hSc
      have ht : L (0, 1) = 0 := Prod.ext hHt h0.symm
      conv_lhs => rw [hdec v, map_add, map_add, map_smul, map_smul, map_smul, hI, ht, smul_zero,
        smul_zero, add_zero, add_zero]
    have hsurj : Surjective L := by
      have htr := P.transverse (E (w, 0)) hedge (by rw [hs0, abs_zero]; exact zero_le_one)
      have hE : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E (w, 0) :=
        (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
      have hEs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) E.symm (E (w, 0)) :=
        (h.contMDiffOn_symm.contMDiffAt
          (E.open_target.mem_nhds (E.map_source hp))).mdifferentiableAt
          (by simp)
      have hpair : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.height y, P.sign y)) (E (w, 0)) :=
        ((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign) _).mdifferentiableAt (by simp)
      have hEd : Surjective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E (w, 0)) := by
        have hid : (E ∘ E.symm) =ᶠ[𝓝 (E (w, 0))] id :=
          eventually_of_mem (E.open_target.mem_nhds (E.map_source hp)) fun y hy => E.right_inv hy
        have hc := mfderiv_comp (E (w, 0)) (by rwa [E.left_inv hp]) hEs
        rw [hid.mfderiv_eq, mfderiv_id, E.left_inv hp] at hc
        exact fun v => ⟨_, (DFunLike.congr_fun hc v).symm⟩
      have hcomp := mfderiv_comp (w, (0 : ℝ)) hpair hE
      rw [show (fun y => (P.height y, P.sign y)) ∘ E = fun q => (H q, S q) from rfl,
        mfderiv_eq_fderiv, hH.fderiv_prodMk hS] at hcomp
      intro v
      obtain ⟨u, hu⟩ := htr v
      obtain ⟨u', rfl⟩ := hEd u
      exact ⟨u', (DFunLike.congr_fun hcomp u').trans hu⟩
    obtain ⟨a, ha⟩ := hsurj (1, 0)
    obtain ⟨b, hb⟩ := hsurj (0, 1)
    rw [hL] at ha hb
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ha hb
    rcases mul_eq_zero.1 hb.1 with h' | h'
    · exact one_ne_zero (by rw [← hb.2, h', zero_mul] : (1 : ℝ) = 0)
    · exact one_ne_zero (by rw [← ha.1, h', mul_zero] : (1 : ℝ) = 0)
  obtain ⟨u, v, hu, hv, hsu, hsv, huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ)))
    (hcont.isOpen_inter_preimage E.open_source isOpen_Ioi : IsOpen (E.source ∩ _))
    (by
      rintro ⟨w, t⟩ ⟨hw, ht⟩
      obtain rfl : t = 0 := ht
      exact ⟨h.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hw) (by norm_num),
        hzero w hw⟩)
  obtain ⟨η, hη, hηv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (hsv rfl))
  refine ⟨min η 1, ⟨lt_min hη one_pos, min_le_right _ _⟩, fun w hw t ht => ?_⟩
  refine (huv ⟨hsu hw, hηv ?_⟩).2
  rw [mem_closedBall, Real.dist_eq, sub_zero]
  exact (abs_le.2 ht).trans (min_le_left _ _)

end IsCollarChart

variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- The charts of a filling read back in the piece, with disjoint targets. -/
theorem IsFilling.exists_collarCharts [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M]
    (hQ : IsFilling ι γ P Q) :
    ∃ (e : N → ℂ × ℝ → M) (τ : N → ℝ → ℝ) (E : N → OpenPartialHomeomorph (ℂ × ℝ) N),
      (∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) ∧ IsCollarChart ι P x (e x) (E x)) ∧
      (∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x,
        e y = e x ∧ τ y = τ x ∧ E y = E x) ∧
      (∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
        Disjoint (e x '' handleBox) (e y '' handleBox) ∧ Disjoint (E x).target (E y).target) ∧
      ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox := by
  classical
  obtain ⟨e, τ, hch, hconst, hdisj, hcov⟩ := hQ.exists_charts
  obtain ⟨U, hU, hPU, hιo, hιs, hιd⟩ := hQ.exists_nhds
  have : Nonempty N := P.isConnected.nonempty.to_type
  have hinj : InjOn ι U := injOn_iff_injective.2 hιo.injective
  obtain ⟨g, hg, hιU, hgs, -⟩ := exists_leftInverse_mvfderiv hU hιs hinj hιd
  have hgU : ∀ y ∈ ι '' U, g y ∈ U ∧ ι (g y) = y := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hg u hu]
    exact ⟨hu, rfl⟩
  have key : ∀ x ∈ P.filled, ∃ E : OpenPartialHomeomorph (ℂ × ℝ) N,
      E.source = handleBox ∩ e x ⁻¹' (ι '' U) ∧ ⇑E = g ∘ e x ∧
      E.target = U ∩ ι ⁻¹' (e x '' handleBox) ∧ IsCollarChart ι P x (e x) E := fun x hx => by
    have h := hch x hx
    have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
    obtain ⟨k, hk, hek, hks, -⟩ :=
      exists_leftInverse_mvfderiv hbox h.contMDiffOn h.injOn h.bijective
    let E : OpenPartialHomeomorph (ℂ × ℝ) N :=
      { toFun := g ∘ e x
        invFun := k ∘ ι
        source := handleBox ∩ e x ⁻¹' (ι '' U)
        target := U ∩ ι ⁻¹' (e x '' handleBox)
        map_source' := fun p hp =>
          ⟨(hgU _ hp.2).1, by simp only [mem_preimage, comp_apply, (hgU _ hp.2).2];
                              exact mem_image_of_mem _ hp.1⟩
        map_target' := by
          rintro y ⟨hy, p, hp, hpy⟩
          simp only [comp_apply, ← hpy, hk p hp]
          exact ⟨hp, mem_preimage.2 (hpy ▸ mem_image_of_mem ι hy)⟩
        left_inv' := fun p hp => by simp only [comp_apply, (hgU _ hp.2).2, hk p hp.1]
        right_inv' := by
          rintro y ⟨hy, p, hp, hpy⟩
          simp only [comp_apply, ← hpy, hk p hp]
          rw [hpy, hg y hy]
        open_source := h.continuousOn.isOpen_inter_preimage hbox hιU
        open_target := hιs.continuousOn.isOpen_inter_preimage hU hek
        continuousOn_toFun := hgs.continuousOn.comp (h.continuousOn.mono inter_subset_left)
          fun p hp => hp.2
        continuousOn_invFun := hks.continuousOn.comp (hιs.continuousOn.mono inter_subset_left)
          fun y hy => hy.2 }
    have hside : ∀ p ∈ E.source, g (e x p) ∈ P.side ↔ 1 ≤ ‖p.1‖ := fun p hp => by
      refine ⟨fun hs => (h.mem_side p hp.1).1 ⟨_, hs, (hgU _ hp.2).2⟩, fun h1 => ?_⟩
      obtain ⟨y, hy, hye⟩ := (h.mem_side p hp.1).2 h1
      rwa [← hye, hg y (hPU hy)]
    have hsrc : ∀ p ∈ handleBox, 1 ≤ ‖p.1‖ → p ∈ E.source := fun p hp h1 =>
      ⟨hp, image_mono hPU ((h.mem_side p hp).2 h1)⟩
    refine ⟨E, rfl, rfl, rfl, ?_, ?_, fun p hp => (hgU _ hp.2).2, hside,
      fun p hp => ?_, fun p hp h1 => ?_, hsrc, ?_⟩
    · exact hgs.comp (h.contMDiffOn.mono inter_subset_left) fun p hp => hp.2
    · exact hks.comp (hιs.mono inter_subset_left) fun y hy => hy.2
    · refine ⟨fun hy => h.norm_eq_one_of_mem_edge hU hPU hιo hp.1 hy (hgU _ hp.2).2.symm,
        fun h1 => ?_⟩
      obtain ⟨y, hy, hye, -⟩ := h.exists_edge_point hU hPU hιo hp.1 h1
      show g (e x p) ∈ P.edge
      rwa [← hye, hg y (hPU (show 0 ≤ P.height y from (show P.height y = 0 from hy).ge))]
    · obtain ⟨y, hy, hye, hs⟩ := h.exists_edge_point hU hPU hιo hp.1 h1
      show (0 < P.sign (g (e x p)) ↔ 0 < p.2) ∧ (P.sign (g (e x p)) = 0 ↔ p.2 = 0)
      rwa [← hye, hg y (hPU (show 0 ≤ P.height y from (show P.height y = 0 from hy).ge))]
    · show (g ∘ e x) '' (sphere 0 1 ×ˢ {0}) = _
      rw [image_comp, h.circle, image_image]
      exact (image_congr fun y hy => hg y (hPU (show 0 ≤ P.height y from
        (P.filled_subset (connectedComponentIn_subset _ _ hy)).1.ge))).trans (image_id' _)
  have : Nonempty (OpenPartialHomeomorph (ℂ × ℝ) N) :=
    ⟨{ toFun := fun _ => Classical.arbitrary N
       invFun := fun _ => 0
       source := ∅
       target := ∅
       map_source' := fun _ h => h.elim
       map_target' := fun _ h => h.elim
       left_inv' := fun _ h => h.elim
       right_inv' := fun _ h => h.elim
       open_source := isOpen_empty
       open_target := isOpen_empty
       continuousOn_toFun := continuousOn_empty _
       continuousOn_invFun := continuousOn_empty _ }⟩
  choose! E hsrc hfun htgt hE using key
  -- one chart for each component
  set rep : N → N := fun y =>
    if h : (connectedComponentIn P.filled y).Nonempty then h.some else y
  have hrep : ∀ x ∈ P.filled, rep x ∈ connectedComponentIn P.filled x := fun x hx => by
    simp only [rep, dif_pos (show (connectedComponentIn P.filled x).Nonempty from
      ⟨x, mem_connectedComponentIn hx⟩)]
    exact Nonempty.some_mem _
  have hrf : ∀ x ∈ P.filled, rep x ∈ P.filled := fun x hx =>
    connectedComponentIn_subset _ _ (hrep x hx)
  refine ⟨e, τ, fun x => E (rep x), fun x hx => ⟨hch x hx, ?_⟩,
    fun x hx y hy => ⟨(hconst x hx y hy).1, (hconst x hx y hy).2, ?_⟩,
    fun x hx y hy hxy => ⟨hdisj x hx y hy hxy, ?_⟩, hcov⟩
  · have H := hE _ (hrf x hx)
    rw [(hconst x hx _ (hrep x hx)).1] at H
    exact ⟨H.contMDiffOn, H.contMDiffOn_symm, H.apply_eq, H.mem_side, H.mem_edge,
      H.sign, H.mem_source, by rw [H.circle, connectedComponentIn_eq (hrep x hx)]⟩
  · show E (rep y) = E (rep x)
    have hc : connectedComponentIn P.filled y = connectedComponentIn P.filled x :=
      (connectedComponentIn_eq hy).symm
    simp only [rep, hc]
    have hne : (connectedComponentIn P.filled x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    simp only [dif_pos hne]
  · rw [htgt _ (hrf x hx), htgt _ (hrf y hy), (hconst x hx _ (hrep x hx)).1,
      (hconst y hy _ (hrep y hy)).1]
    exact disjoint_left.2 fun z h1 h2 => disjoint_left.1 (hdisj x hx y hy hxy) h1.2 h2.2

end Canon.Sutured

end
