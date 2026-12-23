import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.ChartFamily
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.ReturnBigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.FingerBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.SquareLevel

/-!
# A finger pushed across the bigon of a returning arc

The bigon of a returning arc lies in a plane in the level of the discs, where a push takes the
segment of the finger between the two levels off the sheet. Spread over a thin tube, the push moves
nothing near the edge, the other cores and the finger outside the band of the two levels.

## Main results

* `Canon.Sutured.Frame.IsFingerChart.exists_rayPush`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsFingerChart

open PlaneCurves

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ}
  {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- In a plane in the level of the discs a ray segment on the core is cut out by the distance from
the axis, and at a level the sheet by the height, independently. -/
private theorem exists_reading (he : F.IsFingerChart φ i M Lv e) {v : ℂ} (hv : v ∈ M)
    {aa bb : ℝ} (haa : 0 < aa) (hbb : bb < 1) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo aa bb) {k₀ : ℂ → N}
    (hk : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k₀) (hk0 : ∀ w, (F.disc (k₀ w)).im = 0) {w₀ : ℂ}
    (hL : ∃ L : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (k₀ w₀) ∧ ∀ᶠ w in 𝓝 w₀, L (k₀ w) = w)
    (hk₀ : k₀ w₀ = e (v, x₀)) :
    ∃ (q p : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ w₀ ∈ U ∧ ContDiffOn ℝ ∞ q U ∧ ContDiffOn ℝ ∞ p U ∧
      k₀ ⁻¹' ((fun x => e (v, x)) '' Icc aa bb) ∩ U = U ∩ q ⁻¹' {0} ∧
      (x₀ ∈ Lv → k₀ ⁻¹' (φ ⁻¹' {1}) ∩ U = U ∩ p ⁻¹' {0}) ∧
      Surjective (fderiv ℝ (fun z => (q z, p z)) w₀) := by
  classical
  have hv1 := he.norm_ray v hv
  have hxI : x₀ ∈ Icc (0 : ℝ) 1 := ⟨(haa.trans hx₀.1).le, (hx₀.2.trans hbb).le⟩
  have hvb : (v, x₀) ∈ fingerBox := by
    simpa using ray_mem_fingerBox hv1 (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hxI
  have hvs : e (v, x₀) ∈ discSet P F.core F.disc := by
    simpa using he.ray_mem_discSet hv (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hxI
  have hkc : Continuous k₀ := hk.continuous
  set P' : ℂ → ℂ × ℝ := fun w => e.symm (k₀ w)
  have hP0 : P' w₀ = (v, x₀) := by
    show e.symm (k₀ w₀) = (v, x₀)
    rw [hk₀, e.left_inv (he.box_subset hvb)]
  obtain ⟨δ, hδ, hδM, hδL⟩ : ∃ δ > 0, (∀ u ∈ M, ‖u - v‖ < δ → u = v) ∧
      ∀ r ∈ Lv, x₀ ∈ Lv → |r - x₀| < δ → r = x₀ := by
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ M, ‖u - v‖ < δ → u = v :=
      M.eventually_all.2 fun u _ => by
        rcases eq_or_ne u v with rfl | h
        · exact .of_forall fun _ _ => rfl
        · exact (eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 h))).mono
            fun δ hδ h' => absurd (h'.trans hδ) (lt_irrefl _)
    have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ r ∈ Lv, x₀ ∈ Lv → |r - x₀| < δ → r = x₀ :=
      Lv.eventually_all.2 fun r _ => by
        rcases eq_or_ne r x₀ with rfl | h
        · exact .of_forall fun _ _ _ => rfl
        · exact (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 h))).mono
            fun δ hδ _ h' => absurd (h'.trans hδ) (lt_irrefl _)
    obtain ⟨δ, h, hδ⟩ := ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    exact ⟨δ, hδ, h⟩
  set Ω : Set (ℂ × ℝ) := e.source ∩ ({p | ‖p.1‖ < 2} ∩ ({p | p.1 ≠ 0} ∩
    ({p | ‖p.1 - (‖p.1‖ : ℂ) * v‖ < δ / 2} ∩ ({p | 1 / 2 < ‖p.1‖} ∩
    ({p | |p.2 - x₀| < δ} ∩ Prod.snd ⁻¹' Ioo aa bb)))))
  have hΩ : IsOpen Ω := e.open_source.inter <| (isOpen_lt (by fun_prop) continuous_const).inter <|
    (isOpen_ne_fun continuous_fst continuous_const).inter <|
    (isOpen_lt (by fun_prop) continuous_const).inter <|
    (isOpen_lt continuous_const (by fun_prop)).inter <|
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  have hmemΩ : (v, x₀) ∈ Ω := by
    refine ⟨he.box_subset hvb, ?_, hv0, ?_, ?_, ?_, hx₀⟩
    · show ‖v‖ < 2
      rw [hv1]; norm_num
    · show ‖v - (‖v‖ : ℂ) * v‖ < δ / 2
      rw [hv1]; simpa using half_pos hδ
    · show (1 : ℝ) / 2 < ‖v‖
      rw [hv1]; norm_num
    · show |x₀ - x₀| < δ
      simpa using hδ
  set U₁ := interior {w | k₀ w ∈ e.target ∧ P' w ∈ Ω ∧
    (k₀ w ∈ discSet P F.core F.disc ↔ 0 ≤ P.height (k₀ w) ∧
      (∀ j, F.core j (e (v, x₀)) = 0 → F.core j (k₀ w) ≤ 0) ∧ (F.disc (k₀ w)).im = 0)}
  have hw₀U : w₀ ∈ U₁ := mem_interior_iff_mem_nhds.2 <| by
    have hkt : k₀ w₀ ∈ e.target := hk₀ ▸ e.map_source (he.box_subset hvb)
    filter_upwards [hkc.continuousAt.eventually_mem (e.open_target.mem_nhds hkt),
      ((e.continuousAt_symm hkt).comp hkc.continuousAt).eventually_mem
        (hΩ.mem_nhds
          (show e.symm (k₀ w₀) ∈ Ω from (show e.symm (k₀ w₀) = _ from hP0).symm ▸ hmemΩ)),
      (hk₀ ▸ hkc.continuousAt : Tendsto k₀ (𝓝 w₀) (𝓝 (e (v, x₀)))).eventually
        (F.eventually_mem_discSet_iff hvs)] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hP : ContDiffOn ℝ ∞ P' U₁ := fun w hw => by
    have h := (he.isLevelChart.contMDiffOn_symm.contMDiffAt
      (e.open_target.mem_nhds (interior_subset hw).1)).comp w hk.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 h).contDiffWithinAt
  have hfacts : ∀ w ∈ U₁, e (P' w) = k₀ w ∧ P' w ∈ fingerBox ∧ 0 ≤ (P' w).2 ∧
      1 / 2 < ‖(P' w).1‖ := fun w hw => by
    obtain ⟨ht, ⟨-, h2, -, -, hh, -, hx⟩, -⟩ := interior_subset hw
    exact ⟨e.right_inv ht, ⟨(show ‖(P' w).1‖ ≤ 4 by linarith [show ‖(P' w).1‖ < 2 from h2]),
      abs_le.2 ⟨by linarith [hx.1], (hx.2.trans hbb).le⟩⟩, (haa.trans hx.1).le, hh⟩
  set q : ℂ → ℝ := fun w => ‖(P' w).1‖ - 1
  set p : ℂ → ℝ := fun w => (P' w).2 - x₀
  have hqU : ContDiffOn ℝ ∞ q U₁ := ((contDiff_fst.comp_contDiffOn hP).norm ℝ
    fun w hw h => by
      have h' := (hfacts w hw).2.2.2
      rw [show (P' w).1 = 0 from h, norm_zero] at h'
      linarith).sub contDiffOn_const
  have hpU : ContDiffOn ℝ ∞ p U₁ := (contDiff_snd.comp_contDiffOn hP).sub contDiffOn_const
  refine ⟨q, p, U₁, isOpen_interior, hw₀U, hqU, hpU, ?_, fun hx₀L => ?_, ?_⟩
  · ext w
    refine ⟨fun ⟨⟨x, hx, hxw⟩, hw⟩ => ⟨hw, ?_⟩, fun ⟨hw, hq⟩ => ⟨?_, hw⟩⟩
    · have hbx : (v, x) ∈ fingerBox := by
        simpa using ray_mem_fingerBox hv1 (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
          ⟨haa.le.trans hx.1, hx.2.trans hbb.le⟩
      have : P' w = (v, x) := by
        show e.symm (k₀ w) = (v, x)
        rw [show k₀ w = e (v, x) from hxw.symm, e.left_inv (he.box_subset hbx)]
      simp [q, this, hv1]
    · obtain ⟨hew, hbox, h0, -⟩ := hfacts w hw
      obtain ⟨-, hΩw, hiff⟩ := interior_subset hw
      have hn : ‖(P' w).1‖ = 1 := sub_eq_zero.1 hq
      have hS : k₀ w ∈ discSet P F.core F.disc := by
        refine hiff.2 ⟨?_, fun j hj => ?_, hk0 w⟩
        · rw [← hew]
          rcases h0.lt_or_eq with h | h
          · exact ((he.isLevelChart.pos_iff _ (he.box_subset hbox)).2 h).le
          · exact ((he.isLevelChart.eq_zero_iff _ (he.box_subset hbox)).2 h.symm).ge
        · rcases eq_or_ne j i with rfl | hji
          · rw [← hew, ((he.core_iff _ hbox h0).2).2 hn]
          · rw [← hew]; exact (he.core_neg j hji _ hbox h0).le
      have hM : (P' w).1 ∈ M := by
        have := ((he.disc_iff _ hbox h0).1 (hew.symm ▸ hS)).2
        simpa [hn] using this
      have hvw : (P' w).1 = v := hδM _ hM <| by
        have := hΩw.2.2.2.1
        simp only [mem_ofPred_eq, hn, Complex.ofReal_one, one_mul] at this
        linarith
      refine ⟨(P' w).2, ⟨hΩw.2.2.2.2.2.2.1.le, hΩw.2.2.2.2.2.2.2.le⟩, ?_⟩
      show e (v, (P' w).2) = k₀ w
      rw [← hvw]
      exact hew
  · ext w
    refine ⟨fun ⟨h1, hw⟩ => ⟨hw, ?_⟩, fun ⟨hw, hp⟩ => ⟨?_, hw⟩⟩ <;>
      obtain ⟨hew, hbox, h0, -⟩ := hfacts w hw
    · have hx := (he.sheet_iff _ hbox h0).1 (hew.symm ▸ h1)
      exact sub_eq_zero.2 (hδL _ hx hx₀L (interior_subset hw).2.1.2.2.2.2.2.1)
    · show φ (k₀ w) = 1
      rw [← hew]
      exact (he.sheet_iff _ hbox h0).2 ((sub_eq_zero.1 hp : (P' w).2 = x₀) ▸ hx₀L)
  -- along the plane the chart is an immersion into the level, whose plane at the point is that of
  -- the ray
  obtain ⟨L, hLs, hLk⟩ := hL
  have hep : e (P' w₀) = k₀ w₀ := by rw [hP0, hk₀]
  have hsrc : (v, x₀) ∈ e.source := he.box_subset hvb
  have heat : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e (v, x₀) :=
    he.isLevelChart.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hsrc)
  set A : ℂ →L[ℝ] ℂ × ℝ := fderiv ℝ P' w₀
  have hA : HasFDerivAt P' A (w₀) :=
    ((hP.contDiffAt (isOpen_interior.mem_nhds hw₀U)).differentiableAt (by simp)).hasFDerivAt
  have hAinj : Injective A := by
    have hd : ContDiffAt ℝ ∞ (L ∘ e) (v, x₀) :=
      contMDiffAt_iff_contDiffAt.1 ((hk₀ ▸ hLs).comp _ heat)
    have h1 : HasFDerivAt ((L ∘ e) ∘ P') ((fderiv ℝ (L ∘ e) (v, x₀)).comp A) w₀ :=
      HasFDerivAt.comp w₀ (by rw [hP0]; exact (hd.differentiableAt (by simp)).hasFDerivAt) hA
    have h2 : ((L ∘ e) ∘ P') =ᶠ[𝓝 w₀] id := by
      filter_upwards [hLk, isOpen_interior.mem_nhds hw₀U] with w h hw
      simp [(hfacts w hw).1, h]
    have hid := h1.unique ((hasFDerivAt_id w₀).congr_of_eventuallyEq h2)
    exact fun x y h => (DFunLike.congr_fun hid x).symm.trans
      ((congrArg (fderiv ℝ (L ∘ e) (v, x₀)) h).trans (DFunLike.congr_fun hid y))
  set G : N → ℝ := fun y => (F.disc y).im
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := Complex.imCLM.contMDiff.comp F.contMDiff
  have hΓ : HasFDerivAt (G ∘ e) (fderiv ℝ (G ∘ e) (v, x₀)) (v, x₀) :=
    ((contMDiffAt_iff_contDiffAt.1 (hG.contMDiffAt.comp _ heat)).differentiableAt
      (by simp)).hasFDerivAt
  set ℓ : ℂ × ℝ →L[ℝ] ℝ := fderiv ℝ (G ∘ e) (v, x₀)
  have hℓA : ℓ.comp A = 0 :=
    (HasFDerivAt.comp w₀ (by rw [hP0]; exact hΓ) hA).unique <| by
      refine (hasFDerivAt_const (0 : ℝ) w₀).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_interior.mem_nhds hw₀U] with w hw
      show G (e (P' w)) = 0
      rw [(hfacts w hw).1]
      exact hk0 w
  set J : ℝ × ℝ →L[ℝ] ℂ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hJ : ∀ r : ℝ × ℝ, J r = ((r.1 : ℂ) * v, r.2) := fun r => by
    simp [J, Complex.real_smul]
  have hJ0 : J (1, x₀) = (v, x₀) := by simp [hJ]
  have hℓJ : ℓ.comp J = 0 := by
    have h1 : HasFDerivAt ((G ∘ e) ∘ J) (ℓ.comp J) (1, x₀) :=
      HasFDerivAt.comp _ (by rw [hJ0]; exact hΓ) J.hasFDerivAt
    refine ((uniqueDiffWithinAt_Ici (1 : ℝ)).prod uniqueDiffWithinAt_univ).eq
      h1.hasFDerivWithinAt (x := ((1 : ℝ), x₀)) ?_
    have heq : ((G ∘ e) ∘ J) =ᶠ[𝓝[Ici (1 : ℝ) ×ˢ univ] ((1 : ℝ), x₀)] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (prod_mem_nhds
        (Iio_mem_nhds (show (1 : ℝ) < 4 by norm_num)) (Ioo_mem_nhds hx₀.1 hx₀.2))] with r hr hr'
      show (F.disc (e (J r))).im = 0
      rw [hJ, (he.ray_mem_discSet hv ⟨hr.1, hr'.1.le⟩
        ⟨(haa.trans hr'.2.1).le, (hr'.2.2.trans hbb).le⟩).2]
      rfl
    exact (hasFDerivWithinAt_const (0 : ℝ) _ _).congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin ⟨self_mem_Ici, trivial⟩)
  have hℓ : ℓ ≠ 0 := fun h0 => by
    refine F.regular _ hvs ?_
    have hsymm : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm (e (v, x₀)) :=
      he.isLevelChart.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc))
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (e (v, x₀)) =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((G ∘ e) ∘ e.symm) (e (v, x₀)) :=
      Filter.EventuallyEq.mfderiv_eq <| by
        filter_upwards [e.open_target.mem_nhds (e.map_source hsrc)] with y hy
        simp [e.right_inv hy]
    rw [h1]
    refine ((HasMFDerivAt.comp (e (v, x₀)) ?_ (hsymm.mdifferentiableAt (by simp)).hasMFDerivAt
      ).mfderiv).trans (ContinuousLinearMap.zero_comp _)
    rw [e.left_inv hsrc]
    exact hasMFDerivAt_iff_hasFDerivAt.2 (h0 ▸ hΓ)
  set Φ : ℂ × ℝ → ℝ × ℝ := fun r => (‖r.1‖ - 1, r.2 - x₀)
  obtain ⟨D, hD⟩ : ∃ D : ℂ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt Φ D (v, x₀) :=
    ⟨_, (((contDiffAt_fst.norm ℝ hv0).sub contDiffAt_const).prodMk
      (contDiffAt_snd.sub contDiffAt_const)).differentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp) |>.hasFDerivAt⟩
  have hDJ : D.comp J = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    refine (HasFDerivAt.comp _ (by rw [hJ0]; exact hD) J.hasFDerivAt).unique
      (((hasFDerivAt_id _).sub_const ((1 : ℝ), x₀)).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_fst.tendsto ((1 : ℝ), x₀)).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r (hr : 0 < r.1)
    simp [Φ, hJ, hv1, abs_of_pos hr, Prod.ext_iff]
  -- so no direction of the plane is lost
  have hT : Injective ((ℓ.prod D : ℂ × ℝ →L[ℝ] ℝ × ℝ × ℝ) : ℂ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).2 fun ⟨c, z⟩ => ?_
    obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
      by_contra! h
      exact hℓ (ContinuousLinearMap.ext h)
    refine ⟨(c / ℓ u) • u + J (z - D ((c / ℓ u) • u)), ?_⟩
    simp [show ∀ r, ℓ (J r) = 0 from DFunLike.congr_fun hℓJ,
      show ∀ r, D (J r) = r from DFunLike.congr_fun hDJ, div_mul_cancel₀ _ hu]
  have hDA : Injective ((D.comp A : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ) := fun x y h =>
    hAinj (hT (Prod.ext ((DFunLike.congr_fun hℓA x).trans (DFunLike.congr_fun hℓA y).symm) h))
  rw [show fderiv ℝ (fun z => (q z, p z)) w₀ = D.comp A from
    (HasFDerivAt.comp w₀ (g := Φ) (by rw [hP0]; exact hD) hA).fderiv]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex])).1 hDA

/-- **The push of a finger.** The segment of a ray between two adjacent levels joined by a
returning arc is moved off the sheet by a motion supported away from the edge, the other cores and
the finger outside a band about the two levels. -/
theorem exists_rayPush (he : F.IsFingerChart φ i M Lv e) (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    {v : ℂ} (hv : v ∈ M) {a b : ℝ} (ha : a ∈ Lv) (hb : b ∈ Lv) (hab : a < b)
    (hadj : ∀ x ∈ Lv, x ∉ Ioo a b)
    (hret : e (v, b) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, a)))
    (hedge : Disjoint (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, a)))
      P.edge) :
    ∃ ε > 0, 0 < a - 3 * ε ∧ b + 3 * ε < 1 / 2 ∧
      (∀ x ∈ Lv, x ∈ Icc (a - 3 * ε) (b + 3 * ε) → x = a ∨ x = b) ∧
      ∃ (Θ : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)) (C : Set N),
        Continuous (fun q : ℝ × N => Θ q.1 q.2) ∧ (∀ y, Θ 0 y = y) ∧ IsClosed C ∧
        C ⊆ {y | 0 < P.height y} ∧ (∀ s, ∀ y ∉ C, Θ s y = y) ∧
        (∀ y ∈ C, ∀ j ≠ i, F.core j y < 0) ∧
        (∀ y ∈ C, 0 ≤ F.core i y →
          y ∈ e '' {p ∈ fingerBox | p.2 ∈ Ioo (a - ε) (b + ε)}) ∧
        (∀ p ∈ fingerBox, 0 ≤ p.2 → p.2 ∉ Ioo (a - ε) (b + ε) → e p ∉ C) ∧
        ∀ x ∈ Icc (a - ε) (b + ε), φ (Θ 1 (e (v, x))) ≠ 1 := by
  classical
  obtain ⟨g, hg, hg1, hgm1, hgy, hgin, hglow, hgbox⟩ :=
    he.exists_returnBigon hφ htr hv ha hb hab hadj hret hedge
  -- the band
  obtain ⟨ε, hε, hε0, hε1, hsep⟩ : ∃ ε > 0, 0 < a - 3 * ε ∧ b + 3 * ε < 1 / 2 ∧
      ∀ x ∈ Lv, x ∈ Icc (a - 3 * ε) (b + 3 * ε) → x = a ∨ x = b := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < a - 3 * ε ∧ b + 3 * ε < 1 / 2 ∧
        ∀ x ∈ Lv, x ∈ Icc (a - 3 * ε) (b + 3 * ε) → x = a ∨ x = b := by
      refine (((continuous_const.sub (continuous_const.mul continuous_id)).tendsto' _ _
        (by simp)).eventually (eventually_gt_nhds (he.levels ha).1)).and
        ((((continuous_const.add (continuous_const.mul continuous_id)).tendsto' _ _
          (by simp)).eventually (eventually_lt_nhds (he.levels hb).2)).and
        (Lv.eventually_all.2 fun x hx => ?_))
      by_cases hxab : x = a ∨ x = b
      · exact .of_forall fun _ _ => hxab
      · have hout : x < a ∨ b < x := by
          by_contra h
          simp only [not_or, not_lt] at h hxab
          exact hadj x hx ⟨h.1.lt_of_ne (Ne.symm hxab.1), h.2.lt_of_ne hxab.2⟩
        rcases hout with h | h
        · exact (((continuous_const.sub (continuous_const.mul continuous_id)).tendsto' _ _
            (by simp)).eventually (eventually_gt_nhds h)).mono
            fun ε (hε : x < a - 3 * ε) hx' => absurd hx'.1 hε.not_ge
        · exact (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' _ _
            (by simp)).eventually (eventually_lt_nhds h)).mono
            fun ε (hε : b + 3 * ε < x) hx' => absurd hx'.2 hε.not_ge
    obtain ⟨ε, h, hε⟩ := (h1.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    exact ⟨ε, hε, h⟩
  have hv1 := he.norm_ray v hv
  have hbox : ∀ {x : ℝ}, x ∈ Icc (a - 3 * ε) (b + 3 * ε) → (v, x) ∈ fingerBox := fun {x} hx => by
    simpa using ray_mem_fingerBox hv1 (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set seg : Set N := (fun x => e (v, x)) '' Icc (a - 3 * ε) (b + 3 * ε)
  have hsegc : IsCompact seg := isCompact_Icc.image_of_continuousOn
    (e.continuousOn.comp (by fun_prop) fun x hx => he.box_subset (hbox hx))
  -- the open set about the bigon
  set G : N → ℝ := fun y => (F.disc y).im
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := Complex.imCLM.contMDiff.comp F.contMDiff
  set E₁ : Set N := e '' {p ∈ fingerBox | 0 ≤ p.2 ∧ p.2 ∉ Ioo (a - ε) (b + ε)}
  have hE₁ : IsClosed E₁ := by
    refine (IsCompact.image_of_continuousOn ?_ (e.continuousOn.mono fun p hp =>
      he.box_subset hp.1)).isClosed
    exact isCompact_fingerBox.inter_right ((isClosed_le continuous_const continuous_snd).inter
      (isOpen_Ioo.preimage continuous_snd).isClosed_compl)
  set slice : Set (ℂ × ℝ) := e.source ∩ ({p | ‖p.1‖ < 2} ∩ Prod.snd ⁻¹' Ioo (a - ε) (b + ε))
  set E₂ : Set N := {y | 0 ≤ P.height y ∧ 0 ≤ F.core i y} \ e '' slice
  have hE₂ : IsClosed E₂ := by
    refine IsClosed.sdiff ?_ (e.isOpen_image_of_subset_source (e.open_source.inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_Ioo.preimage continuous_snd)))
      inter_subset_left)
    exact (isClosed_le continuous_const P.continuous_height).inter
      (isClosed_le continuous_const (F.continuous_core i))
  set Ω : Set N := ({y | 0 < P.height y} ∩ interior {y | ∀ j, j ≠ i → F.core j y < 0}) ∩
    (interior {y | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y ≠ 0} ∩
      interior {y | φ y = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (G y, (φ y).im)) y)}) ∩ (E₁ ∪ E₂)ᶜ
  have hΩ : IsOpen Ω := (((isOpen_lt continuous_const P.continuous_height).inter
    isOpen_interior).inter (isOpen_interior.inter isOpen_interior)).inter
    (hE₁.union hE₂).isOpen_compl
  have hgΩ : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ Ω ∧ G (g z) = 0 := fun z hz => by
    obtain ⟨hS, hpos, hj, hseg⟩ := hgy _ (mem_image_of_mem g hz)
    refine ⟨⟨⟨⟨hpos, mem_interior_iff_mem_nhds.2 (eventually_all.2 fun j => ?_)⟩,
      mem_interior_iff_mem_nhds.2 (eventually_mfderiv_ne_zero hG (F.regular _ hS)),
      mem_interior_iff_mem_nhds.2 ?_⟩, ?_⟩, by simp [G, show F.disc (g z) = 1 from hS.2]⟩
    · rcases eq_or_ne j i with rfl | hji
      · exact .of_forall fun _ h => absurd rfl h
      · exact ((F.continuous_core j).continuousAt.eventually_lt_const (hj j hji)).mono
          fun y hy _ => hy
    · by_cases h1 : φ (g z) = 1
      · have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, (φ y).im)) (g z)) := by
          intro pq
          obtain ⟨c, d⟩ := (show ℝ × ℝ from pq)
          obtain ⟨x, hx1, hx2⟩ := exists_mfderiv_pair
            (hφ.contMDiff_im.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
            (htr _ hS h1) d c
          exact ⟨x, (mfderiv_pair_apply (hG.mdifferentiableAt (by simp))
            (hφ.contMDiff_im.mdifferentiableAt (by simp)) x).trans (Prod.ext hx2 hx1)⟩
        exact (eventually_surjective_mfderiv_prod hG hφ.contMDiff_im hs).mono fun y hy _ => hy
      · exact (hφ.contMDiff.continuous.continuousAt.eventually_ne h1).mono
          fun y hy h => absurd h hy
    · rintro (⟨p, ⟨hp, hp0, hpx⟩, hpz⟩ | ⟨⟨-, hk⟩, hslice⟩)
      · have := hgbox p hp hp0 (hpz ▸ mem_image_of_mem g hz)
        exact hpx ⟨by linarith [this.1], by linarith [this.2]⟩
      · obtain ⟨x, hx, hxz⟩ := hseg (le_antisymm (hS.1.2 i) hk)
        exact hslice ⟨(v, x), ⟨he.box_subset (hbox ⟨by linarith [hx.1], by linarith [hx.2]⟩),
          (show ‖v‖ < 2 by rw [hv1]; norm_num), by linarith [hx.1], by linarith [hx.2]⟩, hxz⟩
  -- the plane and its tube
  obtain ⟨k₀, d, Θ₀, hk, hki, hkΩ, hkL, hd, hdk, hdsrc, hΘs, hΘt, hΘΩ, hΘG, hΘ0, -⟩ :=
    exists_levelTube hΩ hG (fun y hy _ => interior_subset hy.1.2.1) hg.isDiscMap hgΩ
      (ι := Empty) (h := Empty.elim) (fun j => j.elim) Empty.elim fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq_one isOpen_univ
          hG.contMDiffOn (mem_univ (g z)) (interior_subset (hgΩ z hz).1.1.2.1)
        exact ⟨U, Y, hU, hxU, hY, fun y hy => ⟨hYv y hy, fun j => j.elim⟩⟩
  have hsrc : ∀ z ∈ closedBall (0 : ℂ) 1, (d z, (0 : ℝ)) ∈ Θ₀.source := fun z hz =>
    hdsrc ⟨mem_image_of_mem d hz, rfl⟩
  set W₀ : Set ℂ := {w | (w, (0 : ℝ)) ∈ Θ₀.source}
  have hW₀ : IsOpen W₀ := Θ₀.open_source.preimage (continuous_id.prodMk continuous_const)
  have hkc : Continuous k₀ := hk.continuous
  have hcorner : ∀ z : ℂ, z = 1 ∨ z = -1 → z ∈ closedBall (0 : ℂ) 1 := by
    rintro z (rfl | rfl) <;> simp
  have hread : ∀ (w : ℂ) (x₀ : ℝ), x₀ ∈ Ioo (a - 3 * ε) (b + 3 * ε) → k₀ w = e (v, x₀) →
      ∃ (q p : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ ∞ q U ∧ ContDiffOn ℝ ∞ p U ∧
        k₀ ⁻¹' seg ∩ U = U ∩ q ⁻¹' {0} ∧
        (x₀ ∈ Lv → k₀ ⁻¹' (φ ⁻¹' {1}) ∩ U = U ∩ p ⁻¹' {0}) ∧
        Surjective (fderiv ℝ (fun z => (q z, p z)) w) := fun w x₀ hx hwx =>
    exists_reading he hv hε0 (by linarith) hx hk (fun u => (hkΩ u).2) (hkL w) hwx
  -- the whole plane is read in the tube near the disc
  have hB : ∀ w, φ (k₀ w) = 1 → IsRegularCurveAt (k₀ ⁻¹' (φ ⁻¹' {1})) w := fun w hw => by
    obtain ⟨L, hL, hLk⟩ := hkL w
    have hs := surjective_fderiv_comp_plane hG hk (fun u => (hkΩ u).2) hφ.contMDiff_im hL hLk
      (interior_subset (hkΩ w).1.1.2.2 hw)
    refine ⟨fun u => (φ (k₀ u)).im, {u | 0 < (φ (k₀ u)).re},
      isOpen_lt continuous_const (Complex.continuous_re.comp (hφ.contMDiff.continuous.comp hkc)),
      by simp [hw], (contMDiff_iff_contDiff.1 (hφ.contMDiff_im.comp hk)).contDiffOn, ?_,
      fun h0 => ?_⟩
    · ext u
      refine ⟨fun ⟨h1, hu⟩ => ⟨hu, by simp [show φ (k₀ u) = 1 from h1]⟩, fun ⟨hu, h1⟩ => ⟨?_, hu⟩⟩
      exact hφ.eq_one_of_im_eq_zero (le_of_lt (hkΩ u).1.1.1.1) h1 (le_of_lt hu)
    · obtain ⟨u, hu⟩ := hs 1
      rw [show ((fun y => (φ y).im) ∘ k₀) = fun u => (φ (k₀ u)).im from rfl, h0] at hu
      exact zero_ne_one hu
  -- points of the segment in the plane are read in the tube
  have hAsrc : ∀ w, k₀ w ∈ seg → ∃ x₀ ∈ Ioo (a - 3 * ε) (b + 3 * ε), k₀ w = e (v, x₀) :=
    fun w ⟨x, hx, hxw⟩ => by
      refine ⟨x, ?_, hxw.symm⟩
      by_contra h
      refine (hkΩ w).1.2 (.inl ⟨(v, x), ⟨hbox hx, by linarith [hx.1], fun h' => h ?_⟩, hxw⟩)
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hcross : ∀ z : ℂ, z = 1 ∨ z = -1 →
      CrossesAt (k₀ ⁻¹' seg) (k₀ ⁻¹' (φ ⁻¹' {1})) (d z) := fun z hz => by
    have hz' := hcorner z hz
    obtain ⟨x₀, hxL, hx, hxd⟩ :
        ∃ x₀ ∈ Lv, x₀ ∈ Ioo (a - 3 * ε) (b + 3 * ε) ∧ k₀ (d z) = e (v, x₀) := by
      rcases hz with rfl | rfl
      · exact ⟨a, ha, ⟨by linarith, by linarith⟩, (hdk _ hz').trans hg1⟩
      · exact ⟨b, hb, ⟨by linarith, by linarith⟩, (hdk _ hz').trans hgm1⟩
    obtain ⟨q, p, U, hU, hwU, hq, hp, hA, hB', hs⟩ := hread _ x₀ hx hxd
    exact ⟨q, p, U, hU, hwU, hq, hp, hA, hB' hxL, hs⟩
  -- the push in the plane
  have hcs : ∀ {x}, x ∈ Icc a b → x ∈ Icc (a - 3 * ε) (b + 3 * ε) := fun {x} hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hseg0 : ∀ y ∈ seg, F.core i y = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (he.core_iff _ (hbox hx) (show 0 ≤ x by linarith [hx.1])).2.2 hv1
  have hbig : IsPushBigon (k₀ ⁻¹' seg) (k₀ ⁻¹' (φ ⁻¹' {1})) d :=
    { isBigon := ⟨hd, fun z hz => by
          show k₀ (d z) ∈ seg
          rw [hdk z (mem_closedBall_zero_iff.2 hz.1.le)]
          exact image_mono (fun x hx => hcs hx) (hg.upper hz),
        fun z hz => by
          show φ (k₀ (d z)) = 1
          rw [hdk z (mem_closedBall_zero_iff.2 hz.1.le)]
          exact hg.lower hz⟩
      isClosed_left := hsegc.isClosed.preimage hkc
      isClosed_right := (isClosed_singleton.preimage hφ.contMDiff.continuous).preimage hkc
      regular_left := fun w hw => by
        obtain ⟨x₀, hx, hwx⟩ := hAsrc w hw
        obtain ⟨q, p, U, hU, hwU, hq, hp, hA, -, hs⟩ := hread w x₀ hx hwx
        exact CrossesAt.left (B := p ⁻¹' {0})
          ⟨q, p, U, hU, hwU, hq, hp, hA, inter_comm _ _, hs⟩
      regular_right := hB
      crosses := hcross
      lower_notMem := fun z h1 h2 hz => (hglow z h1 h2).ne <| hseg0 _ <|
        hdk z (mem_closedBall_zero_iff.2 h1.le) ▸ hz
      notMem_closure := fun z _ => by
        rw [show k₀ ⁻¹' seg ∩ d '' ball 0 1 = ∅ from eq_empty_iff_forall_notMem.2 fun w hw => by
          obtain ⟨hw, u, hu, rfl⟩ := hw
          exact (hgin u hu).ne (hseg0 _ (hdk u (ball_subset_closedBall hu) ▸ hw))]
        simp }
  obtain ⟨T, ⟨K, hK, hKW, hTfix⟩, -, hTAB, -⟩ := exists_motion_planeBigon hbig isClosed_empty
    (fun x hx => hx.elim) (fun x hx => hx.2.elim) (fun x hx => hx.1.elim) (inter_empty _)
    (fun u _ _ hu => (hu (mem_sphere_zero_iff_norm.2 norm_one)).elim)
    (fun ⟨u, hu, _⟩ => (hu.upper (x := 1) ⟨norm_one, le_rfl⟩).elim)
    (fun ⟨u, hu, _⟩ => (hu.lower (x := 1) ⟨norm_one, le_rfl⟩).elim) hW₀
    (image_subset_iff.2 hsrc)
  -- the push spread over the tube
  obtain ⟨r, hr, hrK⟩ : ∃ r > 0, K ×ˢ closedBall (0 : ℝ) r ⊆ Θ₀.source := by
    obtain ⟨u, w, -, hw, hKu, h0w, huw⟩ := generalized_tube_lemma hK isCompact_singleton
      Θ₀.open_source (show K ×ˢ {(0 : ℝ)} ⊆ Θ₀.source from fun p ⟨hp1, (hp2 : p.2 = 0)⟩ => by
        rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp2]
        exact hKW hp1)
    obtain ⟨r, hr, hrw⟩ := nhds_basis_closedBall.mem_iff.1
      (hw.mem_nhds (h0w (mem_singleton 0)))
    exact ⟨r, hr, (prod_mono hKu hrw).trans huw⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hsc : ∀ s : ℝ, ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℂ × ℝ => (s * χ p.2, p.1) := fun s =>
    ((contDiff_const.mul (hχ.comp contDiff_snd)).contMDiff).prodMk contDiff_fst.contMDiff
  let T' : ℝ → ((ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) := fun s =>
    { toFun := fun p => (T.toFun (s * χ p.2) p.1, p.2)
      invFun := fun p => (T.invFun (s * χ p.2) p.1, p.2)
      left_inv := fun p => Prod.ext (T.left_inv _ _) rfl
      right_inv := fun p => Prod.ext (T.right_inv _ _) rfl
      contMDiff_toFun := (T.contMDiff_toFun.comp (hsc s)).prodMk_space contDiff_snd.contMDiff
      contMDiff_invFun := (T.contMDiff_invFun.comp (hsc s)).prodMk_space contDiff_snd.contMDiff }
  have hT'c : Continuous fun q : ℝ × (ℂ × ℝ) => T' q.1 q.2 :=
    (T.contMDiff_toFun.continuous.comp ((continuous_fst.mul (hχ.continuous.comp
      (continuous_snd.comp continuous_snd))).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  obtain ⟨Θ, hΘc, hΘ₁0, hΘe, hΘfix⟩ := Chartwise.exists_family_supported (F := EuclideanSpace ℝ
    (Fin 3)) Θ₀ hΘs hΘt T' hT'c (fun p =>
      Prod.ext (show T.toFun (0 * χ p.2) p.1 = p.1 by rw [zero_mul, T.zero]) rfl)
    (hK.prod (isCompact_closedBall (0 : ℝ) r)) hrK fun s p hp => Prod.ext (by
      show T.toFun (s * χ p.2) p.1 = p.1
      by_cases h : p.1 ∈ K
      · rw [χ.zero_of_le_dist (show r ≤ dist p.2 0 from
          (not_le.1 fun h' => hp ⟨h, mem_closedBall.2 h'⟩).le), mul_zero, T.zero]
      · exact hTfix _ _ h) rfl
  set C := Θ₀ '' (K ×ˢ closedBall (0 : ℝ) r)
  have hCΩ : ∀ y ∈ C, y ∈ Ω := fun y ⟨p, hp, hpy⟩ => hpy ▸ hΘΩ (Θ₀.map_source (hrK hp))
  refine ⟨ε, hε, hε0, hε1, hsep, Θ, C, hΘc, hΘ₁0, ((hK.prod (isCompact_closedBall (0 : ℝ) r)
    ).image_of_continuousOn (Θ₀.continuousOn.mono hrK)).isClosed, fun y hy => (hCΩ y hy).1.1.1,
    hΘfix, fun y hy j hj => interior_subset (hCΩ y hy).1.1.2 j hj, fun y hy hk => ?_,
    fun p hp hp0 hpx hpC => (hCΩ _ hpC).2 (.inl ⟨p, ⟨hp, hp0, hpx⟩, rfl⟩), fun x hx hφx => ?_⟩
  · obtain ⟨p, hp, rfl⟩ : y ∈ e '' slice := by_contra fun h =>
      (hCΩ y hy).2 (.inr ⟨⟨(hCΩ y hy).1.1.1.le, hk⟩, h⟩)
    exact ⟨p, ⟨⟨(show ‖p.1‖ ≤ 4 by linarith [show ‖p.1‖ < 2 from hp.2.1]),
      abs_le.2 ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩, hp.2.2⟩, rfl⟩
  · -- a point of the slice on the moved sheet would be a corner that the push removes
    have hxS : x ∈ Icc (a - 3 * ε) (b + 3 * ε) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hyS : e (v, x) ∈ discSet P F.core F.disc := by
      simpa using he.ray_mem_discSet hv (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
        ⟨by linarith [hxS.1], by linarith [hxS.2]⟩
    obtain ⟨w, hw⟩ : ∃ w, k₀ w = e (v, x) ∧ Θ 1 (e (v, x)) = k₀ (T.toFun 1 w) := by
      by_cases hC : e (v, x) ∈ C
      · obtain ⟨⟨w, t⟩, hp, hpy⟩ := hC
        have ht : t = 0 := by
          rw [show t = G (Θ₀ (w, t)) from (hΘG _ (hrK hp)).symm, hpy]
          simp [G, show F.disc (e (v, x)) = 1 from hyS.2]
        subst ht
        have hT'0 : T' 1 (w, 0) = (T.toFun 1 w, 0) := by
          show (T.toFun (1 * χ 0) w, (0 : ℝ)) = _
          rw [χ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le), one_mul]
        have hTK : T.toFun 1 w ∈ K := by
          by_contra h
          have h1 := congrArg (T.invFun 1) (hTfix 1 _ h)
          rw [T.left_inv, T.left_inv] at h1
          exact h (h1.symm ▸ hp.1)
        refine ⟨w, (hΘ0 w (hrK hp)).symm.trans hpy, ?_⟩
        rw [← hpy, hΘe 1 _ (hrK hp), hT'0, hΘ0 _ (hKW hTK)]
      · rw [hΘfix 1 _ hC] at hφx ⊢
        have hxL : x ∈ Lv := (he.sheet_iff _ (hbox hxS) (show 0 ≤ x by linarith [hxS.1])).1 hφx
        obtain ⟨z, hz, hzx⟩ : ∃ z ∈ closedBall (0 : ℂ) 1, g z = e (v, x) := by
          rcases hsep x hxL hxS with rfl | rfl
          · exact ⟨1, hcorner 1 (.inl rfl), hg1⟩
          · exact ⟨-1, hcorner (-1) (.inr rfl), hgm1⟩
        have hwk : k₀ (d z) = e (v, x) := (hdk z hz).trans hzx
        refine ⟨d z, hwk, ?_⟩
        by_cases hdK : d z ∈ K
        · exact absurd ⟨(d z, 0), ⟨hdK, mem_closedBall_self hr.le⟩,
            (hΘ0 _ (hsrc z hz)).trans hwk⟩ hC
        · rw [hTfix 1 _ hdK, hwk]
    obtain ⟨⟨hA', hB'⟩, hne⟩ := hTAB ⟨mem_image_of_mem _
      (show w ∈ k₀ ⁻¹' seg from ⟨x, hxS, hw.1.symm⟩),
      (show φ (k₀ (T.toFun 1 w)) = 1 from hw.2 ▸ hφx)⟩
    obtain ⟨x', hx', hxe⟩ := hA'
    have hxL : x' ∈ Lv := (he.sheet_iff _ (hbox hx') (show 0 ≤ x' by linarith [hx'.1])).1
      (show φ (e (v, x')) = 1 from (show e (v, x') = k₀ (T.toFun 1 w) from hxe) ▸ hB')
    refine hne ?_
    rcases hsep x' hxL hx' with rfl | rfl
    · exact .inl (hki (hxe.symm.trans ((hdk _ (hcorner 1 (.inl rfl))).trans hg1).symm))
    · exact .inr (hki (hxe.symm.trans ((hdk _ (hcorner (-1) (.inr rfl))).trans hgm1).symm))

end Canon.Sutured.Frame.IsFingerChart

end
