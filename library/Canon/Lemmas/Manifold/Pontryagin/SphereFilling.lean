/-
Fillings of framings standard at infinity and change of the chart of the sphere.
-/
import Canon.Lemmas.Manifold.FramingNumberDiffeomorph
import Canon.Lemmas.Manifold.StandardFraming.Existence
import Canon.Lemmas.Manifold3.KKT.EndGerm

/-!
# Fillings of framings standard at infinity

A framing standard at infinity is filled over a small ball by the frame
`w ↦ (|w|² - a²) - 2 w wᵀ - 2 a [w]ₓ`, for a cut-off `a` of the size of the ball; the same frame
fills the translations of three-space over the point at infinity of the three-sphere.  Two ways of
seeing three-space with a point at infinity are carried into one another by a diffeomorphism, so
the Pontryagin number of the filled translations does not depend on them.

## Main results

* `Manifold.IsStandardAtInfinity.exists_isFilledFraming_capFrame`: the filling.
* `Manifold.exists_translationChart`: the three-sphere as three-space with a point at infinity.
* `Manifold.IsStandardAtInfinity.exists_fillings`: the data of an asymptotic Pontryagin number,
  with both fillings smooth framings.
* `Manifold.IsFramingNumber.of_endChart`: independence of the chart of the sphere.
-/

open Set Module Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

open TranslationFilling StandardFraming

/-- The filling frame of the ball of radius `ρ`: seen from infinity it is the frame of
translations away from the ball of radius `ρ / 2`. -/
def capFrame (ρ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  turnEquiv (cap ((4 * ρ)⁻¹ • w)) w

theorem capFrame_turn_pos (ρ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    0 < cap ((4 * ρ)⁻¹ • w) ^ 2 + ‖w‖ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [cap]
  · have := norm_pos_iff.2 hw
    positivity

theorem capFrame_apply (ρ : ℝ) (w v : EuclideanSpace ℝ (Fin 3)) :
    capFrame ρ w v = turn (cap ((4 * ρ)⁻¹ • w)) w v :=
  DFunLike.congr_fun (coe_turnEquiv (capFrame_turn_pos ρ w)) v

theorem contDiff_capFrame (ρ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ fun w => capFrame ρ w v := by
  have h : (fun w => capFrame ρ w v) = fun w => turn (cap ((4 * ρ)⁻¹ • w)) w v :=
    funext fun w => capFrame_apply ρ w v
  rw [h]
  exact contDiff_turn_comp (a := fun w => cap ((4 * ρ)⁻¹ • w)) (z := fun w => w)
    (contDiff_cap.comp (contDiff_const_smul _)) contDiff_id v

theorem map_capFrame (ρ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (capFrame ρ w)
      ((Orientation.euclidean 3).toFun 0) = -(Orientation.euclidean 3).toFun 0 := by
  refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 ?_
  rw [capFrame, coe_turnEquiv (capFrame_turn_pos ρ w)]
  exact det_turn_neg (capFrame_turn_pos ρ w)

theorem capFrame_eq_fderiv_inversion {ρ : ℝ} (hρ : 0 < ρ) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ρ / 2 ≤ ‖w‖) (v : EuclideanSpace ℝ (Fin 3)) :
    capFrame ρ w v = fderiv ℝ (EuclideanGeometry.inversion 0 1)
      (EuclideanGeometry.inversion 0 1 w) v := by
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
  have hinv : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 w ≠ 0 := by
    rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
    exact hw0
  have hc : 1 / 8 ≤ ‖(4 * ρ)⁻¹ • w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    linarith
  rw [capFrame_apply, cap_eq_zero hc, fderiv_inversion_eq_turn hinv,
    EuclideanGeometry.inversion_inversion _ one_ne_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {r ρ : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- A smooth frame takes constants to smooth fields. -/
theorem contMDiffOn_frame_apply {U : Set M}
    (h : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) U) (v : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p => (⟨p, τ p v⟩ : TangentBundle (𝓡 3) M)) U := by
  refine (ContMDiffOn.sum_section (s := Finset.univ)
    (t := fun i p => v i • τ p (EuclideanSpace.single i 1)) fun i _ =>
      (h.contMDiffOn i).const_smul_section).congr fun p _ => ?_
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp

/-- **A framing standard at infinity is filled by the cap frame of every smaller ball**, to a
smooth framing of the manifold. -/
theorem IsStandardAtInfinity.exists_isFilledFraming_capFrame [T2Space M]
    (hs : IsStandardAtInfinity o e r τ) (hρ : 0 < ρ) (hρr : ρ < r) :
    ∃ τ', IsFilledFraming e ρ (capFrame ρ) τ τ' ∧ IsFraming o τ' ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i p => τ' p (EuclideanSpace.single i 1)) univ := by
  classical
  obtain ⟨⟨hl, hinj, hor⟩, -, hr1, hfr, hpos, hstd⟩ := hs
  let E := EuclideanSpace ℝ (Fin 3)
  have hB : closedBall (0 : E) ρ ⊆ ball 0 r := closedBall_subset_ball hρr
  have hB1 : ball (0 : E) r ⊆ ball 0 1 := ball_subset_ball hr1
  let C := e '' closedBall (0 : E) ρ
  let inv : M → E := invFunOn e (closedBall (0 : E) ρ)
  have hinvmem : ∀ p ∈ C, inv p ∈ closedBall (0 : E) ρ := fun p hp => invFunOn_mem hp
  have hinveq : ∀ p ∈ C, e (inv p) = p := fun p hp => invFunOn_eq hp
  let τ' (p : M) : E ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
    if hp : p ∈ C then (capFrame ρ (inv p)).trans
      (show E ≃ₗ[ℝ] E from ((hl ⟨inv p, hB1 (hB (hinvmem p hp))⟩).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv)
    else τ p
  have hin : ∀ w ∈ closedBall (0 : E) ρ, ∀ v,
      τ' (e w) v = mfderiv (𝓡 3) (𝓡 3) e w (capFrame ρ w v) := by
    intro w hw v
    have hC : e w ∈ C := mem_image_of_mem e hw
    have heq : inv (e w) = w :=
      hinj (hB1 (hB (hinvmem _ hC))) (hB1 (hB hw)) (hinveq _ hC)
    have key : ∀ (y : E) (hy : y ∈ ball (0 : E) 1), y = w →
        (show E from (hl ⟨y, hy⟩).mfderivToContinuousLinearEquiv (n := ∞) (by simp)
          (capFrame ρ y v)) = (show E from mfderiv (𝓡 3) (𝓡 3) e w (capFrame ρ w v)) := by
      rintro y hy rfl
      exact DFunLike.congr_fun ((hl ⟨y, hy⟩).mfderivToContinuousLinearEquiv_coe (by simp)) _
    simp only [τ', dif_pos hC]
    exact key _ (hB1 (hB (hinvmem _ hC))) heq
  have hout : ∀ p, p ∉ C → τ' p = τ p := fun p hp => dif_neg hp
  have hagree : ∀ u ∈ ball (0 : E) r, ∀ v,
      τ' (e u) v = mfderiv (𝓡 3) (𝓡 3) e u (capFrame ρ u v) := by
    intro u hu v
    by_cases hu' : u ∈ closedBall (0 : E) ρ
    · exact hin u hu' v
    · have hu2 : ρ < ‖u‖ := not_le.1 fun h => hu' (mem_closedBall_zero_iff.2 h)
      have hC : e u ∉ C := by
        rintro ⟨x, hx, hxe⟩
        exact hu' (hinj (hB1 (hB hx)) (hB1 hu) hxe ▸ hx)
      rw [hout _ hC, hstd u (fun h => by rw [h, norm_zero] at hu2; linarith)
        (mem_ball_zero_iff.1 hu), capFrame_eq_fderiv_inversion hρ (by linarith)]
  have hcont : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e (ball (0 : E) 1) := fun x hx =>
    (hl ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt
  have hCcl : IsClosed C :=
    ((isCompact_closedBall (0 : E) ρ).image_of_continuousOn
      (hcont.continuousOn.mono (hB.trans hB1))).isClosed
  have hτs : ∀ v, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E)) ∞
      (fun p => (⟨p, τ' p v⟩ : TangentBundle (𝓡 3) M)) := fun v p => by
    by_cases hp : p ∈ C
    · obtain ⟨w, hw, rfl⟩ := hp
      let hloc := hl ⟨w, hB1 (hB hw)⟩
      have hww : hloc.localInverse (e w) = w :=
        hloc.localInverse_left_inv hloc.localInverse_mem_target
      have hi : ContMDiffAt (𝓡 3) (𝓡 3) ∞ hloc.localInverse (e w) :=
        hloc.localInverse_contMDiffAt
      have hsec : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E)) ∞
          (fun x : E => (⟨x, capFrame ρ x v⟩ : TangentBundle (𝓡 3) E)) := fun x =>
        contMDiffAt_vectorSpace_iff_contDiffAt.2 (contDiff_capFrame ρ v).contDiffAt
      have ht := hcont.contMDiffOn_tangentMapWithin (m := ∞) (by simp) isOpen_ball.uniqueMDiffOn
      have hev : ∀ᶠ q in 𝓝 (e w), hloc.localInverse q ∈ ball (0 : E) r ∧
          e (hloc.localInverse q) = q :=
        Filter.Eventually.and
          (hi.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hww]; exact hB hw)))
          (Filter.eventually_of_mem
            (hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source)
            fun q hq => hloc.localInverse_right_inv hq)
      refine ((ht.contMDiffAt ?_).comp (e w) ((hsec _).comp (e w) hi)).congr_of_eventuallyEq ?_
      · refine (isOpen_ball.preimage (FiberBundle.continuous_proj E _)).mem_nhds ?_
        show hloc.localInverse (e w) ∈ ball (0 : E) 1
        rw [hww]
        exact hB1 (hB hw)
      · filter_upwards [hev] with q hq
        show (⟨q, τ' q v⟩ : TangentBundle (𝓡 3) M) = ⟨e (hloc.localInverse q),
          mfderivWithin (𝓡 3) (𝓡 3) e (ball (0 : E) 1) (hloc.localInverse q)
            (capFrame ρ (hloc.localInverse q) v)⟩
        rw [mfderivWithin_of_isOpen isOpen_ball (hB1 hq.1), ← hagree _ hq.1 v, hq.2]
    · have hp0 : p ≠ e 0 := fun h => hp ⟨0, mem_closedBall_self hρ.le, h.symm⟩
      refine ((contMDiffOn_frame_apply hfr v).contMDiffAt
        (isOpen_compl_singleton.mem_nhds hp0)).congr_of_eventuallyEq ?_
      filter_upwards [hCcl.isOpen_compl.mem_nhds hp] with q hq
      rw [hout q hq]
  refine ⟨τ', ⟨hout, hin⟩, ⟨continuous_frame_of_contMDiff hτs, fun p => ?_⟩,
    isLocalFrameOn_of_contMDiffOn fun v => (hτs v).contMDiffOn⟩
  by_cases hp : p ∈ C
  · obtain ⟨w, hw, rfl⟩ := hp
    obtain ⟨A, hA, hAo⟩ := hor w (hB1 (hB hw))
    have hfac : τ' (e w) = (capFrame ρ w).trans A :=
      LinearEquiv.ext fun v => (hin w hw v).trans (hA _).symm
    have := (Orientation.reindex_finCongr_self _ _).symm.trans hAo
    rw [hfac]
    refine ((map_trans_apply (capFrame ρ w) A _).trans
      (congrArg (_root_.Orientation.map _ A) (map_capFrame ρ w))).trans ?_
    exact (_root_.Orientation.map_neg A _).trans
      ((congrArg Neg.neg this).trans (neg_neg (o.toFun (e w))))
  · rw [hout p hp]
    exact hpos p fun h => hp ⟨0, mem_closedBall_self hρ.le, h.symm⟩

/-- The three-sphere is three-space with a point at infinity: an orientation-preserving
parametrisation `φ` of the complement of a point, glued by the inversion to a parametrisation of a
neighbourhood of the point. -/
theorem exists_translationChart :
    ∃ φ e : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧
      Injective φ ∧ Injective e ∧ range φ = {e 0}ᶜ ∧
      (∀ w, w ≠ 0 → φ (EuclideanGeometry.inversion 0 1 w) = e w) ∧
      ∃ x, (Orientation.euclidean 3).PreservesAt (sphereOrientation 3) φ x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hx : x ≠ 0 := fun h => by
    simpa [x] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have hinv : ∀ {w : EuclideanSpace ℝ (Fin 3)}, w ≠ 0 →
      EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 w ≠ 0 := fun {w} hw => by
    rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
    exact hw
  rcases Orientation.preservesAt_or_neg (Orientation.euclidean 3) (sphereOrientation 3)
    ((isLocalDiffeomorph_sphereBall v x).bijective_mfderiv (by simp)) with h | h
  · refine ⟨sphereBall v, sphereBall' v, isLocalDiffeomorph_sphereBall v,
      isLocalDiffeomorph_sphereBall' v, injective_sphereBall v, injective_sphereBall' v, ?_,
      fun w hw => ?_, x, h⟩
    · rw [range_sphereBall, sphereBall'_zero]
    · rw [sphereBall_eq_sphereBall'_inversion v (hinv hw),
        EuclideanGeometry.inversion_inversion _ one_ne_zero]
  · refine ⟨sphereBall' v, sphereBall v, isLocalDiffeomorph_sphereBall' v,
      isLocalDiffeomorph_sphereBall v, injective_sphereBall' v, injective_sphereBall v, ?_,
      fun w hw => (sphereBall_eq_sphereBall'_inversion v hw).symm,
      EuclideanGeometry.inversion 0 1 x, ?_⟩
    · rw [range_sphereBall', sphereBall_zero]
    · have hd : MDifferentiableAt (𝓡 3) (𝓡 3)
          (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (EuclideanGeometry.inversion 0 1 x) :=
        ((contDiffAt_const.inversion contDiffAt_const contDiffAt_id (hinv hx)
          (n := (1 : ℕ∞))).differentiableAt (by simp)).mdifferentiableAt
      refine (Orientation.PreservesAt.comp (g := sphereBall (n := 3) v)
        (f := EuclideanGeometry.inversion 0 1) (o' := -Orientation.euclidean 3)
        (o'' := sphereOrientation 3) (x := EuclideanGeometry.inversion 0 1 x) ?_
        (preservesAt_neg_inversion (hinv hx))
        ((isLocalDiffeomorph_sphereBall v _).contMDiffAt.mdifferentiableAt (by simp))
        hd).congr_of_eventuallyEq (Filter.eventually_of_mem
          (isOpen_compl_singleton.mem_nhds (hinv hx)) fun w hw => ?_)
      · rw [EuclideanGeometry.inversion_inversion _ one_ne_zero]
        have := Orientation.preservesAt_neg_neg_iff.2 h
        rwa [Orientation.neg_neg] at this
      · show sphereBall v (EuclideanGeometry.inversion 0 1 w) = sphereBall' v w
        rw [sphereBall_eq_sphereBall'_inversion v (hinv hw),
          EuclideanGeometry.inversion_inversion _ one_ne_zero]

/-- **Fillings exist.** A framing standard at infinity and the frame of translations of
three-space are filled by one frame of a small ball to smooth framings of the manifold and of the
three-sphere. -/
theorem IsStandardAtInfinity.exists_fillings [T2Space M] (hs : IsStandardAtInfinity o e r τ) :
    ∃ (ρ : ℝ) (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3))
      (e₀ φ₀ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (τ₀ τ₀' : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      0 < ρ ∧ ρ < r ∧
      IsEndParametrisation (sphereOrientation 3) e₀ ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₀ ∧ Injective φ₀ ∧ range φ₀ = {e₀ 0}ᶜ ∧
      (∀ w, w ≠ 0 → ‖w‖ < 1 → φ₀ (EuclideanGeometry.inversion 0 1 w) = e₀ w) ∧
      (∀ x v, τ₀ (φ₀ x) v = mfderiv (𝓡 3) (𝓡 3) φ₀ x v) ∧
      IsFilledFraming e ρ h τ τ' ∧ IsFilledFraming e₀ ρ h τ₀ τ₀' ∧
      IsFraming o τ' ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i p => τ' p (EuclideanSpace.single i 1)) univ ∧
      IsFraming (sphereOrientation 3) τ₀' ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i p => τ₀' p (EuclideanSpace.single i 1)) univ := by
  obtain ⟨φ, e₀, hφ, he₀, hφi, hei, hr, hglue, ho⟩ := exists_translationChart
  obtain ⟨τ₀, -, -, hτ₀, hs₀, -⟩ := exists_filledTranslations hφ he₀ hφi hei hr hglue ho
  have hr0 : 0 < r := hs.2.1
  set s : ℝ := min r (1 / 2)
  have hspos : 0 < s := lt_min hr0 (by norm_num)
  have hρs : s / 2 < s := half_lt_self hspos
  obtain ⟨τ', hfill, hF, hfr⟩ :=
    hs.exists_isFilledFraming_capFrame (ρ := s / 2) (half_pos hspos)
      (hρs.trans_le (min_le_left _ _))
  obtain ⟨τ₀', hfill₀, hF₀, hfr₀⟩ :=
    (hs₀.of_eqOn hs₀.1 hspos (min_le_right _ _) fun _ _ => rfl).exists_isFilledFraming_capFrame
      (half_pos hspos) hρs
  exact ⟨s / 2, capFrame (s / 2), e₀, φ, τ₀, τ₀', τ', half_pos hspos,
    hρs.trans_le (min_le_left _ _), hs₀.1, hφ, hφi, hr, fun w hw _ => hglue w hw, hτ₀, hfill,
    hfill₀, hF, hfr, hF₀, hfr₀⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : Orientation (𝓡 3) N}
  {φ : EuclideanSpace ℝ (Fin 3) → M}
  {e' φ' : EuclideanSpace ℝ (Fin 3) → N}

/-- A parametrisation glued to an end parametrisation by the inversion preserves orientation. -/
theorem preservesAt_of_inversion_eq (he : IsEndParametrisation o e)
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hglue : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ (EuclideanGeometry.inversion 0 1 w) = e w)
    (x : EuclideanSpace ℝ (Fin 3)) : (Orientation.euclidean 3).PreservesAt o φ x := by
  refine preservesAt_of_exists hφ ?_ x
  obtain ⟨hl, -, hor⟩ := he
  let w : EuclideanSpace ℝ (Fin 3) := (2 : ℝ)⁻¹ • EuclideanSpace.single 0 1
  have hw : ‖w‖ < 1 := by simp [w, norm_smul]; norm_num
  have hw0 : w ≠ 0 := fun h => by
    simpa [w] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  set x₀ := EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 w with hx₀
  have hx0 : x₀ ≠ 0 := by
    rw [hx₀, Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
    exact hw0
  have hinv : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x₀ = w :=
    EuclideanGeometry.inversion_inversion _ one_ne_zero w
  have hwb : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_ball_zero_iff.2 hw
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3)
      (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ :=
    ((contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx0
      (n := (1 : ℕ∞))).differentiableAt (by simp)).mdifferentiableAt
  have hne : ∀ᶠ y in 𝓝 x₀, φ y = e (EuclideanGeometry.inversion 0 1 y) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0,
      hd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hinv ▸ hwb))] with y hy hy'
    have hy0 : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 y ≠ 0 := by
      rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
      exact hy
    exact (congrArg φ (EuclideanGeometry.inversion_inversion _ one_ne_zero y).symm).trans
      (hglue _ hy0 (mem_ball_zero_iff.1 hy'))
  have hc := Orientation.PreservesAt.comp (g := e) (f := EuclideanGeometry.inversion 0 1)
    (o' := -Orientation.euclidean 3) (x := x₀) (by rw [hinv]; exact (hor w hwb).neg)
    (preservesAt_neg_inversion hx0)
    (by rw [hinv]; exact (hl ⟨w, hwb⟩).contMDiffAt.mdifferentiableAt (by simp)) hd
  exact ⟨x₀, (by rwa [Orientation.neg_neg] at hc : Orientation.PreservesAt _ _ _ _
    ).congr_of_eventuallyEq (Filter.EventuallyEq.symm hne)⟩

section Change

variable (e φ e' φ')

open scoped Classical in
/-- The map between two spaces seen as three-space with a point at infinity. -/
def endChartMap (p : M) : N :=
  if p = e 0 then e' 0 else φ' (invFun φ p)

variable {e φ e' φ'}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
theorem endChartMap_apply (hφi : Injective φ) (hr : range φ = {e 0}ᶜ)
    (x : EuclideanSpace ℝ (Fin 3)) : endChartMap e φ e' φ' (φ x) = φ' x := by
  have : φ x ≠ e 0 := mem_compl_singleton_iff.1 (hr ▸ mem_range_self x)
  rw [endChartMap, if_neg this, leftInverse_invFun hφi x]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
theorem endChartMap_end (hφi : Injective φ)
    (hr : range φ = {e 0}ᶜ)
    (hglue : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ (EuclideanGeometry.inversion 0 1 w) = e w)
    (hglue' : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ' (EuclideanGeometry.inversion 0 1 w) = e' w)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ < 1) : endChartMap e φ e' φ' (e w) = e' w := by
  rcases eq_or_ne w 0 with rfl | h0
  · exact if_pos rfl
  · rw [← hglue w h0 hw, endChartMap_apply hφi hr, hglue' w h0 hw]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
theorem endChartMap_endChartMap (hφi : Injective φ) (hr : range φ = {e 0}ᶜ)
    (hφi' : Injective φ') (hr' : range φ' = {e' 0}ᶜ) (p : M) :
    endChartMap e' φ' e φ (endChartMap e φ e' φ' p) = p := by
  by_cases hp : p = e 0
  · rw [hp, show endChartMap e φ e' φ' (e 0) = e' 0 from if_pos rfl]
    exact if_pos rfl
  · obtain ⟨x, rfl⟩ : p ∈ range φ := by rw [hr]; exact hp
    rw [endChartMap_apply hφi hr, endChartMap_apply hφi' hr']

theorem contMDiff_endChartMap [T2Space M] (he : IsEndParametrisation o e)
    (he' : IsEndParametrisation o' e')
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hφi : Injective φ) (hr : range φ = {e 0}ᶜ)
    (hglue : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ (EuclideanGeometry.inversion 0 1 w) = e w)
    (hφ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ')
    (hglue' : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ' (EuclideanGeometry.inversion 0 1 w) = e' w) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (endChartMap e φ e' φ') := fun p => by
  by_cases hp : p = e 0
  · subst hp
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      mem_ball_self one_pos
    let hloc := he.1 ⟨0, h0⟩
    have hz : hloc.localInverse (e 0) = 0 :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hi := hloc.localInverse_contMDiffAt
    have he'0 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e' (hloc.localInverse (e 0)) := by
      rw [hz]
      exact (he'.1 ⟨0, h0⟩).contMDiffAt
    refine (he'0.comp (e 0) hi).congr_of_eventuallyEq ?_
    filter_upwards [hi.continuousAt.preimage_mem_nhds
      ((isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1)).mem_nhds (hz.symm ▸ h0)),
      hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with q hq hqs
    show endChartMap e φ e' φ' q = e' (hloc.localInverse q)
    conv_lhs => rw [← hloc.localInverse_right_inv hqs]
    exact endChartMap_end hφi hr hglue hglue' (mem_ball_zero_iff.1 hq)
  · obtain ⟨Φ, hΦs, hΦ⟩ := exists_partialDiffeomorph_of_injective hφ hφi
    obtain ⟨x, rfl⟩ : p ∈ range φ := by rw [hr]; exact hp
    have hx : φ x ∈ Φ.target := by
      rw [← congrFun hΦ x]
      exact Φ.toPartialEquiv.map_source (by rw [hΦs]; trivial)
    refine ((hφ'.contMDiff.contMDiffAt).comp (φ x)
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hx] with q hq
    show endChartMap e φ e' φ' q = φ' (Φ.invFun q)
    conv_lhs => rw [← Φ.toPartialEquiv.right_inv' hq, show Φ.toPartialEquiv.toFun = φ from hΦ]
    exact endChartMap_apply hφi hr _

/-- **Independence of the chart of the filled manifold.**  A manifold seen as three-space with a
point at infinity in two ways, with the translations filled by one frame of one ball: every
Pontryagin number of one filled framing is one of the other. -/
theorem IsFramingNumber.of_endChart [T2Space M] [T2Space N]
    (he : IsEndParametrisation o e) (he' : IsEndParametrisation o' e')
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hφi : Injective φ) (hr : range φ = {e 0}ᶜ)
    (hglue : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ (EuclideanGeometry.inversion 0 1 w) = e w)
    (hφ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ') (hφi' : Injective φ')
    (hr' : range φ' = {e' 0}ᶜ)
    (hglue' : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ' (EuclideanGeometry.inversion 0 1 w) = e' w)
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {τ₁ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {τ₂ τ₂' : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτ : ∀ x v, τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x v)
    (hτ₂ : ∀ x v, τ₂ (φ' x) v = mfderiv (𝓡 3) (𝓡 3) φ' x v)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hfill : IsFilledFraming e ρ h τ τ₁) (hfill' : IsFilledFraming e' ρ h τ₂ τ₂')
    {q : ℝ} (hq : IsFramingNumber o τ₁ q) : IsFramingNumber o' τ₂' q := by
  let Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := endChartMap e φ e' φ'
      invFun := endChartMap e' φ' e φ
      left_inv := endChartMap_endChartMap hφi hr hφi' hr'
      right_inv := endChartMap_endChartMap hφi' hr' hφi hr
      contMDiff_toFun := contMDiff_endChartMap he he' hφ hφi hr hglue hφ' hglue'
      contMDiff_invFun := contMDiff_endChartMap he' he hφ' hφi' hr' hglue' hφ hglue }
  have hΦφ : ∀ x, Φ (φ x) = φ' x := endChartMap_apply hφi hr
  have hΦe : ∀ {w : EuclideanSpace ℝ (Fin 3)}, ‖w‖ < 1 → Φ (e w) = e' w := fun hw =>
    endChartMap_end hφi hr hglue hglue' hw
  have hdφ : ∀ x v, mfderiv (𝓡 3) (𝓡 3) Φ (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x v) =
      mfderiv (𝓡 3) (𝓡 3) φ' x v := fun x v => by
    rw [← mfderiv_comp_apply x (Φ.mdifferentiable (by simp) _)
      ((hφ x).contMDiffAt.mdifferentiableAt (by simp)),
      show ⇑Φ ∘ φ = φ' from funext hΦφ]
  have hde : ∀ {w : EuclideanSpace ℝ (Fin 3)}, ‖w‖ < 1 → ∀ v,
      mfderiv (𝓡 3) (𝓡 3) Φ (e w) (mfderiv (𝓡 3) (𝓡 3) e w v) =
        mfderiv (𝓡 3) (𝓡 3) e' w v := fun {w} hw v => by
    have hb := mem_ball_zero_iff.2 hw
    rw [← mfderiv_comp_apply w (Φ.mdifferentiable (by simp) _)
      ((he.1 ⟨w, hb⟩).contMDiffAt.mdifferentiableAt (by simp))]
    rw [Filter.EventuallyEq.mfderiv_eq (f := e') (f₁ := ⇑Φ ∘ e)
      (eventually_of_mem (isOpen_ball.mem_nhds hb) fun u hu => hΦe (mem_ball_zero_iff.1 hu))]
    rfl
  have hΦo : o.Preserves o' Φ := fun p => by
    by_cases hp : p = e 0
    · subst hp
      have h0 : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp
      have hb := mem_ball_zero_iff.2 h0
      refine Orientation.preservesAt_neg_neg_iff.1 (Orientation.PreservesAt.of_comp_right
        (he.2.2 0 hb) ((he'.2.2 0 hb).congr_of_eventuallyEq
          (eventually_of_mem (isOpen_ball.mem_nhds hb) fun u hu =>
            (hΦe (mem_ball_zero_iff.1 hu)).symm))
        (Φ.mdifferentiable (by simp) _) ((he.1 ⟨0, hb⟩).contMDiffAt.mdifferentiableAt (by simp)))
    · obtain ⟨x, rfl⟩ : p ∈ range φ := by rw [hr]; exact hp
      exact Orientation.PreservesAt.of_comp_right (preservesAt_of_inversion_eq he hφ hglue x)
        ((preservesAt_of_inversion_eq he' hφ' hglue' x).congr_of_eventuallyEq
          (Eventually.of_forall fun y => (hΦφ y).symm))
        (Φ.mdifferentiable (by simp) _) ((hφ x).contMDiffAt.mdifferentiableAt (by simp))
  have hcb : ∀ {w : EuclideanSpace ℝ (Fin 3)}, w ∈ closedBall 0 ρ → ‖w‖ < 1 := fun hw =>
    (mem_closedBall_zero_iff.1 hw).trans_lt hρ
  have heq : Manifold.mapFraming Φ (by simp) τ₁ = τ₂' := by
    funext p
    obtain ⟨p, rfl⟩ : ∃ x, Φ x = p := ⟨Φ.symm p, Φ.apply_symm_apply p⟩
    refine LinearEquiv.ext fun v => ?_
    rw [mapFraming_apply]
    by_cases hp : p ∈ e '' closedBall 0 ρ
    · obtain ⟨w, hw, rfl⟩ := hp
      have key : ∀ q, q = e' w → (show EuclideanSpace ℝ (Fin 3) from τ₂' q v) =
          (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) e' w (h w v)) := by
        rintro _ rfl
        exact hfill'.2 w hw v
      rw [hfill.2 w hw v]
      exact (hde (hcb hw) (h w v)).trans (key _ (hΦe (hcb hw))).symm
    · rw [hfill.1 p hp]
      obtain ⟨x, rfl⟩ : p ∈ range φ := by
        rw [hr]
        exact fun hp0 => hp ⟨0, mem_closedBall_self hρ0, (mem_singleton_iff.1 hp0).symm⟩
      have hx : Φ (φ x) ∉ e' '' closedBall 0 ρ := by
        rintro ⟨w, hw, hwe⟩
        exact hp ⟨w, hw, Φ.injective (((hΦe (hcb hw)).trans hwe) : Φ (e w) = Φ (φ x))⟩
      have key : ∀ q, q = φ' x → (show EuclideanSpace ℝ (Fin 3) from τ₂ q v) =
          (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) φ' x v) := by
        rintro _ rfl
        exact hτ₂ x v
      rw [hfill'.1 _ hx, hτ x v]
      exact (hdφ x v).trans (key _ (hΦφ x)).symm
  exact heq ▸ hq.mapFraming hΦo

end Change

end Manifold

end
