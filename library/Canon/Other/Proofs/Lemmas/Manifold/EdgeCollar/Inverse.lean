import Canon.Other.Proofs.Lemmas.Manifold.EdgeChart
import Canon.Other.Proofs.Lemmas.Topology.Plane.BoundaryCollar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Inverting coordinates along a line in a surface

A smooth map to the plane with bijective differential at an interior point has a smooth inverse
nearby. If a map to the plane carries a line in a metric space to the first axis and is injective
near each of its points, it is injective on an open set about the whole line that shrinks as fast
as desired. On a connected open set of the plane a smooth immersion into a surface has frames of
one sign.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- A map to the plane that is injective near each point of a line, which it carries to the first
axis, is injective on an open set about the whole line, within any distance `ε`. -/
theorem exists_isOpen_injOn_near_line {X : Type*} [MetricSpace X] {γ : ℝ → X} (hγ : Continuous γ)
    {W : Set X} (hW : IsOpen W) {Φ : X → ℝ × ℝ} (hΦ : ContinuousOn Φ W)
    (hval : ∀ s, Φ (γ s) = (s, 0)) {U : ℝ → Set X} (hU : ∀ s, IsOpen (U s))
    (hUm : ∀ s, γ s ∈ U s) (hUW : ∀ s, U s ⊆ W) (hinj : ∀ s, InjOn Φ (U s))
    {ε : ℝ → ℝ} (hε : Continuous ε) (hε0 : ∀ s, 0 < ε s) :
    ∃ V : Set X, IsOpen V ∧ V ⊆ W ∧ (∀ s, γ s ∈ V) ∧ InjOn Φ V ∧
      (∀ x ∈ V, dist x (γ (Φ x).1) < ε (Φ x).1) ∧ ∀ x ∈ V, ∃ s, x ∈ U s := by
  obtain ⟨r, hr, hrs⟩ := exists_contDiff_pos_of_local
    (P := fun s e => e ≤ ε s ∧ ∃ s₀, Metric.ball (γ s) e ⊆ U s₀)
    (fun s e e' _ hle h => ⟨hle.trans h.1,
      h.2.imp fun _ h' => (Metric.ball_subset_ball hle).trans h'⟩) fun s => by
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 (hU s) _ (hUm s)
    refine ⟨min (R / 2) (ε s / 2), lt_min (half_pos hR) (half_pos (hε0 s)), ?_⟩
    filter_upwards [hε.continuousAt.eventually_const_lt (half_lt_self (hε0 s)),
      hγ.continuousAt.eventually (Metric.ball_mem_nhds (γ s) (half_pos hR))] with x hx hxs
    refine ⟨(min_le_right _ _).trans hx.le, s, fun y hy => hRU ?_⟩
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle y (γ x) (γ s), min_le_left (R / 2) (ε s / 2)]
  have hfst : ContinuousOn (fun x => (Φ x).1) W := continuous_fst.comp_continuousOn hΦ
  refine ⟨{x | x ∈ W ∧ dist x (γ (Φ x).1) < r (Φ x).1}, ?_, fun x hx => hx.1, fun s => ?_, ?_,
    fun x hx => hx.2.trans_le (hrs _).2.1, fun x hx => ?_⟩
  · have hc : ContinuousOn (fun x => dist x (γ (Φ x).1) - r (Φ x).1) W :=
      (continuous_dist.comp_continuousOn
        (continuousOn_id.prodMk (hγ.comp_continuousOn hfst))).sub
        (hr.continuous.comp_continuousOn hfst)
    simpa [inter_def, sub_neg] using hc.isOpen_inter_preimage hW (isOpen_Iio (a := (0 : ℝ)))
  · exact ⟨hUW s (hUm s), by simp [hval s, (hrs s).1]⟩
  · rintro x hx y hy he
    obtain ⟨-, s₀, hs₀⟩ := (hrs (Φ x).1).2
    refine hinj s₀ (hs₀ hx.2) (hs₀ ?_) he
    rw [he]
    exact hy.2
  · obtain ⟨-, s₀, hs₀⟩ := (hrs (Φ x).1).2
    exact ⟨s₀, hs₀ hx.2⟩

namespace MarkedSurface

variable {S : MarkedSurface}

/-- At an interior point a smooth map to the plane with bijective differential has a smooth
inverse between open sets. -/
theorem exists_localInverse_interior {Φ : S.carrier → ℝ × ℝ} {W : Set S.carrier} (hW : IsOpen W)
    (hΦ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ W) {x : S.carrier} (hx : x ∈ W)
    (hi : x ∈ S.interior)
    (hd : Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ x)) :
    ∃ (U : Set S.carrier) (O : Set (ℝ × ℝ)) (g : ℝ × ℝ → S.carrier),
      IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ IsOpen O ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g O ∧
      MapsTo Φ U O ∧ (∀ u ∈ U, g (Φ u) = u) ∧ ∀ p ∈ O, g p ∈ U ∧ Φ (g p) = p := by
  set e := extChartAt (𝓡∂ 2) x with he
  set h := Φ ∘ e.symm with hh
  have hxe : x ∈ e.source := mem_extChartAt_source x
  have hΦx : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ x := hΦ.contMDiffAt (hW.mem_nhds hx)
  have hnhd : range (𝓡∂ 2) ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.1 hi
  have hhd : ContDiffAt ℝ ∞ h (e x) := by
    have := (contMDiffAt_iff.1 hΦx).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at this
    exact this.contDiffAt hnhd
  have hmd : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ x = fderiv ℝ h (e x) := by
    rw [(hΦx.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
    exact fderivWithin_of_mem_nhds hnhd
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ h (e x)).toLinearMap
      (by have h' := hd; rw [hmd] at h'; exact h')).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) (e x) :=
    (hhd.differentiableAt (by simp)).hasFDerivAt
  set P := hhd.toOpenPartialHomeomorph h hL (by simp) with hP
  have hPc : (P : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = h :=
    hhd.toOpenPartialHomeomorph_coe hL (by simp)
  -- the open set in the chart where the map and its inverse are smooth
  set N := _root_.interior (range (𝓡∂ 2)) ∩ (_root_.interior e.target ∩ e.symm ⁻¹' W) with hN
  have hte : _root_.interior e.target ∈ 𝓝 (e x) := by
    refine interior_mem_nhds.2 ?_
    have hm := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x
    rwa [nhdsWithin_eq_nhds.2 hnhd] at hm
  have hNo : IsOpen N := isOpen_interior.inter
    (((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hW)
  have hxN : e x ∈ N := ⟨hi, mem_of_mem_nhds hte, by
    show e.symm (e x) ∈ W
    rwa [e.left_inv hxe]⟩
  obtain ⟨M, hM, hMo, hxM⟩ := eventually_nhds_iff.1 (show ∀ᶠ z in 𝓝 (e x),
      z ∈ N ∧ ∃ D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ,
        HasFDerivAt h (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) z ∧ ContDiffAt ℝ ∞ h z from by
    have hev : ∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ h z := by
      filter_upwards [hNo.mem_nhds hxN] with z hz
      have hzt : z ∈ e.target := interior_subset hz.2.1
      refine ContMDiffAt.contDiffAt ?_
      exact (hΦ.contMDiffAt (hW.mem_nhds hz.2.2)).comp z
        ((contMDiffOn_extChartAt_symm x).contMDiffAt
          (mem_interior_iff_mem_nhds.1 hz.2.1))
    have hinv : ∀ᶠ z in 𝓝 (e x), (fderiv ℝ h z).IsInvertible := by
      have hc : ContinuousAt (fderiv ℝ h) (e x) :=
        (hhd.fderiv_right (m := 0) (by simp)).continuousAt
      have hLd : fderiv ℝ h (e x) = (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) := hL.fderiv
      have hmem := hc.eventually_mem (show range ((↑) : (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) →
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) ∈ 𝓝 (fderiv ℝ h (e x)) by
        rw [hLd]
        exact ContinuousLinearEquiv.nhds L)
      filter_upwards [hmem] with z ⟨D, hD⟩
      exact ⟨D, hD⟩
    filter_upwards [hNo.mem_nhds hxN, hev, hinv] with z hz hzs ⟨D, hD⟩
    exact ⟨hz, D, hD ▸ (hzs.differentiableAt (by simp)).hasFDerivAt, hzs⟩)
  set O := P '' (P.source ∩ M)
  have hPO : IsOpen O := P.isOpen_image_source_inter hMo
  refine ⟨e.source ∩ e ⁻¹' (P.source ∩ M), O, e.symm ∘ P.symm, ?_, ?_, ?_, hPO, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      (P.open_source.inter hMo)
  · exact ⟨hxe, hhd.mem_toOpenPartialHomeomorph_source hL (by simp), hxM⟩
  · rintro u ⟨hu, -, huM⟩
    have := (hM _ huM).1.2.2
    rwa [mem_preimage, e.left_inv hu] at this
  · rintro _ ⟨z, ⟨hz, hzM⟩, rfl⟩
    obtain ⟨hzN, D, hD, hzs⟩ := hM z hzM
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hps : P.symm (P z) = z := P.left_inv hz
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (P z) ?_ ?_
    · rw [hps]
      exact (contMDiffOn_extChartAt_symm x).contMDiffAt (mem_interior_iff_mem_nhds.1 hzN.2.1)
    · refine ContDiffAt.contMDiffAt (P.contDiffAt_symm (P.map_source hz)
        (f₀' := D) ?_ ?_)
      · rw [hps, hPc]; exact hD
      · rw [hps, hPc]; exact hzs
  · rintro u ⟨hu, huP⟩
    exact ⟨e u, huP, by simp [hPc, hh, e.left_inv hu]⟩
  · rintro u ⟨hu, huP, -⟩
    have : Φ u = P (e u) := by simp [hPc, hh, e.left_inv hu]
    simp only [Function.comp_apply, this, P.left_inv huP, e.left_inv hu]
  · rintro _ ⟨z, ⟨hz, hzM⟩, rfl⟩
    have hzt : z ∈ e.target := interior_subset (hM z hzM).1.2.1
    simp only [Function.comp_apply, P.left_inv hz]
    exact ⟨⟨e.map_target hzt, by rw [mem_preimage, e.right_inv hzt]; exact ⟨hz, hzM⟩⟩,
      by rw [hPc]; rfl⟩

/-- A continuous right inverse of a smooth map of a plane into the surface, immersive at a point
sent into the interior, is smooth at its image. -/
theorem contMDiffAt_of_rightInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) {F : E → S.carrier} {u : E}
    (hF : ContMDiffAt 𝓘(ℝ, E) (𝓡∂ 2) ∞ F u)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡∂ 2) F u))
    {g : S.carrier → E} (hgc : ContinuousAt g (F u)) (hgu : g (F u) = u)
    (hright : ∀ᶠ w in 𝓝 (F u), F (g w) = w) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ g (F u) := by
  set e := extChartAt (𝓡∂ 2) (F u)
  set h : E → EuclideanSpace ℝ (Fin 2) := fun v => e (F v)
  have hh : ContDiffAt ℝ ∞ h u :=
    ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt (x := F u)).comp u hF)
  have hmd : mfderiv 𝓘(ℝ, E) (𝓡∂ 2) F u = fderiv ℝ h u := by
    rw [(hF.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    rfl
  have hbij : Function.Bijective (fderiv ℝ h u).toLinearMap := by
    have hi : Function.Injective (fderiv ℝ h u).toLinearMap := by rw [hmd] at hinj; exact hinj
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hE])).1 hi⟩
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ h u).toLinearMap hbij).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) u :=
    (hh.differentiableAt (by simp)).hasFDerivAt
  have hli := hh.to_localInverse hL (by simp)
  have hP : ∀ᶠ v in 𝓝 u, hh.localInverse hL (by simp) (h v) = v :=
    (hh.hasStrictFDerivAt' hL (by simp)).eventually_left_inverse
  have heq : g =ᶠ[𝓝 (F u)] fun w => hh.localInverse hL (by simp) (e w) := by
    filter_upwards [hright, (hgu ▸ hgc.tendsto).eventually hP] with w hw hw'
    simp only [h, hw] at hw'
    exact hw'.symm
  exact ((hli.contMDiffAt).comp (F u) (contMDiffAt_extChartAt (x := F u))).congr_of_eventuallyEq heq

/-- Read in the chart at a nearby point, a frame is positive iff its determinant has the sign of
the orientation there. -/
lemma isPositiveFrame_iff_det {x y : S.carrier}
    {f : EuclideanSpace ℝ (Fin 2) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ}
    (hf : f ≠ 0) (hfo : rayOfNeZero ℝ f hf = S.orientation.orient x)
    (hA : PreservesOrientation (tangentCoordChange (𝓡∂ 2) y x y).toLinearMap
      (S.orientation.orient y) (S.orientation.orient x)) (v w : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveFrame y v w ↔ 0 < f planeFrameBasis *
      (tangentCoordChange (𝓡∂ 2) y x y v 0 * tangentCoordChange (𝓡∂ 2) y x y w 1 -
        tangentCoordChange (𝓡∂ 2) y x y w 0 * tangentCoordChange (𝓡∂ 2) y x y v 1) := by
  set A := tangentCoordChange (𝓡∂ 2) y x y
  obtain ⟨h, hAo⟩ := hA
  refine (hAo _).trans ?_
  rw [← hfo, isPositiveFrame_rayOfNeZero, ← apply_planeFrame]
  refine iff_of_eq (congrArg (0 < f ·) ?_)
  ext k : 1
  simp only [frameMap, Fin.cast_cast]
  generalize Fin.cast _ k = k'
  fin_cases k' <;> rfl

/-- A smooth immersion of a connected open set of the plane has frames of one sign. -/
theorem isPositiveFrame_of_isPreconnected {F : ℝ × ℝ → S.carrier} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F s)
    (hinj : ∀ z ∈ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F z)) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ s)
    (hpos : IsPositiveFrame (F z₀) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F z₀ (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F z₀ (0, 1))) :
    ∀ z ∈ s, IsPositiveFrame (F z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F z (0, 1)) := by
  let Q : ℝ × ℝ → Prop := fun z =>
    IsPositiveFrame (F z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F z (0, 1))
  have hloc : ∀ z ∈ s, ∀ᶠ z' in 𝓝 z, Q z' ↔ Q z := by
    intro z hz
    obtain ⟨f, hf, hfo⟩ : ∃ (f : EuclideanSpace ℝ (Fin 2)
        [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0),
        rayOfNeZero ℝ f hf = S.orientation.orient (F z) := by
      induction S.orientation.orient (F z) using Module.Ray.ind with
      | h f hf => exact ⟨f, hf, rfl⟩
    set e := extChartAt (𝓡∂ 2) (F z)
    have hFz : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F z := hF.contMDiffAt (hs.mem_nhds hz)
    have hh : ContDiffAt ℝ ∞ (fun w => e (F w)) z :=
      ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt (x := F z)).comp z hFz)
    let d : ℝ × ℝ → ℝ := fun w => f planeFrameBasis *
      (fderiv ℝ (fun w => e (F w)) w (1, 0) 0 * fderiv ℝ (fun w => e (F w)) w (0, 1) 1 -
        fderiv ℝ (fun w => e (F w)) w (0, 1) 0 * fderiv ℝ (fun w => e (F w)) w (1, 0) 1)
    have hdc : ContinuousAt d z := by
      have hc : ContinuousAt (fderiv ℝ (fun w => e (F w))) z :=
        (hh.fderiv_right (m := 0) (by simp)).continuousAt
      have hv : ∀ (v : ℝ × ℝ) (k : Fin 2),
          ContinuousAt (fun w => fderiv ℝ (fun w => e (F w)) w v k) z := fun v k =>
        (PiLp.continuous_apply 2 _ k).continuousAt.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).continuous.continuousAt.comp
            hc)
      exact continuousAt_const.mul (((hv _ _).mul (hv _ _)).sub ((hv _ _).mul (hv _ _)))
    have key : ∀ᶠ w in 𝓝 z, (Q w ↔ 0 < d w) ∧ d w ≠ 0 := by
      filter_upwards [hs.mem_nhds hz, hFz.continuousAt.eventually_mem
          ((isOpen_extChartAt_source (I := 𝓡∂ 2) (F z)).mem_nhds (mem_extChartAt_source (F z))),
        hFz.continuousAt.eventually (S.orientation.eventually_preserves (F z))] with w hw hwe hA
      have hwc : F w ∈ (chartAt (EuclideanHalfSpace 2) (F z)).source := by
        simpa using hwe
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F w :=
        (hF.contMDiffAt (hs.mem_nhds hw)).mdifferentiableAt (by simp)
      set A := tangentCoordChange (𝓡∂ 2) (F w) (F z) (F w) with hAdef
      set M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F w
      have h1 := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) hwc).hasMFDerivAt
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt hwc,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hwc] at h1
      have h2 : HasFDerivAt (fun w => e (F w)) (A.comp M) w :=
        hasMFDerivAt_iff_hasFDerivAt.1 (h1.comp w hm.hasMFDerivAt)
      have hd : d w = f planeFrameBasis * (A (M (1, 0)) 0 * A (M (0, 1)) 1 -
          A (M (0, 1)) 0 * A (M (1, 0)) 1) := by
        simp only [d, h2.fderiv]
        rfl
      rw [hd]
      refine ⟨isPositiveFrame_iff_det hf hfo hA _ _, mul_ne_zero
        ((f.map_basis_ne_zero_iff _).2 hf) fun h0 => ?_⟩
      -- a vanishing determinant gives a vector in the kernel
      have hAi : Function.Injective A := by
        intro u v huv
        have := congrArg (tangentCoordChange (𝓡∂ 2) (F z) (F w) (F w)) huv
        rwa [hAdef, tangentCoordChange_symm (x := F z) (y := F w) hwc (mem_chart_source _ _),
          tangentCoordChange_symm (x := F z) (y := F w) hwc (mem_chart_source _ _)] at this
      have hAM : Function.Injective (A.comp M) := hAi.comp (hinj w hw)
      set p := A (M (1, 0))
      set q := A (M (0, 1))
      have key : ∀ a b : ℝ, a • p + b • q = 0 → a = 0 ∧ b = 0 := fun a b hab => by
        have he : A.comp M (a • (1, 0) + b • (0, 1)) = A.comp M 0 := by
          rw [map_zero, map_add, map_smul, map_smul]
          exact hab
        simpa using hAM he
      have h₁ : q 1 • p + (-p 1) • q = 0 := by
        ext k
        fin_cases k <;> simp <;> linarith
      have h₂ : (-q 0) • p + p 0 • q = 0 := by
        ext k
        fin_cases k <;> simp <;> linarith
      obtain ⟨-, hp1⟩ := key _ _ h₁
      obtain ⟨-, hp0⟩ := key _ _ h₂
      have hp : (1 : ℝ) • p + (0 : ℝ) • q = 0 := by
        ext k
        fin_cases k <;> simp [hp0, neg_eq_zero.1 hp1]
      exact one_ne_zero (key _ _ hp).1
    obtain ⟨hQz, hd0⟩ := key.self_of_nhds
    rcases lt_or_gt_of_ne hd0 with hneg | hp
    · filter_upwards [key, hdc.eventually_lt_const hneg] with w hw hwd
      rw [hw.1, hQz]
      exact iff_of_false hwd.not_gt hneg.not_gt
    · filter_upwards [key, hdc.eventually_const_lt hp] with w hw hwd
      rw [hw.1, hQz]
      exact iff_of_true hwd hp
  have hopen : ∀ p : Prop, IsOpen {z | z ∈ s ∧ (Q z ↔ p)} := fun p =>
    isOpen_iff_mem_nhds.2 fun z ⟨hz, hzp⟩ =>
      Filter.mem_of_superset ((hs.eventually_mem hz).and (hloc z hz))
        fun w ⟨hw, hwz⟩ => ⟨hw, hwz.trans hzp⟩
  intro z hz
  have := hsc.subset_left_of_subset_union (hopen True) (hopen False)
    (disjoint_left.2 fun w hw hw' => hw'.2.1 (hw.2.2 trivial))
    (fun w hw => (em (Q w)).imp (fun h => ⟨hw, iff_of_true h trivial⟩)
      fun h => ⟨hw, iff_of_false h id⟩) ⟨z₀, hz₀, hz₀, iff_of_true hpos trivial⟩ hz
  exact this.2.2 trivial

end MarkedSurface

end Canon

end
