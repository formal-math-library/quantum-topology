/-
The saddles of a flow with one source and one sink, and their circles on the middle surface.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.Clock
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.Height
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SaddleLines
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems.Planar
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands

/-!
# The saddles of a flow

Near a saddle of index one the lines of the flow are hyperbolas. The angle about the axis and the
product of the height and of the distance from the axis are constant on a line, so they are
coordinates on the middle surface, in a thin annulus about the circle of the saddle.

## Main definitions

* `SeibergWitten.HeegaardPlug.axisEquiv`: space as a line and a plane.
* `SeibergWitten.HeegaardPlug.ringPoint`: points at a given distance from the axis.

## Main results

* `SeibergWitten.HeegaardPlug.image_chartFoot_saddleRing`: the circle of a saddle.
* `SeibergWitten.HeegaardPlug.exists_annulus`: the annulus about it.
* `SeibergWitten.HeegaardPlug.IsHeight.exists_saddle`: coordinates at the saddle and in the annulus.
-/

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Space as a line and a plane. -/
def axisEquiv : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => !₂[z.2, z.1.re, z.1.im]
      invFun := fun y => (⟨y 1, y 2⟩, y 0)
      map_add' := fun y z => by ext l; fin_cases l <;> simp
      map_smul' := fun s y => by ext l; fin_cases l <;> simp
      left_inv := fun y => by simp
      right_inv := fun y => by ext l; fin_cases l <;> simp }

/-- The coordinates of a point. -/
theorem axisEquiv_apply (z : ℂ × ℝ) : axisEquiv z = !₂[z.2, z.1.re, z.1.im] := rfl

/-- The distance from the axis. -/
theorem radialSq_axisEquiv (z : ℂ × ℝ) : Canon.radialSq (axisEquiv z) = ‖z.1‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Canon.radialSq, axisEquiv_apply, sq]

/-- The distance from the plane. -/
theorem norm_axisEquiv_zero (y : ℝ) : ‖axisEquiv (0, y)‖ = |y| := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, axisEquiv_apply, Real.sqrt_sq_eq_abs]

/-- A cube about the origin contains a cylinder. -/
theorem axisEquiv_mem_coordBox {r : ℝ} {z : ℂ × ℝ} (h : ‖z.1‖ ≤ r) (h' : |z.2| ≤ r) :
    axisEquiv z ∈ Canon.coordBox r := fun l => by
  fin_cases l
  exacts [h', (Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h]

/-- The linear flow at a saddle. -/
theorem linFlow_axisEquiv (t : ℝ) (z : ℂ × ℝ) : Canon.linFlow 1 t (axisEquiv z) =
    axisEquiv (Real.exp t • z.1, Real.exp (-t) * z.2) := by
  ext l
  fin_cases l <;> simp [axisEquiv_apply, Canon.morseSign, Complex.exp_ofReal_re]

variable {N : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow N} {m : H.MiddleSurface}
  {f : N.carrier → ℝ} {κ r : ℝ} {ρ : ℝ → ℝ} {q : N.carrier}
  {χ : OpenPartialHomeomorph N.carrier (EuclideanSpace ℝ (Fin 3))}

/-- The height near a saddle. -/
theorem height_axisEquiv (h1 : f q = 1) (hχ : Canon.IsMorseChart f q 1 χ) {z : ℂ × ℝ}
    (hz : axisEquiv z ∈ χ.target) : f (χ.symm (axisEquiv z)) = 1 + (‖z.1‖ ^ 2 - z.2 ^ 2) := by
  rw [hχ.2.2.2 _ (χ.map_target hz), χ.right_inv hz, h1, ← radialSq_axisEquiv]
  simp [Fin.sum_univ_three, Canon.morseSign, axisEquiv_apply, Canon.radialSq]
  ring

/-- The flow near a saddle. -/
theorem flow_axisEquiv (hχ : Canon.IsLinearChart H.field q 1 χ)
    (hsub : Canon.coordBox r ⊆ χ.target) {z : ℂ × ℝ} (h : ‖z.1‖ ≤ r) (h' : |z.2| ≤ r) {t : ℝ}
    (ht : ‖Real.exp t • z.1‖ ≤ r) (ht' : |Real.exp (-t) * z.2| ≤ r) :
    H.flow t (χ.symm (axisEquiv z)) =
      χ.symm (axisEquiv (Real.exp t • z.1, Real.exp (-t) * z.2)) := by
  rw [hχ.flow_symm H.isFlow H.contMDiff_field hsub (axisEquiv_mem_coordBox h h')
    (linFlow_axisEquiv t z ▸ axisEquiv_mem_coordBox ht ht'), linFlow_axisEquiv]


/-- The circle of a saddle is the foot of a ring about it. -/
theorem image_chartFoot_saddleRing (hq : q ∈ H.zeros 1) (hχ : Canon.IsLinearChart H.field q 1 χ)
    (hr : 0 < r) (hsub : Canon.coordBox r ⊆ χ.target) :
    m.chartFoot χ '' Canon.saddleRing r = m.comingFrom q := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (m.foot_mem_comingFrom_iff (m.saddleRing_subset_chartDomain hq hχ hr hsub hy).2).2
      (Canon.HeegaardFlow.MiddleSurface.tendsto_atBot_symm_of_mem_saddleRing hχ hr hsub hy)
  · have hp' : Tendsto (fun t => H.flow t (m.collar (p, 0))) atBot (𝓝 q) := by
      rw [← funext (m.collar_eq_flow p)]
      exact hp
    obtain ⟨t, h1, h2, h3⟩ := (hχ.tendsto_atBot_iff H.isFlow H.contMDiff_field
      (r := r / 2) (by positivity) fun y hy => hsub fun l => (hy l).trans (by linarith)).1 hp'
    set x := H.flow t (m.collar (p, 0))
    have hx : x ∈ range m.collar := m.flow_mem_range (mem_range_self _) t
    obtain ⟨⟨u, v⟩, hz⟩ := axisEquiv.surjective (χ x)
    have hv : v = 0 := by simpa [← hz, axisEquiv_apply] using h3 0 (by simp [Canon.morseSign])
    subst hv
    have hu0 : u ≠ 0 := fun e => by
      have h4 : x = q := χ.injOn h1 hχ.mem_source (by
        rw [hχ.map_center, ← hz, e]
        exact map_zero axisEquiv)
      exact (m.mem_range_iff.1 hx).1 (.inr ⟨q, hq, by rw [h4]; simp [H.flow_zero_eq hq]⟩)
    have hu : ‖u‖ ≤ r := (Complex.norm_le_abs_re_add_abs_im u).trans (by
      have h4 := h2 1
      have h5 := h2 2
      rw [← hz] at h4 h5
      simp only [axisEquiv_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val] at h4 h5
      linarith)
    have he : Real.exp (Real.log (r / 2 / ‖u‖)) = r / 2 / ‖u‖ := Real.exp_log (by positivity)
    have hn : ‖Real.exp (Real.log (r / 2 / ‖u‖)) • u‖ = r / 2 := by
      rw [he, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu0)]
    have h6 := flow_axisEquiv (z := (u, 0)) hχ hsub hu (by simpa using hr.le)
      (hn.le.trans (by linarith)) (by simpa using hr.le)
    rw [hz, χ.left_inv h1, mul_zero] at h6
    refine ⟨axisEquiv (Real.exp (Real.log (r / 2 / ‖u‖)) • u, 0),
      ⟨by simp [axisEquiv_apply], by rw [radialSq_axisEquiv, hn]⟩, ?_⟩
    rw [Canon.HeegaardFlow.MiddleSurface.chartFoot, ← h6, m.foot_flow hx,
      m.foot_flow (mem_range_self _), Canon.HeegaardFlow.MiddleSurface.foot, m.coords_collar]

/-- A point at the distance `r / 2` from the axis. Its height grows with the distance of `ζ` from
zero. -/
def ringPoint (r κ : ℝ) (ζ : ℂ) : ℂ × ℝ := ((r / 2 / ‖ζ‖) • ζ, κ * Real.log ‖ζ‖ / (r / 2))

/-- The distance from the axis. -/
theorem norm_ringPoint_fst (hr : 0 < r) {ζ : ℂ} (hζ : ζ ≠ 0) : ‖(ringPoint r κ ζ).1‖ = r / 2 := by
  rw [ringPoint, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hζ)]

/-- The point determines `ζ`. -/
theorem ringPoint_inverse (hr : 0 < r) (hκ : 0 < κ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (Real.exp (r / 2 * (ringPoint r κ ζ).2 / κ) / (r / 2)) • (ringPoint r κ ζ).1 = ζ := by
  have h0 := norm_ne_zero_iff.2 hζ
  have e : r / 2 * (κ * Real.log ‖ζ‖ / (r / 2)) / κ = Real.log ‖ζ‖ := by field_simp
  simp only [ringPoint]
  rw [e, Real.exp_log (norm_pos_iff.2 hζ), smul_smul,
    show ‖ζ‖ / (r / 2) * (r / 2 / ‖ζ‖) = 1 by field_simp, one_smul]

/-- The point depends smoothly on `ζ`. -/
theorem contDiffAt_ringPoint {ζ : ℂ} (hζ : ζ ≠ 0) : ContDiffAt ℝ ∞ (ringPoint r κ) ζ := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) ζ := contDiffAt_norm ℝ hζ
  have h0 := norm_ne_zero_iff.2 hζ
  exact ((contDiffAt_const.div h h0).smul contDiffAt_id).prodMk
    ((contDiffAt_const.mul (h.log h0)).div_const _)

/-- The differential of the point is injective. -/
theorem injective_fderiv_ringPoint (hr : 0 < r) (hκ : 0 < κ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Injective (fderiv ℝ (ringPoint r κ) ζ) := by
  have h := ((contDiffAt_ringPoint (r := r) (κ := κ) hζ).differentiableAt (by simp)).hasFDerivAt
  have h1 : DifferentiableAt ℝ
      (fun z : ℂ × ℝ => (Real.exp (r / 2 * z.2 / κ) / (r / 2)) • z.1) (ringPoint r κ ζ) := by
    fun_prop
  have h2 : (fun z : ℂ × ℝ => (Real.exp (r / 2 * z.2 / κ) / (r / 2)) • z.1) ∘ ringPoint r κ
      =ᶠ[𝓝 ζ] id := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with z hz
    exact ringPoint_inverse hr hκ hz
  have h3 := (h1.hasFDerivAt.comp ζ h).unique ((hasFDerivAt_id ζ).congr_of_eventuallyEq h2)
  exact LeftInverse.injective (g := fderiv ℝ
    (fun z : ℂ × ℝ => (Real.exp (r / 2 * z.2 / κ) / (r / 2)) • z.1) (ringPoint r κ ζ))
    fun v => DFunLike.congr_fun h3 v


/-- The foot of the points of the ring, with the heights, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_chartFoot_ringPoint (hχ : Canon.IsLinearChart H.field q 1 χ)
    (hr : 0 < r) (hκ : 0 < κ) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hm : axisEquiv (ringPoint r κ ζ) ∈ m.chartDomain χ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (fun ζ => m.chartFoot χ (axisEquiv (ringPoint r κ ζ))) ζ := by
  set T : ℂ → EuclideanSpace ℝ (Fin 3) := fun ζ => axisEquiv (ringPoint r κ ζ)
  have hT : ∀ z ≠ 0, ContDiffAt ℝ ∞ T z := fun z hz =>
    axisEquiv.contDiff.contDiffAt.comp z (contDiffAt_ringPoint hz)
  have hs : ∀ᶠ z in 𝓝 ζ, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (m.chartFoot χ ∘ T) z := by
    filter_upwards [isOpen_ne.mem_nhds hζ,
      (hT ζ hζ).continuousAt.preimage_mem_nhds (m.isOpen_chartDomain.mem_nhds hm)] with z hz hz'
    exact (m.contMDiffAt_chartFoot hχ.mem_atlas hz').comp z (hT z hz).contMDiffAt
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hs ?_
  have hd := ((hT ζ hζ).differentiableAt (by simp)).hasFDerivAt
  have hf := (m.contMDiffAt_chartFoot hχ.mem_atlas hm).mdifferentiableAt (by simp)
  change Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (m.chartFoot χ ∘ T) ζ)
  rw [(hf.hasMFDerivAt.comp ζ (hasMFDerivAt_iff_hasFDerivAt.2 hd)).mfderiv]
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Canon.differential (𝓡 3) (𝓡 2) (m.chartFoot χ) (T ζ)).comp (fderiv ℝ T ζ)
  change Bijective L
  have hi : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    obtain ⟨c, hc⟩ := m.exists_smul_of_differential_chartFoot_eq_zero hχ hm hv
    have hR := ((contDiffAt_ringPoint (r := r) (κ := κ) hζ).differentiableAt (by simp)).hasFDerivAt
    have hTR : fderiv ℝ T ζ = (axisEquiv : ℂ × ℝ →L[ℝ] _).comp (fderiv ℝ (ringPoint r κ) ζ) :=
      (axisEquiv.hasFDerivAt.comp ζ hR).fderiv
    have hrate : Canon.rateMap 1 (T ζ) =
        axisEquiv ((ringPoint r κ ζ).1, -(ringPoint r κ ζ).2) := by
      ext l
      fin_cases l <;> simp [T, Canon.rateMap, axisEquiv_apply, Canon.morseSign]
    rw [hTR, hrate, ← map_smul] at hc
    have hc' : fderiv ℝ (ringPoint r κ) ζ v = c • ((ringPoint r κ ζ).1, -(ringPoint r κ ζ).2) :=
      axisEquiv.injective hc
    have h1 := (hR.fst.norm_sq).unique ((hasFDerivAt_const ((r / 2) ^ 2) ζ).congr_of_eventuallyEq
      (by
        filter_upwards [isOpen_ne.mem_nhds hζ] with z hz
        rw [norm_ringPoint_fst hr hz]))
    have h2 := DFunLike.congr_fun h1 v
    have h3 : (fderiv ℝ (ringPoint r κ) ζ v).1 = c • (ringPoint r κ ζ).1 := by rw [hc']; rfl
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_fst', h3, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_ringPoint_fst hr hζ, zero_apply] at h2
    have h4 : c = 0 := by simpa [hr.ne'] using h2
    rw [h4, zero_smul] at hc'
    exact injective_fderiv_ringPoint hr hκ hζ (hc'.trans (map_zero _).symm)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hi⟩


/-- The heights of the points of a thin ring. -/
theorem abs_ringPoint_snd_lt (hr : 0 < r) (hκ : 0 < κ) {ζ : ℂ} (hζ : ζ ∈ circleDomain) :
    |(ringPoint r κ ζ).2| < κ / (2 * r) := by
  rw [ringPoint, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos (half_pos hr), div_lt_div_iff₀
    (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hζ.2 (mul_pos hκ hr)]

/-- The points of the ring at height zero. -/
theorem image_ringPoint_sphere (hr : 0 < r) :
    (fun ζ => axisEquiv (ringPoint r κ ζ)) '' sphere 0 1 = Canon.saddleRing r := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨ζ, hζ, rfl⟩
    have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have h0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; norm_num)
    exact ⟨by simp [axisEquiv_apply, ringPoint, h1],
      by simp only [radialSq_axisEquiv, norm_ringPoint_fst hr h0]⟩
  · obtain ⟨⟨u, v⟩, rfl⟩ := axisEquiv.surjective y
    obtain ⟨h1, h2⟩ := hy
    rw [radialSq_axisEquiv, sq_eq_sq₀ (norm_nonneg _) (by positivity)] at h2
    obtain rfl : v = 0 := by simpa [axisEquiv_apply] using h1
    have h3 : ‖(r / 2)⁻¹ • u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), h2,
        inv_mul_cancel₀ (by positivity)]
    refine ⟨(r / 2)⁻¹ • u, mem_sphere_zero_iff_norm.2 h3, congrArg axisEquiv (Prod.ext ?_ ?_)⟩
    · simp only [ringPoint, h3, div_one, smul_smul]
      rw [mul_inv_cancel₀ (by positivity), one_smul]
    · simp only [ringPoint, h3, Real.log_one, mul_zero, zero_div]

/-- **The annulus of a saddle.** The lines of the points of a thin ring about a saddle meet the
surface in an annulus about its circle. -/
theorem exists_annulus (hq : q ∈ H.zeros 1) (hχ : Canon.IsLinearChart H.field q 1 χ)
    (hr : 0 < r) (hsub : Canon.coordBox r ⊆ χ.target) {W : Set m.surface.carrier} (hW : IsOpen W)
    (hqW : m.comingFrom q ⊆ W) : ∀ᶠ κ in 𝓝[>] 0, ∃ A : OpenPartialHomeomorph ℂ m.surface.carrier,
      IsSmoothChart 𝓘(ℝ, ℂ) (𝓡 2) A ∧ A.source = circleDomain ∧ A.target ⊆ W ∧
      A '' sphere 0 1 = m.comingFrom q ∧ ∀ ζ ∈ circleDomain,
        axisEquiv (ringPoint r κ ζ) ∈ m.chartDomain χ ∧
        A ζ = m.chartFoot χ (axisEquiv (ringPoint r κ ζ)) := by
  obtain ⟨U, hU, hKU, hUd, hinj⟩ := m.exists_isOpen_injOn_chartFoot hq hχ hr hsub
  have hc : ContinuousOn (m.chartFoot χ) U := fun y hy =>
    (m.contMDiffAt_chartFoot hχ.mem_atlas (hUd hy)).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hδU⟩ := (Canon.isCompact_saddleRing hr).exists_thickening_subset_open
    (hc.isOpen_inter_preimage hU hW) (subset_inter hKU fun y hy =>
      hqW (image_chartFoot_saddleRing hq hχ hr hsub ▸ mem_image_of_mem _ hy))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 2 * r * δ by positivity)] with κ ⟨hκ, hκδ⟩
  have hm : ∀ ζ ∈ circleDomain, axisEquiv (ringPoint r κ ζ) ∈ U ∩ m.chartFoot χ ⁻¹' W :=
    fun ζ hζ => by
      refine hδU (Metric.mem_thickening_iff.2 ⟨axisEquiv ((ringPoint r κ ζ).1, 0),
        ⟨by simp [axisEquiv_apply], by rw [radialSq_axisEquiv, norm_ringPoint_fst hr hζ.1]⟩, ?_⟩)
      have h := abs_ringPoint_snd_lt hr hκ hζ
      rw [lt_div_iff₀ (by positivity)] at h
      rw [dist_eq_norm, ← map_sub, show ringPoint r κ ζ - ((ringPoint r κ ζ).1, 0) =
        (0, (ringPoint r κ ζ).2) from Prod.ext (sub_self _) (sub_zero _), norm_axisEquiv_zero]
      nlinarith
  obtain ⟨A, hA, hAs, hAe⟩ := exists_isSmoothChart (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2)
    (f := fun ζ => m.chartFoot χ (axisEquiv (ringPoint r κ ζ))) isOpen_circleDomain
    (fun ζ hζ ζ' hζ' e => by
      have h := axisEquiv.injective (hinj (hm ζ hζ).1 (hm ζ' hζ').1 (Prod.ext e (by
        simp only [radialSq_axisEquiv, norm_ringPoint_fst hr hζ.1, norm_ringPoint_fst hr hζ'.1])))
      rw [← ringPoint_inverse hr hκ hζ.1, h, ringPoint_inverse hr hκ hζ'.1])
    (fun ζ hζ => isLocalDiffeomorphAt_chartFoot_ringPoint hχ hr hκ hζ.1 (hUd (hm ζ hζ).1))
  refine ⟨A, hA, hAs, ?_, ?_, fun ζ hζ => ⟨hUd (hm ζ hζ).1, congrFun hAe ζ⟩⟩
  · rw [← A.image_source_eq_target, hAs, hAe]
    exact image_subset_iff.2 fun ζ hζ => (hm ζ hζ).2
  · rw [hAe, ← image_chartFoot_saddleRing hq hχ hr hsub, ← image_ringPoint_sphere (κ := κ) hr,
      image_image]


/-- **The saddles and their circles.** -/
theorem IsHeight.exists_saddle (hf : IsHeight m f) (hq : q ∈ H.zeros 1)
    {W : Set m.surface.carrier} (hW : IsOpen W) (hqW : m.comingFrom q ⊆ W) :
    ∀ᶠ κ in 𝓝[>] 0, ∀ ρ, IsClock κ ρ → ∃ (s : OpenPartialHomeomorph (ℂ × ℝ) N.carrier)
      (A : OpenPartialHomeomorph ℂ m.surface.carrier), IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) s ∧
      s.source = saddleDomain ∧
      (∀ z ∈ saddleDomain, ρ (f (s z)) = 1 + ‖z.1‖ ^ 2 - z.2 ^ 2) ∧
      IsSmoothChart 𝓘(ℝ, ℂ) (𝓡 2) A ∧ A.source = circleDomain ∧
      A '' sphere 0 1 = m.comingFrom q ∧ A.target ⊆ W ∧
      (∀ z ∈ saddleDomain, z.1 ≠ 0 →
        ∃ t, s z = m.collar (A (Real.exp (‖z.1‖ * z.2) • (z.1 / ‖z.1‖)), t)) ∧
      ∀ x, 1 / 2 < ρ (f x) → Tendsto (fun t => H.flow t x) atTop (𝓝 q) →
        ∃ y : ℝ, y ^ 2 < 1 / 2 ∧ s (0, y) = x := by
  obtain ⟨χ, hχ, hM⟩ := hf.exists_chart 1 q hq
  obtain ⟨r, hr, hsub⟩ := Canon.exists_coordBox_subset
    (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
  have h1 : f q = 1 := (hf.apply_zero 1 q hq).trans Nat.cast_one
  filter_upwards [exists_annulus hq hχ hr hsub hW hqW,
    Ioo_mem_nhdsGT (show 0 < r ^ 2 by positivity)] with κ ⟨A, hA, hAs, hAW, hAq, hAr⟩ ⟨hκ, hκr⟩ ρ hρ
  set c := √κ
  have hc : 0 < c := Real.sqrt_pos.2 hκ
  have hcκ : c ^ 2 = κ := Real.sq_sqrt hκ.le
  have hcr : c ≤ r := (Real.sqrt_le_left hr.le).2 hκr.le
  have hb : ∀ z ∈ saddleDomain, ‖(c • z).1‖ ≤ r ∧ |(c • z).2| ≤ r := fun z hz => by
    have h2 : |z.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hz.2])
    have h3 := hz.1
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, abs_mul, abs_of_pos hc,
      Real.norm_of_nonneg hc.le]
    constructor <;> nlinarith [norm_nonneg z.1, abs_nonneg z.2]
  have ht : ∀ z ∈ saddleDomain, axisEquiv (c • z) ∈ χ.target := fun z hz =>
    hsub (axisEquiv_mem_coordBox (hb z hz).1 (hb z hz).2)
  obtain ⟨s, hs, hss, hse⟩ := exists_isSmoothChart (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓡 3)
    (f := fun z => χ.symm (axisEquiv (c • z))) isOpen_saddleDomain
    (fun z hz z' hz' e => smul_right_injective _ hc.ne'
      (axisEquiv.injective (χ.symm.injOn (ht z hz) (ht z' hz') e)))
    (fun z hz => ((((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne') :
      (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ).trans axisEquiv).toDiffeomorph.isLocalDiffeomorph z).comp
        (K := 𝓡 3) (P := N.carrier) (g := χ.symm)
        (hg := Canon.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hχ.mem_atlas (ht z hz))))
  have hse' : ∀ z, s z = χ.symm (axisEquiv (c • z)) := congrFun hse
  refine ⟨s, A, hs, hss, fun z hz => ?_, hA, hAs, hAq, hAW, fun z hz hz0 => ?_, fun x hx hxq => ?_⟩
  · have h2 := height_axisEquiv h1 hM (ht z hz)
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, mul_pow, mul_pow, Real.norm_eq_abs,
      sq_abs, hcκ, ← mul_sub] at h2
    rw [hse', h2, hρ.apply_of_mem _ ⟨by nlinarith [hz.2, norm_nonneg z.1],
      by nlinarith [hz.1, norm_nonneg z.1, sq_nonneg z.2]⟩, add_sub_assoc]
  · set ζ : ℂ := Real.exp (‖z.1‖ * z.2) • (z.1 / ‖z.1‖)
    have hn := norm_pos_iff.2 hz0
    have hζn : ‖ζ‖ = Real.exp (‖z.1‖ * z.2) := by
      rw [norm_smul, norm_div, Complex.norm_real, norm_norm, div_self hn.ne', mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hζ : ζ ∈ circleDomain := by
      refine ⟨norm_pos_iff.1 (hζn ▸ Real.exp_pos _), ?_⟩
      rw [hζn, Real.log_exp, abs_mul, abs_norm]
      have h2 : |z.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hz.2])
      nlinarith [hz.1, abs_nonneg z.2]
    obtain ⟨h2, h3⟩ := hAr ζ hζ
    set τ := Real.log (r / 2 / (c * ‖z.1‖))
    have hτ : Real.exp τ = r / 2 / (c * ‖z.1‖) := Real.exp_log (by positivity)
    have hp1 : Real.exp τ • (c • z).1 = (ringPoint r κ ζ).1 := by
      have hd : z.1 / (‖z.1‖ : ℂ) = ‖z.1‖⁻¹ • z.1 := by
        rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
      simp only [ringPoint, hζn, ζ]
      rw [hτ, Prod.smul_fst, smul_smul, smul_smul, div_mul_cancel₀ _ (Real.exp_pos _).ne', hd,
        smul_smul]
      congr 1
      field_simp
    have hp2 : Real.exp (-τ) * (c • z).2 = (ringPoint r κ ζ).2 := by
      simp only [ringPoint, hζn, Real.log_exp]
      rw [Real.exp_neg, hτ, Prod.smul_snd, smul_eq_mul, ← hcκ]
      field_simp
    have h4 := flow_axisEquiv hχ hsub (hb z hz).1 (hb z hz).2 (t := τ)
      (by
        rw [hp1, norm_ringPoint_fst hr hζ.1]
        linarith)
      (by
        rw [hp2]
        refine (abs_ringPoint_snd_lt hr hκ hζ).le.trans ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith)
    rw [hp1, hp2, Prod.mk.eta, ← hse'] at h4
    have h5 : s z ∈ range m.collar := by
      rw [← H.isFlow.neg_apply τ (s z), h4]
      exact m.flow_mem_range h2.2 _
    refine ⟨(m.coords (s z)).2, ?_⟩
    rw [h3, Canon.HeegaardFlow.MiddleSurface.chartFoot, ← h4, m.foot_flow h5]
    exact (m.collar_coords h5).symm
  · by_cases hx0 : H.field x = 0
    · refine ⟨0, by norm_num, ?_⟩
      have h2 : x = q := tendsto_nhds_unique (tendsto_const_nhds.congr fun t =>
        (H.isFlow.eq_self_of_field_eq_zero H.contMDiff_field hx0 t).symm) hxq
      rw [hse', h2, show c • ((0 : ℂ), (0 : ℝ)) = 0 from smul_zero c, map_zero, ← hχ.map_center,
        χ.left_inv hχ.mem_source]
    have hfx : f x < 1 := h1 ▸ hf.lt_of_tendsto_atTop hx0 hxq
    have hfx' : 1 + κ * -(1 / 2) < f x := hρ.strictMono.lt_iff_lt.1 (by
      rw [hρ.apply_of_mem _ (by norm_num)]
      linarith)
    obtain ⟨t, h2, h3, h4⟩ := (hχ.tendsto_atTop_iff H.isFlow H.contMDiff_field hr hsub).1 hxq
    obtain ⟨⟨u, v⟩, hz⟩ := axisEquiv.surjective (χ (H.flow t x))
    have hu : u = 0 := Complex.ext
      (by simpa [← hz, axisEquiv_apply] using h4 1 (by simp [Canon.morseSign]))
      (by simpa [← hz, axisEquiv_apply] using h4 2 (by simp [Canon.morseSign]))
    subst hu
    have hv : v ≠ 0 := fun e => by
      have h5 : H.flow t x = q := χ.injOn h2 hχ.mem_source (by
        rw [hχ.map_center, ← hz, e]
        exact map_zero axisEquiv)
      have h6 : x = q := by rw [← H.isFlow.neg_apply t x, h5, H.flow_zero_eq hq]
      exact hx0 (h6 ▸ Canon.LinearZeroFlow.field_eq_zero hq)
    have hvr : |v| ≤ r := by simpa [← hz, axisEquiv_apply] using h3 0
    set w := √((1 - f x) / κ)
    have hw : 0 < w := Real.sqrt_pos.2 (div_pos (by linarith) hκ)
    have hw2 : w ^ 2 = (1 - f x) / κ := Real.sq_sqrt (div_pos (by linarith) hκ).le
    have hw3 : w ^ 2 < 1 / 2 := by
      rw [hw2, div_lt_iff₀ hκ]
      linarith
    have hY : (v / |v| * w) ^ 2 = w ^ 2 := by
      rw [mul_pow, div_pow, sq_abs, div_self (by positivity), one_mul]
    have hmem : ((0 : ℂ), v / |v| * w) ∈ saddleDomain := ⟨by simp, by simpa only [hY] using hw3⟩
    have hτ : Real.exp (- -Real.log (c * w / |v|)) * v = c * (v / |v| * w) := by
      rw [neg_neg, Real.exp_log (by positivity)]
      ring
    have h5 := flow_axisEquiv hχ hsub (z := (0, v)) (by simpa using hr.le) hvr
      (t := -Real.log (c * w / |v|)) (by simpa using hr.le) (by
        rw [hτ]
        exact (hb _ hmem).2)
    have h6 := height_axisEquiv h1 hM (ht _ hmem)
    rw [hz, χ.left_inv h2, hτ, show (Real.exp (-Real.log (c * w / |v|)) • ((0 : ℂ), v).1,
      c * (v / |v| * w)) = c • ((0 : ℂ), v / |v| * w) by simp, ← hse', ← H.isFlow.map_add] at h5
    have h7 : f (s (0, v / |v| * w)) = f x := by
      rw [hse', h6, Prod.smul_snd, smul_eq_mul, mul_pow, hcκ, hY, hw2, mul_div_cancel₀ _ hκ.ne']
      simp
    have h8 := (hf.strictMono hx0).injective (a₁ := -Real.log (c * w / |v|) + t) (a₂ := 0)
      (by simp only [h5, h7, H.isFlow.map_zero])
    exact ⟨v / |v| * w, by rwa [hY], by rw [← h5, h8, H.isFlow.map_zero]⟩

end SeibergWitten.HeegaardPlug
