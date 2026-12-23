/-
Small discs across a surface at all nearby points.
-/
import Canon.Lemmas.SurfaceKnot.CleanDisc

/-!
# Small transverse discs

Two vectors that complete the tangent plane at a point to a positive frame of four-space span,
placed at any nearby point of the surface, discs that meet it only at their centres when they are
small.  The sign of the frame does not depend on the chart.

## Main definitions

* `SurfaceKnot.Family.IsDisc`: a disc in a set meeting the surface only at its centre;
* `SurfaceKnot.Family.frameDet`: the determinant of the frame.

## Main results

* `SurfaceKnot.Family.eventually_isDisc`: small discs at nearby points;
* `SurfaceKnot.Family.eventually_frameDet_pos`: frames stay positive at nearby points.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

/-- The determinant of combinations of two vectors with two further ones. -/
theorem det₄_combination (a b c d : E4) (p q r s : ℝ) :
    det₄ (p • a + q • b) (r • a + s • b) c d = (p * s - q * r) * det₄ a b c d := by
  simp only [det₄, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_zero]
  simp [Fin.succAbove]
  ring

/-- The determinant with a horizontal vector and the upward one is that of the projections. -/
theorem det₄_lift_up (a b : E4) (η : E3) :
    det₄ a b (lift η 0) up = ⟪cross₃ (proj a) (proj b), η⟫ := by
  simp only [det₄, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_zero]
  simp [Fin.succAbove, lift, up, PiLp.inner_apply, Fin.sum_univ_three, cross₃_apply_zero,
    cross₃_apply_one, cross₃_apply_two]
  ring

/-- The determinant is continuous. -/
@[fun_prop]
theorem continuous_det₄ {T : Type*} [TopologicalSpace T] {a b c d : T → E4} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => det₄ (a x) (b x) (c x) (d x) := by
  unfold det₄
  refine Continuous.matrix_det (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A) (t : ℝ)

/-- A disc in a set that meets the surface at most at its centre. -/
def IsDisc (U : Set E4) (c u v : E4) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ p q : ℝ, p ^ 2 + q ^ 2 ≤ ε ^ 2 →
    c + (p • u + q • v) ∈ U ∧ (0 < p ^ 2 + q ^ 2 → c + (p • u + q • v) ∉ e.surface t)

/-- The determinant of the tangent vectors at a point and two further vectors. -/
def frameDet (a : M) (u v : E4) : ℝ :=
  det₄ (A.tangent (e.toFun t) a 0) (A.tangent (e.toFun t) a 1) u v

variable {e t}

/-- The frame of two transverse vectors, the second their meridian partner, is positive. -/
theorem frameDet_meridianPartner_pos {a : M} {u : E4} (hu : e.IsTransverse t a u) :
    0 < e.frameDet t a u (e.meridianPartner t a u) := by
  rw [frameDet, ← inner_cross₄]
  exact real_inner_self_pos.2 (cross₄_ne_zero hu)

/-- The first vector of a positive frame is transverse. -/
theorem isTransverse_of_frameDet_ne_zero {a : M} {u v : E4} (h : e.frameDet t a u v ≠ 0) :
    e.IsTransverse t a u := by
  have h' := (linearIndependent_of_det₄_ne_zero h).comp Fin.castSucc (Fin.castSucc_injective 3)
  unfold IsTransverse
  convert h' using 1
  funext i
  fin_cases i <;> rfl

/-- Where the projection is an immersion the normal and the upward vector make a positive frame. -/
theorem frameDet_normal_up_pos {a : M} (ha : e.IsImmersedAt t a) :
    0 < e.frameDet t a (lift (e.normal t a) 0) up := by
  rw [frameDet, det₄_lift_up]
  exact real_inner_self_pos.2 ((e.isImmersedAt_iff t a).1 ha)

/-- The tangent vectors at a point of a chart are a positive change of those of the chart. -/
theorem exists_frameDet_eq {a b : M} (hb : b ∈ (A.chart a).source) :
    ∃ r : ℝ, 0 < r ∧ ∀ u v, e.frameDet t b u v = r *
      det₄ (fderiv ℝ (e.chartMap a) (t, A.chart a b) (0, EuclideanSpace.single 0 1))
        (fderiv ℝ (e.chartMap a) (t, A.chart a b) (0, EuclideanSpace.single 1 1)) u v := by
  set x₀ := A.chart b b with hx₀
  set θ := A.chart a ∘ (A.chart b).symm with hθ
  have hmem : x₀ ∈ (A.chart b).target ∩ (A.chart b).symm ⁻¹' (A.chart a).source :=
    ⟨(A.chart b).map_source (A.mem_source b),
      show (A.chart b).symm x₀ ∈ _ by rw [hx₀, (A.chart b).left_inv (A.mem_source b)]; exact hb⟩
  have hopen : IsOpen ((A.chart b).target ∩ (A.chart b).symm ⁻¹' (A.chart a).source) :=
    (A.chart b).isOpen_inter_preimage_symm (A.chart a).open_source
  have hθd : DifferentiableAt ℝ θ x₀ :=
    ((A.smooth_change b a).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hθ₀ : θ x₀ = A.chart a b := by
    simp [hθ, hx₀, (A.chart b).left_inv (A.mem_source b)]
  set D := fderiv ℝ (e.chartMap a) (t, A.chart a b)
  have hD : HasFDerivAt (fun x : E2 => e.chartMap a (t, x))
      (D.comp (ContinuousLinearMap.inr ℝ ℝ E2)) (θ x₀) := by
    rw [hθ₀]
    exact (((e.contDiffAt_chartMap (p := (t, A.chart a b))
      ((A.chart a).map_source hb)).differentiableAt (by simp)).hasFDerivAt).comp (A.chart a b)
      ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))
  have heq : e.toFun t ∘ (A.chart b).symm =ᶠ[𝓝 x₀] (fun x : E2 => e.chartMap a (t, x)) ∘ θ := by
    filter_upwards [hopen.mem_nhds hmem] with x hx
    show e.toFun t _ = e.toFun t ((A.chart a).symm (A.chart a _))
    rw [(A.chart a).left_inv hx.2]
  have hT := ((hD.comp x₀ hθd.hasFDerivAt).congr_of_eventuallyEq heq).fderiv
  refine ⟨(fderiv ℝ θ x₀).det, A.det_change_pos b a x₀ hmem, fun u v => ?_⟩
  have htan : ∀ i, A.tangent (e.toFun t) b i =
      (fderiv ℝ θ x₀ (EuclideanSpace.single i 1)) 0 • D (0, EuclideanSpace.single 0 1) +
        (fderiv ℝ θ x₀ (EuclideanSpace.single i 1)) 1 • D (0, EuclideanSpace.single 1 1) := by
    intro i
    rw [Atlas.tangent, hT, ← map_smul, ← map_smul, ← map_add]
    show D (0, fderiv ℝ θ x₀ (EuclideanSpace.single i 1)) = _
    congr 1
    refine Prod.ext (by simp) ?_
    simpa using E2.eq_sum_single (fderiv ℝ θ x₀ (EuclideanSpace.single i 1))
  rw [frameDet, htan 0, htan 1, det₄_combination, E2.det_eq]

/-- Positive frames stay positive at nearby points. -/
theorem eventually_frameDet_pos {a₀ : M} {u₀ v₀ : E4} (h : 0 < e.frameDet t a₀ u₀ v₀) :
    ∀ᶠ z : M × E4 × E4 in 𝓝 (a₀, u₀, v₀), 0 < e.frameDet t z.1 z.2.1 z.2.2 := by
  set χ := A.chart a₀
  obtain ⟨r₀, hr₀, h₀⟩ := exists_frameDet_eq (e := e) (t := t) (a := a₀) (A.mem_source a₀)
  rw [h₀] at h
  have hsrc : ∀ᶠ z : M × E4 × E4 in 𝓝 (a₀, u₀, v₀), z.1 ∈ χ.source :=
    continuousAt_fst.eventually (χ.open_source.mem_nhds (A.mem_source a₀))
  have hc : ContinuousAt (fun z : M × E4 × E4 => det₄
      (fderiv ℝ (e.chartMap a₀) (t, χ z.1) (0, EuclideanSpace.single 0 1))
      (fderiv ℝ (e.chartMap a₀) (t, χ z.1) (0, EuclideanSpace.single 1 1)) z.2.1 z.2.2)
      (a₀, u₀, v₀) := by
    have h1 : ContinuousAt (fun z : M × E4 × E4 => fderiv ℝ (e.chartMap a₀) (t, χ z.1))
        (a₀, u₀, v₀) :=
      ((e.contDiffAt_chartMap (p := (t, χ a₀)) (χ.map_source (A.mem_source a₀))).continuousAt_fderiv
        (by simp)).comp (f := fun z : M × E4 × E4 => (t, χ z.1))
        (continuousAt_const.prodMk ((χ.continuousAt (A.mem_source a₀)).comp continuousAt_fst))
    have hd : Continuous fun w : (E4 × E4) × E4 × E4 => det₄ w.1.1 w.1.2 w.2.1 w.2.2 := by fun_prop
    exact hd.continuousAt.comp (f := fun z : M × E4 × E4 =>
      ((fderiv ℝ (e.chartMap a₀) (t, χ z.1) (0, EuclideanSpace.single 0 1),
        fderiv ℝ (e.chartMap a₀) (t, χ z.1) (0, EuclideanSpace.single 1 1)), z.2))
      (((h1.clm_apply continuousAt_const).prodMk (h1.clm_apply continuousAt_const)).prodMk
        continuousAt_snd)
  filter_upwards [hsrc, continuousAt_const.eventually_lt hc
    ((pos_iff_pos_of_mul_pos h).1 hr₀)] with z hz hz'
  obtain ⟨r, hr, hr'⟩ := exists_frameDet_eq (e := e) (t := t) hz
  rw [hr']
  exact mul_pos hr hz'

variable [CompactSpace M] [T2Space M]

/-- Small discs of a frame at nearby points lie in a given open set and meet the surface only at
their centres. -/
theorem eventually_isDisc {a₀ : M} {u₀ v₀ : E4} (h : e.frameDet t a₀ u₀ v₀ ≠ 0) {U : Set E4}
    (hU : IsOpen U) (ha₀ : e.toFun t a₀ ∈ U) :
    ∀ᶠ z : (M × E4 × E4) × ℝ in 𝓝 (a₀, u₀, v₀) ×ˢ 𝓝[>] (0 : ℝ),
      e.IsDisc t U (e.toFun t z.1.1) z.1.2.1 z.1.2.2 z.2 := by
  set χ := A.chart a₀
  set x₀ := χ a₀
  have hx₀ : x₀ ∈ χ.target := χ.map_source (A.mem_source a₀)
  let Q := E2 × (ℝ × ℝ) × (E4 × E4)
  let πx : Q →L[ℝ] E2 := ContinuousLinearMap.fst ℝ E2 _
  let πpq : Q →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (E4 × E4)).comp (ContinuousLinearMap.snd ℝ E2 _)
  let πuv : Q →L[ℝ] E4 × E4 :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E4 × E4)).comp (ContinuousLinearMap.snd ℝ E2 _)
  set z₀ : Q := (x₀, (0, 0), (u₀, v₀))
  set D := fderiv ℝ (e.chartMap a₀) (t, x₀)
  have h1 : HasStrictFDerivAt (fun z : Q => e.chartMap a₀ (t, z.1))
      (D.comp ((0 : Q →L[ℝ] ℝ).prod πx)) z₀ :=
    ((e.contDiffAt_chartMap (p := (t, x₀)) hx₀).hasStrictFDerivAt (by simp)).comp z₀
      ((hasStrictFDerivAt_const t z₀).prodMk πx.hasStrictFDerivAt)
  have hp := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp πpq).hasStrictFDerivAt (x := z₀)).smul
    (((ContinuousLinearMap.fst ℝ E4 E4).comp πuv).hasStrictFDerivAt (x := z₀))
  have hq := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp πpq).hasStrictFDerivAt (x := z₀)).smul
    (((ContinuousLinearMap.snd ℝ E4 E4).comp πuv).hasStrictFDerivAt (x := z₀))
  have hG := (h1.add (hp.add hq)).prodMk (πuv.hasStrictFDerivAt (x := z₀))
  have hinj := eventually_eq_of_eq_of_injective hG ((injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨dx, ⟨dp, dq⟩, du, dv⟩ := w
    obtain ⟨hmid, huv⟩ : D (0, dx) + (dp • u₀ + dq • v₀) = 0 ∧ (du, dv) = 0 := by
      have := Prod.ext_iff.1 hw
      refine ⟨?_, this.2⟩
      simpa [z₀, πx, πpq, πuv, Q] using this.1
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 huv
    have hD : D (0, dx) = dx 0 • A.tangent (e.toFun t) a₀ 0 + dx 1 • A.tangent (e.toFun t) a₀ 1 := by
      rw [tangent_eq, tangent_eq, ← map_smul, ← map_smul, ← map_add]
      congr 1
      refine Prod.ext (by simp) ?_
      simpa using E2.eq_sum_single dx
    rw [hD] at hmid
    have hli := linearIndependent_of_det₄_ne_zero h
    have := Fintype.linearIndependent_iff.1 hli ![dx 0, dx 1, dp, dq] (by
      simp [Fin.sum_univ_four]
      rw [← hmid]
      abel)
    have e0 := this 0
    have e1 := this 1
    have e2 := this 2
    have e3 := this 3
    simp at e0 e1 e2 e3
    obtain rfl : dx = 0 := by ext i; fin_cases i <;> simp [e0, e1]
    simp [e2, e3]
    rfl)
  rw [nhds_prod_eq] at hinj
  obtain ⟨V, hV, hVinj⟩ := Filter.mem_prod_self_iff.1 hinj
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hN : χ.source ∩ χ ⁻¹' Metric.ball x₀ η ∈ 𝓝 a₀ :=
    Filter.inter_mem (χ.open_source.mem_nhds (A.mem_source a₀))
      ((χ.continuousAt (A.mem_source a₀)) (Metric.ball_mem_nhds _ hη))
  have hΨ : Continuous fun z : (M × E4 × E4) × (ℝ × ℝ) =>
      e.toFun t z.1.1 + (z.2.1 • z.1.2.1 + z.2.2 • z.1.2.2) := by
    have := e.continuous_toFun t
    fun_prop
  have hin : Tendsto (fun y : E4 => (t, y)) (𝓝 (e.toFun t a₀)) (𝓝 (t, e.toFun t a₀)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hW := (hΨ.continuousAt (x := ((a₀, u₀, v₀), ((0 : ℝ), (0 : ℝ))))).eventually
    (p := fun y => y ∈ U ∧ ∀ x, e.toFun t x = y → x ∈ χ.source ∩ χ ⁻¹' Metric.ball x₀ η) (by
      simp only [zero_smul, add_zero]
      exact Filter.inter_mem (hU.mem_nhds ha₀) (hin.eventually (e.eventually_mem_of_toFun_eq hN)))
  rw [nhds_prod_eq] at hW
  obtain ⟨P, hP, Q', hQ', hPQ⟩ := Filter.eventually_prod_iff.1 hW
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.mem_nhds_iff.1 hQ'
  have hnear : ∀ᶠ w : M × E4 × E4 in 𝓝 (a₀, u₀, v₀), w.1 ∈ χ.source ∩ χ ⁻¹' Metric.ball x₀ η ∧
      dist w.2.1 u₀ < η ∧ dist w.2.2 v₀ < η :=
    (Filter.Eventually.and (show ∀ᶠ w : M × E4 × E4 in 𝓝 (a₀, u₀, v₀), w.1 ∈ χ.source ∩ χ ⁻¹' Metric.ball x₀ η from continuous_fst.continuousAt.preimage_mem_nhds hN))
      (((continuous_snd.fst.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using hη)).and
      ((continuous_snd.snd.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using hη)))
  filter_upwards [(hP.and hnear).prod_mk (Filter.inter_mem (Ioo_mem_nhdsGT (lt_min hη hρ))
    self_mem_nhdsWithin)] with z hz
  obtain ⟨⟨hPz, ⟨has, hab⟩, hu', hv'⟩, hεlt, hε⟩ := hz
  refine ⟨hε, fun p q hle => ?_⟩
  have habs : |p| < min η ρ ∧ |q| < min η ρ := by
    constructor <;> refine lt_of_le_of_lt ?_ hεlt.2 <;>
      refine abs_le_of_sq_le_sq ?_ (le_of_lt hε) <;> nlinarith [sq_nonneg p, sq_nonneg q]
  obtain ⟨hpU, hpW⟩ := hPQ hPz (hρQ (show (p, q) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ρ by
    simp [Prod.dist_eq, habs.1.trans_le (min_le_right _ _), habs.2.trans_le (min_le_right _ _)]))
  refine ⟨hpU, fun hpq ⟨x, hx⟩ => ?_⟩
  obtain ⟨hxs, hxb⟩ := hpW x hx
  have hz1 : (χ z.1.1, (p, q), z.1.2) ∈ Metric.ball z₀ η := by
    simp only [Metric.mem_ball, Prod.dist_eq, z₀, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨hab, ⟨habs.1.trans_le (min_le_left _ _), habs.2.trans_le (min_le_left _ _)⟩, hu', hv'⟩
  have hz2 : (χ x, ((0 : ℝ), (0 : ℝ)), z.1.2) ∈ Metric.ball z₀ η := by
    simp only [Metric.mem_ball, Prod.dist_eq, z₀, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨hxb, ⟨by simpa using hη, by simpa using hη⟩, hu', hv'⟩
  have := hVinj (Set.mk_mem_prod (hball hz1) (hball hz2)) ?_
  · have h0 : (p, q) = ((0 : ℝ), (0 : ℝ)) := congrArg (fun z : Q => z.2.1) this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    norm_num at hpq
  · simp [chartMap, χ, (A.chart a₀).left_inv has, (A.chart a₀).left_inv hxs, hx, πpq, πuv, Q]

end Family

end SurfaceKnot
