/-
The ring spread along a parallel of a tube in the shell of the 4-ball.
-/
import Canon.Lemmas.Knot.TubeParallelField
import Canon.Models.HopfBand

/-!
# Spreading a parallel over the shell between the radii `1/2` and `1`

The map `(θ, s) ↦ ((1 + s) / 2) • T i (2π θ, p)` embeds the annulus in the shell; scaling the
field of the parallel along the rays gives a nowhere tangent field on it.  Nothing here mentions
lasagna diagrams.

## Main results

* `Lasagna.Ring.spread_parametrization`: the embedding and its field.
-/

open scoped Manifold ContDiff Canon.Models.Annulus RealInnerProductSpace
open Metric Module Canon.Models.Annulus Filter Topology

noncomputable section

namespace Lasagna.Ring

open SeifertSurface.Hemisphere (E2 E4)

/-- A field of period `2π` in `ℝ⁴` spread over the shell, the height being the radius. -/
def spread (c : ℝ → E4) (x : Ann) : E4 :=
  ((1 + (x.2 : ℝ)) / 2) • c (2 * Real.pi * L 0 x.1)

/-- The same in the chart at `x`. -/
def inChart (c : ℝ → E4) (x : Ann) (w : E2) : E4 :=
  ((1 + fs (side x) (w 0)) / 2) • c (2 * Real.pi * (fl (side x) (w 1) - 1 + base x.1))

/-- The sign of the chart at `x`. -/
def sign (x : Ann) : ℝ := if side x then -1 else 1

theorem sign_ne (x : Ann) : sign x ≠ 0 := by unfold sign; split_ifs <;> norm_num

variable {c : ℝ → E4} (hper : Function.Periodic c (2 * Real.pi)) (hc : ContDiff ℝ ∞ c)

include hper in
theorem spread_coe (r : ℝ) (s : unitInterval) :
    spread c ((r : Circ), s) = ((1 + (s : ℝ)) / 2) • c (2 * Real.pi * r) := by
  unfold spread
  dsimp only
  rw [L_coe_eq, mul_sub, mul_comm (2 * Real.pi) ((toIcoDiv one_pos 0 r : ℤ) : ℝ),
    hper.sub_int_mul_eq]

include hc in
theorem contDiff_inChart (x : Ann) : ContDiff ℝ ∞ (inChart c x) := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun w : E2 => w i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold inChart fs fl
  cases side x <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact ((contDiff_const.add (h 0)).div_const _).smul
      (hc.comp (contDiff_const.mul (((h 1).sub contDiff_const).add contDiff_const)))
  · exact ((contDiff_const.add (contDiff_const.sub (h 0))).div_const _).smul
      (hc.comp (contDiff_const.mul (((h 1).neg.sub contDiff_const).add contDiff_const)))

theorem height_self (x : Ann) : fs (side x) (extChartAt (𝓡∂ 2) x x 0) = x.2 := fs_fs _ _

theorem angle_self (x : Ann) :
    fl (side x) (extChartAt (𝓡∂ 2) x x 1) - 1 + base x.1 = L (base x.1) x.1 := by
  show fl (side x) (fl (side x) (L (base x.1) x.1 + 1 - base x.1)) - 1 + base x.1 = _
  rw [fl_fl]
  ring

include hper in
theorem spread_chart_symm (x : Ann) {w : E2} (hw : w ∈ (extChartAt (𝓡∂ 2) x).target) :
    spread c ((extChartAt (𝓡∂ 2) x).symm w) = inChart c x w := by
  have hr := extChartAt_target_subset_range (I := 𝓡∂ 2) x hw
  rw [range_eq_halfSpace] at hr
  have h1 : w 0 < 1 := by
    have h' : ((𝓡∂ 2).symm w) ∈ (achart (base x.1) (side x)).target := hw.2
    rw [← Canon.Models.Annulus.symm_val hr]
    exact h'.1
  show spread c ((((fl (side x) (((𝓡∂ 2).symm w).1 1) - 1 + base x.1 : ℝ)) : Circ),
    Set.projIcc 0 1 zero_le_one (fs (side x) (((𝓡∂ 2).symm w).1 0))) = _
  rw [spread_coe hper, Canon.Models.Annulus.symm_val hr,
    Set.projIcc_of_mem _ (fs_mem ⟨hr, h1.le⟩)]
  rfl

include hper hc in
theorem continuous_spread : Continuous (spread c) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 := ((contDiff_inChart hc x).continuous.continuousAt.comp
    (continuousAt_extChartAt (I := 𝓡∂ 2) x))
  refine h1.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) x] with y hy
  show inChart c x (extChartAt (𝓡∂ 2) x y) = _
  rw [← spread_chart_symm hper x ((extChartAt (𝓡∂ 2) x).map_source hy),
    (extChartAt (𝓡∂ 2) x).left_inv hy]

include hper in
theorem written_eq (x : Ann) {w : E2} (hw : w ∈ (extChartAt (𝓡∂ 2) x).target) :
    writtenInExtChartAt (𝓡∂ 2) (𝓡 4) x (spread c) w = inChart c x w := by
  refine Eq.trans ?_ (spread_chart_symm hper x hw)
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_self_apply]
  rfl

include hper hc in
theorem contMDiff_spread : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (spread c) := fun x =>
  contMDiffAt_of_written (continuous_spread hper hc).continuousAt (contDiff_inChart hc x) (by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x] with w hw
    exact written_eq hper x hw)

/-- The differential of `spread c` in the chart at `x`. -/
def dSpread (c : ℝ → E4) (x : Ann) : E2 →L[ℝ] E4 :=
  fderiv ℝ (inChart c x) (extChartAt (𝓡∂ 2) x x)

include hper hc in
theorem mfderiv_spread (x : Ann) : mfderiv (𝓡∂ 2) (𝓡 4) (spread c) x = dSpread c x := by
  refine (HasMFDerivAt.mfderiv ⟨(continuous_spread hper hc).continuousAt, ?_⟩)
  refine (((contDiff_inChart hc x).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
    ).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x] with w hw
    exact written_eq hper x hw
  · exact written_eq hper x (mem_extChartAt_target x)

include hper in
theorem deriv_periodic : Function.Periodic (deriv c) (2 * Real.pi) := fun t => by
  have h := deriv_comp_add_const c (2 * Real.pi) t
  rw [show (fun s => c (s + 2 * Real.pi)) = c from funext hper] at h
  exact h.symm

include hper hc in
theorem dSpread_apply (x : Ann) (v : E2) :
    dSpread c x v = (sign x * v 0 / 2) • c (2 * Real.pi * L 0 x.1) +
      (sign x * v 1 * (2 * Real.pi) * ((1 + (x.2 : ℝ)) / 2)) •
        deriv c (2 * Real.pi * L 0 x.1) := by
  let P : Fin 2 → E2 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hA : HasFDerivAt (fun w : E2 => (1 + fs (side x) (w 0)) / 2)
      ((sign x / 2) • P 0) (extChartAt (𝓡∂ 2) x x) := by
    unfold sign
    cases side x <;> simp only [fs_false, fs_true, Bool.false_eq_true, if_false, if_true]
    · refine (((P 0).hasFDerivAt.const_add (1 : ℝ)).mul_const (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v; simp [P]
    · refine ((((P 0).hasFDerivAt.const_sub (1 : ℝ)).const_add (1 : ℝ)).mul_const
        (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v; simp [P]; ring
  have hB : HasFDerivAt (fun w : E2 => 2 * Real.pi * (fl (side x) (w 1) - 1 + base x.1))
      ((2 * Real.pi * sign x) • P 1) (extChartAt (𝓡∂ 2) x x) := by
    unfold sign
    cases side x <;> simp only [fl_false, fl_true, Bool.false_eq_true, if_false, if_true]
    · refine ((((P 1).hasFDerivAt.sub_const 1).add_const _).const_mul _).congr_fderiv ?_
      ext v; simp [P]
    · refine ((((P 1).hasFDerivAt.neg.sub_const 1).add_const _).const_mul _).congr_fderiv ?_
      ext v; simp [P]
  have hC := ((hc.differentiable (by simp)) _).hasDerivAt.hasFDerivAt.comp _ hB
  have h := hA.fun_smul hC
  simp only [height_self, Function.comp_apply, angle_self] at h
  rw [dSpread, show inChart c x = fun w : E2 => ((1 + fs (side x) (w 0)) / 2) •
    c (2 * Real.pi * (fl (side x) (w 1) - 1 + base x.1)) from rfl, h.fderiv]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, L (base x.1) x.1 = L 0 x.1 + k := by
    refine ⟨-toIcoDiv one_pos (base x.1) (L 0 x.1), ?_⟩
    have h' := L_coe_eq (base x.1) (L 0 x.1)
    rw [coe_L] at h'
    rw [h']
    push_cast
    ring
  have e : ∀ {g : ℝ → E4}, Function.Periodic g (2 * Real.pi) →
      g (2 * Real.pi * (L 0 x.1 + k)) = g (2 * Real.pi * L 0 x.1) := fun hg => by
    rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ), hg.int_mul k]
  simp [P, hk, e hper, e (deriv_periodic hper), smul_smul]
  module

/-- A vector of the plane. -/
def vec2 (a b : ℝ) : E2 := !₂[a, b]

@[simp] theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := by simp [vec2]

@[simp] theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := by simp [vec2]

/-- The orientation of the ring: positive in every chart. -/
def orientation : Manifold.Orientation (𝓡∂ 2) Ann := -SeifertSurface.HopfBand.bandOrientation

/-- Two vectors along the axes of a chart with signs of positive product form a positive basis. -/
theorem exists_basis (x : Ann) {a b : ℝ} (h : 0 < a * b) :
    ∃ B : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x),
      B.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (orientation.toFun x) ∧
      B 0 = vec2 a 0 ∧ B 1 = vec2 0 b := by
  have ha : a ≠ 0 := fun e => by simp [e] at h
  have hb : b ≠ 0 := fun e => by simp [e] at h
  let e : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let B := e.unitsSMul ![Units.mk0 a ha, Units.mk0 b hb]
  have hB : ∀ i, B i = ((![Units.mk0 a ha, Units.mk0 b hb] i : ℝˣ) : ℝ) • e i := fun i =>
    Basis.unitsSMul_apply i
  refine ⟨B, ?_, ?_, ?_⟩
  · have h1 : B.orientation = e.orientation := by
      refine ((Basis.orientation_eq_iff_det_pos e B).2 ?_).symm
      rw [Basis.det_unitsSMul_self]
      simpa [Fin.prod_univ_two] using h
    refine h1.trans ?_
    show _ = _root_.Orientation.reindex ℝ E2 _ (- -SeifertSurface.HopfBand.planeBasis.orientation)
    rw [show (- -SeifertSurface.HopfBand.planeBasis.orientation : _root_.Orientation ℝ E2 _) =
      SeifertSurface.HopfBand.planeBasis.orientation from
        neg_neg (SeifertSurface.HopfBand.planeBasis.orientation : Module.Ray ℝ _),
      ← Basis.orientation_reindex]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    simp [SeifertSurface.HopfBand.planeBasis, e]
  · refine (hB 0).trans ?_
    ext i; fin_cases i <;> simp [e, vec2]
  · refine (hB 1).trans ?_
    ext i; fin_cases i <;> simp [e, vec2]

section parallel

variable {m : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L') (i : Fin m)
  (p w : ℂ)

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The parallel in `ℝ⁴`. -/
def curve (t : ℝ) : E4 := T i (t, p)

/-- The field of the parallel in `ℝ⁴`. -/
def field (t : ℝ) : E4 :=
  (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (T.parallelField p w i t)).2

theorem periodic_curve : Function.Periodic (curve T i p) (2 * Real.pi) := fun t =>
  congrArg Subtype.val (T.periodic i t p)

theorem periodic_field : Function.Periodic (field T i p w) (2 * Real.pi) := fun t =>
  congrArg (fun v => (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v).2)
    (T.periodic_parallelField p w i t)

theorem contDiff_curve : ContDiff ℝ ∞ (curve T i p) := by
  refine contMDiff_iff_contDiff.1 ?_
  exact (contMDiff_coe_sphere (m := ∞)).comp
    ((T.contMDiff i).comp (contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ fun t : ℝ => (t, p)))

theorem contDiff_field : ContDiff ℝ ∞ (field T i p w) := by
  refine contMDiff_iff_contDiff.1 ?_
  exact (contMDiff_snd_tangentBundle_modelSpace E4 𝓘(ℝ, E4)).comp
    (((contMDiff_coe_sphere (m := ∞)).contMDiff_tangentMap (m := ∞) (by simp)).comp
      (T.contMDiff_parallelField p w i))

/-- The differential of the inclusion of the sphere is orthogonal to the point. -/
theorem inner_coe (q : sphere (0 : E4) 1) (u : TangentSpace (𝓡 3) q) :
    ⟪(q : E4), (show E4 from mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) q u)⟫ = 0 := by
  have h : (show E4 from mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) q u) ∈
      (ℝ ∙ (q : E4))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 3) q]
    exact ⟨u, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

theorem deriv_curve (t : ℝ) :
    deriv (curve T i p) t = (show E4 from
      mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (T i (t, p))
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) ((1 : ℝ), (0 : ℂ)))) := by
  have h1 := T.mfderiv_parallel_apply p i 1 t
  rw [one_mul] at h1
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T i (1 * s, p)) t :=
    (((T.contMDiff i).comp ((contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id)).prodMk
      contMDiff_const)).mdifferentiable (by simp)) t
  have h := mfderiv_comp t ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _) hc
  have e : (((↑) : sphere (0 : E4) 1 → E4) ∘ fun s => T i (1 * s, p)) = curve T i p := by
    funext s; simp [curve]
  rw [e, mfderiv_eq_fderiv] at h
  have h2 := congrArg (fun φ => φ (1 : ℝ)) h
  rw [← fderiv_apply_one_eq_deriv]
  refine h2.trans ?_
  show (mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (T i (1 * t, p))) _ = _
  rw [one_mul]
  exact congrArg _ h1

theorem norm_curve (t : ℝ) : ‖curve T i p t‖ = 1 := norm_eq_of_mem_sphere _

theorem inner_deriv (t : ℝ) : ⟪curve T i p t, deriv (curve T i p) t⟫ = 0 := by
  rw [deriv_curve]; exact inner_coe _ _

theorem inner_field (t : ℝ) : ⟪curve T i p t, field T i p w t⟫ = 0 := inner_coe _ _

theorem independent (t a b : ℝ)
    (h : a • curve T i p t + b • deriv (curve T i p) t = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    have := congrArg (fun z => ⟪curve T i p t, z⟫) h
    simp [inner_add_right, real_inner_smul_right, norm_curve,
      inner_deriv] at this
    exact this
  refine ⟨ha, ?_⟩
  rw [ha, zero_smul, zero_add, deriv_curve] at h
  rcases smul_eq_zero.1 h with hb | hd
  · exact hb
  · have h0 := congrArg Prod.fst (T.mfderiv_injective i (t, p)
      ((injective_mvfderiv_subtypeVal_sphere (n := 3) _
        (hd.trans (map_zero _).symm)).trans (map_zero _).symm))
    exact absurd h0 (one_ne_zero (α := ℝ))

theorem field_ne {w : ℂ} (hw : w ≠ 0) (t a b : ℝ) :
    field T i p w t ≠ a • curve T i p t + b • deriv (curve T i p) t := fun h => by
  have ha : a = 0 := by
    have := congrArg (fun z => ⟪curve T i p t, z⟫) h
    simp [inner_add_right, real_inner_smul_right, norm_curve,
      inner_deriv, inner_field] at this
    exact this.symm
  rw [ha, zero_smul, zero_add, deriv_curve] at h
  have h0 := T.mfderiv_injective i (t, p) ((injective_mvfderiv_subtypeVal_sphere (n := 3) _
      (h.trans (map_smul
        (mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (T i (t, p))) b _).symm)).trans
        (map_smul (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p)) b _).symm)
  exact hw ((congrArg Prod.snd h0).trans (smul_zero b))

/-- The points of the parallel in the shell. -/
def shell : Set E4 :=
  {x | ∃ t : ℝ, ∃ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, x = ρ • (T i (t, p) : E4)}

/-- The field of the parallel in the shell. -/
def shellField : Set (TangentBundle (𝓡 4) E4) :=
  {x | ∃ t : ℝ, ∃ ρ ∈ Set.Icc (1 / 2 : ℝ) 1,
    x = ⟨ρ • (T i (t, p) : E4), ρ • field T i p w t⟩}

theorem spread_injective : Function.Injective (spread (curve T i p)) := by
  intro x y h
  have hr : ∀ z : Ann, 0 ≤ (1 + (z.2 : ℝ)) / 2 := fun z => by linarith [z.2.2.1]
  have h2 := congrArg norm h
  simp only [spread, norm_smul, norm_curve, Real.norm_eq_abs, abs_of_nonneg (hr _), mul_one] at h2
  unfold spread at h
  rw [h2] at h
  have h3 := smul_right_injective E4 (by linarith [y.2.2.1] : ((1 + (y.2 : ℝ)) / 2) ≠ 0) h
  obtain ⟨-, -, n, hn⟩ := T.injective (Subtype.ext h3)
  have hL : Canon.Models.Annulus.L 0 x.1 = Canon.Models.Annulus.L 0 y.1 + n :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  refine Prod.ext ?_ (Subtype.ext (by linarith))
  rw [← coe_L 0 x.1, ← coe_L 0 y.1, hL, AddCircle.coe_add, intCast_circ, add_zero]

theorem exists_height {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) (t : ℝ) :
    ∃ x : Ann, (1 + (x.2 : ℝ)) / 2 = ρ ∧
      ∀ g : ℝ → E4, Function.Periodic g (2 * Real.pi) → spread g x = ρ • g t ∧
        g (2 * Real.pi * Canon.Models.Annulus.L 0 x.1) = g t := by
  refine ⟨((t / (2 * Real.pi) : ℝ), ⟨2 * ρ - 1, by linarith [hρ.1], by linarith [hρ.2]⟩),
    by ring, fun g hg => ?_⟩
  have h1 : g (2 * Real.pi * Canon.Models.Annulus.L 0 ((t / (2 * Real.pi) : ℝ) : Circ)) = g t := by
    rw [L_coe_eq, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne',
      mul_comm (2 * Real.pi) ((toIcoDiv one_pos 0 _ : ℤ) : ℝ), hg.sub_int_mul_eq]
  refine ⟨?_, h1⟩
  show ((1 + (2 * ρ - 1)) / 2) • _ = _
  rw [h1]
  ring_nf

theorem height_mem (x : Ann) : (1 + (x.2 : ℝ)) / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨by linarith [x.2.2.1], by linarith [x.2.2.2]⟩

/-- The field over the ring. -/
def spreadField (x : Ann) : TangentBundle (𝓡 4) E4 :=
  ⟨spread (curve T i p) x, spread (field T i p w) x⟩

theorem contMDiff_spreadField : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ (spreadField T i p w) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiff_spread (periodic_curve T i p) (contDiff_curve T i p) x, ?_⟩
  refine (contMDiff_spread (periodic_field T i p w) (contDiff_field T i p w) x)
    |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp [spreadField])

/-- The spread parallel is a smooth embedding of the annulus and the spread field is nowhere
tangent to it. -/
theorem spread_parametrization {w : ℂ} (hw : w ≠ 0) :
    ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (spread (curve T i p)) ∧
      Function.Injective (spread (curve T i p)) ∧
      (∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 4) (spread (curve T i p)) x)) ∧
      ∀ x (v : TangentSpace (𝓡∂ 2) x), spreadField T i p w x ≠
        ⟨spread (curve T i p) x, mfderiv (𝓡∂ 2) (𝓡 4) (spread (curve T i p)) x v⟩ := by
  have hP := periodic_curve T i p
  have hC := contDiff_curve T i p
  have hd : ∀ x v, mfderiv (𝓡∂ 2) (𝓡 4) (spread (curve T i p)) x v =
      dSpread (curve T i p) x v := fun x v =>
    DFunLike.congr_fun (mfderiv_spread hP hC x) v
  refine ⟨contMDiff_spread hP hC, spread_injective T i p, fun x u v h => ?_, fun x v h => ?_⟩
  · rw [hd, hd] at h
    have h' : dSpread (curve T i p) x ((show E2 from u) - (show E2 from v)) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.2 h)
    rw [dSpread_apply hP hC] at h'
    obtain ⟨h0, h1⟩ := independent T i p _ _ _ h'
    refine (sub_eq_zero (a := (show E2 from u)) (b := (show E2 from v))).1
      (PiLp.ext fun j => ?_)
    fin_cases j
    · simpa [sign_ne, PiLp.zero_apply, WithLp.ofLp_zero, Pi.zero_apply] using h0
    · have : 0 < 1 + (x.2 : ℝ) := by linarith [x.2.2.1]
      simpa [sign_ne, Real.pi_ne_zero, this.ne', PiLp.zero_apply, WithLp.ofLp_zero,
        Pi.zero_apply] using h1
  · have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
    replace h2 : spread (field T i p w) x = dSpread (curve T i p) x (show E2 from v) :=
      h2.trans (hd x v)
    rw [dSpread_apply hP hC] at h2
    have hr : (1 + (x.2 : ℝ)) / 2 ≠ 0 := by linarith [x.2.2.1]
    have h3 := congrArg (((1 + (x.2 : ℝ)) / 2)⁻¹ • ·) h2
    simp only [spread, smul_smul, inv_mul_cancel₀ hr, one_smul, smul_add] at h3
    exact field_ne T i p hw _ _ _ h3

end parallel

end Lasagna.Ring

end
