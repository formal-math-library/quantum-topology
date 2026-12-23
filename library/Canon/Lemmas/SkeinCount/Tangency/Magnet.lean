/-
A magnetic term for the discs about a framing change.
-/
import Canon.Lemmas.SkeinCount.DiscClass
import Canon.Lemmas.SkeinCount.DiscPiece
import Canon.Lemmas.SkeinCount.Magnetic.Class
import Canon.Lemmas.SkeinCount.Tangency.Chart
import Canon.Lemmas.SkeinCount.Tangency.Transverse

/-!
# A magnetic term about a framing change

Over a small disc in the plane of the third coordinate the discs have two sheets, which are far from
each other and from `ℝ³`. So a magnetic term can be added there which gives the discs a positive
area.

## Main definitions and results

* `SkeinsOnBranes.Tangency.magnet`: the magnetic term.
* `SkeinsOnBranes.Tangency.formula_mem_space`, `SkeinsOnBranes.Tangency.region_subset_space`: the
  discs and the chart about the framing change miss its hole.
* `SkeinsOnBranes.Tangency.isCurveAt_placed`: the discs are stable maps of one class.
-/

noncomputable section

open Set Filter Topology Module AlgebraicTopology
open Manifold.FlatKahlerPlane (area_apply)
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff unitInterval

namespace SkeinsOnBranes.Tangency

theorem pairing_eq (z : Fin 3 → ℂ) : Magnetic.pairing ![0, 0, 1] z = z 2 := by
  rw [Magnetic.pairing_apply]
  simp [Fin.sum_univ_three]

/-- The magnetic term over a small disc in the plane of the third coordinate. -/
def magnet : MagneticTerm where
  normal := ![0, 0, 1]
  normal_ne_zero h := by simpa using congrFun h 2
  side := Complex.imCLM.comp (ContinuousLinearMap.proj 0)
  zone := Ioo (1 / 128) (1 / 8)
  isOpen_zone := isOpen_Ioo
  density z := expNegInvGlue (1 / 16384 - Complex.normSq (z - mk (1 / 4) (1 / 32)))
  contDiff_density := expNegInvGlue.contDiff.comp
    (contDiff_const.sub (Disc.contDiff_normSq.comp (contDiff_id.sub contDiff_const)))
  density_nonneg _ := expNegInvGlue.nonneg _
  hole := {z | Complex.normSq (z - mk (1 / 4) (1 / 32)) ≤ 1 / 16384}
  isClosed_hole := isClosed_le (Complex.continuous_normSq.comp (continuous_id.sub continuous_const))
    continuous_const
  density_eq_zero _ hz := expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_le.1 hz).le)
  chainMap_notMem w _ h := by
    rw [closure_Ioo (by norm_num)] at h
    have h1 := h.1
    rw [show (Complex.imCLM.comp (ContinuousLinearMap.proj 0) : (Fin 3 → ℂ) →L[ℝ] ℝ)
      (Flat.chainMap w) = (Flat.chainMap w 0).im from rfl, (Flat.im_chainMap w).1] at h1
    norm_num at h1

theorem mem_of_mem_hole {v : ℂ} (h : v ∈ magnet.hole) :
    v.re ∈ Icc (31 / 128 : ℝ) (33 / 128) ∧ v.im ∈ Icc (3 / 128 : ℝ) (5 / 128) := by
  have h1 : Complex.normSq (v - mk (1 / 4) (1 / 32)) ≤ 1 / 16384 := h
  rw [Complex.normSq_apply] at h1
  simp at h1
  have h2 : |v.re - 1 / 4| ≤ 1 / 128 := abs_le_of_sq_le_sq (by
    nlinarith [mul_self_nonneg (v.im - 32⁻¹)]) (by norm_num)
  have h3 : |v.im - 1 / 32| ≤ 1 / 128 := abs_le_of_sq_le_sq (by
    nlinarith [mul_self_nonneg (v.re - 4⁻¹)]) (by norm_num)
  rw [abs_le] at h2 h3
  constructor <;> constructor <;> linarith

theorem deriv_cut_le {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 3 / 8) : deriv cut x ≤ -8 := by
  rw [(hasDerivAt_cut (by linarith)).deriv]
  have hu : 0 < 7 / 8 - x := by linarith
  have hinv : (7 / 8 - x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hu two_pos]
    linarith
  have hexp : (1 : ℝ) / 16 ≤ Real.exp (-(7 / 8 - x)⁻¹) := by
    have h3 := Real.exp_one_lt_three
    have h2 : Real.exp 2 ≤ 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 hinv).trans h2)
  have hd : (1 : ℝ) / 16 ≤ Real.exp (-(7 / 8 - x)⁻¹) / (7 / 8 - x) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Over the hole the discs have two sheets. -/
theorem im_formula {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) (h : sine w ∈ magnet.hole) :
    7 / 8 ≤ (cosine w).re ∧ (formula s w 0).im ∈ Ioo (1 / 128 : ℝ) (1 / 8) ∨
      1 / 8 < (formula s w 0).im := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_of_mem_hole h
  have hh := height_nonneg hw
  have hh' := height_le_half w
  have e := sq_add_sq_eq w
  rw [sine_re] at h1 h2
  rw [sine_im] at h3 h4
  rw [formula_zero_im]
  rcases le_or_gt (7 / 8) (cosine w).re with hc | hc
  · refine .inl ⟨hc, ?_⟩
    rw [deriv_cut_eq_zero hc, sub_zero, cosine_re]
    have : height w * w.im * (2 * ((1 + height w) * w.re)) =
        2 * (((1 + height w) * w.im) * (height w * w.re)) := by ring
    rw [this]
    constructor <;> nlinarith
  · right
    rw [cosine_re] at hc ⊢
    set k := height w
    set a := w.re
    set b := w.im
    have ha : 0 < a := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    have hb : 0 < b := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    have hk : 1 / 10 < k := by
      by_contra hcon
      have h5 := not_lt.1 hcon
      have h6 : ((1 + k) * a) ^ 2 = 1 - 3 * k ^ 2 - 2 * k ^ 3 - ((1 + k) * b) ^ 2 := by
        linear_combination (1 + k) ^ 2 * e
      have h7 : ((1 + k) * a) ^ 2 < (7 / 8) ^ 2 := by
        have : 0 < (1 + k) * a := by positivity
        nlinarith
      have h8 : ((1 + k) * b) ^ 2 ≤ (33 / 128) ^ 2 := by
        have : 0 < (1 + k) * b := by positivity
        nlinarith
      have h9 : k ^ 2 ≤ 1 / 100 := by nlinarith
      have h10 : k ^ 3 ≤ 1 / 1000 := by nlinarith
      linarith
    have ha' : a < 2 / 5 := by nlinarith
    have hb' : b ≤ 33 / 128 := by nlinarith
    have hk' : 3 / 8 < k := by nlinarith
    have ha'' : a ≤ 5 / 48 := by nlinarith
    have hb'' : 1 / 8 ≤ b := by nlinarith
    have hd := deriv_cut_le (x := (1 + k) * a) (by positivity) (by nlinarith)
    have h5 : 3 / 64 < k * b := by nlinarith
    have h6 : 8 ≤ 2 * ((1 + k) * a) - deriv cut ((1 + k) * a) := by
      have : 0 < (1 + k) * a := by positivity
      linarith
    nlinarith

theorem formula_mem_space (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : formula s w ∈ magnet.space := by
  refine magnet.mem_space.2 fun h1 h2 => ?_
  rw [show magnet.normal = ![0, 0, 1] from rfl, pairing_eq] at h2
  have h3 : (formula s w 0).im ∈ frontier (Ioo (1 / 128 : ℝ) (1 / 8)) := h1
  rw [frontier_Ioo (by norm_num)] at h3
  rcases im_formula (s := s) hw h2 with ⟨-, h4, h5⟩ | h4 <;> rcases h3 with h | h <;>
    rw [h] at h4 <;> first | (norm_num at h4; done) | (rw [h] at h5; norm_num at h5)

/-- The chart about the framing change misses the hole. -/
theorem region_subset_space : region ⊆ magnet.space := fun x hx => by
  refine magnet.mem_space.2 fun h _ => ?_
  have h1 : (x 0).im ∈ frontier (Ioo (1 / 128 : ℝ) (1 / 8)) := h
  rw [frontier_Ioo (by norm_num)] at h1
  have h2 : 1 / 128 ≤ (x 0).im := by rcases h1 with h | h <;> rw [h]; norm_num
  have h3 : scaleN * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 2).im ^ 4) < 1 := hx
  rw [scaleN] at h3
  nlinarith [sq_nonneg (x 0).re, sq_nonneg ((x 2).im ^ 2)]

/-! ### The area -/

theorem area_map (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    (L a).re * (L (a * Complex.I)).im - (L a).im * (L (a * Complex.I)).re =
      LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) * Complex.normSq a := by
  have h (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, h a, h (a * Complex.I)]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply]
  ring

theorem flux_disc (s : ℝ) (p : Surface) :
    magnet.flux ![(disc s).partialDeriv p 1, (disc s).partialDeriv p 0] =
      LinearMap.det ((fderiv ℝ sine (val p) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) *
        Complex.normSq (Disc.scale (Disc.index p) (val p)) := by
  have h1 (δ : ℂ) : fderiv ℝ (formula s) (val p) δ 2 = fderiv ℝ sine (val p) δ := by
    have h2 := (hasFDerivAt_pi'.1
      ((contDiff_formula_right s).differentiable (by simp) (val p)).hasFDerivAt) 2
    exact (DFunLike.congr_fun (HasFDerivAt.fderiv (f := sine) h2) δ).symm
  have h3 (k : Fin 2) : Magnetic.pairing magnet.normal ((disc s).partialDeriv p k) =
      fderiv ℝ sine (val p)
        (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv (EuclideanSpace.single k 1)) := by
    rw [show magnet.normal = ![0, 0, 1] from rfl, pairing_eq, ← h1]
    exact congrFun (mfderiv_disc s p _) 2
  rw [MagneticTerm.flux_apply, area_apply, h3, h3, Disc.planeEquiv_single_one,
    Disc.planeEquiv_single_zero, mul_one, area_map]

theorem flux_pos (s : ℝ) {p : Surface} (h : 7 / 8 ≤ (cosine (val p)).re) :
    0 < magnet.flux ![(disc s).partialDeriv p 1, (disc s).partialDeriv p 0] := by
  rw [flux_disc]
  obtain ⟨-, h1, h2⟩ := re_large (norm_val_le p) h
  exact mul_pos (det_sine_pos h1 (by linarith [height_nonneg (norm_val_le p)]))
    (Complex.normSq_pos.2 (Disc.scale_ne_zero p))

theorem pairing_formula (s : ℝ) (w : ℂ) : Magnetic.pairing magnet.normal (formula s w) = sine w :=
  pairing_eq _

/-- The magnetic term is there on one sheet, and is positive there. -/
theorem factor_mul_flux_nonneg (s : ℝ) (p : Surface) : 0 ≤ magnet.factor (formula s (val p)) *
    magnet.flux ![(disc s).partialDeriv p 1, (disc s).partialDeriv p 0] := by
  rw [MagneticTerm.factor, pairing_formula]
  split_ifs with h
  · by_cases hp : sine (val p) ∈ magnet.hole
    · rcases im_formula (s := s) (norm_val_le p) hp with ⟨hc, -⟩ | h'
      · exact mul_nonneg (magnet.density_nonneg _) (flux_pos s hc).le
      · exact absurd (show (formula s (val p) 0).im ∈ Ioo (1 / 128 : ℝ) (1 / 8) from h).2 h'.not_gt
    · rw [magnet.density_eq_zero _ hp, zero_mul]
  · rw [zero_mul]

/-- A point of the sheet. -/
def sheetPoint : Surface :=
  ⟨mk (15 / 16) (31 / 128), mem_closedBall_zero_iff.2 (by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    norm_num)⟩

theorem val_sheetPoint : val sheetPoint = mk (15 / 16) (31 / 128) := rfl

theorem factor_mul_flux_pos (s : ℝ) : 0 < magnet.factor (formula s (val sheetPoint)) *
    magnet.flux ![(disc s).partialDeriv sheetPoint 1, (disc s).partialDeriv sheetPoint 0] := by
  have hc : 7 / 8 ≤ (cosine (val sheetPoint)).re := by
    rw [cosine_re, val_sheetPoint, height, mk_re, mk_im]
    norm_num
  refine mul_pos ?_ (flux_pos s hc)
  have h1 : magnet.side (formula s (val sheetPoint)) ∈ magnet.zone := by
    show (formula s (val sheetPoint) 0).im ∈ Ioo (1 / 128 : ℝ) (1 / 8)
    rw [formula_zero_im, deriv_cut_eq_zero hc, cosine_re, val_sheetPoint, height, mk_re, mk_im]
    norm_num
  rw [MagneticTerm.factor, if_pos h1, pairing_formula]
  refine expNegInvGlue.pos_of_pos (sub_pos.2 ?_)
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sine_re, sine_im, val_sheetPoint,
    height]
  simp only [mk_re, mk_im]
  norm_num

/-! ### The class -/

/-- The disc with the parameter `s`, over the time zero. -/
def discTrack (s : ℝ) : C(Surface, magnet.space × ℝ) :=
  ⟨fun p => (⟨formula s (val p), formula_mem_space s (norm_val_le p)⟩, 0),
    (((contDiff_formula_right s).continuous.comp continuous_val).subtype_mk _).prodMk
      continuous_const⟩

theorem mapsTo_discTrack (s : ℝ) :
    MapsTo (discTrack s) ((𝓡∂ 2).boundary Surface) (track magnet.brane.map) := fun _ hp =>
  MagneticTerm.mem_track ⟨_, (mapsTo_boundary s hp).symm⟩

/-- The class of the discs. -/
def tangencyClass : magnet.brane.RelativeClass :=
  (relativeHomology.map ℤ (discTrack 0) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    (mapsTo_discTrack 0) 2).hom Disc.fundamentalClass

/-- The discs in the space without the hole. -/
def placed (s : ℝ) : NodalMap (Fin 3 → ℂ) magnet.space :=
  magnet.lift (disc s) fun p => formula_mem_space s (norm_val_le p)

theorem map_discTrack_eq (s : ℝ) :
    relativeHomology.map ℤ (discTrack s) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
        (mapsTo_discTrack s) 2 =
      relativeHomology.map ℤ (discTrack 0) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
        (mapsTo_discTrack 0) 2 := by
  have h1 : Continuous fun q : Surface × I => (1 - (q.2 : ℝ)) * s :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul continuous_const
  have h2 : Continuous fun q : Surface × I => val q.1 := continuous_val.comp continuous_fst
  have h := contDiff_formula.continuous.comp (h1.prodMk h2)
  refine relativeHomology.map_eq_of_homotopy ℤ (mapsTo_discTrack s) (mapsTo_discTrack 0)
    ⟨fun q => (⟨formula ((1 - (q.2 : ℝ)) * s) (val q.1), formula_mem_space _ (norm_val_le q.1)⟩, 0),
      ?_⟩ (fun p => ?_) (fun p => ?_) (fun p hp τ => ?_) 2
  · exact (h.subtype_mk _).prodMk continuous_const
  · refine Prod.ext (Subtype.ext ?_) rfl
    show formula ((1 - 0) * s) (val p) = formula s (val p)
    rw [sub_zero, one_mul]
  · refine Prod.ext (Subtype.ext ?_) rfl
    show formula ((1 - 1) * s) (val p) = formula 0 (val p)
    rw [sub_self, zero_mul]
  · exact MagneticTerm.mem_track ⟨_, (mapsTo_boundary _ hp).symm⟩

/-- **The discs are stable maps of one class.** -/
theorem isCurveAt_placed (s : ℝ) : (placed s).IsCurveAt magnet.brane.toBraneFamily tangencyClass
    0 :=
  MagneticTerm.isCurveAt_lift (fun _ hp => ⟨_, (mapsTo_boundary s hp).symm⟩)
    (fun _ hp => absurd hp (Finset.notMem_empty _)) (factor_mul_flux_nonneg s)
    ⟨sheetPoint, factor_mul_flux_pos s⟩
    ⟨Disc.fundamentalClass, mapsTo_discTrack s, Disc.fundamentalClass_restrict,
      congrArg (fun g => g.hom Disc.fundamentalClass) (map_discTrack_eq s)⟩

end SkeinsOnBranes.Tangency
