/-
Relative oriented links in the slab: braids of two strands and their skein relations.
-/
import Canon.Lemmas.Skein.RelativeSkein.Velocities
import Canon.Lemmas.RibbonGraph.SlabTangent
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Braids of two strands in the slab

The slab `ℝ² × [0, 1]` with its standard orientation carries relative oriented links made of arcs
that rise from the bottom plane to the top plane.  The braids of two strands with a positive
crossing, with a negative crossing and without a crossing form a skein triple, in the coordinate
ball `RelativeSkeinSlab.crossingBall`, and adding a small circle beside a braid gives a trivial
union.

The height of the points of the ball with `x + y = s` is `sigma s`; `level` is a smooth function
of the height which inverts `sigma` on `(-7, 7)` and has absolute value at least `7` outside its
image, so that a strand is a curve `u ↦ (f (level u), u)` for the corresponding curve `f` of the
standard picture.
-/

open Set Filter RibbonGraphB Skein.RelativeLink
open scoped Manifold ContDiff Topology

noncomputable section

namespace RelativeSkeinSlab

/-! ### Heights -/

/-- A smooth increasing map of the line onto `(0, 1)`. -/
def sigma (s : ℝ) : ℝ := (1 + s / Real.sqrt (1 + s * s)) / 2

/-- The denominator of `level`: it is `r` for `r ≥ 1/50` and positive everywhere. -/
def levelDen (r : ℝ) : ℝ :=
  r * Real.smoothTransition (100 * r - 1) +
    (1 - Real.smoothTransition (100 * r - 1)) * (1 / 100)

/-- A smooth function of the height that inverts `sigma` on `(-7, 7)`. -/
def level (u : ℝ) : ℝ :=
  (2 * u - 1) / Real.sqrt (levelDen (1 - (2 * u - 1) * (2 * u - 1)))

/-- `1 + s²` is positive. -/
theorem one_add_mul_self_pos (s : ℝ) : 0 < 1 + s * s := by nlinarith [mul_self_nonneg s]

/-- `sigma` is smooth. -/
theorem contDiff_sigma : ContDiff ℝ ∞ sigma :=
  (contDiff_const.add (contDiff_id.div
    ((contDiff_const.add (contDiff_id.mul contDiff_id)).sqrt fun s => (one_add_mul_self_pos s).ne')
    fun s => (Real.sqrt_pos.2 (one_add_mul_self_pos s)).ne')).div_const 2

/-- `sigma` takes values in `(0, 1)`. -/
theorem sigma_mem_Ioo (s : ℝ) : sigma s ∈ Ioo (0 : ℝ) 1 := by
  have hq : |s| < Real.sqrt (1 + s * s) := by
    rw [← Real.sqrt_mul_self_eq_abs]
    exact Real.sqrt_lt_sqrt (mul_self_nonneg s) (by linarith)
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have hp : 0 < Real.sqrt (1 + s * s) := Real.sqrt_pos.2 (one_add_mul_self_pos s)
  have h3 : -1 < s / Real.sqrt (1 + s * s) := by rw [lt_div_iff₀ hp]; linarith
  have h4 : s / Real.sqrt (1 + s * s) < 1 := by rw [div_lt_one hp]; linarith
  constructor <;> unfold sigma <;> linarith

/-- The derivative of `sigma` is positive. -/
theorem deriv_sigma_pos (s : ℝ) : 0 < deriv sigma s := by
  have hp : (0 : ℝ) < 1 + s * s := by nlinarith [mul_self_nonneg s]
  have hr : 0 < Real.sqrt (1 + s * s) := Real.sqrt_pos.2 hp
  have hs : Real.sqrt (1 + s * s) * Real.sqrt (1 + s * s) = 1 + s * s :=
    Real.mul_self_sqrt hp.le
  have h1 : HasDerivAt (fun s : ℝ => 1 + s * s) (s + s) s := by
    simpa using ((hasDerivAt_id s).fun_mul (hasDerivAt_id s)).const_add 1
  have h2 := (((hasDerivAt_id s).fun_div (h1.sqrt hp.ne') hr.ne').const_add 1).div_const 2
  rw [show sigma = fun s => (1 + id s / Real.sqrt (1 + s * s)) / 2 from rfl, h2.deriv]
  apply div_pos _ two_pos
  apply div_pos _ (pow_pos hr 2)
  simp only [id]
  refine sub_pos.2 ?_
  rw [one_mul, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
  nlinarith

/-- `sigma` is injective. -/
theorem sigma_injective : Function.Injective sigma :=
  (strictMono_of_deriv_pos deriv_sigma_pos).injective

/-- `levelDen r` is `r` for `r ≥ 1/50`. -/
theorem levelDen_of_le {r : ℝ} (h : 1 / 50 ≤ r) : levelDen r = r := by
  rw [levelDen, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- For `r ≤ 1/50` the value `levelDen r` lies between `1/100` and `1/50`. -/
theorem levelDen_mem {r : ℝ} (h : r ≤ 1 / 50) : levelDen r ∈ Icc (1 / 100 : ℝ) (1 / 50) := by
  rcases le_total r (1 / 100) with h' | h'
  · rw [levelDen, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have h0 := Real.smoothTransition.nonneg (100 * r - 1)
    have h1 := Real.smoothTransition.le_one (100 * r - 1)
    constructor <;> unfold levelDen <;> nlinarith

/-- `levelDen` is positive. -/
theorem levelDen_pos (r : ℝ) : 0 < levelDen r := by
  rcases le_total (1 / 50) r with h | h
  · rw [levelDen_of_le h]; linarith
  · linarith [(levelDen_mem h).1]

/-- `level` is smooth. -/
theorem contDiff_level : ContDiff ℝ ∞ level := by
  have hw : ContDiff ℝ ∞ fun u : ℝ => 2 * u - 1 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have hd : ContDiff ℝ ∞ levelDen := by
    have hθ : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (100 * r - 1) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact (contDiff_id.mul hθ).add ((contDiff_const.sub hθ).mul contDiff_const)
  exact hw.div ((hd.comp (contDiff_const.sub (hw.mul hw))).sqrt fun u => (levelDen_pos _).ne')
    fun u => (Real.sqrt_pos.2 (levelDen_pos _)).ne'

/-- `level` inverts `sigma` on `[-7, 7]`. -/
theorem level_sigma {s : ℝ} (h : |s| ≤ 7) : level (sigma s) = s := by
  have hp : (0 : ℝ) < 1 + s * s := by nlinarith [mul_self_nonneg s]
  have hr : 0 < Real.sqrt (1 + s * s) := Real.sqrt_pos.2 hp
  have hs := Real.mul_self_sqrt hp.le
  have hw : 2 * sigma s - 1 = s / Real.sqrt (1 + s * s) := by unfold sigma; ring
  have hrr : 1 - (s / Real.sqrt (1 + s * s)) * (s / Real.sqrt (1 + s * s)) = 1 / (1 + s * s) := by
    rw [div_mul_div_comm, hs]
    field_simp
    ring
  have h7 : s * s ≤ 49 := by nlinarith [abs_nonneg s, abs_mul_abs_self s]
  rw [level, hw, hrr, levelDen_of_le (by rw [div_le_div_iff₀ (by norm_num) hp]; linarith),
    one_div, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ hr.ne']

/-- `sigma` inverts `level` where its absolute value is less than `7`. -/
theorem sigma_level {u : ℝ} (h : |level u| < 7) : sigma (level u) = u := by
  obtain ⟨w, rfl⟩ : ∃ w, u = (w + 1) / 2 := ⟨2 * u - 1, by ring⟩
  have hw : (2 * ((w + 1) / 2) - 1) = w := by ring
  rw [level, hw] at h ⊢
  have hd := levelDen_pos (1 - w * w)
  have hs := Real.sqrt_pos.2 hd
  have h49 : w * w < 49 * levelDen (1 - w * w) := by
    rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs] at h
    nlinarith [abs_mul_abs_self w, abs_nonneg w, Real.mul_self_sqrt hd.le]
  have hr : 1 / 50 ≤ 1 - w * w := by
    by_contra hlt
    linarith [(levelDen_mem (le_of_not_ge hlt)).2]
  rw [levelDen_of_le hr] at hs ⊢
  have hr0 : 0 < 1 - w * w := by linarith
  have e : 1 + w / Real.sqrt (1 - w * w) * (w / Real.sqrt (1 - w * w)) = (1 - w * w)⁻¹ := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hr0.le, one_add_div hr0.ne', sub_add_cancel,
      one_div]
  rw [sigma, e, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ hs.ne', add_comm]

/-- `level` is bounded by `10` on `[0, 1]`. -/
theorem abs_level_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : |level u| ≤ 10 := by
  have hw : |2 * u - 1| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hd : 1 / 100 ≤ levelDen (1 - (2 * u - 1) * (2 * u - 1)) := by
    rcases le_total (1 / 50) (1 - (2 * u - 1) * (2 * u - 1)) with h | h
    · rw [levelDen_of_le h]; linarith
    · exact (levelDen_mem h).1
  have hs : 1 / 10 ≤ Real.sqrt (levelDen (1 - (2 * u - 1) * (2 * u - 1))) := by
    calc (1 / 10 : ℝ) = Real.sqrt (1 / 100) := by
          rw [show (1 / 100 : ℝ) = (1 / 10) * (1 / 10) by norm_num,
            Real.sqrt_mul_self (by norm_num)]
      _ ≤ _ := Real.sqrt_le_sqrt hd
  rw [level, abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hs), div_le_iff₀ (by linarith)]
  linarith

/-- The bottom plane has level `-10`. -/
theorem level_zero : level 0 = -10 := by
  rw [level, show (1 : ℝ) - (2 * 0 - 1) * (2 * 0 - 1) = 0 by norm_num, levelDen,
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  rw [show Real.sqrt (0 * 0 + (1 - 0) * (1 / 100)) = 1 / 10 by
    rw [show (0 : ℝ) * 0 + (1 - 0) * (1 / 100) = (1 / 10) * (1 / 10) by norm_num,
      Real.sqrt_mul_self (by norm_num)]]
  norm_num

/-- The top plane has level `10`. -/
theorem level_one : level 1 = 10 := by
  rw [level, show (1 : ℝ) - (2 * 1 - 1) * (2 * 1 - 1) = 0 by norm_num, levelDen,
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  rw [show Real.sqrt (0 * 0 + (1 - 0) * (1 / 100)) = 1 / 10 by
    rw [show (0 : ℝ) * 0 + (1 - 0) * (1 / 100) = (1 / 10) * (1 / 10) by norm_num,
      Real.sqrt_mul_self (by norm_num)]]
  norm_num

/-! ### Curves in the slab -/

/-- The curve in space over the curve `f` of the plane, parametrised by the height. -/
def riseCurve (f : ℝ → ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ := ((f (level u)).1, (f (level u)).2, u)

/-- The strand of the slab over the curve `f` of the plane. -/
def strand (f : ℝ → ℝ × ℝ) (u : ℝ) : SlabSpace := slabClamp (riseCurve f u)

/-- The curve over a smooth curve of the plane is smooth. -/
theorem contDiff_riseCurve {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (riseCurve f) :=
  (hf.fst.comp contDiff_level).prodMk ((hf.snd.comp contDiff_level).prodMk contDiff_id)

/-- A strand, as a curve of space, is the rising curve. -/
theorem coe_strand {f : ℝ → ℝ × ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (strand f u : ℝ × ℝ × ℝ) = riseCurve f u :=
  coe_slabClamp_of_mem hu

/-- A strand is smooth in the slab. -/
theorem contMDiffOn_strand {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiffOn 𝓘(ℝ, ℝ) slabModel ∞ (strand f) (Icc 0 1) :=
  contMDiffOn_slabCurve (contDiff_riseCurve hf) fun _ hu => hu

/-- The velocity of a strand. -/
theorem mfderivWithin_strand {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) slabModel (strand f) (Icc 0 1) u (1 : ℝ) = deriv (riseCurve f) u :=
  mfderivWithin_slabCurve (contDiff_riseCurve hf) (fun _ h => h) hu

/-- A rising curve has vertical speed `1`. -/
theorem deriv_riseCurve_height {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    (deriv (riseCurve f) u).2.2 = 1 := by
  have h := ((contDiff_riseCurve hf).differentiable (by simp) u).hasDerivAt
  have h' : HasDerivAt (fun u : ℝ => (riseCurve f u).2.2) (deriv (riseCurve f) u).2.2 u :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).comp_hasDerivAt u h
  exact h'.unique (hasDerivAt_id u)

/-- A relative oriented link in the slab made of two strands over curves of the plane that do
not meet, and of closed components beside them. -/
def pairLink {inputs outputs : Finset SlabSpace} (f : Fin 2 → ℝ → ℝ × ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hne : ∀ s, f 0 s ≠ f 1 s) {n : ℕ}
    (L : Knot.Link slabModel SlabSpace n)
    (hL : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, strand (f i) u ≠ L j t)
    (hLint : ∀ j t, L j t ∈ slabModel.interior SlabSpace)
    (h0 : range (fun i => strand (f i) 0) = inputs)
    (h1 : range (fun i => strand (f i) 1) = outputs) :
    Skein.RelativeLink slabModel SlabSpace Skein.LinkStructure.orientedOnly inputs outputs
      (fun _ => 0) where
  numArcs := 2
  numLoops := n
  loops := L
  arc i := strand (f i)
  contMDiffOn_arc' i := contMDiffOn_strand (hf i)
  velocity_ne_zero' i t ht h := by
    have e := deriv_riseCurve_height (hf i) t
    rw [← mfderivWithin_strand (hf i) ht, h] at e
    exact zero_ne_one e
  injective_arc' i j s hs t ht h := by
    have e : riseCurve (f i) s = riseCurve (f j) t := by
      rw [← coe_strand hs, ← coe_strand ht, h]
    obtain rfl : s = t := congrArg (fun p => p.2.2) e
    have e' : f i (level s) = f j (level s) :=
      Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) e :) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e :)
    refine ⟨?_, rfl⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd e' (hne _)
    · exact absurd e'.symm (hne _)
    · rfl
  arc_ne_loop' i j s hs t := hL i s hs j t
  loop_mem_interior' := hLint
  arc_mem_boundary_iff' i t ht := by
    rw [mem_boundary_slab_iff, coe_strand ht]
    rfl
  transverse' i t ht h := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl <;> simp
    have e := height_eq_zero_of_mem_boundaryTangentSpace h
    rw [mfderivWithin_strand (hf i) ht'] at e
    exact one_ne_zero ((deriv_riseCurve_height (hf i) t).symm.trans e)
  range_ends' := by rw [h0, h1]
  range_oriented' _ := ⟨h0, h1⟩
  loopFraming h := absurd h Bool.false_ne_true
  arcFraming h := absurd h Bool.false_ne_true
  contMDiff_loopFraming' h := absurd h Bool.false_ne_true
  periodic_loopFraming' h := absurd h Bool.false_ne_true
  independent_loopFraming' h := absurd h Bool.false_ne_true
  contMDiffOn_arcFraming' h := absurd h Bool.false_ne_true
  independent_arcFraming' h := absurd h Bool.false_ne_true
  arcFraming_end' h := absurd h Bool.false_ne_true

end RelativeSkeinSlab
