import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.FingerFibre
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk

/-!
# Curves that are graphs over the height in a thin finger tube

A graph over the height of the disc coordinate goes, under the tube about the left oval, into the
plane of that oval. When the tube is thin and the graph is vertical wherever the oval turns, the
image is again a graph over the height. The numbers of such a tube are collected in
`IsFingerData` and such a graph, vertical at `c` far out, is an `IsFingerLine`.

## Main results

* `Canon.Clasper.eventually_deriv_fingerHeight_pos`
* `Canon.Clasper.IsFingerLine.contDiff_graph`, `Canon.Clasper.IsFingerLine.graph_lt`
-/
noncomputable section

open Complex Set Topology Filter Function
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Clasper

open UnknotTube (V)
open SlamDunk (shiftMap)

/-- The point `(x, y)` of the plane of the left oval. -/
def planePoint (x y : ℝ) : V := !₂[x, y, 0]

/-- The graph of a function of the height in the plane of the left oval, up to height `Y`. -/
def planeGraph (G : ℝ → ℝ) (Y : ℝ) : Set V := (fun y => planePoint (G y) y) '' Icc (-Y) Y

/-- A point of the circle over a direction of the plane. -/
theorem coe_exp_arg {u : ℂ} (hu : u ≠ 0) : ((Circle.exp u.arg : Circle) : ℂ) = ‖u‖⁻¹ • u := by
  rw [Complex.real_smul, Circle.coe_exp, Complex.ofReal_inv,
    eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)),
    Complex.norm_mul_exp_arg_mul_I]

/-- The radius and the direction of a point moving as a graph over the height. -/
theorem hasDerivAt_direction {G : ℝ → ℝ} {G' t : ℝ} (hG : HasDerivAt G G' t)
    (hu : (⟨G t, t⟩ : ℂ) ≠ 0) :
    HasDerivAt (fun s => ‖(⟨G s, s⟩ : ℂ)‖) ((G t * G' + t) / ‖(⟨G t, t⟩ : ℂ)‖) t ∧
      HasDerivAt (fun s => ‖(⟨G s, s⟩ : ℂ)‖⁻¹ • (⟨G s, s⟩ : ℂ))
        (((G t - t * G') / ‖(⟨G t, t⟩ : ℂ)‖ ^ 2) •
          (I * (‖(⟨G t, t⟩ : ℂ)‖⁻¹ • (⟨G t, t⟩ : ℂ)))) t := by
  have hnorm : ∀ s, ‖(⟨G s, s⟩ : ℂ)‖ = √(G s ^ 2 + s ^ 2) := fun s => by
    rw [Complex.norm_def, normSq_mk]; ring_nf
  have hpos := norm_pos_iff.2 hu
  have hd : HasDerivAt (fun s => ‖(⟨G s, s⟩ : ℂ)‖)
      ((G t * G' + t) / ‖(⟨G t, t⟩ : ℂ)‖) t := by
    simp only [hnorm] at hpos ⊢
    refine (((hG.pow 2).add (hasDerivAt_pow 2 t)).sqrt (Real.sqrt_pos.1 hpos).ne').congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    field_simp
    simp
    ring
  refine ⟨hd, ?_⟩
  have hu' : HasDerivAt (fun s => (⟨G s, s⟩ : ℂ)) (⟨G', 1⟩ : ℂ) t := by
    have h := equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (hG.prodMk (hasDerivAt_id t))
    refine (h.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
  refine ((hd.inv hpos.ne').smul hu').congr_deriv ?_
  have hr : ‖(⟨G t, t⟩ : ℂ)‖ ^ 2 = G t ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_mk]; ring
  simp only [Pi.inv_apply]
  generalize ‖(⟨G t, t⟩ : ℂ)‖ = r at hr hpos ⊢
  apply Complex.ext <;> simp [-Complex.ofReal_sub, -Complex.ofReal_mul, -Complex.ofReal_div] <;>
    field_simp
  · linear_combination G' * hr
  · linear_combination hr

variable {δ a ρ η : ℝ}

/-- The height of the point at distance `‖u‖` in the fibre over the direction of `u`. -/
def fingerHeight (δ a η : ℝ) (u : ℂ) : ℝ :=
  ovalHeight (‖u‖⁻¹ • u) + fingerRadius δ a η ‖u‖ * fingerBlend (‖u‖⁻¹ • u)

/-- Its distance along the axis. -/
def fingerAbscissa (δ a ρ η : ℝ) (u : ℂ) : ℝ :=
  -5 + (13 / 2 + fingerRadius δ a (fingerThin ρ η (‖u‖⁻¹ • u)) ‖u‖) * (‖u‖⁻¹ • u).re

theorem fingerThin_blend (hρ : ρ ∈ Ico (19 / 20 : ℝ) 1) (hη : η ∈ Ioc (0 : ℝ) 1) (r : ℝ) (z : ℂ) :
    fingerRadius δ a (fingerThin ρ η z) r * fingerBlend z =
      fingerRadius δ a η r * fingerBlend z := by
  rcases le_or_gt z.re ρ with h | h
  · rw [(fingerThin_props hρ.2 hη.1 hη.2 z).2.2 h]
  · have : fingerBlend z = 0 := by
      rw [fingerBlend, Real.smoothTransition.one_of_one_le (by linarith [hρ.1]), sub_self, zero_mul]
    simp [this]

theorem contDiffAt_fingerAbscissa (hρ : ρ ∈ Ico (19 / 20 : ℝ) 1) (hη : η ∈ Ioc (0 : ℝ) 1)
    (hδ : 0 < δ) (hδ' : δ < 13 / 7) {u : ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fingerAbscissa δ a ρ η) u := by
  have hr : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖) u := contDiffAt_norm ℝ hu
  have hz : ContDiffAt ℝ ∞ (fun v : ℂ => (‖v‖⁻¹ • v).re) u :=
    reCLM.contDiff.contDiffAt.comp u ((hr.inv (norm_ne_zero_iff.2 hu)).smul contDiffAt_id)
  have hκ : ContDiffAt ℝ ∞ (fun v : ℂ => fingerThin ρ η (‖v‖⁻¹ • v)) u :=
    contDiffAt_const.add (contDiffAt_const.mul
      (Real.smoothTransition.contDiff.contDiffAt.comp u ((hz.sub contDiffAt_const).div_const _)))
  have hp := fingerThin_props hρ.2 hη.1 hη.2 (‖u‖⁻¹ • u)
  set x := fingerThin ρ η (‖u‖⁻¹ • u) * a * ‖u‖
  have hlin : ContDiffAt ℝ ∞ (fun v : ℂ => fingerThin ρ η (‖v‖⁻¹ • v) * a * ‖v‖) u :=
    (hκ.mul contDiffAt_const).mul hr
  have hs : ContDiffAt ℝ ∞ (fun v : ℂ => fingerThin ρ η (‖v‖⁻¹ • v) *
      (δ * (fingerThin ρ η (‖v‖⁻¹ • v) * a * ‖v‖) /
        √(1 + (fingerThin ρ η (‖v‖⁻¹ • v) * a * ‖v‖) ^ 2))) u := by
    refine hκ.mul ((contDiffAt_const.mul hlin).div ((contDiffAt_const.add (hlin.pow 2)).sqrt ?_) ?_)
    · positivity
    · positivity
  refine contDiffAt_const.add ((contDiffAt_const.add ?_).mul hz)
  refine ((contDiffAt_const.mul hs).div (contDiffAt_const.sub (contDiffAt_const.mul hs)) ?_)
  have : fingerThin ρ η (‖u‖⁻¹ • u) * (δ * x / √(1 + x ^ 2)) < 13 / 7 := by
    rw [mul_div_assoc]
    calc _ ≤ 1 * (δ * 1) := le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (abs_lt.1 (abs_div_sqrt_le x).2).2.le hδ.le) hp.1.le)
          (mul_le_mul_of_nonneg_right hp.2.1 (by linarith))
      _ < 13 / 7 := by linarith
  linarith

/-- In thin fibres the height rises along a graph over the height, provided that the graph is
vertical wherever its direction is not close to the height's axis. -/
theorem eventually_deriv_fingerHeight_pos (hδ : 0 < δ) (ha : 0 < a) {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hne : ∀ t, (⟨G t, t⟩ : ℂ) ≠ 0) (M : ℝ)
    (hzone : ∀ t ∈ Icc (-M) M,
      |G t| < 11 / 13 * ‖(⟨G t, t⟩ : ℂ)‖ ∨ deriv G t = 0 ∧ G t ≠ 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-M) M, ∃ d > 0,
      HasDerivAt (fun s => fingerHeight δ a η ⟨G s, s⟩) d t := by
  have hcont : Continuous fun t => ‖(⟨G t, t⟩ : ℂ)‖ :=
    continuous_norm.comp (equivRealProdCLM.symm.continuous.comp
      (hG.continuous.prodMk continuous_id))
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hcont.continuousOn
  obtain ⟨Γ, hΓ⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    (hG.continuous_deriv (by simp)).continuousOn
  set K := 60 / 13 * δ * a with hK
  have hK0 : 0 < K := by positivity
  set E : ℝ := |Γ| + 1
  have hE : 0 < E := by positivity
  filter_upwards [eventually_fingerRadius_estimate hδ ha (ε := K / (4 * E)) (by positivity) L,
    self_mem_nhdsWithin] with η hest hη t ht
  set u : ℂ := ⟨G t, t⟩
  set r := ‖u‖
  have hr : 0 < r := norm_pos_iff.2 (hne t)
  have hr2 : r ^ 2 = G t ^ 2 + t ^ 2 := by
    simp only [r, u]
    rw [← Complex.normSq_eq_norm_sq, normSq_mk]; ring
  have hrL : r ∈ Icc (-L) L := by
    have := hL t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    constructor <;> linarith
  obtain ⟨d, hd, hd1, hd2⟩ := hest r hrL
  rw [← hK] at hd1 hd2
  obtain ⟨hnorm, hz⟩ := hasDerivAt_direction
    ((hG.differentiable (by simp) t).hasDerivAt) (hne t)
  set z : ℂ := r⁻¹ • u
  set G' := deriv G t
  set ν := (G t - t * G') / r ^ 2
  have hz1 : normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_cancel₀ hr.ne', one_pow]
  have hzre : z.re = G t / r := by
    rw [Complex.smul_re, smul_eq_mul, div_eq_inv_mul]
  have hzim : z.im = t / r := by
    rw [Complex.smul_im, smul_eq_mul, div_eq_inv_mul]
  have hH := hasDerivAt_ovalHeight hz hz1
  have hre : HasDerivAt (fun s => (‖(⟨G s, s⟩ : ℂ)‖⁻¹ • (⟨G s, s⟩ : ℂ)).re) (ν * -z.im) t :=
    (reCLM.hasFDerivAt.comp_hasDerivAt t hz).congr_deriv
      (show (ν • (I * z)).re = _ by rw [Complex.smul_re, smul_eq_mul, I_mul_re])
  have him : HasDerivAt (fun s => (‖(⟨G s, s⟩ : ℂ)‖⁻¹ • (⟨G s, s⟩ : ℂ)).im) (ν * z.re) t :=
    (imCLM.hasFDerivAt.comp_hasDerivAt t hz).congr_deriv
      (show (ν • (I * z)).im = _ by rw [Complex.smul_im, smul_eq_mul, I_mul_im])
  set q := 20 * z.re - 18
  set β := Real.smoothTransition q
  set β' := deriv Real.smoothTransition q
  have hst : HasDerivAt
      (fun s => Real.smoothTransition (20 * (‖(⟨G s, s⟩ : ℂ)‖⁻¹ • (⟨G s, s⟩ : ℂ)).re - 18))
      (β' * (20 * (ν * -z.im))) t :=
    HasDerivAt.comp t (h₂ := Real.smoothTransition)
      (h := fun s => 20 * (‖(⟨G s, s⟩ : ℂ)‖⁻¹ • (⟨G s, s⟩ : ℂ)).re - 18)
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) q).hasDerivAt
      ((hre.const_mul 20).sub_const 18)
  set φ := fingerRadius δ a η r
  set α := (G t * G' + t) * t / r ^ 2
  have hY : HasDerivAt (fun s => fingerHeight δ a η ⟨G s, s⟩)
      (ν * ovalSpeed z + ((1 - β) * (d * α + φ * (ν * z.re)) + φ * ν * β' * (20 * z.im ^ 2))) t :=
          by
    refine (hH.add ((hd.comp t hnorm).mul ((hst.const_sub 1).mul him))).congr_deriv ?_
    have e : (G t * G' + t) / r * z.im = α := by rw [hzim]; simp only [α]; field_simp
    show ν * ovalSpeed z + (d * ((G t * G' + t) / r) * ((1 - β) * z.im) +
      φ * (-(β' * (20 * (ν * -z.im))) * z.im + (1 - β) * (ν * z.re))) = _
    linear_combination (d * (1 - β)) * e
  refine ⟨_, ?_, hY⟩
  -- nearly linear radius
  have hsum : α + r * (ν * z.re) = 1 := by
    simp only [α, ν, hzre]
    field_simp
    linear_combination -hr2
  have hα : |α| ≤ E := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2), div_le_iff₀ (by positivity)]
    have h1 : |G t * t| ≤ r ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (G t + t), sq_nonneg (G t - t)]
    have h2 := (hΓ t ht).trans (le_abs_self Γ)
    rw [Real.norm_eq_abs] at h2
    calc |(G t * G' + t) * t| = |G' * (G t * t) + t ^ 2| := by ring_nf
      _ ≤ |G'| * |G t * t| + t ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      _ ≤ E * r ^ 2 := by
          nlinarith [mul_le_mul h2 h1 (abs_nonneg _) (abs_nonneg Γ), sq_nonneg (G t)]
  have hmain : 0 < d * α + φ * (ν * z.re) := by
    have he : d * α + φ * (ν * z.re) = η ^ 2 * K + ((d - η ^ 2 * K) * α +
        (φ - η ^ 2 * K * r) / r * (1 - α)) := by
      rw [show 1 - α = r * (ν * z.re) by linarith]
      field_simp
      linear_combination (η ^ 2 * K) * hsum
    have hb1 : |(d - η ^ 2 * K) * α| ≤ η ^ 2 * (K / (4 * E)) * E := by
      rw [abs_mul]; exact mul_le_mul hd1 hα (abs_nonneg _) (by positivity)
    have hb2 : |(φ - η ^ 2 * K * r) / r * (1 - α)| ≤ η ^ 2 * (K / (4 * E)) * (2 * E) := by
      rw [abs_mul, abs_div, abs_of_pos hr]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [div_le_iff₀ hr]
        exact hd2.trans_eq (by rw [abs_of_pos hr])
      · refine (abs_sub _ _).trans ?_
        rw [abs_one]
        linarith [abs_nonneg Γ]
    have e1 : η ^ 2 * (K / (4 * E)) * E = η ^ 2 * K / 4 := by field_simp
    have e2 : η ^ 2 * (K / (4 * E)) * (2 * E) = η ^ 2 * K / 2 := by field_simp; ring
    have : 0 < η ^ 2 * K := by have : (0 : ℝ) < η := hη; positivity
    rw [he]
    linarith [(abs_le.1 hb1).1, (abs_le.1 hb2).1]
  have hφ : 0 ≤ φ := by
    have h := (abs_le.1 hd2).1
    rw [abs_of_pos hr] at h
    have : K / (4 * E) ≤ K := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg Γ]
    nlinarith [mul_nonneg (sq_nonneg η) (mul_nonneg (sub_nonneg.2 this) hr.le)]
  obtain ⟨hD0, hDp, hDz⟩ := re_mul_ovalSpeed z
  have hβ : 0 ≤ 1 - β := sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hβ' : 0 ≤ β' := Real.smoothTransition.monotone.deriv_nonneg
  have hflat : z.re < 9 / 10 → β = 0 ∧ β' = 0 := fun h => by
    have hq : q < 0 := by simp only [q]; linarith
    refine ⟨Real.smoothTransition.zero_of_nonpos hq.le, ?_⟩
    have : Real.smoothTransition =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hq] with x hx using Real.smoothTransition.zero_of_nonpos hx.le
    simp only [β', this.deriv_eq, deriv_const]
  rcases hzone t ht with h | ⟨hG0, hGne⟩
  · have habs : |z.re| < 11 / 13 := by
      rw [hzre, abs_div, abs_of_pos hr, div_lt_iff₀ hr]; exact h
    obtain ⟨e1, e2⟩ := hflat (by linarith [le_abs_self z.re])
    rw [hDz habs, e1, e2]
    linarith
  · have hν : ν = z.re / r := by
      simp only [ν, G'] at *
      rw [hG0, hzre]
      field_simp
      ring
    have h1 : 0 ≤ ν * ovalSpeed z := by
      rw [hν, div_mul_eq_mul_div]; exact div_nonneg hD0 hr.le
    have h2 : 0 ≤ φ * ν * β' * (20 * z.im ^ 2) := by
      rcases lt_or_ge z.re (9 / 10) with h | h
      · rw [(hflat h).2]; simp
      · have : 0 ≤ ν := hν ▸ div_nonneg (by linarith) hr.le
        positivity
    rcases lt_or_ge z.re (19 / 20) with h | h
    · have : β < 1 := Real.smoothTransition.lt_one_of_lt_one (by simp only [q]; linarith)
      nlinarith [mul_pos (sub_pos.2 this) hmain]
    · have : 0 < ν * ovalSpeed z := by
        rw [hν, div_mul_eq_mul_div]
        exact div_pos (hDp (by rw [abs_of_pos (by linarith)]; linarith)) hr
      nlinarith [mul_nonneg hβ hmain.le]

/-- The slope of the radius in a thin fibre. -/
def fingerSlope (δ a η : ℝ) : ℝ := η ^ 2 * (60 / 13 * δ * a)

/-- The numbers of a thin finger tube which is good up to the distance `5 R`. -/
structure IsFingerData (δ a ρ η R : ℝ) : Prop where
  delta_pos : 0 < δ
  delta_lt : δ < 13 / 7
  a_pos : 0 < a
  rho : ρ ∈ Ico (19 / 20 : ℝ) 1
  eta : η ∈ Ioc (0 : ℝ) 1
  two_le : 2 ≤ R
  slope_small : fingerSlope δ a η * (5 * R) ≤ 1 / 4
  thin : ∀ r ∈ Icc (-(5 * R)) (5 * R),
    |fingerRadius δ a η r - fingerSlope δ a η * r| ≤ fingerSlope δ a η / 40 * |r|

/-- A graph over the height of the disc coordinate that is vertical at `c` far out and whose
image rises. -/
structure IsFingerLine (δ a η R c : ℝ) (H : ℝ → ℝ) : Prop where
  pos : 0 < c
  le : c ≤ 1 / 10
  smooth : ContDiff ℝ ∞ H
  ne_zero : ∀ t, (⟨H t, t⟩ : ℂ) ≠ 0
  far : ∀ t, R ≤ |t| → H t = c
  deriv_pos : ∀ t ∈ Icc (-(4 * R)) (4 * R), ∃ d > 0,
    HasDerivAt (fun s => fingerHeight δ a η ⟨H s, s⟩) d t

/-- The parameter of the point at a height. -/
def fingerTime (δ a η R : ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ :=
  invFunOn (fun s => fingerHeight δ a η ⟨H s, s⟩) (Ioo (-(4 * R)) (4 * R)) y

/-- The cut-off: one on the heights below `1 + 6/5 k R`, zero from `1 + 13/10 k R` on. -/
def fingerCutoff (k R y : ℝ) : ℝ :=
  1 - Real.smoothTransition
    ((y ^ 2 - (1 + k * (6 / 5 * R)) ^ 2) /
      ((1 + k * (13 / 10 * R)) ^ 2 - (1 + k * (6 / 5 * R)) ^ 2))

/-- The image of a line, continued by the vertical at `x₀`. -/
def fingerGraph (δ a ρ η R x₀ : ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ :=
  x₀ + fingerCutoff (fingerSlope δ a η) R y *
    (fingerAbscissa δ a ρ η ⟨H (fingerTime δ a η R H y), fingerTime δ a η R H y⟩ - x₀)

/-- The image of a point of the plane of the disc coordinate. -/
theorem fingerMap_polar (hρ : ρ ∈ Ico (19 / 20 : ℝ) 1) (hη : η ∈ Ioc (0 : ℝ) 1) {u : ℂ}
    (hu : u ≠ 0) :
    fingerMap (Circle.exp u.arg,
        (fingerRadius δ a (fingerThin ρ η (Circle.exp u.arg : ℂ)) ‖u‖ : ℂ)) =
      planePoint (fingerAbscissa δ a ρ η u) (fingerHeight δ a η u) := by
  ext i
  fin_cases i <;>
    simp [fingerMap, planePoint, fingerAbscissa, fingerHeight, coe_exp_arg hu,
      fingerThin_blend hρ hη, -Circle.coe_exp]

/-- A horizontal shift in polar coordinates. -/
theorem shiftMap_polar (g : ℂ → ℂ) (u : ℂ) :
    shiftMap g (Circle.exp u.arg, (‖u‖ : ℂ)) = (Circle.exp (g u).arg, (‖g u‖ : ℂ)) := by
  have hpolar : ∀ v : ℂ, exchangeCircles (Circle.exp v.arg, (‖v‖ : ℂ)) = ((1 : Circle), v) :=
    fun v => by
      simp [exchangeCircles, Complex.arg_ofReal_of_nonneg, Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I]
  rw [shiftMap, hpolar]
  simp [exchangeCircles]

theorem norm_mk_le (x y : ℝ) : |y| ≤ ‖(⟨x, y⟩ : ℂ)‖ ∧ ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| :=
  ⟨Complex.abs_im_le_norm ⟨x, y⟩, Complex.norm_le_abs_re_add_abs_im ⟨x, y⟩⟩

namespace IsFingerData

variable {R : ℝ} (hD : IsFingerData δ a ρ η R)

include hD

theorem slope_pos : 0 < fingerSlope δ a η := by
  have := hD.eta.1
  have := hD.delta_pos
  have := hD.a_pos
  unfold fingerSlope
  positivity

theorem cutoff_props :
    ContDiff ℝ ∞ (fingerCutoff (fingerSlope δ a η) R) ∧
      (∀ y, |y| ≤ 1 + fingerSlope δ a η * (6 / 5 * R) →
        fingerCutoff (fingerSlope δ a η) R y = 1) ∧
      (∀ y, 1 + fingerSlope δ a η * (13 / 10 * R) ≤ |y| →
        fingerCutoff (fingerSlope δ a η) R y = 0) ∧
      ∀ y, fingerCutoff (fingerSlope δ a η) R y ∈ Icc (0 : ℝ) 1 := by
  have hk := mul_pos hD.slope_pos (show (0 : ℝ) < R by linarith [hD.two_le])
  set k := fingerSlope δ a η
  have hgap : 0 < (1 + k * (13 / 10 * R)) ^ 2 - (1 + k * (6 / 5 * R)) ^ 2 := by nlinarith
  refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)), fun y hy => ?_, fun y hy => ?_,
    fun y => ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩⟩
  · rw [fingerCutoff, Real.smoothTransition.zero_of_nonpos, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs y, abs_nonneg y]) hgap.le
  · rw [fingerCutoff, Real.smoothTransition.one_of_one_le, sub_self]
    rw [one_le_div hgap]
    nlinarith [sq_abs y]

/-- The vertical line at `c` rises linearly above the flat part of the oval. -/
theorem fingerHeight_vertical {c t : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 10) (h1 : R ≤ |t|)
    (h2 : |t| ≤ 4 * R) :
    1 + fingerSlope δ a η * (9 / 10 * |t|) ≤ |fingerHeight δ a η ⟨c, t⟩| ∧
      |fingerHeight δ a η ⟨c, t⟩| ≤ 1 + fingerSlope δ a η * (11 / 10 * |t|) ∧
      0 ≤ t * fingerHeight δ a η ⟨c, t⟩ := by
  have hk := hD.slope_pos
  have hR := hD.two_le
  set k := fingerSlope δ a η
  set u : ℂ := ⟨c, t⟩ with hu
  set r := ‖u‖
  have hr : 0 < r := norm_pos_iff.2 fun h => hc.ne' (congrArg re h)
  obtain ⟨hrt, hrt'⟩ := norm_mk_le c t
  rw [← hu] at hrt hrt'
  rw [abs_of_pos hc] at hrt'
  have he := hD.thin r ⟨by linarith, by linarith⟩
  rw [abs_of_pos hr] at he
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have hre : (r⁻¹ • u).re = c / r := by rw [Complex.smul_re, smul_eq_mul, div_eq_inv_mul]
  have him : (r⁻¹ • u).im = t / r := by rw [Complex.smul_im, smul_eq_mul, div_eq_inv_mul]
  have hcs : |(r⁻¹ • u).re| ≤ 1 / 20 := by
    rw [hre, abs_of_pos (div_pos hc hr), div_le_iff₀ hr]
    linarith
  have hH : ovalHeight (r⁻¹ • u) ^ 2 = 1 := by
    rw [ovalHeight_sq (by rw [Complex.normSq_eq_norm_sq, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne', one_pow]), profile_eq_one (by linarith)]
  have hb : fingerBlend (r⁻¹ • u) = t / r := by
    rw [fingerBlend, Real.smoothTransition.zero_of_nonpos
      (by linarith [le_abs_self (r⁻¹ • u).re]), sub_zero, one_mul, him]
  have hsgn := (ovalHeight_sign (r⁻¹ • u)).1
  rw [him] at hsgn
  set φ := fingerRadius δ a η r
  have hy : fingerHeight δ a η u = ovalHeight (r⁻¹ • u) + φ / r * t := by
    show ovalHeight (r⁻¹ • u) + φ * fingerBlend (r⁻¹ • u) = _
    rw [hb]; ring
  have hφ1 : k * (39 / 40) ≤ φ / r := by rw [le_div_iff₀ hr]; linarith
  have hφ2 : φ / r ≤ k * (41 / 40) := by rw [div_le_iff₀ hr]; linarith
  have hφ0 : 0 ≤ φ / r := le_trans (by positivity) hφ1
  have p1 := mul_le_mul_of_nonneg_right hφ1 (abs_nonneg t)
  have p2 := mul_le_mul_of_nonneg_right hφ2 (abs_nonneg t)
  have p3 := mul_nonneg hk.le (abs_nonneg t)
  have p4 := mul_nonneg hφ0 (abs_nonneg t)
  have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
  rw [hy]
  rcases lt_or_gt_of_ne ht0 with ht | ht
  · have hh : ovalHeight (r⁻¹ • u) = -1 := (sq_eq_one_iff.1 hH).resolve_left fun h => by
      rw [h, mul_one] at hsgn
      linarith [div_neg_of_neg_of_pos ht hr]
    rw [abs_of_neg ht] at p1 p2 p3 p4 ⊢
    rw [hh, abs_of_neg (by linarith)]
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith
  · have hh : ovalHeight (r⁻¹ • u) = 1 := (sq_eq_one_iff.1 hH).resolve_right fun h => by
      rw [h] at hsgn
      linarith [div_pos ht hr]
    rw [abs_of_pos ht] at p1 p2 p3 p4 ⊢
    rw [hh, abs_of_pos (by linarith)]
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith

/-- The real discs of radius `R` stay below the height `1 + 11/10 k R`. -/
theorem abs_height_le (z : Circle) {s : ℝ} (hs : |s| ≤ R) :
    |ovalHeight z + fingerRadius δ a η s * fingerBlend z| ≤
      1 + fingerSlope δ a η * (11 / 10 * R) := by
  have hk := hD.slope_pos
  have hR := hD.two_le
  set k := fingerSlope δ a η
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have he := hD.thin s ⟨by linarith, by linarith⟩
  have hH : |ovalHeight (z : ℂ)| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by
    rw [← sq, ovalHeight_sq (Circle.normSq_coe z)]; exact profile_le_one _)
  have hb : |fingerBlend (z : ℂ)| ≤ 1 := by
    rw [fingerBlend, abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) ?_
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
      linarith [Real.smoothTransition.nonneg (20 * (z : ℂ).re - 18)]
    · exact (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z)
  have hφ : |fingerRadius δ a η s| ≤ k * (41 / 40 * R) := by
    have h1 : |k * s| ≤ k * R := by
      rw [abs_mul, abs_of_pos hk]; exact mul_le_mul_of_nonneg_left hs hk.le
    have h2 : k / 40 * |s| ≤ k / 40 * R := mul_le_mul_of_nonneg_left hs (by positivity)
    have h3 := abs_add_le (fingerRadius δ a η s - k * s) (k * s)
    rw [sub_add_cancel] at h3
    linarith
  have h4 := mul_le_mul hφ hb (abs_nonneg _) (by positivity)
  rw [← abs_mul, mul_one] at h4
  refine (abs_add_le _ _).trans ?_
  linarith [mul_pos hk (show (0 : ℝ) < R by linarith)]

/-- The vertical line at a small `c` goes to the right half of the oval's neighbourhood. -/
theorem fingerAbscissa_vertical {c t : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 10)
    (hc'' : c ≤ 1 / (80 * δ * a)) (ht : |t| ≤ 4 * R) :
    0 < (‖(⟨c, t⟩ : ℂ)‖⁻¹ • (⟨c, t⟩ : ℂ)).re ∧ -5 < fingerAbscissa δ a ρ η ⟨c, t⟩ ∧
      fingerAbscissa δ a ρ η ⟨c, t⟩ < 2 := by
  have hk := hD.slope_pos
  have hδ := hD.delta_pos
  have ha := hD.a_pos
  set u : ℂ := ⟨c, t⟩ with hu
  have hr : 0 < ‖u‖ := norm_pos_iff.2 fun h => hc.ne' (congrArg re h)
  obtain ⟨-, hrt'⟩ := norm_mk_le c t
  rw [← hu, abs_of_pos hc] at hrt'
  have hre : (‖u‖⁻¹ • u).re = c / ‖u‖ := by rw [Complex.smul_re, smul_eq_mul, div_eq_inv_mul]
  have hz1 : (‖u‖⁻¹ • u).re ≤ 1 := by
    rw [hre, div_le_one hr]; exact le_trans (le_abs_self _) (Complex.abs_re_le_norm u)
  have hz0 : 0 < (‖u‖⁻¹ • u).re := by rw [hre]; exact div_pos hc hr
  obtain ⟨hκ0, hκ1, hκη⟩ := fingerThin_props hD.rho.2 hD.eta.1 hD.eta.2 (‖u‖⁻¹ • u)
  obtain ⟨hmono, hzero⟩ := strictMono_fingerRadius hδ hD.delta_lt ha hκ0 hκ1
  have hφ0 := (hmono hr).le
  rw [hzero] at hφ0
  suffices hsmall : fingerRadius δ a (fingerThin ρ η (‖u‖⁻¹ • u)) ‖u‖ < 1 / 2 by
    refine ⟨hz0, ?_, ?_⟩ <;> simp only [fingerAbscissa] <;> nlinarith
  rcases le_or_gt (‖u‖⁻¹ • u).re ρ with h | h
  · rw [hκη h]
    have hR := hD.two_le
    have he := hD.thin ‖u‖ ⟨by linarith, by linarith⟩
    rw [abs_of_pos hr] at he
    have h1 := mul_le_mul_of_nonneg_left (show ‖u‖ ≤ 5 * R by linarith) hk.le
    linarith [(abs_le.1 he).2, hD.slope_small]
  · set κ := fingerThin ρ η (‖u‖⁻¹ • u)
    have hr2 : ‖u‖ ≤ 2 * c := by
      rw [hre, lt_div_iff₀ hr] at h
      nlinarith [hD.rho.1]
    set s := κ * (δ * (κ * a * ‖u‖) / √(1 + (κ * a * ‖u‖) ^ 2))
    have hs : s ≤ 1 / 40 := by
      calc s ≤ 1 * (δ * (1 * a * (2 * c))) := by
            refine mul_le_mul hκ1 ?_ (by positivity) zero_le_one
            refine (div_le_self (by positivity) (Real.one_le_sqrt.2 (by nlinarith))).trans ?_
            gcongr
        _ ≤ δ * a * (2 * (1 / (80 * δ * a))) := by
            rw [one_mul, one_mul, mul_assoc]
            gcongr
        _ = 1 / 40 := by field_simp; ring
    show fibreLine s < 1 / 2
    refine (fibreLine_lt (t := 1 / 30) (by norm_num) (by linarith)).trans ?_
    norm_num [fibreLine]

end IsFingerData

namespace IsFingerLine

variable {R c c' x₀ : ℝ} {H H' : ℝ → ℝ}

theorem strictMonoOn (hL : IsFingerLine δ a η R c H) :
    StrictMonoOn (fun s => fingerHeight δ a η ⟨H s, s⟩) (Icc (-(4 * R)) (4 * R)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hL.deriv_pos t ht).choose_spec.2.continuousAt.continuousWithinAt) fun t ht => by
      obtain ⟨d, hd, hd'⟩ := hL.deriv_pos t (interior_subset ht)
      rwa [hd'.deriv]

/-- The parameter undoes the height. -/
theorem fingerTime_height (hL : IsFingerLine δ a η R c H) {t : ℝ}
    (ht : t ∈ Ioo (-(4 * R)) (4 * R)) :
    fingerTime δ a η R H (fingerHeight δ a η ⟨H t, t⟩) = t :=
  (hL.strictMonoOn.injOn.mono Ioo_subset_Icc_self).leftInvOn_invFunOn ht

theorem contDiffAt_coord (hL : IsFingerLine δ a η R c H) (hD : IsFingerData δ a ρ η R) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun s => fingerHeight δ a η ⟨H s, s⟩) t ∧
      ContDiffAt ℝ ∞ (fun s => fingerAbscissa δ a ρ η ⟨H s, s⟩) t := by
  have hne := hL.ne_zero t
  have hu : ContDiffAt ℝ ∞ (fun s => (⟨H s, s⟩ : ℂ)) t :=
    (equivRealProdCLM.symm.contDiff.comp (hL.smooth.prodMk
        contDiff_id)).contDiffAt.congr_of_eventuallyEq
      (.of_forall fun s => Complex.ext (by simp) (by simp))
  refine ⟨?_, ContDiffAt.comp t (f := fun s => (⟨H s, s⟩ : ℂ))
    (contDiffAt_fingerAbscissa hD.rho hD.eta hD.delta_pos hD.delta_lt hne) hu⟩
  have hr : ContDiffAt ℝ ∞ (fun s => ‖(⟨H s, s⟩ : ℂ)‖) t :=
    ContDiffAt.comp t (f := fun s => (⟨H s, s⟩ : ℂ)) (contDiffAt_norm ℝ hne) hu
  have hz := (hr.inv (norm_ne_zero_iff.2 hne)).smul hu
  refine (contDiff_ovalHeight.contDiffAt.comp t hz).add
    (ContDiffAt.mul ?_ (contDiff_fingerBlend.contDiffAt.comp t hz))
  have hlin : ContDiffAt ℝ ∞ (fun s => η * a * ‖(⟨H s, s⟩ : ℂ)‖) t := contDiffAt_const.mul hr
  have hs : ContDiffAt ℝ ∞ (fun s => η * (δ * (η * a * ‖(⟨H s, s⟩ : ℂ)‖) /
      √(1 + (η * a * ‖(⟨H s, s⟩ : ℂ)‖) ^ 2))) t := by
    refine contDiffAt_const.mul ((contDiffAt_const.mul hlin).div
      ((contDiffAt_const.add (hlin.pow 2)).sqrt ?_) ?_) <;> positivity
  refine (contDiffAt_const.mul hs).div (contDiffAt_const.sub (contDiffAt_const.mul hs)) ?_
  have := (abs_div_sqrt_le (η * a * ‖(⟨H t, t⟩ : ℂ)‖)).2
  rw [mul_div_assoc]
  nlinarith [abs_lt.1 this, mul_pos hD.eta.1 hD.delta_pos, hD.delta_lt,
    mul_le_mul_of_nonneg_right hD.eta.2 hD.delta_pos.le]

/-- The parameter is defined and smooth up to the height `1 + 7/5 k R`. -/
theorem fingerTime_spec (hL : IsFingerLine δ a η R c H) (hD : IsFingerData δ a ρ η R) {y : ℝ}
    (hy : |y| ≤ 1 + fingerSlope δ a η * (7 / 5 * R)) :
    fingerTime δ a η R H y ∈ Ioo (-(4 * R)) (4 * R) ∧
      fingerHeight δ a η ⟨H (fingerTime δ a η R H y), fingerTime δ a η R H y⟩ = y ∧
      ContDiffAt ℝ ∞ (fun v => fingerAbscissa δ a ρ η
        ⟨H (fingerTime δ a η R H v), fingerTime δ a η R H v⟩) y := by
  have hR := hD.two_le
  have hk := mul_pos hD.slope_pos (show (0 : ℝ) < R by linarith)
  set f := fun s => fingerHeight δ a η ⟨H s, s⟩ with hf
  have hM : |4 * R| = 4 * R := abs_of_pos (by linarith)
  have hM' : |-(4 * R)| = 4 * R := by rw [abs_neg, hM]
  obtain ⟨h1, -, h3⟩ := hD.fingerHeight_vertical hL.pos hL.le (by rw [hM]; linarith) hM.le
  obtain ⟨h1', -, h3'⟩ := hD.fingerHeight_vertical hL.pos hL.le (by rw [hM']; linarith) hM'.le
  rw [hM] at h1
  rw [hM'] at h1'
  rw [abs_of_nonneg (by nlinarith)] at h1
  rw [abs_of_nonpos (by nlinarith)] at h1'
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have e1 : f (4 * R) = fingerHeight δ a η ⟨c, 4 * R⟩ := by
    simp only [hf]; rw [hL.far _ (by rw [hM]; linarith)]
  have e2 : f (-(4 * R)) = fingerHeight δ a η ⟨c, -(4 * R)⟩ := by
    simp only [hf]; rw [hL.far _ (by rw [hM']; linarith)]
  obtain ⟨t, ht, rfl⟩ : y ∈ f '' Ioo (-(4 * R)) (4 * R) := intermediate_value_Ioo (by linarith)
    (fun t _ => (hL.contDiffAt_coord hD t).1.continuousAt.continuousWithinAt)
    (mem_Ioo.2 ⟨show f (-(4 * R)) < y by rw [e2]; linarith,
      show y < f (4 * R) by rw [e1]; linarith⟩)
  refine ⟨by rwa [hL.fingerTime_height ht], by rw [hL.fingerTime_height ht], ?_⟩
  obtain ⟨d, hd0, hd⟩ := hL.deriv_pos t (Ioo_subset_Icc_self ht)
  have hinv : ContDiffAt ℝ ∞ (fingerTime δ a η R H) (f t) := by
    refine ((map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) isOpen_Ioo
      (fun s _ => (hL.contDiffAt_coord hD s).1.contMDiffAt.contMDiffWithinAt)
      (hL.strictMonoOn.injOn.mono Ioo_subset_Icc_self) ht ?_).2).contDiffAt
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    show Bijective (ContinuousLinearMap.toSpanSingleton ℝ d : ℝ →L[ℝ] ℝ)
    exact ⟨fun v w h => by simpa [hd0.ne'] using h, fun v => ⟨v / d, by simp [hd0.ne']⟩⟩
  exact ContDiffAt.comp _ (f := fingerTime δ a η R H)
    (g := fun s => fingerAbscissa δ a ρ η ⟨H s, s⟩) (hL.contDiffAt_coord hD _).2 hinv

/-- The continued image of a line is smooth. -/
theorem contDiff_graph (hL : IsFingerLine δ a η R c H) (hD : IsFingerData δ a ρ η R) :
    ContDiff ℝ ∞ (fingerGraph δ a ρ η R x₀ H) := by
  obtain ⟨hs, -, h0, -⟩ := hD.cutoff_props
  have hk := mul_pos hD.slope_pos (show (0 : ℝ) < R by linarith [hD.two_le])
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases le_or_gt |y| (1 + fingerSlope δ a η * (13 / 10 * R)) with hy | hy
  · exact contDiffAt_const.add (hs.contDiffAt.mul
      ((hL.fingerTime_spec hD (hy.trans (by linarith))).2.2.sub contDiffAt_const))
  · refine contDiffAt_const (c := x₀).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with v hv
    rw [fingerGraph, h0 v (le_of_lt hv), zero_mul, add_zero]

/-- Beyond the heights of the support two lines vertical at one `c` have the same parameter. -/
theorem fingerTime_eq (hL : IsFingerLine δ a η R c H) (hL' : IsFingerLine δ a η R c H')
    (hD : IsFingerData δ a ρ η R) {t : ℝ} (ht : t ∈ Ioo (-(4 * R)) (4 * R)) :
    (|fingerHeight δ a η ⟨H t, t⟩| ≤ 1 + fingerSlope δ a η * (11 / 10 * R) ↔
        |fingerHeight δ a η ⟨H' t, t⟩| ≤ 1 + fingerSlope δ a η * (11 / 10 * R)) ∧
      (1 + fingerSlope δ a η * (11 / 10 * R) < |fingerHeight δ a η ⟨H t, t⟩| → H' t = H t) := by
  have hR := hD.two_le
  rcases le_or_gt R |t| with h | h
  · rw [hL.far t h, hL'.far t h]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  have key : ∀ {K : ℝ → ℝ}, IsFingerLine δ a η R c K →
      |fingerHeight δ a η ⟨K t, t⟩| ≤ 1 + fingerSlope δ a η * (11 / 10 * R) := fun {K} hK => by
    have hRR : |R| = R := abs_of_pos (by linarith)
    obtain ⟨-, h2, -⟩ := hD.fingerHeight_vertical hK.pos hK.le hRR.ge (by rw [hRR]; linarith)
    obtain ⟨-, h2', -⟩ := hD.fingerHeight_vertical (t := -R) hK.pos hK.le
      (by rw [abs_neg, hRR]) (by rw [abs_neg, hRR]; linarith)
    rw [hRR] at h2
    rw [abs_neg, hRR] at h2'
    rw [← hK.far R hRR.ge] at h2
    rw [← hK.far (-R) (by rw [abs_neg, hRR])] at h2'
    obtain ⟨ht1, ht2⟩ := abs_lt.1 h
    rw [abs_le] at h2 h2' ⊢
    exact ⟨h2'.1.trans (hK.strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩
        (Ioo_subset_Icc_self ht) ht1.le),
      (hK.strictMonoOn.monotoneOn (Ioo_subset_Icc_self ht) ⟨by linarith, by linarith⟩
        ht2.le).trans h2.2⟩
  exact ⟨⟨fun _ => key hL', fun _ => key hL⟩, fun hlt => absurd (key hL) (not_le.2 hlt)⟩

/-- The continued images of two lines vertical at one `c` agree beyond the support. -/
theorem graph_eq (hL : IsFingerLine δ a η R c H) (hL' : IsFingerLine δ a η R c H')
    (hD : IsFingerData δ a ρ η R) {y : ℝ}
    (hy : 1 + fingerSlope δ a η * (11 / 10 * R) < |y|) :
    fingerGraph δ a ρ η R x₀ H' y = fingerGraph δ a ρ η R x₀ H y := by
  rcases le_or_gt |y| (1 + fingerSlope δ a η * (13 / 10 * R)) with h | h
  · have hk := mul_pos hD.slope_pos (show (0 : ℝ) < R by linarith [hD.two_le])
    obtain ⟨ht, e, -⟩ := hL.fingerTime_spec hD (h.trans (by linarith))
    have he := (hL.fingerTime_eq hL' hD ht).2 (by rwa [e])
    have : fingerTime δ a η R H' y = fingerTime δ a η R H y := by
      conv_lhs => rw [← e, ← he]
      exact hL'.fingerTime_height ht
    simp only [fingerGraph, this, he]
  · simp only [fingerGraph, hD.cutoff_props.2.2.1 y h.le, zero_mul]

/-- Below the cut-off the graph is the image of the line. -/
theorem graph_eq_point (hL : IsFingerLine δ a η R c H) (hD : IsFingerData δ a ρ η R) {y : ℝ}
    (hy : |y| ≤ 1 + fingerSlope δ a η * (6 / 5 * R)) :
    planePoint (fingerGraph δ a ρ η R x₀ H y) y =
      planePoint (fingerAbscissa δ a ρ η ⟨H (fingerTime δ a η R H y), fingerTime δ a η R H y⟩)
        (fingerHeight δ a η ⟨H (fingerTime δ a η R H y), fingerTime δ a η R H y⟩) := by
  have hk := mul_pos hD.slope_pos (show (0 : ℝ) < R by linarith [hD.two_le])
  obtain ⟨-, e, -⟩ := hL.fingerTime_spec hD (hy.trans (by linarith))
  rw [e, fingerGraph, hD.cutoff_props.2.1 y hy, one_mul, add_sub_cancel]

/-- The parameter of height zero. -/
theorem fingerTime_zero (hL : IsFingerLine δ a η R c H) (hD : IsFingerData δ a ρ η R) :
    fingerTime δ a η R H 0 = 0 := by
  have h := hL.fingerTime_height (t := 0) ⟨by linarith [hD.two_le], by linarith [hD.two_le]⟩
  rwa [show fingerHeight δ a η ⟨H 0, 0⟩ = 0 by simp [fingerHeight, ovalHeight, fingerBlend]] at h

/-- Disjoint lines have images in a fixed order, and so have their continuations by verticals in
the same order. -/
theorem graph_lt {x₀' : ℝ} (hL : IsFingerLine δ a η R c H) (hL' : IsFingerLine δ a η R c' H')
    (hD : IsFingerData δ a ρ η R) {Φ : Circle × ℂ → V} (hΦ : Injective Φ)
    (hreal : ∀ (z : Circle) (r : ℝ),
      Φ (z, (r : ℂ)) = fingerMap (z, (fingerRadius δ a (fingerThin ρ η z) r : ℂ)))
    (hne : ∀ t, H t ≠ H' t) (hx : x₀ < x₀')
    (h0 : fingerAbscissa δ a ρ η ⟨H 0, 0⟩ < fingerAbscissa δ a ρ η ⟨H' 0, 0⟩) (y : ℝ) :
    fingerGraph δ a ρ η R x₀ H y < fingerGraph δ a ρ η R x₀' H' y := by
  obtain ⟨-, -, hcut0, hcutI⟩ := hD.cutoff_props
  rcases le_or_gt |y| (1 + fingerSlope δ a η * (13 / 10 * R)) with hy | hy
  swap
  · simpa [fingerGraph, hcut0 y hy.le] using hx
  have hk := mul_pos hD.slope_pos (show (0 : ℝ) < R by linarith [hD.two_le])
  set A := fun v => fingerAbscissa δ a ρ η
    ⟨H (fingerTime δ a η R H v), fingerTime δ a η R H v⟩ with hA
  set A' := fun v => fingerAbscissa δ a ρ η
    ⟨H' (fingerTime δ a η R H' v), fingerTime δ a η R H' v⟩ with hA'
  suffices hlt : A y < A' y by
    obtain ⟨b0, b1⟩ := hcutI y
    simp only [fingerGraph]
    rcases eq_or_lt_of_le b0 with hb | hb
    · rw [← hb]; simpa using hx
    · simp only [hA, hA'] at hlt
      nlinarith
  by_contra hle
  push Not at hle
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hsub : ∀ v ∈ uIcc 0 y, |v| ≤ 1 + fingerSlope δ a η * (7 / 5 * R) := fun v hv =>
    (abs_le.2 (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hy1, hy2⟩ hv :)).trans (by linarith)
  have h0' : A 0 < A' 0 := by
    simpa only [hA, hA', hL.fingerTime_zero hD, hL'.fingerTime_zero hD] using h0
  obtain ⟨p, hp, e⟩ := intermediate_value_uIcc (f := fun v => A' v - A v)
    (fun v hv => ((hL'.fingerTime_spec hD (hsub v hv)).2.2.continuousAt.sub
      (hL.fingerTime_spec hD (hsub v hv)).2.2.continuousAt).continuousWithinAt)
    (show (0 : ℝ) ∈ uIcc (A' 0 - A 0) (A' y - A y) from
      ⟨min_le_of_right_le (by linarith), le_max_of_le_left (by linarith)⟩)
  obtain ⟨-, eh, -⟩ := hL.fingerTime_spec hD (hsub p hp)
  obtain ⟨-, eh', -⟩ := hL'.fingerTime_spec hD (hsub p hp)
  set u : ℂ := ⟨H (fingerTime δ a η R H p), fingerTime δ a η R H p⟩
  set u' : ℂ := ⟨H' (fingerTime δ a η R H' p), fingerTime δ a η R H' p⟩
  have hpt : Φ (Circle.exp u.arg, (‖u‖ : ℂ)) = Φ (Circle.exp u'.arg, (‖u'‖ : ℂ)) := by
    rw [hreal, hreal, fingerMap_polar hD.rho hD.eta (hL.ne_zero _),
      fingerMap_polar hD.rho hD.eta (hL'.ne_zero _), eh, eh']
    simp only [hA, hA'] at e
    rw [sub_eq_zero.1 e]
  have h' := hΦ hpt
  have hn : ‖u‖ = ‖u'‖ := Complex.ofReal_inj.1 (congrArg Prod.snd h' :)
  have hz : ((Circle.exp u.arg : Circle) : ℂ) = Circle.exp u'.arg :=
    congrArg (fun q : Circle × ℂ => (q.1 : ℂ)) h'
  rw [Circle.coe_exp, Circle.coe_exp] at hz
  have huu : u = u' := by
    rw [← Complex.norm_mul_exp_arg_mul_I u, ← Complex.norm_mul_exp_arg_mul_I u', hn, hz]
  have ht := congrArg im huu
  have hre := congrArg re huu
  simp only [u, u'] at ht hre
  rw [← ht] at hre
  exact hne _ hre

end IsFingerLine

end Canon.Clasper
