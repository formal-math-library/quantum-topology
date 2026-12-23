/-
An open handle off its axis in polar coordinates about a vertical half line of circles.
-/
import Canon.Lemmas.FurtherNotions.CompressionBody.Polar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Saddle coordinates

The open handle `ℂ × ℝ` off its axis is mapped diffeomorphically onto a part of the product of the
cylinder `Circle × ℝ` and the half line of the numbers `t` with `0 < ε t`, where `ε` is a sign: the
point `(r u, x)` goes to the point of angle `u` and signed distance `r x` from the middle circle at
the height `ε exp (x² - r²)`.  What is left out is the part of the middle circle times the half line
where `1 ≤ ε t`.  The height extends over the axis, with a saddle in the middle.

## Main definitions

* `Sutured.DiagramModel.saddleMap ε`, with its inverse `saddleInv ε` on `saddleSet ε`.

## Main results

* `Sutured.DiagramModel.isLocalDiffeomorphAt_saddleMap`, `injOn_saddleMap`, `saddleMap_saddleInv`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open PlanarDomain (dir)

noncomputable section

namespace Sutured.DiagramModel

/-- The handle off its axis in polar coordinates. -/
def saddleMap (ε : ℝ) (p : ℂ × ℝ) : (Circle × ℝ) × ℝ :=
  ((dir p.1, ‖p.1‖ * p.2), ε * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2))

/-- The distance from the axis of the handle. -/
def saddleRadius (ε : ℝ) (q : (Circle × ℝ) × ℝ) : ℝ :=
  √((√(Real.log (ε * q.2) ^ 2 + 4 * q.1.2 ^ 2) - Real.log (ε * q.2)) / 2)

/-- The inverse of the polar coordinates. -/
def saddleInv (ε : ℝ) (q : (Circle × ℝ) × ℝ) : ℂ × ℝ :=
  (saddleRadius ε q * q.1.1, q.1.2 / saddleRadius ε q)

/-- The points that come from the handle. -/
def saddleSet (ε : ℝ) : Set ((Circle × ℝ) × ℝ) :=
  {q | 0 < ε * q.2 ∧ (q.1.2 = 0 → ε * q.2 < 1)}

variable {ε : ℝ}

theorem isOpen_saddleSet : IsOpen (saddleSet ε) := by
  have h : saddleSet ε = {q : (Circle × ℝ) × ℝ | 0 < ε * q.2} ∩
      ({q : (Circle × ℝ) × ℝ | q.1.2 = 0} ∩ {q | 1 ≤ ε * q.2})ᶜ := by
    ext q
    simp [saddleSet]
  rw [h]
  have hc : Continuous fun q : (Circle × ℝ) × ℝ => ε * q.2 := by fun_prop
  exact (isOpen_lt continuous_const hc).inter
    ((isClosed_eq (continuous_snd.comp continuous_fst) continuous_const).inter
      (isClosed_le continuous_const hc)).isOpen_compl

/-- The numbers under the two roots are positive. -/
theorem saddleRadius_pos_aux {q : (Circle × ℝ) × ℝ} (hq : q ∈ saddleSet ε) :
    0 < Real.log (ε * q.2) ^ 2 + 4 * q.1.2 ^ 2 ∧
      0 < (√(Real.log (ε * q.2) ^ 2 + 4 * q.1.2 ^ 2) - Real.log (ε * q.2)) / 2 := by
  set r := Real.log (ε * q.2) with hr
  rcases eq_or_ne q.1.2 0 with h | h
  · have hr0 : r < 0 := Real.log_neg hq.1 (hq.2 h)
    refine ⟨by nlinarith [sq_nonneg q.1.2], ?_⟩
    have := Real.sqrt_nonneg (r ^ 2 + 4 * q.1.2 ^ 2)
    linarith
  · have h2 : 0 < q.1.2 ^ 2 := by positivity
    refine ⟨by nlinarith [sq_nonneg r], ?_⟩
    have : |r| < √(r ^ 2 + 4 * q.1.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [le_abs_self r]

theorem saddleRadius_pos {q : (Circle × ℝ) × ℝ} (hq : q ∈ saddleSet ε) : 0 < saddleRadius ε q :=
  Real.sqrt_pos.2 (saddleRadius_pos_aux hq).2

/-- The sign of the height of a point of the handle. -/
theorem mul_saddleMap_snd (hε : ε * ε = 1) (p : ℂ × ℝ) :
    ε * (saddleMap ε p).2 = Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2) := by
  rw [saddleMap, ← mul_assoc, hε, one_mul]

/-- The coordinates of a point of the handle determine its distance from the axis. -/
theorem saddleRadius_saddleMap (hε : ε * ε = 1) (p : ℂ × ℝ) :
    saddleRadius ε (saddleMap ε p) = ‖p.1‖ := by
  rw [saddleRadius, mul_saddleMap_snd hε, Real.log_exp,
    show (saddleMap ε p).1.2 = ‖p.1‖ * p.2 from rfl,
    show (p.2 ^ 2 - ‖p.1‖ ^ 2) ^ 2 + 4 * (‖p.1‖ * p.2) ^ 2 = (p.2 ^ 2 + ‖p.1‖ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity),
    show (p.2 ^ 2 + ‖p.1‖ ^ 2 - (p.2 ^ 2 - ‖p.1‖ ^ 2)) / 2 = ‖p.1‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

theorem mapsTo_saddleMap (hε : ε * ε = 1) : MapsTo (saddleMap ε) {p | p.1 ≠ 0} (saddleSet ε) := by
  intro p hp
  rw [saddleSet, mem_ofPred_eq, mul_saddleMap_snd hε]
  refine ⟨Real.exp_pos _, fun h => (Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero⟩
  have h0 : 0 < ‖p.1‖ := norm_pos_iff.2 hp
  have hx : p.2 = 0 := (mul_eq_zero.1 (show ‖p.1‖ * p.2 = 0 from h)).resolve_left h0.ne'
  rw [hx]
  nlinarith

/-- A point off the axis is recovered from its coordinates. -/
theorem saddleInv_saddleMap (hε : ε * ε = 1) {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    saddleInv ε (saddleMap ε p) = p := by
  refine Prod.ext ?_ ?_
  · change (saddleRadius ε (saddleMap ε p) : ℂ) * dir p.1 = p.1
    rw [saddleRadius_saddleMap hε, PlanarDomain.norm_mul_dir hp]
  · change ‖p.1‖ * p.2 / saddleRadius ε (saddleMap ε p) = p.2
    rw [saddleRadius_saddleMap hε, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hp)]

/-- All points of the set are coordinates. -/
theorem saddleMap_saddleInv (hε : ε * ε = 1) {q : (Circle × ℝ) × ℝ} (hq : q ∈ saddleSet ε) :
    (saddleInv ε q).1 ≠ 0 ∧ saddleMap ε (saddleInv ε q) = q := by
  obtain ⟨h1, h2⟩ := saddleRadius_pos_aux hq
  have hR := saddleRadius_pos hq
  have hR2 : saddleRadius ε q ^ 2 =
      (√(Real.log (ε * q.2) ^ 2 + 4 * q.1.2 ^ 2) - Real.log (ε * q.2)) / 2 := Real.sq_sqrt h2.le
  have hn : ‖(saddleInv ε q).1‖ = saddleRadius ε q := by
    rw [show (saddleInv ε q).1 = saddleRadius ε q * q.1.1 from rfl, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_of_nonneg hR.le]
  refine ⟨norm_ne_zero_iff.1 (hn ▸ hR.ne'), Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · exact PlanarDomain.dir_mul_coe hR _
  · change ‖(saddleInv ε q).1‖ * (q.1.2 / saddleRadius ε q) = q.1.2
    rw [hn, mul_div_cancel₀ _ hR.ne']
  · change ε * Real.exp ((q.1.2 / saddleRadius ε q) ^ 2 - ‖(saddleInv ε q).1‖ ^ 2) = q.2
    have hs := Real.sq_sqrt h1.le
    have key : (q.1.2 / saddleRadius ε q) ^ 2 - saddleRadius ε q ^ 2 = Real.log (ε * q.2) := by
      rw [div_pow, sub_eq_iff_eq_add, div_eq_iff (by positivity), hR2]
      nlinarith
    rw [hn, key, Real.exp_log hq.1, ← mul_assoc, hε, one_mul]

private theorem contMDiffAt_saddleMap {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (saddleMap ε) p := by
  have hn : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ℂ × ℝ => ‖p.1‖) p :=
    ((contDiffAt_norm ℝ hp).contMDiffAt (n := ∞)).comp p contMDiffAt_fst
  refine (((PlanarDomain.contMDiffAt_dir hp).comp p contMDiffAt_fst).prodMk ?_).prodMk ?_
  · exact (contDiff_mul.contMDiff _).comp p (hn.prodMk_space contMDiffAt_snd)
  · have h : ContDiff ℝ ∞ fun y : ℝ × ℝ => ε * Real.exp (y.2 ^ 2 - y.1 ^ 2) := by fun_prop
    exact (h.contMDiff _).comp p (hn.prodMk_space contMDiffAt_snd)

private theorem contMDiffAt_saddleInv {q : (Circle × ℝ) × ℝ} (hq : q ∈ saddleSet ε) :
    ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ (saddleInv ε) q := by
  obtain ⟨h1, h2⟩ := saddleRadius_pos_aux hq
  have hx : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × ℝ) × ℝ => q.1.2) q := contMDiffAt_snd.comp q contMDiffAt_fst
  have hu : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × ℝ) × ℝ => (q.1.1 : ℂ)) q :=
    (PlanarDomain.contMDiff_coe_circle _).comp q (contMDiffAt_fst.comp q contMDiffAt_fst)
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => Real.log (ε * y.2)) (q.1.2, q.2) :=
    ContDiffAt.log (contDiffAt_const.mul contDiffAt_snd) hq.1.ne'
  have hr : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ =>
      √((√(Real.log (ε * y.2) ^ 2 + 4 * y.1 ^ 2) - Real.log (ε * y.2)) / 2)) (q.1.2, q.2) :=
    (((((hl.pow 2).add (contDiffAt_const.mul (contDiffAt_fst.pow 2))).sqrt h1.ne').sub
      hl).div_const 2).sqrt h2.ne'
  have hR : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (saddleRadius ε) q :=
    ContMDiffAt.comp (g := fun y : ℝ × ℝ =>
      √((√(Real.log (ε * y.2) ^ 2 + 4 * y.1 ^ 2) - Real.log (ε * y.2)) / 2)) q hr.contMDiffAt
      (hx.prodMk_space contMDiffAt_snd)
  refine ContMDiffAt.prodMk ?_ ?_
  · exact ContMDiffAt.comp (g := fun y : ℝ × ℂ => (y.1 : ℂ) * y.2) q
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).contMDiff _)
      (hR.prodMk_space hu)
  · exact ContMDiffAt.comp (g := fun y : ℝ × ℝ => y.1 / y.2) q
      (contDiffAt_fst.div contDiffAt_snd (saddleRadius_pos hq).ne').contMDiffAt (hx.prodMk_space hR)

/-- The polar coordinates are a local diffeomorphism off the axis. -/
theorem isLocalDiffeomorphAt_saddleMap (hε : ε * ε = 1) {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (saddleMap ε) p :=
  FurtherNotions.isLocalDiffeomorphAt_of_invOn (g := saddleInv ε) (U := {p | p.1 ≠ 0})
    (V := saddleSet ε) (isOpen_ne_fun continuous_fst continuous_const) isOpen_saddleSet
    (fun _ h => (contMDiffAt_saddleMap h).contMDiffWithinAt)
    (fun _ h => (contMDiffAt_saddleInv h).contMDiffWithinAt) (mapsTo_saddleMap hε)
    (fun _ h => (saddleMap_saddleInv hε h).1)
    ⟨fun _ h => saddleInv_saddleMap hε h, fun _ h => (saddleMap_saddleInv hε h).2⟩ hp

/-- The polar coordinates are injective off the axis. -/
theorem injOn_saddleMap (hε : ε * ε = 1) : InjOn (saddleMap ε) {p | p.1 ≠ 0} :=
    fun p hp q hq h => by
  rw [← saddleInv_saddleMap hε hp, h, saddleInv_saddleMap hε hq]

end Sutured.DiagramModel

end
