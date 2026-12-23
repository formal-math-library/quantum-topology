/-
The radial stretch that makes the shrinking cylinder a round one.
-/
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CylinderLimit

/-!
# The radial stretch

`stretch a z = |z|^(a - 1) z` fixes the unit sphere and multiplies `log |z|` by `a`. For
`a = √(1 - t)` it pulls the shrinking cylinder at time `t` back to `(1 - t)` times the round one.

* `Riemannian.StandardCap.stretch`: the map, smooth in `a` and `z` together away from the origin.
* `Riemannian.StandardCap.stretch_stretch`, `injOn_stretch`: its inverse is `stretch a⁻¹`.
* `Riemannian.StandardCap.shrinking_stretch`: the pullback of the shrinking cylinder.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set

set_option maxSynthPendingDepth 3

namespace Riemannian.StandardCap

open Coord (Space)

variable {n : ℕ}

/-- The factor `|z|^(a - 1)` of the radial stretch. -/
noncomputable def stretchFactor (a : ℝ) (z : Space n) : ℝ :=
  Real.exp ((a - 1) / 2 * Real.log (‖z‖ ^ 2))

/-- The radial stretch `z ↦ |z|^(a - 1) z`. -/
noncomputable def stretch (a : ℝ) (z : Space n) : Space n := stretchFactor a z • z

/-- The stretch is smooth in `a` and `z` together away from the origin. -/
theorem contDiffOn_stretch :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => stretch p.1 p.2) (univ ×ˢ {0}ᶜ) := by
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => Real.log (‖p.2‖ ^ 2)) (univ ×ˢ {0}ᶜ) :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn.log fun p hp =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 hp.2)
  exact ((((contDiff_fst.sub contDiff_const).div_const 2).contDiffOn.mul h).exp).smul
    contDiff_snd.contDiffOn

/-- The stretch is smooth away from the origin. -/
theorem contDiffOn_stretch_slice (a : ℝ) : ContDiffOn ℝ ∞ (stretch (n := n) a) {0}ᶜ :=
  contDiffOn_stretch.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨mem_univ _, hz⟩

/-- The length of the stretch: `log |stretch a z| = a log |z|`. -/
theorem log_norm_sq_stretch (a : ℝ) {z : Space n} (hz : z ≠ 0) :
    Real.log (‖stretch a z‖ ^ 2) = a * Real.log (‖z‖ ^ 2) := by
  rw [stretch, stretchFactor, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    Real.log_mul (by positivity) (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)), ← Real.exp_nat_mul,
    Real.log_exp]
  push_cast
  ring

/-- The stretch keeps the origin away. -/
theorem stretch_ne_zero (a : ℝ) {z : Space n} (hz : z ≠ 0) : stretch a z ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' hz

/-- Two stretches compose to the stretch by the product. -/
theorem stretch_stretch (a b : ℝ) {z : Space n} (hz : z ≠ 0) :
    stretch a (stretch b z) = stretch (a * b) z := by
  rw [stretch, stretchFactor, log_norm_sq_stretch b hz, stretch, stretch, stretchFactor,
    stretchFactor, smul_smul, ← Real.exp_add]
  ring_nf

/-- The stretch by one is the identity. -/
theorem stretch_one (z : Space n) : stretch 1 z = z := by simp [stretch, stretchFactor]

/-- The stretch is injective away from the origin. -/
theorem injOn_stretch {a : ℝ} (ha : a ≠ 0) : InjOn (stretch (n := n) a) {0}ᶜ :=
    fun x hx y hy h => by
  have := congrArg (stretch a⁻¹) h
  rwa [stretch_stretch _ _ hx, stretch_stretch _ _ hy, inv_mul_cancel₀ ha, stretch_one,
    stretch_one] at this

/-- The differential of the stretch. -/
theorem fderiv_stretch (a : ℝ) {z : Space n} (hz : z ≠ 0) (v : Space n) :
    fderiv ℝ (stretch a) z v =
      stretchFactor a z • (v + ((a - 1) / ‖z‖ ^ 2 * ⟪z, v⟫) • z) := by
  have hl := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).const_mul ((a - 1) / 2)
  have h : HasFDerivAt (stretch a) _ z := hl.exp.smul (hasFDerivAt_id z)
  rw [h.fderiv]
  simp [stretchFactor, smul_smul, smul_add]
  ring_nf

/-- The shrinking cylinder on two vectors. -/
theorem shrinking_apply (t : ℝ) {w : Space 3} (hw : w ≠ 0) (u v : Space 3) :
    shrinking t w u v =
      2 / ‖w‖ ^ 2 * ((1 - t) * ⟪u, v⟫ + t * (⟪w, u⟫ * ⟪w, v⟫ / ‖w‖ ^ 2)) := by
  have e : Coord.tensorMap 3 (Coord.ricJetVal Surgery.cylinder 0 w) u v =
      ricci Surgery.cylinder w u v := by
    rw [Coord.tensorMap_apply, Coord.ricci_eq_sum_ric Neck.isMetricOn_cylinder hw]
    rfl
  simp only [shrinking, add_apply, smul_apply, smul_eq_mul, e, Neck.ricci_cylinder hw,
    Surgery.cylinder_apply]
  ring

/-- **The stretch pulls the shrinking cylinder back to a multiple of the round one.** -/
theorem shrinking_stretch {t : ℝ} (ht : t ≤ 1) {z : Space 3} (hz : z ≠ 0) (u v : Space 3) :
    shrinking t (stretch √(1 - t) z) (fderiv ℝ (stretch √(1 - t)) z u)
        (fderiv ℝ (stretch √(1 - t)) z v) = (1 - t) * Surgery.cylinder z u v := by
  set a := √(1 - t) with ha
  have ha2 : a * a = 1 - t := Real.mul_self_sqrt (by linarith)
  rw [shrinking_apply t (stretch_ne_zero a hz), fderiv_stretch a hz, fderiv_stretch a hz,
    Surgery.cylinder_apply, stretch]
  set c := stretchFactor a z with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hS : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_comm z u]
  set s := ‖z‖ ^ 2
  set p := ⟪z, u⟫
  set q := ⟪z, v⟫
  field_simp
  linear_combination (q * p) * ha2

end Riemannian.StandardCap
