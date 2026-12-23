/-
The closed unit disc of the complex plane, with and without its centre: connectedness and the
Möbius transformations that move a given interior point to the centre.  Radial isotopies of a
normed space with support in a spherical shell.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UnitInterval
import Mathlib.Order.Hom.Set

open Complex Set
open scoped ComplexConjugate

namespace PuncturedDisc

/-- The punctured closed disc `{z : 0 < ‖z‖ ≤ r}` of the complex plane is preconnected. -/
theorem isPreconnected_punctured_closedBall (r : ℝ) :
    IsPreconnected {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ r} := by
  have h : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ r} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioc 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h0, hr⟩
      refine ⟨(‖z‖, Complex.arg z), ⟨⟨h0, hr⟩, mem_univ _⟩, ?_⟩
      simp
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h0, hr⟩, -⟩, rfl⟩
      have : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg h0.le]
      show 0 < ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ ∧ ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ ≤ r
      rw [this]
      exact ⟨h0, hr⟩
  rw [h]
  apply IsPreconnected.image
  · exact (isPreconnected_Ioc.prod isPreconnected_univ)
  · exact Continuous.continuousOn (by fun_prop)

/-- The closed unit disc of the complex plane without its centre is not compact: the centre is a
limit of its points. -/
theorem not_compactSpace : ¬ CompactSpace ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) := by
  intro h
  have hc : IsCompact (Metric.closedBall (0 : ℂ) 1 \ {0}) := isCompact_iff_compactSpace.2 h
  have h0 : (0 : ℂ) ∈ closure (Metric.closedBall (0 : ℂ) 1 \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min ε 1 / 2 := by positivity
    refine ⟨((min ε 1 / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hm.le]
      linarith [min_le_right ε 1]
    · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact hm.ne'
    · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hm.le]
      linarith [min_le_left ε 1]
  rw [hc.isClosed.closure_eq] at h0
  exact h0.2 rfl

/-- The Möbius transformation `z ↦ (z + w) / (1 + conj w * z)`; for `‖w‖ < 1` it maps the closed
unit disc onto itself, the unit circle onto itself, and `0` to `w`. -/
noncomputable def moebius (w z : ℂ) : ℂ := (z + w) / (1 + conj w * z)

/-- The denominator of the Möbius transformation does not vanish on the closed unit disc. -/
theorem one_add_conj_mul_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + conj w * z ≠ 0 := by
  intro h
  have h1 : conj w * z = -1 := by linear_combination h
  have h2 : ‖conj w * z‖ = 1 := by rw [h1]; simp
  rw [norm_mul, RCLike.norm_conj] at h2
  have h3 : ‖w‖ * ‖z‖ < 1 := by
    calc ‖w‖ * ‖z‖ ≤ ‖w‖ * 1 := by gcongr
      _ < 1 := by linarith
  linarith

/-- The identity behind the Möbius transformation of the disc:
`|1 + conj w z|² - |z + w|² = (1 - |z|²)(1 - |w|²)`. -/
theorem normSq_sub_normSq (w z : ℂ) :
    Complex.normSq (1 + conj w * z) - Complex.normSq (z + w) =
      (1 - Complex.normSq z) * (1 - Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

/-- `1 - |moebius w z|² = (1 - |z|²)(1 - |w|²) / |1 + conj w z|²` on the closed unit disc. -/
theorem one_sub_normSq_moebius {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - Complex.normSq (moebius w z) =
      (1 - Complex.normSq z) * (1 - Complex.normSq w) / Complex.normSq (1 + conj w * z) := by
  have h := one_add_conj_mul_ne_zero hw hz
  have h' : Complex.normSq (1 + conj w * z) ≠ 0 := by simpa using h
  rw [moebius, Complex.normSq_div, ← normSq_sub_normSq, eq_div_iff h', sub_mul,
    div_mul_cancel₀ _ h', one_mul]

/-- The Möbius transformation maps the closed unit disc into itself. -/
theorem norm_moebius_le_one {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : ‖moebius w z‖ ≤ 1 := by
  have h := one_sub_normSq_moebius hw hz
  have h1 : 0 ≤ 1 - Complex.normSq (moebius w z) := by
    rw [h]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    apply mul_nonneg
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    · rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (moebius w z)]

/-- On the closed unit disc the Möbius transformation has norm one exactly on the unit circle. -/
theorem norm_moebius_eq_one_iff {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖moebius w z‖ = 1 ↔ ‖z‖ = 1 := by
  have h := one_sub_normSq_moebius hw hz
  have hd : 0 < Complex.normSq (1 + conj w * z) :=
    Complex.normSq_pos.2 (one_add_conj_mul_ne_zero hw hz)
  have hw' : 0 < 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq z] at h
  constructor
  · intro h1
    rw [h1] at h
    have h2 : (1 - ‖z‖ ^ 2) * (1 - Complex.normSq w) / Complex.normSq (1 + conj w * z) = 0 := by
      rw [← h]; ring
    rw [div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · nlinarith [norm_nonneg z]
      · linarith
    · linarith
  · intro h1
    rw [h1] at h
    have h2 : 1 - ‖moebius w z‖ ^ 2 = 0 := by rw [h]; simp
    nlinarith [norm_nonneg (moebius w z)]

/-- The Möbius transformation with parameter `-w` inverts the one with parameter `w` on the
closed unit disc. -/
theorem moebius_neg_moebius {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    moebius (-w) (moebius w z) = z := by
  have h := one_add_conj_mul_ne_zero hw hz
  have h1 : (1 : ℂ) - conj w * w ≠ 0 := by
    intro h0
    have h2 : conj w * w = 1 := by linear_combination -h0
    have h3 : ‖conj w * w‖ = 1 := by rw [h2]; simp
    rw [norm_mul, RCLike.norm_conj] at h3
    nlinarith [norm_nonneg w]
  have hu : moebius w z * (1 + conj w * z) = z + w := by
    unfold moebius
    rw [div_mul_cancel₀ _ h]
  have h2 : 1 + conj (-w) * moebius w z ≠ 0 := by
    intro h0
    apply h1
    have : (1 + conj (-w) * moebius w z) * (1 + conj w * z) = 1 - conj w * w := by
      rw [map_neg]
      linear_combination (-conj w) * hu
    rw [← this, h0, zero_mul]
  have h3 : moebius (-w) (moebius w z) = (moebius w z + -w) / (1 + conj (-w) * moebius w z) := rfl
  rw [h3, div_eq_iff h2, map_neg]
  linear_combination hu

/-- The Möbius transformation takes the value `w` only at `0`, on the closed unit disc. -/
theorem moebius_eq_iff {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : moebius w z = w ↔ z = 0 := by
  constructor
  · intro h
    have h1 := moebius_neg_moebius hw hz
    rw [h] at h1
    rw [← h1]
    simp [moebius]
  · rintro rfl
    simp [moebius]

/-- The Möbius transformation is continuous on the closed unit disc. -/
theorem continuousOn_moebius {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (moebius w) (Metric.closedBall 0 1) := by
  unfold moebius
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    exact one_add_conj_mul_ne_zero hw (by simpa using hz)

end PuncturedDisc

/-!
# Radial isotopies with compact support

For radii `0 < a < r ≤ r' < b` and a centre `c` of a real normed space `E` we construct a family
of homeomorphisms of `E`, continuous in the parameter and the point, which starts at the
identity, leaves every point outside the shell `a ≤ ‖z - c‖ ≤ b` fixed at all times, moves
points along the rays from `c`, and at time `1` maps the sphere of radius `r` about `c` onto the
sphere of radius `r'`.  In a proper space the closed ball of radius `b` is compact, so this is
an isotopy with compact support that pushes a round sphere, and all that lies outside it, away
from the centre.

The main result is `RadialIsotopy.exists_radial_isotopy`.
-/

open Set Filter Topology

namespace RadialIsotopy

/-! ### The radial profile -/

/-- The piecewise linear profile of the radial push: the identity outside `[a, b]`, linear on
`[a, r]` and on `[r, b]`, and mapping `r` to `m`. -/
noncomputable def profile (a r b m x : ℝ) : ℝ :=
  max x (min (a + (x - a) * ((m - a) / (r - a))) (b - (b - x) * ((b - m) / (b - r))))

variable {a r b m x : ℝ}

/-- The profile never decreases a radius. -/
theorem le_profile (a r b m x : ℝ) : x ≤ profile a r b m x := le_max_left _ _

/-- The profile is jointly continuous in the target `m` and the radius `x`. -/
theorem continuous_profile (a r b : ℝ) :
    Continuous fun p : ℝ × ℝ => profile a r b p.1 p.2 := by
  unfold profile
  fun_prop

/-- For `m = r` the profile is the identity. -/
theorem profile_self (har : a < r) (hrb : r < b) (x : ℝ) : profile a r b r x = x := by
  unfold profile
  have h1 : (r - a) / (r - a) = 1 := div_self (by linarith)
  have h2 : (b - r) / (b - r) = 1 := div_self (by linarith)
  rw [h1, h2]
  simp

/-- The profile fixes the radii below `a`. -/
theorem profile_of_le (har : a < r) (hrm : r ≤ m) (hx : x ≤ a) : profile a r b m x = x := by
  unfold profile
  apply max_eq_left
  apply (min_le_left _ _).trans
  have h1 : 1 ≤ (m - a) / (r - a) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  nlinarith

/-- The profile fixes the radii above `b`. -/
theorem profile_of_ge (hrm : r ≤ m) (hmb : m < b) (hx : b ≤ x) : profile a r b m x = x := by
  unfold profile
  apply max_eq_left
  apply (min_le_right _ _).trans
  have h1 : (b - m) / (b - r) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  nlinarith

/-- The profile maps `r` to `m`. -/
theorem profile_apply (har : a < r) (hrm : r ≤ m) (hmb : m < b) : profile a r b m r = m := by
  unfold profile
  have h1 : (r - a) * ((m - a) / (r - a)) = m - a := by
    have : r - a ≠ 0 := by linarith
    field_simp
  have h2 : (b - r) * ((b - m) / (b - r)) = b - m := by
    have : b - r ≠ 0 := by linarith
    field_simp
  rw [h1, h2]
  have h3 : a + (m - a) = m := by ring
  have h4 : b - (b - m) = m := by ring
  rw [h3, h4, min_self]
  exact max_eq_right hrm

/-- The profile is strictly increasing. -/
theorem strictMono_profile (har : a < r) (hrm : r ≤ m) (hmb : m < b) :
    StrictMono (profile a r b m) := by
  intro x y hxy
  unfold profile
  have h1 : 0 < (m - a) / (r - a) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (b - m) / (b - r) := div_pos (by linarith) (by linarith)
  apply max_lt_max hxy
  apply min_lt_min
  · nlinarith
  · nlinarith

/-- The profile is onto. -/
theorem surjective_profile (har : a < r) (hrm : r ≤ m) (b : ℝ) :
    Function.Surjective (profile a r b m) := by
  have hc : Continuous (profile a r b m) :=
    (continuous_profile a r b).comp (Continuous.prodMk_right m)
  refine hc.surjective ?_ ?_
  · exact tendsto_atTop_mono (le_profile a r b m) tendsto_id
  · refine Tendsto.congr' ?_ tendsto_id
    filter_upwards [eventually_le_atBot a] with x hx
    exact (profile_of_le har hrm hx).symm

/-- The profile as an increasing bijection of the line. -/
noncomputable def profileIso (har : a < r) (hrm : r ≤ m) (hmb : m < b) : ℝ ≃o ℝ :=
  (strictMono_profile har hrm hmb).orderIsoOfSurjective _ (surjective_profile har hrm b)

/-- The increasing bijection is the profile. -/
theorem profileIso_apply (har : a < r) (hrm : r ≤ m) (hmb : m < b) (x : ℝ) :
    profileIso har hrm hmb x = profile a r b m x := rfl

/-! ### Radial maps -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map of a normed space with profile `e`: a point of norm `ρ ≥ a` is moved along
its ray to the point of norm `e ρ`. -/
noncomputable def radial (e : ℝ → ℝ) (a : ℝ) (z : E) : E :=
  (1 + (e ‖z‖ - ‖z‖) / max ‖z‖ a) • z

/-- A radial map whose profile fixes the radii up to `a` fixes the ball of radius `a`. -/
theorem radial_of_le {e : ℝ → ℝ} (he : ∀ x ≤ a, e x = x) {z : E} (hz : ‖z‖ ≤ a) :
    radial e a z = z := by
  unfold radial
  rw [he _ hz, sub_self, zero_div, add_zero, one_smul]

/-- A radial map fixes every point whose norm is fixed by the profile. -/
theorem radial_of_eq {e : ℝ → ℝ} {z : E} (hz : e ‖z‖ = ‖z‖) : radial e a z = z := by
  unfold radial
  rw [hz, sub_self, zero_div, add_zero, one_smul]

/-- Outside the ball of radius `a` a radial map rescales by the ratio of the new radius to the
old one. -/
theorem radial_of_ge {e : ℝ → ℝ} (ha : 0 < a) {z : E} (hz : a ≤ ‖z‖) :
    radial e a z = (e ‖z‖ / ‖z‖) • z := by
  unfold radial
  have hz0 : ‖z‖ ≠ 0 := (ha.trans_le hz).ne'
  rw [max_eq_left hz]
  congr 1
  field_simp
  ring

/-- A radial map changes the norm by its profile. -/
theorem norm_radial {e : ℝ → ℝ} (ha : 0 < a) (he : ∀ x ≤ a, e x = x) (hmono : Monotone e)
    (z : E) : ‖radial e a z‖ = e ‖z‖ := by
  rcases le_total ‖z‖ a with hz | hz
  · rw [radial_of_le he hz, he _ hz]
  · rw [radial_of_ge ha hz, norm_smul]
    have hpos : 0 < ‖z‖ := ha.trans_le hz
    have hea : a ≤ e ‖z‖ := by
      have := hmono hz
      rwa [he a le_rfl] at this
    rw [Real.norm_of_nonneg (div_nonneg (ha.le.trans hea) hpos.le)]
    field_simp

/-- Radial maps with mutually inverse profiles are mutually inverse. -/
theorem radial_radial {e e' : ℝ → ℝ} (ha : 0 < a) (he : ∀ x ≤ a, e x = x)
    (he' : ∀ x ≤ a, e' x = x) (hmono : Monotone e) (hinv : ∀ x, e' (e x) = x) (z : E) :
    radial e' a (radial e a z) = z := by
  rcases le_total ‖z‖ a with hz | hz
  · rw [radial_of_le he hz, radial_of_le he' hz]
  · have hpos : 0 < ‖z‖ := ha.trans_le hz
    have hea : a ≤ e ‖z‖ := by
      have := hmono hz
      rwa [he a le_rfl] at this
    have hn : ‖radial e a z‖ = e ‖z‖ := norm_radial ha he hmono z
    rw [radial_of_ge ha (by rw [hn]; exact hea), hn, hinv, radial_of_ge ha hz, smul_smul]
    have h1 : ‖z‖ / e ‖z‖ * (e ‖z‖ / ‖z‖) = 1 := by
      have : e ‖z‖ ≠ 0 := (ha.trans_le hea).ne'
      field_simp
    rw [h1, one_smul]

/-- A radial map is continuous in its profile and its point together. -/
theorem continuous_radial {T : Type*} [TopologicalSpace T] {g : T × ℝ → ℝ} (hg : Continuous g)
    (ha : 0 < a) : Continuous fun p : T × E => radial (fun x => g (p.1, x)) a p.2 := by
  unfold radial
  have hmax : Continuous fun p : T × E => max ‖p.2‖ a := by fun_prop
  have hne : ∀ p : T × E, max ‖p.2‖ a ≠ 0 := fun p => (lt_max_of_lt_right ha).ne'
  have hnum : Continuous fun p : T × E => g (p.1, ‖p.2‖) - ‖p.2‖ := by fun_prop
  exact (continuous_const.add (hnum.div hmax hne)).smul continuous_snd

/-- The homeomorphism of a normed space which moves each point along its ray according to an
increasing bijection `e` of the line fixing the radii up to `a`. -/
noncomputable def radialHomeomorph (e : ℝ ≃o ℝ) (ha : 0 < a) (he : ∀ x ≤ a, e x = x) :
    E ≃ₜ E where
  toFun := radial e a
  invFun := radial e.symm a
  left_inv := radial_radial ha he (fun x hx => by
    have := he x hx
    rw [← this, e.symm_apply_apply, this]) e.monotone e.symm_apply_apply
  right_inv := radial_radial ha (fun x hx => by
    have := he x hx
    rw [← this, e.symm_apply_apply, this]) he e.symm.monotone e.apply_symm_apply
  continuous_toFun := by
    have h := continuous_radial (T := Unit) (E := E) (g := fun p => e p.2)
      (e.continuous.comp continuous_snd) ha
    exact h.comp (Continuous.prodMk_right ())
  continuous_invFun := by
    have h := continuous_radial (T := Unit) (E := E) (g := fun p => e.symm p.2)
      (e.symm.continuous.comp continuous_snd) ha
    exact h.comp (Continuous.prodMk_right ())

/-- The radial homeomorphism acts as the radial map of its profile. -/
theorem radialHomeomorph_apply (e : ℝ ≃o ℝ) (ha : 0 < a) (he : ∀ x ≤ a, e x = x) (z : E) :
    radialHomeomorph e ha he z = radial e a z := rfl

/-! ### The radial isotopy -/

/-- The stage at time `t` of the radial push about the origin: the sphere of radius `r` has
reached the radius `r + t (r' - r)`. -/
noncomputable def push (ha : 0 < a) (har : a < r) {r' : ℝ} (hrr' : r ≤ r') (hr'b : r' < b)
    (t : unitInterval) : E ≃ₜ E :=
  radialHomeomorph
    (profileIso (m := r + (t : ℝ) * (r' - r)) har
      (le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 hrr')))
      (lt_of_le_of_lt (by nlinarith [t.2.1, t.2.2]) hr'b))
    ha fun _ hx => profile_of_le har
      (le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 hrr'))) hx

/-- The stages of the radial push are radial maps. -/
theorem push_apply (ha : 0 < a) (har : a < r) {r' : ℝ} (hrr' : r ≤ r') (hr'b : r' < b)
    (t : unitInterval) (z : E) :
    push ha har hrr' hr'b t z = radial (profile a r b (r + (t : ℝ) * (r' - r))) a z := rfl

/-- The radial push changes the norm by the profile. -/
theorem norm_push (ha : 0 < a) (har : a < r) {r' : ℝ} (hrr' : r ≤ r') (hr'b : r' < b)
    (t : unitInterval) (z : E) :
    ‖push ha har hrr' hr'b t z‖ = profile a r b (r + (t : ℝ) * (r' - r)) ‖z‖ := by
  have hrm : r ≤ r + (t : ℝ) * (r' - r) :=
    le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 hrr'))
  have hmb : r + (t : ℝ) * (r' - r) < b := lt_of_le_of_lt (by nlinarith [t.2.1, t.2.2]) hr'b
  rw [push_apply]
  exact norm_radial ha (fun _ hx => profile_of_le har hrm hx)
    (strictMono_profile har hrm hmb).monotone z

/-- **Radial isotopy with support in a shell.**  For radii `0 < a < r ≤ r' < b` and a centre
`c` of a real normed space there is a family `h t`, `0 ≤ t ≤ 1`, of homeomorphisms of the space,
continuous in `(t, z)`, with `h 0` the identity, which fixes at all times the points at
distance at most `a` or at least `b` from `c`, never brings a point closer to `c`, moves at
time `1` every point at distance at least `r` to distance at least `r'`, and maps the sphere of
radius `r` about `c` onto the sphere of radius `r'`. -/
theorem exists_radial_isotopy (c : E) {a r r' b : ℝ} (ha : 0 < a) (har : a < r) (hrr' : r ≤ r')
    (hr'b : r' < b) :
    ∃ h : unitInterval → E ≃ₜ E, Continuous (fun p : unitInterval × E => h p.1 p.2) ∧
      h 0 = Homeomorph.refl E ∧
      (∀ t z, ‖z - c‖ ≤ a → h t z = z) ∧
      (∀ t z, b ≤ ‖z - c‖ → h t z = z) ∧
      (∀ t z, ‖z - c‖ ≤ ‖h t z - c‖) ∧
      (∀ z, r ≤ ‖z - c‖ → r' ≤ ‖h 1 z - c‖) ∧
      h 1 '' Metric.sphere c r = Metric.sphere c r' := by
  have hrm : ∀ t : unitInterval, r ≤ r + (t : ℝ) * (r' - r) := fun t =>
    le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 hrr'))
  have hmb : ∀ t : unitInterval, r + (t : ℝ) * (r' - r) < b := fun t =>
    lt_of_le_of_lt (by nlinarith [t.2.1, t.2.2]) hr'b
  have hm1 : r + ((1 : unitInterval) : ℝ) * (r' - r) = r' := by
    rw [Set.Icc.coe_one]
    ring
  have happ : ∀ (t : unitInterval) (z : E),
      ((Homeomorph.addRight (-c)).trans ((push ha har hrr' hr'b t).trans
        (Homeomorph.addRight c))) z = push ha har hrr' hr'b t (z - c) + c := fun t z => by
    simp [sub_eq_add_neg]
  have hnorm : ∀ (t : unitInterval) (z : E),
      ‖push ha har hrr' hr'b t (z - c) + c - c‖ =
        profile a r b (r + (t : ℝ) * (r' - r)) ‖z - c‖ := fun t z => by
    rw [add_sub_cancel_right, norm_push]
  refine ⟨fun t => (Homeomorph.addRight (-c)).trans ((push ha har hrr' hr'b t).trans
    (Homeomorph.addRight c)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hg : Continuous fun p : unitInterval × ℝ =>
        profile a r b (r + (p.1 : ℝ) * (r' - r)) p.2 :=
      (continuous_profile a r b).comp
        (by fun_prop : Continuous fun p : unitInterval × ℝ => (r + (p.1 : ℝ) * (r' - r), p.2))
    have h1 : Continuous fun p : unitInterval × E =>
        radial (fun x => profile a r b (r + (p.1 : ℝ) * (r' - r)) x) a p.2 :=
      continuous_radial hg ha
    have h2 : Continuous fun p : unitInterval × E =>
        radial (fun x => profile a r b (r + (p.1 : ℝ) * (r' - r)) x) a (p.2 - c) + c :=
      (h1.comp (by fun_prop : Continuous fun p : unitInterval × E => (p.1, p.2 - c))).add
        continuous_const
    refine h2.congr fun p => ?_
    rw [happ]
    rfl
  · ext z
    rw [happ, push_apply]
    have h0 : r + ((0 : unitInterval) : ℝ) * (r' - r) = r := by
      rw [Set.Icc.coe_zero]
      ring
    rw [h0, radial_of_eq (profile_self har (hrr'.trans_lt hr'b) _)]
    simp
  · intro t z hz
    rw [happ, push_apply, radial_of_le (fun _ hx => profile_of_le har (hrm t) hx) hz]
    simp
  · intro t z hz
    rw [happ, push_apply, radial_of_eq (profile_of_ge (hrm t) (hmb t) hz)]
    simp
  · intro t z
    rw [happ, hnorm]
    exact le_profile _ _ _ _ _
  · intro z hz
    rw [happ, hnorm, hm1]
    have := (strictMono_profile har hrr' hr'b).monotone hz
    rwa [profile_apply har hrr' hr'b] at this
  · ext w
    simp only [mem_image, mem_sphere_iff_norm]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [happ, hnorm, hm1, hz, profile_apply har hrr' hr'b]
    · intro hw
      refine ⟨((Homeomorph.addRight (-c)).trans ((push ha har hrr' hr'b 1).trans
        (Homeomorph.addRight c))).symm w, ?_, Homeomorph.apply_symm_apply _ _⟩
      set z := ((Homeomorph.addRight (-c)).trans ((push ha har hrr' hr'b 1).trans
        (Homeomorph.addRight c))).symm w with hzdef
      have hzw : ((Homeomorph.addRight (-c)).trans ((push ha har hrr' hr'b 1).trans
          (Homeomorph.addRight c))) z = w := Homeomorph.apply_symm_apply _ _
      rw [happ] at hzw
      have h1 : profile a r b r' ‖z - c‖ = r' := by
        have h2 := hnorm 1 z
        rw [hzw, hm1] at h2
        rw [← h2]
        exact hw
      exact (strictMono_profile har hrr' hr'b).injective
        (h1.trans (profile_apply har hrr' hr'b).symm)

end RadialIsotopy
