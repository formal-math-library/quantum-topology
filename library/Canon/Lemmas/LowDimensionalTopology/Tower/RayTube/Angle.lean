/-
The angle of a family of curves round the origin.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The angle of a family of curves round the origin

A family of closed curves in the plane that avoid the origin, depending periodically on a second
parameter, has a continuous angle.  When every short arc of each curve is seen positively from the
origin, and every half of one of them, the angle increases along each curve and gains one turn
round it; along the parameter it gains a whole number of turns.

## Main definitions

* `LowDimensionalTopology.Tower.planeCross`: the determinant of two points of the plane.

## Main results

* `LowDimensionalTopology.Tower.exists_angle_family`.
-/

open Set Filter
open scoped Topology Real ComplexConjugate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The determinant of two points of the plane. -/
def planeCross (a b : ℂ) : ℝ :=
  (conj a * b).im

/-- The determinant in polar coordinates. -/
theorem planeCross_polar (r s φ ψ : ℝ) :
    planeCross (r • (Circle.exp φ : ℂ)) (s • (Circle.exp ψ : ℂ)) = r * s * Real.sin (ψ - φ) := by
  simp only [planeCross, Circle.coe_exp, Complex.real_smul, Real.sin_sub, Complex.mul_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- A continuous function on the plane with values in the multiples of a turn is constant. -/
theorem exists_forall_eq_turns {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (h : ∀ p, ∃ n : ℤ, g p = n * (2 * π)) : ∃ n : ℤ, ∀ p, g p = n * (2 * π) := by
  choose n hn using h
  have hpi : (2 * π) ≠ 0 := by positivity
  have hc : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    refine (hg.div_const (2 * π)).congr fun p => ?_
    simp only [Function.comp_apply, hn p, mul_div_cancel_right₀ _ hpi]
  exact ⟨n 0, fun p => by
    rw [hn, PreconnectedSpace.constant inferInstance hc (x := p) (y := 0)]⟩

/-- **The angle of a family of curves round the origin.** -/
theorem exists_angle_family {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hf0 : ∀ p, f p ≠ 0)
    (hα : ∀ θ α, f (θ, α + 2 * π) = f (θ, α)) (hθ : ∀ θ α, f (θ + 2 * π, α) = f (θ, α))
    {δ : ℝ} (hδ : 0 < δ) (hloc : ∀ θ α, ∀ β ∈ Ioo 0 δ, 0 < planeCross (f (θ, α)) (f (θ, α + β)))
    {θ₀ : ℝ} (hhalf : ∀ α, ∀ β ∈ Ioo 0 π, 0 < planeCross (f (θ₀, α)) (f (θ₀, α + β))) :
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧ (∀ θ, StrictMono fun α => Q (θ, α)) ∧
      (∀ θ α, Q (θ, α + 2 * π) = Q (θ, α) + 2 * π) ∧
      (∃ k : ℤ, ∀ θ α, Q (θ + 2 * π, α) = Q (θ, α) + 2 * π * k) ∧
      ∀ p, f p = ‖f p‖ • (Circle.exp (Q p) : ℂ) := by
  have hdir : Continuous fun p => Circle.exp (f p).arg := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    refine (((hf.norm.inv₀ fun p => norm_ne_zero_iff.2 (hf0 p))).smul hf).congr fun p => ?_
    have h := Complex.norm_mul_exp_arg_mul_I (f p)
    show (‖f p‖⁻¹ : ℝ) • f p = (Circle.exp (f p).arg : ℂ)
    rw [Circle.coe_exp, Complex.real_smul]
    nth_rw 2 [← h]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf0 p))]
    simp
  obtain ⟨Q, ⟨-, hQ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hdir⟩ (0 : ℝ × ℝ) (f 0).arg rfl
  have hQe : ∀ p, f p = ‖f p‖ • (Circle.exp (Q p) : ℂ) := fun p => by
    have : Circle.exp (Q p) = Circle.exp (f p).arg := congrFun hQ p
    rw [this, Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hper : ∀ T : ℝ × ℝ, (∀ p, f (p + T) = f p) →
      ∃ n : ℤ, ∀ p, Q (p + T) - Q p = n * (2 * π) := fun T hT => by
    refine exists_forall_eq_turns (by fun_prop) fun p => ?_
    have h1 := hQe (p + T)
    rw [hT] at h1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Subtype.ext
      (smul_right_injective ℂ (norm_ne_zero_iff.2 (hf0 p)) (h1.symm.trans (hQe p))))
    exact ⟨n, by linarith⟩
  obtain ⟨N, hN⟩ := hper (0, 2 * π) fun p => by simpa [Prod.add_def] using hα p.1 p.2
  obtain ⟨k, hk⟩ := hper (2 * π, 0) fun p => by simpa [Prod.add_def] using hθ p.1 p.2
  have hN' : ∀ θ α, Q (θ, α + 2 * π) = Q (θ, α) + N * (2 * π) := fun θ α => by
    have := hN (θ, α)
    simp only [Prod.mk_add_mk, add_zero] at this
    linarith
  have hk' : ∀ θ α, Q (θ + 2 * π, α) = Q (θ, α) + 2 * π * k := fun θ α => by
    have := hk (θ, α)
    simp only [Prod.mk_add_mk, add_zero] at this
    linarith
  have hsin : ∀ θ α β, 0 < planeCross (f (θ, α)) (f (θ, α + β)) →
      0 < Real.sin (Q (θ, α + β) - Q (θ, α)) := fun θ α β h => by
    rw [hQe (θ, α), hQe (θ, α + β), planeCross_polar] at h
    exact (mul_pos_iff_of_pos_left (mul_pos (norm_pos_iff.2 (hf0 _)) (norm_pos_iff.2 (hf0 _)))).1 h
  -- an increment of positive sine stays between nothing and a half turn
  have hrange : ∀ θ α b, (∀ β ∈ Ioo 0 b, 0 < planeCross (f (θ, α)) (f (θ, α + β))) →
      ∀ β ∈ Ioo 0 b, Q (θ, α + β) - Q (θ, α) ∈ Ioo 0 π := by
    intro θ α b hb β hβ
    have hg : Continuous fun x => Q (θ, α + x) - Q (θ, α) := by fun_prop
    have hne : ∀ x ∈ Ioc 0 β, Real.sin (Q (θ, α + x) - Q (θ, α)) ≠ 0 := fun x hx =>
      (hsin θ α x (hb x ⟨hx.1, hx.2.trans_lt hβ.2⟩)).ne'
    have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), Q (θ, α + x) - Q (θ, α) ∈ Ioo (-π) π ∧ x ∈ Ioo 0 β := by
      refine Filter.Eventually.and ?_ (Filter.eventually_of_mem (Ioo_mem_nhdsGT hβ.1) fun _ h => h)
      exact nhdsWithin_le_nhds (hg.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos])))
    obtain ⟨x, hx, hx0, hxβ⟩ := hsmall.exists
    have hxp : Q (θ, α + x) - Q (θ, α) ∈ Ioo 0 π := by
      refine ⟨lt_of_not_ge fun hle => ?_, hx.2⟩
      exact (hsin θ α x (hb x ⟨hx0, hxβ.trans hβ.2⟩)).not_ge
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hx.1.le)
    have hsub : ∀ y ∈ (fun x => Q (θ, α + x) - Q (θ, α)) '' Icc x β, y ≠ 0 ∧ y ≠ π := by
      rintro _ ⟨z, hz, rfl⟩
      have := hne z ⟨hx0.trans_le hz.1, hz.2⟩
      constructor <;> intro h <;> simp [h] at this
    have hconn := (isPreconnected_Icc (a := x) (b := β)).image _ hg.continuousOn
    have hxm : Q (θ, α + x) - Q (θ, α) ∈ (fun x => Q (θ, α + x) - Q (θ, α)) '' Icc x β :=
      ⟨x, left_mem_Icc.2 hxβ.le, rfl⟩
    have hβm : Q (θ, α + β) - Q (θ, α) ∈ (fun x => Q (θ, α + x) - Q (θ, α)) '' Icc x β :=
      ⟨β, right_mem_Icc.2 hxβ.le, rfl⟩
    refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · exact (hsub 0 (hconn.Icc_subset hβm hxm ⟨hle, hxp.1.le⟩)).1 rfl
    · exact (hsub π (hconn.Icc_subset hxm hβm ⟨hxp.2.le, hle⟩)).2 rfl
  have hmono : ∀ θ, StrictMono fun α => Q (θ, α) := by
    intro θ a b hab
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg (sub_pos.2 hab).le hδ.le) hn
    set e := (b - a) / n
    have he : e ∈ Ioo 0 δ :=
      ⟨div_pos (sub_pos.2 hab) hn0, (div_lt_iff₀ hn0).2 ((div_lt_iff₀' hδ).1 hn)⟩
    have hstep : ∀ i : ℕ, Q (θ, a + i * e) < Q (θ, a + (i + 1 : ℕ) * e) := fun i => by
      have := (hrange θ (a + i * e) δ (hloc θ _) e he).1
      push_cast
      rw [add_mul, one_mul, ← add_assoc]
      linarith
    have := strictMono_nat_of_lt_succ hstep (Nat.cast_pos.1 hn0)
    simpa [e, mul_div_cancel₀ _ hn0.ne'] using this
  refine ⟨Q, Q.continuous, hmono, fun θ α => ?_, ⟨k, hk'⟩, hQe⟩
  -- one turn: two half turns gain at most half a turn each
  have hle : ∀ α, Q (θ₀, α + π) ≤ Q (θ₀, α) + π := fun α => by
    have hg : Continuous fun x => Q (θ₀, α + x) := by fun_prop
    refine le_of_tendsto (hg.tendsto π |>.mono_left (nhdsWithin_le_nhds (s := Iio π))) ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with x hx
    linarith [(hrange θ₀ α π (hhalf α) x hx).2]
  have h1 : N = 1 := by
    have hlt : Q (θ₀, 0) < Q (θ₀, 0 + 2 * π) := hmono θ₀ (by linarith [Real.pi_pos])
    have h2 : Q (θ₀, 0 + 2 * π) ≤ Q (θ₀, 0) + 2 * π := by
      rw [show (0 : ℝ) + 2 * π = 0 + π + π by ring]
      linarith [hle 0, hle (0 + π)]
    rw [hN'] at hlt h2
    have hNp : (0 : ℝ) < N := by nlinarith [Real.pi_pos]
    have hN1 : (N : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
    have : 0 < N := by exact_mod_cast hNp
    have : N ≤ 1 := by exact_mod_cast hN1
    omega
  rw [hN', h1, Int.cast_one, one_mul]

end LowDimensionalTopology.Tower
