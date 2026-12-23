/-
An annulus near the boundary of the solid torus.
-/
import Canon.Lemmas.Published5.SolidTorusLevels.Heights

/-!
# An annulus near the boundary of the solid torus

The points `(d, u)` of the solid torus with `|d| = exp (-re u)` form an annulus, which lies near the
boundary torus and ends at the circles `u = i` and `u = -i`.

## Main definitions and results

* `Published5.SolidTorusLevels.collarHeight`: a function with these zeros.
* `Published5.SolidTorusLevels.exists_chart_collar`: the annulus is transverse to the annulus where
  the real part of `d` vanishes.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.SolidTorusLevels

/-- The function `exp (-re u) - |d|`. -/
def collarHeight : C(SolidTorus, ℝ) :=
  ⟨fun p => Real.exp (-(p.2 : ℂ).re) - ‖(p.1 : ℂ)‖, by fun_prop⟩

theorem collarHeight_eq_zero_iff {p : SolidTorus} :
    collarHeight p = 0 ↔ ‖(p.1 : ℂ)‖ = Real.exp (-(p.2 : ℂ).re) := by
  show Real.exp (-(p.2 : ℂ).re) - ‖(p.1 : ℂ)‖ = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

theorem collarHeight_eq_zero_iff_of_polar {p : SolidTorus} {r a b : ℝ}
    (hp : (thick p : ℂ × Circle) = polar (r, a, b)) : collarHeight p = 0 ↔ r = Real.cos b := by
  have h1 : ‖(p.1 : ℂ)‖ = Real.exp (-r) := by rw [← norm_polar (r, a, b), ← hp]; rfl
  have h2 : (p.2 : ℂ).re = Real.cos b := by
    have h3 : p.2 = Circle.exp b := congrArg Prod.snd hp
    rw [h3, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [collarHeight_eq_zero_iff, h1, h2, Real.exp_eq_exp, neg_inj]

theorem diameterHeight_eq_zero_iff_of_polar {p : SolidTorus} {r a b : ℝ}
    (hp : (thick p : ℂ × Circle) = polar (r, a, b)) : diameterHeight p = 0 ↔ Real.cos a = 0 := by
  have h1 : (p.1 : ℂ) = Complex.exp ((-r : ℝ) + (a : ℝ) * Complex.I) := congrArg Prod.fst hp
  show (p.1 : ℂ).re = 0 ↔ _
  rw [h1, re_exp_eq_zero_iff]

/-- Near a zero of the cosine, its graph is that of the arcsine or its negative. -/
theorem eq_cos_add_iff {β r c : ℝ} (hcos : Real.cos β = 0) (hsin : Real.sin β = 1 ∨ Real.sin β = -1)
    (hr : |r| < 1) (hc : |c - Real.sin β * Real.arcsin r| < 1) :
    r = Real.cos (β + (c - Real.sin β * Real.arcsin r)) ↔ c = 0 := by
  have h1 := abs_lt.1 hr
  have h2 := abs_lt.1 hc
  have h3 := Real.pi_gt_three
  rw [Real.cos_add, hcos, zero_mul, zero_sub]
  rcases hsin with h | h
  · simp only [h, one_mul] at h2 ⊢
    constructor
    · intro h4
      have h5 := congrArg Real.arcsin h4
      rw [← Real.sin_neg, Real.arcsin_sin (by linarith) (by linarith)] at h5
      linarith
    · rintro rfl
      rw [zero_sub, Real.sin_neg, neg_neg, Real.sin_arcsin (by linarith) (by linarith)]
  · simp only [h, neg_one_mul, sub_neg_eq_add, neg_neg] at h2 ⊢
    constructor
    · intro h4
      have h5 := congrArg Real.arcsin h4
      rw [Real.arcsin_sin (by linarith) (by linarith)] at h5
      linarith
    · rintro rfl
      rw [zero_add, Real.sin_arcsin (by linarith) (by linarith)]

/-- Near a point of the annulus, it is a coordinate plane of a chart, in which the annulus
`re d = 0` is another one, if it contains the point. -/
theorem exists_chart_collar {p : SolidTorus} (hp : collarHeight p = 0) :
    ∃ Φ : OpenPartialHomeomorph SolidTorus (EuclideanHalfSpace 3), p ∈ Φ.source ∧
      (diameterHeight p = 0 → ∀ y ∈ Φ.source, diameterHeight y = 0 ↔ (Φ y).1 1 = 0) ∧
      ∀ y ∈ Φ.source, collarHeight y = 0 ↔ (Φ y).1 2 = 0 := by
  obtain ⟨β, hβ⟩ := Circle.exp_surjective p.2
  have hr : ‖(p.1 : ℂ)‖ = Real.exp (-Real.cos β) := by
    rw [collarHeight_eq_zero_iff.1 hp, ← hβ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, (thick p : ℂ × Circle) = polar (Real.cos β, ψ, β) := by
    refine ⟨(p.1 : ℂ).arg, Prod.ext ?_ hβ.symm⟩
    show (p.1 : ℂ) = Complex.exp ((-Real.cos β : ℝ) + ((p.1 : ℂ).arg : ℝ) * Complex.I)
    rw [Complex.exp_add, ← Complex.ofReal_exp, ← hr, Complex.norm_mul_exp_arg_mul_I]
  have hcos : 0 ≤ Real.cos β := by
    have h1 := mem_closedBall_zero_iff.1 p.1.2
    rw [hr, Real.exp_le_one_iff] at h1
    linarith
  rcases lt_or_eq_of_le hcos with h0 | h0
  · -- off the boundary, the first coordinate is the angle around the core
    let B : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
      { toFun := fun q => (q.2.2 + Real.cos (β + q.1 - 1), ψ + q.2.1, β + q.1 - 1)
        invFun := fun q => (q.2.2 - β + 1, q.2.1 - ψ, q.1 - Real.cos q.2.2)
        left_inv := fun q => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · show β + q.1 - 1 - β + 1 = q.1
            ring
          · show ψ + q.2.1 - ψ = q.2.1
            ring
          · show q.2.2 + Real.cos (β + q.1 - 1) - Real.cos (β + q.1 - 1) = q.2.2
            ring
        right_inv := fun q => by
          have h1 : β + (q.2.2 - β + 1) - 1 = q.2.2 := by ring
          refine Prod.ext ?_ (Prod.ext ?_ h1)
          · show q.1 - Real.cos q.2.2 + Real.cos (β + (q.2.2 - β + 1) - 1) = q.1
            rw [h1]
            ring
          · show ψ + (q.2.1 - ψ) = q.2.1
            ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let U : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1} ∩ {q | 0 < (B q).1} ∩ {q | |q.2.1| < 1}
    have hU : IsOpen U := ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt continuous_const (by fun_prop))).inter (isOpen_lt (by fun_prop) continuous_const)
    have hB : B (1, 0, 0) = (Real.cos β, ψ, β) := by
      show (0 + Real.cos (β + 1 - 1), ψ + 0, β + 1 - 1) = _
      rw [add_sub_cancel_right, zero_add, add_zero]
    obtain ⟨Φ, hΦ, h⟩ := exists_chart_polar B hU (fun q hq => iff_of_true hq.1.2.le hq.1.1.le)
      (q₀ := (1, 0, 0)) ⟨⟨show (0 : ℝ) < 1 from one_pos, show 0 < (B (1, 0, 0)).1 by rwa [hB]⟩,
        show |(0 : ℝ)| < 1 by simp⟩ (x := thick p) (by rw [hB, hψ])
    refine ⟨thick.toOpenPartialHomeomorph.trans Φ, ⟨mem_univ _, hΦ⟩, fun hP y hy => ?_,
      fun y hy => ?_⟩
    · obtain ⟨⟨t, a, h'⟩, hq, hy', hv⟩ := h _ hy.2
      rw [diameterHeight_eq_zero_iff_of_polar hy',
        cos_add_eq_zero_iff ((diameterHeight_eq_zero_iff_of_polar hψ).1 hP) hq.2]
      exact Iff.of_eq (congrArg (· = 0) (congrArg (fun v => v 1) hv).symm)
    · obtain ⟨⟨t, a, h'⟩, hq, hy', hv⟩ := h _ hy.2
      rw [collarHeight_eq_zero_iff_of_polar hy', add_eq_right]
      exact Iff.of_eq (congrArg (· = 0) (congrArg (fun v => v 2) hv).symm)
  · -- at the boundary, the first coordinate is the distance from it
    have hsin : Real.sin β = 1 ∨ Real.sin β = -1 := by
      have h1 := Real.sin_sq_add_cos_sq β
      rw [← h0] at h1
      exact mul_self_eq_one_iff.1 (by linarith)
    let B : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
      { toFun := fun q => (q.1, ψ + q.2.1, β + (q.2.2 - Real.sin β * Real.arcsin q.1))
        invFun := fun q => (q.1, q.2.1 - ψ, q.2.2 - β + Real.sin β * Real.arcsin q.1)
        left_inv := fun q => by simp
        right_inv := fun q => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let U : Set (ℝ × ℝ × ℝ) := {q | |q.2.1| < 1} ∩ {q | |q.1| < 1} ∩
      {q | |q.2.2 - Real.sin β * Real.arcsin q.1| < 1}
    have hU : IsOpen U := ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨Φ, hΦ, h⟩ := exists_chart_polar B hU (fun q hq => Iff.rfl) (q₀ := (0, 0, 0))
      ⟨⟨by simp, by simp⟩, by simp⟩ (x := thick p) (by
        rw [hψ, ← h0]
        simp [B])
    refine ⟨thick.toOpenPartialHomeomorph.trans Φ, ⟨mem_univ _, hΦ⟩, fun hP y hy => ?_,
      fun y hy => ?_⟩
    · obtain ⟨⟨r, a, c⟩, hq, hy', hv⟩ := h _ hy.2
      rw [diameterHeight_eq_zero_iff_of_polar hy',
        cos_add_eq_zero_iff ((diameterHeight_eq_zero_iff_of_polar hψ).1 hP) hq.1.1]
      exact Iff.of_eq (congrArg (· = 0) (congrArg (fun v => v 1) hv).symm)
    · obtain ⟨⟨r, a, c⟩, ⟨⟨-, hr1⟩, hc⟩, hy', hv⟩ := h _ hy.2
      rw [collarHeight_eq_zero_iff_of_polar hy', eq_cos_add_iff h0.symm hsin hr1 hc]
      exact Iff.of_eq (congrArg (· = 0) (congrArg (fun v => v 2) hv).symm)

/-- The annulus is a properly embedded surface. -/
theorem isProperSubmanifold_collarHeight : IsProperSubmanifold 3 2 {x | collarHeight x = 0} :=
  isProperSubmanifold_of_forall_chart (isClosed_eq collarHeight.continuous continuous_const)
    fun x hx => by
      obtain ⟨Φ, hΦ, -, h⟩ := exists_chart_collar hx
      exact Or.inr ⟨Φ, hΦ, h⟩

theorem collarHeight_exchangedTorus (u w : Circle) :
    collarHeight (exchangedTorus (u, w)) = Real.exp (-(u : ℂ).re) - 1 := by
  show Real.exp (-(u : ℂ).re) - ‖(w : ℂ)‖ = _
  rw [Circle.norm_coe]

theorem sign_exp_sub_one (x : ℝ) : SignType.sign (Real.exp x - 1) = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (sub_neg.2 (Real.exp_lt_one_iff.2 h))]
  · simp
  · rw [sign_pos h, sign_pos (sub_pos.2 (Real.one_lt_exp_iff.2 h))]

theorem collarHeight_exchangedTorus_iff (u w : Circle) :
    collarHeight (exchangedTorus (u, w)) = 0 ↔ (u : ℂ).re = 0 := by
  rw [← sign_eq_zero_iff, collarHeight_exchangedTorus, sign_exp_sub_one, sign_eq_zero_iff,
    neg_eq_zero]

theorem eventually_sign_collarHeight {u : Circle} (hu : (u : ℂ).re = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, SignType.sign (collarHeight (exchangedTorus (u * Circle.exp s, w))) =
      SignType.sign ((u : ℂ).im * s) := by
  have hU : {t : ℝ | |t| < π} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using Real.pi_pos)
  filter_upwards [hU] with t ht w
  rw [collarHeight_exchangedTorus, sign_exp_sub_one, Circle.coe_mul, Complex.mul_re, hu, zero_mul,
    zero_sub, neg_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, TorusKnotLevels.sign_mul_sin ht]

/-- At its zeros on the boundary torus the function changes its sign across a circle. -/
theorem crosses_collarHeight (p : Circle × Circle) (hp : collarHeight (exchangedTorus p) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, SignType.sign
      (collarHeight (exchangedTorus (p.1 * Circle.exp s, w))) = SignType.sign (c * s) := by
  have hre := (collarHeight_exchangedTorus_iff p.1 p.2).1 hp
  exact ⟨_, fun h => Circle.coe_ne_zero p.1 (Complex.ext hre h), eventually_sign_collarHeight hre⟩

/-- In the annulus the second coordinate has a nonnegative real part. -/
theorem re_nonneg_of_collarHeight {x : SolidTorus} (hx : collarHeight x = 0) :
    0 ≤ (x.2 : ℂ).re := by
  have h1 := mem_closedBall_zero_iff.1 x.1.2
  rwa [collarHeight_eq_zero_iff.1 hx, Real.exp_le_one_iff, neg_nonpos] at h1

theorem fst_ne_zero_of_collarHeight {x : SolidTorus} (hx : collarHeight x = 0) : (x.1 : ℂ) ≠ 0 := by
  rw [← norm_ne_zero_iff, collarHeight_eq_zero_iff.1 hx]
  exact Real.exp_ne_zero _

/-- Two points of the annulus are equal if the heights of `u` and the directions of `d` agree. -/
theorem eq_of_collarHeight {x y : SolidTorus} (hx : collarHeight x = 0) (hy : collarHeight y = 0)
    (h1 : (x.2 : ℂ).im = (y.2 : ℂ).im)
    (h2 : TorusKnotLevels.direction x.1 = TorusKnotLevels.direction y.1) : x = y := by
  have hsq : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    have h := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have h3 : (x.2 : ℂ).re = (y.2 : ℂ).re := by
    rw [← sq_eq_sq₀ (re_nonneg_of_collarHeight hx) (re_nonneg_of_collarHeight hy)]
    linarith [hsq x.2, hsq y.2, congrArg (· ^ 2) h1]
  refine Prod.ext (Subtype.ext ?_) (Circle.ext (Complex.ext h3 h1))
  rw [← TorusKnotLevels.norm_mul_direction x.1, ← TorusKnotLevels.norm_mul_direction y.1, h2,
    collarHeight_eq_zero_iff.1 hx, collarHeight_eq_zero_iff.1 hy, h3]

theorem re_eq_cos_arg (u : Circle) : (u : ℂ).re = Real.cos (u : ℂ).arg := by
  conv_lhs => rw [← Circle.exp_arg u, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The annulus is a compact connected planar surface. -/
theorem isPlanar_collarHeight : IsCompact {x | collarHeight x = 0} ∧
    IsConnected {x | collarHeight x = 0} ∧ ∃ f : {x | collarHeight x = 0} → ℂ, IsEmbedding f := by
  have hcompact : IsCompact {x | collarHeight x = 0} :=
    (isClosed_eq collarHeight.continuous continuous_const).isCompact
  have := isCompact_iff_compactSpace.1 hcompact
  have : ConnectedSpace (Icc (-(π / 2)) (π / 2)) := isConnected_iff_connectedSpace.1
    (isConnected_Icc (by linarith [Real.pi_pos]))
  have hcos : ∀ θ : Icc (-(π / 2)) (π / 2), 0 ≤ Real.cos θ :=
    fun θ => Real.cos_nonneg_of_mem_Icc θ.2
  have hnorm : ∀ p : Circle × Icc (-(π / 2)) (π / 2),
      ‖(Real.exp (-Real.cos p.2) : ℂ) * (p.1 : ℂ)‖ = Real.exp (-Real.cos p.2) := fun p =>
    TorusKnotLevels.norm_mul_circle (Real.exp_pos _).le _
  have hmem : ∀ p : Circle × Icc (-(π / 2)) (π / 2),
      (Real.exp (-Real.cos p.2) : ℂ) * (p.1 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff, hnorm, Real.exp_le_one_iff, neg_nonpos]
    exact hcos p.2
  have h : {x | collarHeight x = 0} = range fun p : Circle × Icc (-(π / 2)) (π / 2) =>
      ((⟨_, hmem p⟩, Circle.exp p.2) : SolidTorus) := by
    ext x
    constructor
    · intro hx
      have h1 := collarHeight_eq_zero_iff.1 hx
      refine ⟨(TorusKnotLevels.direction x.1, ⟨(x.2 : ℂ).arg, abs_le.1
        (Complex.abs_arg_le_pi_div_two_iff.2 (re_nonneg_of_collarHeight hx))⟩),
          Prod.ext (Subtype.ext ?_) (Circle.exp_arg x.2)⟩
      show (Real.exp (-Real.cos (x.2 : ℂ).arg) : ℂ) * (TorusKnotLevels.direction x.1 : ℂ) = x.1
      rw [← re_eq_cos_arg, ← h1, TorusKnotLevels.norm_mul_direction]
    · rintro ⟨p, rfl⟩
      refine collarHeight_eq_zero_iff.2 ((hnorm p).trans ?_)
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  refine ⟨hcompact, h ▸ isConnected_range (by fun_prop), ?_⟩
  refine exists_isEmbedding_of_polar (r := fun x => (x.1.2 : ℂ).im + 2)
    (z := fun x => TorusKnotLevels.direction x.1.1) (by fun_prop)
    (TorusKnotLevels.continuousOn_direction.comp_continuous (by fun_prop) fun x =>
      fst_ne_zero_of_collarHeight x.2) (fun x => ?_) fun x y h1 h2 =>
        Subtype.ext (eq_of_collarHeight x.2 y.2 (add_right_cancel h1) h2)
  have h1 := (Complex.abs_im_le_norm _).trans (Circle.norm_coe x.1.2).le
  linarith [(abs_le.1 h1).1]

end Published5.SolidTorusLevels
