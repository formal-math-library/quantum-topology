/-
Lemmas only: the straightened model of a boundary becoming tangent to the vector field.
-/
import Canon.Lemmas.Skein.WindowGerm
import Canon.Lemmas.SkeinCount.Adapted.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The straightened tangency

The boundary of `tangencyCurve e g` is `a ↦ (a², a³ + g a, e a)`, a graph over the third axis, so
that space is straightened along it by a polynomial diffeomorphism
(`SkeinsOnBranes.straighten`), in whose coordinates the third axis direction has the normal part
`(3 a² + g, -2 e a)`.  This vector stays in a half-plane for `g > 0` and makes one turn of sign
`e` for `g < 0`; flattened near `a = 0` it stays in a half-plane for all small `g`
(`SkeinsOnBranes.exists_tangencyTurn`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Skein.AxisWindow (turnVec)

/-- The boundary of the tangency model, a curve in space. -/
def tangencyArc (e g a : ℝ) : Fin 3 → ℝ :=
  ![a ^ 2, a ^ 3 + g * a, e * a]

/-- The diffeomorphism of space which carries the first axis to the boundary of the tangency
model; `ρ = ±1` turns the two normal axes. -/
def straighten (e g ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![q 0 ^ 2 + ρ * q 2, q 0 ^ 3 + g * q 0 - ρ * e * q 1, e * q 0]

/-- The inverse of the straightening. -/
def straightenInv (e g ρ : ℝ) (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[e * x 2, -(e * ρ) * (x 1 - (e * x 2) ^ 3 - g * (e * x 2)), ρ * (x 0 - (e * x 2) ^ 2)]

variable {e g ρ : ℝ}

theorem straighten_axis (e g ρ a : ℝ) : straighten e g ρ !₂[a, 0, 0] = tangencyArc e g a := by
  funext k
  fin_cases k <;> simp [straighten, tangencyArc]

theorem contDiff_straighten (e g ρ : ℝ) : ContDiff ℝ ∞ (straighten e g ρ) := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_pi]
  intro k
  fin_cases k
  · exact ((hp 0).pow 2).add (contDiff_const.mul (hp 2))
  · exact (((hp 0).pow 3).add (contDiff_const.mul (hp 0))).sub (contDiff_const.mul (hp 1))
  · exact contDiff_const.mul (hp 0)

theorem contDiff_straightenInv (e g ρ : ℝ) : ContDiff ℝ ∞ (straightenInv e g ρ) := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x k := fun k =>
    (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => e * x 2 := contDiff_const.mul (hp 2)
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact h2
  · exact contDiff_const.mul (((hp 1).sub (h2.pow 3)).sub (contDiff_const.mul h2))
  · exact contDiff_const.mul ((hp 0).sub (h2.pow 2))

theorem straightenInv_straighten (he : e * e = 1) (hρ : ρ * ρ = 1) (g : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    straightenInv e g ρ (straighten e g ρ q) = q := by
  have h : e * (e * q 0) = q 0 := by rw [← mul_assoc, he, one_mul]
  ext k
  fin_cases k <;>
    simp only [straightenInv, straighten, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, h]
  · linear_combination (q 1 * ρ * ρ) * he + q 1 * hρ
  · linear_combination q 2 * hρ

theorem straighten_straightenInv (he : e * e = 1) (hρ : ρ * ρ = 1) (g : ℝ)
    (x : Fin 3 → ℝ) :
    straighten e g ρ (straightenInv e g ρ x) = x := by
  funext k
  fin_cases k <;>
    simp only [straightenInv, straighten, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  · linear_combination (x 0 - (e * x 2) ^ 2) * hρ
  · linear_combination ((x 1 - (e * x 2) ^ 3 - g * (e * x 2)) * e * e) * hρ +
      (x 1 - (e * x 2) ^ 3 - g * (e * x 2)) * he
  · linear_combination x 2 * he

/-- The straightening has the evident differential. -/
theorem hasFDerivAt_straighten (e g ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ), HasFDerivAt (straighten e g ρ) L q ∧
      ∀ v, L v = ![2 * q 0 * v 0 + ρ * v 2, (3 * q 0 ^ 2 + g) * v 0 - ρ * e * v 1, e * v 0] := by
  refine ⟨_, ((contDiff_straighten e g ρ).differentiable (by simp) q).hasFDerivAt, fun v => ?_⟩
  have hline : HasDerivAt (fun s : ℝ => straighten e g ρ (q + s • v))
      (fderiv ℝ (straighten e g ρ) q v) 0 :=
    ((contDiff_straighten e g ρ).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q) (by simp)
  have hp : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => (q + s • v) k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (q k)
  funext k
  have hk := (hasDerivAt_pi.1 hline) k
  fin_cases k
  · refine hk.unique ((((hp 0).pow 2).add ((hp 2).const_mul ρ)).congr_deriv ?_)
    simp
  · refine hk.unique (((((hp 0).pow 3).add ((hp 0).const_mul g)).sub
      ((hp 1).const_mul (ρ * e))).congr_deriv ?_)
    simp
    ring
  · exact hk.unique ((hp 0).const_mul e)

/-- At the parameter `a` of the axis `ρ ∂₃` comes from a vector with the normal part
`(3 a² + g, -2 e a)`, and `-ρ e ∂₂` from the first normal one. -/
theorem fderiv_straighten_axis (he : e * e = 1) (g a : ℝ) :
    fderiv ℝ (straighten e g ρ) !₂[a, 0, 0]
        !₂[ρ * e, 3 * a ^ 2 + g, -(2 * e * a)] = ![0, 0, ρ] ∧
      fderiv ℝ (straighten e g ρ) !₂[a, 0, 0] !₂[0, 1, 0] = ![0, -(ρ * e), 0] := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_straighten e g ρ !₂[a, 0, 0]
  rw [hL.fderiv, hLv, hLv]
  refine ⟨?_, ?_⟩
  · funext k
    fin_cases k <;> simp
    · ring
    · ring
    · linear_combination ρ * he
  · funext k
    fin_cases k <;> simp

/-- The straightening preserves the orientations. -/
theorem preservesAt_straighten (he : e * e = 1) (hρ : ρ * ρ = 1) (g : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
      (straighten e g ρ) q := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_straighten e g ρ q
  have hc : realFrame 3 =
      (Pi.basisFun ℝ (Fin 3)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm) := rfl
  rw [hc]
  refine (Manifold.Orientation.preservesAt_ofModel_iff_det_pos finrank_euclideanSpace_fin
    (Module.finrank_fin_fun ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (Basis.orientation_reindex _ _) (Pi.basisFun ℝ (Fin 3))).2 ?_
  rw [mfderiv_eq_fderiv, hL.fderiv]
  show 0 < (Pi.basisFun ℝ (Fin 3)).det
    fun i => L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, hLv]
  nlinarith [show ρ * ρ * (e * e) = 1 by rw [he, hρ, one_mul]]

/-! ### The normal parts -/

/-- The normal part of the vector field along the straightened tangency. -/
def tangencyNormal (e g a : ℝ) : ℝ × ℝ :=
  (3 * a ^ 2 + g, -(2 * e * a))

/-- The normal part flattened where `χ` is one. -/
def flattenedNormal (χ : ℝ → ℝ) (e g a : ℝ) : ℝ × ℝ :=
  ((1 - χ a) * (3 * a ^ 2 + g) + χ a, (1 - χ a) * -(2 * e * a))

/-- Flattened, the normal part lies in the open half-plane. -/
theorem flattenedNormal_fst_pos {χ : ℝ → ℝ} {δ : ℝ} (h01 : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ a, |a| ≤ δ → χ a = 1) (hδ : 0 ≤ δ) (hg : -(3 * δ ^ 2) < g) (a : ℝ) :
    0 < (flattenedNormal χ e g a).1 := by
  show 0 < (1 - χ a) * (3 * a ^ 2 + g) + χ a
  obtain ⟨h0, h1'⟩ := h01 a
  rcases h1'.eq_or_lt with h | h
  · rw [h]
    norm_num
  · have ha : δ < |a| := not_le.1 fun hle => h.ne (h1 a hle)
    have : δ ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ hδ ha.le 2
    have := mul_pos (sub_pos.2 h) (show 0 < 3 * a ^ 2 + g by linarith)
    linarith

private theorem polar_of_fst_pos {v : ℝ × ℝ} (h : 0 < v.1) :
    ∃ μ : ℝ, 0 < μ ∧ v = (μ * Real.cos (Real.arctan (v.2 / v.1)),
      μ * Real.sin (Real.arctan (v.2 / v.1))) := by
  have hs : 0 < √(1 + (v.2 / v.1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨v.1 * √(1 + (v.2 / v.1) ^ 2), mul_pos h hs, ?_⟩
  rw [Real.cos_arctan, Real.sin_arctan]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp

private theorem polar_cos_eq {v : ℝ × ℝ} {μ μ' t t' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ')
    (h : v = (μ * Real.cos t, μ * Real.sin t)) (h' : v = (μ' * Real.cos t', μ' * Real.sin t')) :
    Real.cos (t - t') = 1 := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj (h.symm.trans h')
  have c1 := Real.cos_sq_add_sin_sq t
  have c2 := Real.cos_sq_add_sin_sq t'
  have : μ ^ 2 = μ' ^ 2 := by
    linear_combination (μ * Real.cos t + μ' * Real.cos t') * e1 +
      (μ * Real.sin t + μ' * Real.sin t') * e2 - μ ^ 2 * c1 + μ' ^ 2 * c2
  have hμe : μ = μ' := (pow_left_inj₀ hμ.le hμ'.le two_ne_zero).1 this
  subst hμe
  rw [Real.cos_sub, mul_left_cancel₀ hμ.ne' e1, mul_left_cancel₀ hμ.ne' e2]
  linear_combination c2

/-- The normal part with negative parameter in polar coordinates: its angle is `e (π + A)`, with
`A` the sum of two arctangents which increases from `-π` to `π`. -/
private theorem polar_of_neg (he : e = 1 ∨ e = -1) (hg : g < 0) (hg' : -(1 / 3) < g) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ a, a < 0 → A a ∈ Ioo (-Real.pi) 0) ∧
      (∀ a, 0 < a → A a ∈ Ioo 0 Real.pi) ∧
      ∀ a, ∃ μ : ℝ, 0 < μ ∧ tangencyNormal e g a =
        (μ * Real.cos (e * (Real.pi + A a)), μ * Real.sin (e * (Real.pi + A a))) := by
  set d : ℝ := √(1 + 3 * g)
  have hd : d * d = 1 + 3 * g := Real.mul_self_sqrt (by linarith)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd1 : d < 1 := by nlinarith
  set p : ℝ := (1 + d) / 3 with hp
  set q : ℝ := (1 - d) / 3 with hq
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by rw [hq]; linarith
  have hsum : p + q = 2 / 3 := by rw [hp, hq]; ring
  have hprod : p * q = -g / 3 := by rw [hp, hq]; linear_combination (-1 / 9 : ℝ) * hd
  refine ⟨fun a => Real.arctan (a / p) + Real.arctan (a / q),
    (Real.contDiff_arctan.comp (contDiff_id.div_const p)).add
      (Real.contDiff_arctan.comp (contDiff_id.div_const q)),
    fun a ha => ⟨?_, ?_⟩, fun a ha => ⟨?_, ?_⟩, fun a => ?_⟩
  · linarith [Real.neg_pi_div_two_lt_arctan (a / p), Real.neg_pi_div_two_lt_arctan (a / q)]
  · exact add_neg (Real.arctan_lt_zero.2 (div_neg_of_neg_of_pos ha hp0))
      (Real.arctan_lt_zero.2 (div_neg_of_neg_of_pos ha hq0))
  · exact add_pos (Real.arctan_pos.2 (div_pos ha hp0)) (Real.arctan_pos.2 (div_pos ha hq0))
  · linarith [Real.arctan_lt_pi_div_two (a / p), Real.arctan_lt_pi_div_two (a / q)]
  set x := a / p
  set y := a / q
  set X := √(1 + x ^ 2)
  set Y := √(1 + y ^ 2)
  have hX : 0 < X := Real.sqrt_pos.2 (by positivity)
  have hY : 0 < Y := Real.sqrt_pos.2 (by positivity)
  refine ⟨-g * (X * Y), mul_pos (neg_pos.2 hg) (mul_pos hX hY), ?_⟩
  have hcos : X * Y * Real.cos (Real.arctan x + Real.arctan y) = 1 - x * y := by
    rw [Real.cos_add, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
    field_simp
    rfl
  have hsin : X * Y * Real.sin (Real.arctan x + Real.arctan y) = x + y := by
    rw [Real.sin_add, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
    field_simp
    rfl
  have hxy : g * (x * y) = -(3 * a ^ 2) := by
    simp only [x, y]
    field_simp
    linear_combination (3 * a ^ 2) * hprod
  have hxy' : g * (x + y) = -(2 * a) := by
    simp only [x, y]
    field_simp
    linear_combination (2 * a) * hprod + (g * a) * hsum
  simp only
  set t := Real.arctan x + Real.arctan y
  have hc : Real.cos (e * (Real.pi + t)) = -Real.cos t := by
    rcases he with rfl | rfl
    · rw [one_mul, add_comm, Real.cos_add_pi]
    · rw [neg_one_mul, Real.cos_neg, add_comm, Real.cos_add_pi]
  have hs : Real.sin (e * (Real.pi + t)) = -(e * Real.sin t) := by
    rcases he with rfl | rfl
    · rw [one_mul, one_mul, add_comm, Real.sin_add_pi]
    · rw [neg_one_mul, Real.sin_neg, add_comm, Real.sin_add_pi, neg_one_mul]
  rw [hc, hs]
  refine Prod.ext ?_ ?_
  · show 3 * a ^ 2 + g = _
    linear_combination -g * hcos + hxy
  · show -(2 * e * a) = _
    linear_combination -(g * e) * hsin - e * hxy'

private theorem abs_arctan_lt (x : ℝ) : |Real.arctan x| < Real.pi / 2 :=
  abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩

/-- **The turn at a tangency.**  For small `g ≠ 0` the normal part is the flattened one turned,
up to a positive factor, by an angle which vanishes far on the left and is `k` full turns far on
the right, `k` being zero for `g > 0` and `e` for `g < 0`. -/
theorem exists_tangencyTurn (he : e = 1 ∨ e = -1) {ι : ℤ} (hι : (ι : ℝ) = e) {χ : ℝ → ℝ}
    {δ δ' : ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ a, |a| ≤ δ → χ a = 1) (h0 : ∀ a, δ' ≤ |a| → χ a = 0) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hg0 : g ≠ 0) (hg : -(3 * δ ^ 2) < g) (hg' : -(1 / 3) < g) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ a, a ≤ -δ' → θ a = 0) ∧
      (∀ a, δ' ≤ a → θ a = (if g < 0 then ι else 0 : ℤ) * (2 * Real.pi)) ∧
      ∀ a, ∃ μ : ℝ, 0 < μ ∧ tangencyNormal e g a = μ • turnVec (θ a) (flattenedNormal χ e g a) := by
  have hm := flattenedNormal_fst_pos (e := e) h01 h1 hδ.le hg
  set φ : ℝ → ℝ := fun a =>
    Real.arctan ((flattenedNormal χ e g a).2 / (flattenedNormal χ e g a).1)
  have hφs : ContDiff ℝ ∞ φ := by
    have h : ContDiff ℝ ∞ fun a => 1 - χ a := contDiff_const.sub hχ
    refine Real.contDiff_arctan.comp (ContDiff.div ?_ ?_ fun a => (hm a).ne')
    · exact h.mul ((contDiff_const.mul contDiff_id).neg)
    · exact (h.mul ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const)).add hχ
  -- an angle of the normal part
  obtain ⟨ν, hνs, hν, hleft, hright⟩ : ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧
      (∀ a, ∃ μ : ℝ, 0 < μ ∧ tangencyNormal e g a = (μ * Real.cos (ν a), μ * Real.sin (ν a))) ∧
      (∀ a, a < 0 → |ν a| < Real.pi) ∧
      ∀ a, 0 < a → |ν a - (if g < 0 then ι else 0 : ℤ) * (2 * Real.pi)| < Real.pi := by
    rcases lt_or_gt_of_ne hg0 with hneg | hpos
    · obtain ⟨A, hA, hl, hr, hp⟩ := polar_of_neg he hneg hg'
      refine ⟨fun a => e * (Real.pi + A a), contDiff_const.mul (contDiff_const.add hA), hp,
        fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨a1, a2⟩ := hl a ha
        have : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
        rw [abs_mul, this, one_mul, abs_lt]
        constructor <;> linarith [Real.pi_pos]
      · obtain ⟨a1, a2⟩ := hr a ha
        rw [if_pos hneg, hι, show e * (Real.pi + A a) - e * (2 * Real.pi) =
          e * (A a - Real.pi) by ring]
        have : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
        rw [abs_mul, this, one_mul, abs_lt]
        constructor <;> linarith [Real.pi_pos]
    · have hn : ∀ a, 0 < (tangencyNormal e g a).1 := fun a => by
        show 0 < 3 * a ^ 2 + g
        positivity
      refine ⟨fun a => Real.arctan ((tangencyNormal e g a).2 / (tangencyNormal e g a).1),
        Real.contDiff_arctan.comp (ContDiff.div ((contDiff_const.mul contDiff_id).neg)
          ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const) fun a => (hn a).ne'),
        fun a => polar_of_fst_pos (hn a), fun a _ => ?_, fun a _ => ?_⟩
      · exact (abs_arctan_lt _).trans (half_lt_self Real.pi_pos)
      · simp only [if_neg (not_lt.2 hpos.le), Int.cast_zero, zero_mul, sub_zero]
        exact (abs_arctan_lt _).trans (half_lt_self Real.pi_pos)
  set k : ℤ := if g < 0 then ι else 0
  -- where nothing is flattened the two angles differ by full turns
  have hfar : ∀ a, δ' ≤ |a| → ∀ j : ℤ, |ν a - j * (2 * Real.pi)| < Real.pi →
      ν a - φ a = j * (2 * Real.pi) := by
    intro a ha j hj
    have e0 : flattenedNormal χ e g a = tangencyNormal e g a := by
      simp [flattenedNormal, tangencyNormal, h0 a ha]
    obtain ⟨μ, hμ, hμe⟩ := hν a
    obtain ⟨μ', hμ', hμe'⟩ := polar_of_fst_pos (hm a)
    have hcos := polar_cos_eq hμ hμ' hμe (e0.symm.trans hμe')
    have hφb : |φ a| < Real.pi / 2 := abs_arctan_lt _
    have e1 : Real.cos (ν a - φ a - j * (2 * Real.pi)) = 1 := by
      rw [Real.cos_sub_int_mul_two_pi]
      exact hcos
    have hD := abs_lt.1 hj
    have hφb' := abs_lt.1 hφb
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 e1
    linarith
  refine ⟨fun a => ν a - φ a, hνs.sub hφs, fun a ha => ?_, fun a ha => ?_, fun a => ?_⟩
  · have h := hfar a (le_trans (by linarith) (neg_le_abs a)) 0
      (by simpa using hleft a (by linarith))
    simpa using h
  · exact hfar a (ha.trans (le_abs_self a)) k (hright a (by linarith))
  · obtain ⟨μ, hμ, hμe⟩ := hν a
    obtain ⟨μ', hμ', hμe'⟩ := polar_of_fst_pos (hm a)
    refine ⟨μ / μ', div_pos hμ hμ', ?_⟩
    simp only
    rw [hμe]
    have c1 : Real.cos (ν a) = Real.cos (ν a - φ a) * Real.cos (φ a) -
        Real.sin (ν a - φ a) * Real.sin (φ a) := by rw [← Real.cos_add, sub_add_cancel]
    have c2 : Real.sin (ν a) = Real.sin (ν a - φ a) * Real.cos (φ a) +
        Real.cos (ν a - φ a) * Real.sin (φ a) := by rw [← Real.sin_add, sub_add_cancel]
    have hμe'' : flattenedNormal χ e g a = (μ' * Real.cos (φ a), μ' * Real.sin (φ a)) := hμe'
    generalize φ a = t at c1 c2 hμe'' ⊢
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hμe''
    simp only at e1 e2
    refine Prod.ext ?_ ?_ <;> simp only [turnVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [c1, e1, e2]
      field_simp
    · rw [c2, e1, e2]
      field_simp

end SkeinsOnBranes

end
