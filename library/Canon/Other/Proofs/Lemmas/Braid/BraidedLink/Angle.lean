import Canon.Other.Proofs.Lemmas.Braid.BraidedLink
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# The angle of a braided link

The shadow of a component of a braided link is written as `radius * exp (2π * turns * I)` with
`turns` strictly increasing by a positive whole number, the winding number, over a period. The
inverse of `turns` cuts each component into as many sheets over the circle of angles as its
winding number.
-/

noncomputable section

open Complex MeasureTheory
open scoped Real

namespace Canon.Link

variable {L : Link} {i j : Fin L.numComponents}

/-- The shadow of a point as a complex number. -/
def planePoint (L : Link) (i : Fin L.numComponents) (t : ℝ) : ℂ :=
  (L.shadow i t).1 + (L.shadow i t).2 * I

lemma planePoint_inj {s t : ℝ} :
    L.planePoint i s = L.planePoint j t ↔ L.shadow i s = L.shadow j t := by
  simp [planePoint, Complex.ext_iff, Prod.ext_iff]

lemma hasDerivAt_planePoint (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (L.planePoint i)
      (((deriv (L.shadow i) t).1 : ℂ) + (deriv (L.shadow i) t).2 * I) t := by
  have h := ((L.contDiff_shadow i).differentiable one_ne_zero t).hasDerivAt
  have h₁ : HasDerivAt (fun u => (L.shadow i u).1) (deriv (L.shadow i) t).1 t := h.fst
  have h₂ : HasDerivAt (fun u => (L.shadow i u).2) (deriv (L.shadow i) t).2 t := h.snd
  exact h₁.ofReal_comp.add (h₂.ofReal_comp.mul_const I)

lemma continuous_planePoint (i : Fin L.numComponents) : Continuous (L.planePoint i) :=
  continuous_iff_continuousAt.2 fun t => (L.hasDerivAt_planePoint i t).continuousAt

lemma planePoint_periodic (i : Fin L.numComponents) : Function.Periodic (L.planePoint i) 1 :=
  fun t => by simp [planePoint, L.shadow_periodic i t]

/-- The velocity of the shadow divided by the shadow, in complex numbers. -/
def logVelocity (L : Link) (i : Fin L.numComponents) (t : ℝ) : ℂ :=
  (((deriv (L.shadow i) t).1 : ℂ) + (deriv (L.shadow i) t).2 * I) / L.planePoint i t

/-- A continuous logarithm of the shadow. -/
def logShadow (L : Link) (i : Fin L.numComponents) (t : ℝ) : ℂ :=
  Complex.log (L.planePoint i 0) + ∫ u in (0 : ℝ)..t, L.logVelocity i u

/-- The distance of a point of the shadow from the origin. -/
def radius (L : Link) (i : Fin L.numComponents) (t : ℝ) : ℝ := Real.exp (L.logShadow i t).re

/-- The angle of a point of the shadow, measured in turns. -/
def turns (L : Link) (i : Fin L.numComponents) (t : ℝ) : ℝ := (L.logShadow i t).im / (2 * π)

lemma radius_pos (i : Fin L.numComponents) (t : ℝ) : 0 < L.radius i t := Real.exp_pos _

namespace IsBraided

variable (hb : L.IsBraided)
include hb

lemma planePoint_ne_zero (i : Fin L.numComponents) (t : ℝ) : L.planePoint i t ≠ 0 := fun h =>
  hb.shadow_ne_zero i t <| by
    simp only [planePoint, Complex.ext_iff] at h
    exact Prod.ext (by simpa using h.1) (by simpa using h.2)

lemma logVelocity_im_pos (i : Fin L.numComponents) (t : ℝ) : 0 < (L.logVelocity i t).im := by
  have hn := Complex.normSq_pos.2 (hb.planePoint_ne_zero i t)
  have hc := hb i t
  simp only [planeCross] at hc
  simp only [logVelocity, planePoint, Complex.div_im] at hn ⊢
  rw [← sub_div]
  refine div_pos ?_ hn
  simpa [mul_comm] using hc

lemma continuous_logVelocity (i : Fin L.numComponents) : Continuous (L.logVelocity i) := by
  have hd := (L.contDiff_shadow i).continuous_deriv le_rfl
  exact (((Complex.continuous_ofReal.comp (continuous_fst.comp hd))).add
    ((Complex.continuous_ofReal.comp (continuous_snd.comp hd)).mul continuous_const)).div
    (L.continuous_planePoint i) (hb.planePoint_ne_zero i)

lemma hasDerivAt_logShadow (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (L.logShadow i) (L.logVelocity i t) t :=
  ((hb.continuous_logVelocity i).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

lemma exp_logShadow (i : Fin L.numComponents) (t : ℝ) :
    Complex.exp (L.logShadow i t) = L.planePoint i t := by
  set f := fun u => L.planePoint i u * Complex.exp (-L.logShadow i u)
  have hf : ∀ u, HasDerivAt f 0 u := fun u => by
    refine ((L.hasDerivAt_planePoint i u).mul (hb.hasDerivAt_logShadow i u).neg.cexp).congr_deriv ?_
    simp only [logVelocity]
    field_simp [hb.planePoint_ne_zero i u]
    ring
  have h := is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt) (fun u => (hf u).deriv) t 0
  simp only [f, logShadow, intervalIntegral.integral_same, add_zero, Complex.exp_neg,
    Complex.exp_log (hb.planePoint_ne_zero i 0)] at h
  rw [mul_inv_cancel₀ (hb.planePoint_ne_zero i 0)] at h
  exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 h).symm

lemma hasDerivAt_turns (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (L.turns i) ((L.logVelocity i t).im / (2 * π)) t :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hb.hasDerivAt_logShadow i t)).div_const _

lemma hasDerivAt_radius (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (L.radius i) (L.radius i t * (L.logVelocity i t).re) t :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hb.hasDerivAt_logShadow i t)).exp

lemma continuous_radius (i : Fin L.numComponents) : Continuous (L.radius i) :=
  continuous_iff_continuousAt.2 fun t => (hb.hasDerivAt_radius i t).continuousAt

lemma turns_strictMono (i : Fin L.numComponents) : StrictMono (L.turns i) :=
  strictMono_of_hasDerivAt_pos (hb.hasDerivAt_turns i) fun t =>
    div_pos (hb.logVelocity_im_pos i t) (by positivity)

/-- Two points have the same shadow when they are at the same distance from the origin and their
angles differ by whole turns. -/
lemma shadow_eq_iff (i j : Fin L.numComponents) (s t : ℝ) :
    L.shadow i s = L.shadow j t ↔
      L.radius i s = L.radius j t ∧ ∃ k : ℤ, L.turns i s = L.turns j t + k := by
  rw [← planePoint_inj, ← hb.exp_logShadow, ← hb.exp_logShadow, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨?_, k, ?_⟩
    · simp [radius, hk]
    · simp [turns, hk]
      field_simp
  · rintro ⟨h₁, k, h₂⟩
    refine ⟨k, Complex.ext ?_ ?_⟩
    · simpa [radius] using h₁
    · simp only [turns] at h₂
      field_simp at h₂
      simp [h₂]
      ring

/-- Twice the signed area spanned by two velocities at a common point of the shadow. -/
lemma planeCross_deriv {i j : Fin L.numComponents} {s t : ℝ}
    (h : L.shadow i s = L.shadow j t) :
    planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) =
      Complex.normSq (L.planePoint i s) * ((L.logVelocity i s).re * (L.logVelocity j t).im -
        (L.logVelocity i s).im * (L.logVelocity j t).re) := by
  have ha : L.logVelocity i s * L.planePoint i s =
      ((deriv (L.shadow i) s).1 : ℂ) + (deriv (L.shadow i) s).2 * I :=
    div_mul_cancel₀ _ (hb.planePoint_ne_zero i s)
  have hc : L.logVelocity j t * L.planePoint i s =
      ((deriv (L.shadow j) t).1 : ℂ) + (deriv (L.shadow j) t).2 * I := by
    rw [planePoint_inj.2 h]
    exact div_mul_cancel₀ _ (hb.planePoint_ne_zero j t)
  simp only [Complex.ext_iff] at ha hc
  simp at ha hc
  simp only [planeCross, Complex.normSq_apply]
  rw [← ha.1, ← ha.2, ← hc.1, ← hc.2]
  ring

/-- Over a period the angle grows by a positive whole number of turns. -/
lemma exists_winding (i : Fin L.numComponents) :
    ∃ m : ℕ, 0 < m ∧ ∀ t, L.logShadow i (t + 1) = L.logShadow i t + m * (2 * π * I) := by
  have hd : ∀ t, HasDerivAt (fun u => L.logShadow i (u + 1) - L.logShadow i u) 0 t := fun t => by
    have hp : L.logVelocity i (t + 1) = L.logVelocity i t := by
      have := L.deriv_shadow_add_int i t 1
      push_cast at this
      simp [logVelocity, this, L.planePoint_periodic i t]
    refine (((hb.hasDerivAt_logShadow i (t + 1)).comp_add_const t 1).sub
      (hb.hasDerivAt_logShadow i t)).congr_deriv ?_
    rw [hp, sub_self]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L.logShadow i (0 + 1)) = Complex.exp (L.logShadow i 0) by
      rw [hb.exp_logShadow, hb.exp_logShadow, L.planePoint_periodic i 0])
  have hall : ∀ t, L.logShadow i (t + 1) = L.logShadow i t + k * (2 * π * I) := fun t => by
    have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
    linear_combination this + hk
  have hpos : 0 < k := by
    have h₁ := hb.turns_strictMono i (show (0 : ℝ) < 0 + 1 by norm_num)
    rw [turns, turns, hall 0, div_lt_div_iff_of_pos_right (by positivity)] at h₁
    have : (0 : ℝ) < k * (2 * π) := by simpa using h₁
    exact_mod_cast (pos_iff_pos_of_mul_pos this).2 (by positivity)
  refine ⟨k.toNat, by omega, fun t => ?_⟩
  rw [hall t, ← Int.cast_natCast k.toNat, Int.toNat_of_nonneg hpos.le]

/-- The winding number of a component about the origin. -/
def winding (i : Fin L.numComponents) : ℕ := (hb.exists_winding i).choose

lemma winding_pos (i : Fin L.numComponents) : 0 < hb.winding i :=
  (hb.exists_winding i).choose_spec.1

lemma turns_add_one (i : Fin L.numComponents) (t : ℝ) :
    L.turns i (t + 1) = L.turns i t + hb.winding i := by
  have : L.logShadow i (t + 1) = L.logShadow i t + (hb.winding i : ℂ) * (2 * π * I) :=
    (hb.exists_winding i).choose_spec.2 t
  simp only [turns, this]
  simp
  field_simp

lemma radius_periodic (i : Fin L.numComponents) : Function.Periodic (L.radius i) 1 := fun t => by
  simp [radius, (hb.exists_winding i).choose_spec.2 t]

lemma radius_add_int (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    L.radius i (t + k) = L.radius i t := by
  simpa using (hb.radius_periodic i).int_mul k t

lemma turns_add_int (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    L.turns i (t + k) = L.turns i t + k * hb.winding i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hb.turns_add_one, ih]; ring
  | pred n ih =>
    push_cast at ih ⊢
    have := hb.turns_add_one i (t + (-(n : ℝ) - 1))
    rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, ih] at this
    linarith

lemma turns_surjective (i : Fin L.numComponents) : Function.Surjective (L.turns i) := by
  intro y
  set k := ⌊(y - L.turns i 0) / hb.winding i⌋
  have hm : (0 : ℝ) < hb.winding i := by exact_mod_cast hb.winding_pos i
  have h₀ := hb.turns_add_int i 0 k
  have h₁ := hb.turns_add_int i 0 (k + 1)
  have hy₀ := (le_div_iff₀ hm).1 (Int.floor_le ((y - L.turns i 0) / hb.winding i))
  have hy₁ := (div_lt_iff₀ hm).1 (Int.lt_floor_add_one ((y - L.turns i 0) / hb.winding i))
  push_cast at h₁
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show (k : ℝ) ≤ k + 1 by linarith)
    (continuous_iff_continuousAt.2 fun t => (hb.hasDerivAt_turns i t).continuousAt).continuousOn
    (show y ∈ Set.Icc (L.turns i k) (L.turns i (k + 1)) by
      rw [zero_add] at h₀ h₁
      exact ⟨by linarith, by linarith⟩)
  exact ⟨x, hx⟩

/-- The parameter at which a component reaches an angle. -/
def paramAt (i : Fin L.numComponents) (φ : ℝ) : ℝ :=
  ((hb.turns_strictMono i).orderIsoOfSurjective (L.turns i) (hb.turns_surjective i)).symm φ

lemma turns_paramAt (i : Fin L.numComponents) (φ : ℝ) : L.turns i (hb.paramAt i φ) = φ :=
  ((hb.turns_strictMono i).orderIsoOfSurjective (L.turns i)
    (hb.turns_surjective i)).apply_symm_apply φ

lemma paramAt_turns (i : Fin L.numComponents) (t : ℝ) : hb.paramAt i (L.turns i t) = t :=
  ((hb.turns_strictMono i).orderIsoOfSurjective (L.turns i)
    (hb.turns_surjective i)).symm_apply_apply t

lemma paramAt_add_winding (i : Fin L.numComponents) (φ : ℝ) :
    hb.paramAt i (φ + hb.winding i) = hb.paramAt i φ + 1 :=
  (hb.turns_strictMono i).injective <| by
    rw [hb.turns_paramAt, hb.turns_add_one, hb.turns_paramAt]

lemma continuous_paramAt (i : Fin L.numComponents) : Continuous (hb.paramAt i) :=
  (OrderIso.continuous _)

lemma hasDerivAt_paramAt (i : Fin L.numComponents) (φ : ℝ) :
    HasDerivAt (hb.paramAt i) (2 * π / (L.logVelocity i (hb.paramAt i φ)).im) φ := by
  have := (hb.hasDerivAt_turns i (hb.paramAt i φ)).of_local_left_inverse
    (hb.continuous_paramAt i).continuousAt
    (div_pos (hb.logVelocity_im_pos i _) (by positivity)).ne'
    (Filter.Eventually.of_forall (hb.turns_paramAt i))
  rwa [inv_div] at this

end IsBraided

end Canon.Link
