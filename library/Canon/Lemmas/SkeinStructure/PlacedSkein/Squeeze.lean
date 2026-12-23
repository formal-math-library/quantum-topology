/-
A squeeze of space into the standard cube that keeps the middle, and changes of speed.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Homfly.Writhe.SpeedChange
import Canon.Lemmas.Skein.Homotopy.EventChart

/-!
# Squeezes of the cube

The standard crossing is given in a cube.  A squeeze of space into this cube that keeps the middle
turns it into a crossing with long straight ends, which curves can be made to run along with
constant speed.

## Main definitions and results

* `SkeinStructure.PlacedSkein.exists_squeezeLine`: the squeeze of the line.
* `SkeinStructure.PlacedSkein.coordMap s`: the function `s` on all coordinates of space.
* `SkeinStructure.PlacedSkein.exists_speed`: a closed curve gets constant speed where a function
  grows along it.
-/

open Set Function Skein
open scoped ContDiff Manifold

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A stretch of the line away from the middle. -/
private def stretch (t : ℝ) : ℝ :=
  t + 8 * MonotoneInterpolation.switch 2 (9 / 4) t - 8 * MonotoneInterpolation.switch 2 (9 / 4) (-t)

/-- The stretch is smooth. -/
private theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  (contDiff_id.add (contDiff_const.mul (MonotoneInterpolation.contDiff_switch _ _))).sub
    (contDiff_const.mul ((MonotoneInterpolation.contDiff_switch _ _).comp contDiff_neg))

/-- The stretch increases. -/
private theorem deriv_stretch_pos (t : ℝ) : 0 < deriv stretch t := by
  have h1 (t : ℝ) := MonotoneInterpolation.hasDerivAt_of_contDiff
    (MonotoneInterpolation.contDiff_switch 2 (9 / 4)) t
  have h2 := ((hasDerivAt_id t).add ((h1 t).const_mul 8)).sub
    ((((h1 (-t)).comp t (hasDerivAt_neg t))).const_mul 8)
  have h3 := MonotoneInterpolation.deriv_switch_nonneg (show (2 : ℝ) < 9 / 4 by norm_num)
  refine lt_of_lt_of_eq ?_ h2.deriv.symm
  linarith [h3 t, h3 (-t)]

/-- The stretch keeps the middle. -/
private theorem stretch_of_abs_le {t : ℝ} (h : |t| ≤ 2) : stretch t = t := by
  have h2 : (2 : ℝ) < 9 / 4 := by norm_num
  rw [stretch, MonotoneInterpolation.switch_of_le h2 (abs_le.1 h).2,
    MonotoneInterpolation.switch_of_le h2 (by linarith [(abs_le.1 h).1])]
  ring

/-- **The squeeze of the line**: it keeps the middle, and its inverse on a large interval extends to
the line. -/
theorem exists_squeezeLine : ∃ s g : ℝ → ℝ, ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ g ∧
    (∀ t, 0 < deriv s t) ∧ (∀ t, 0 < deriv g t) ∧ (∀ t, |t| ≤ 2 → s t = t) ∧
    (∀ t, |s t| < 23 / 8) ∧ ∀ t, |t| ≤ 5 → g (s t) = t := by
  have hd := deriv_stretch_pos
  have hmono : StrictMono stretch := strictMono_of_deriv_pos hd
  have h2 : (2 : ℝ) < 9 / 4 := by norm_num
  have hup : ∀ t, 9 / 4 ≤ t → stretch t = t + 8 := fun t ht => by
    rw [stretch, MonotoneInterpolation.switch_of_ge h2 ht,
      MonotoneInterpolation.switch_of_le h2 (by linarith)]
    ring
  have hdown : ∀ t, t ≤ -(9 / 4) → stretch t = t - 8 := fun t ht => by
    rw [stretch, MonotoneInterpolation.switch_of_le h2 (by linarith),
      MonotoneInterpolation.switch_of_ge h2 (by linarith)]
    ring
  have hsurj : Surjective stretch := fun y => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show -|y| - 9 / 4 ≤ |y| + 9 / 4 by
        linarith [abs_nonneg y]) contDiff_stretch.continuous.continuousOn
      (show y ∈ Icc (stretch (-|y| - 9 / 4)) (stretch (|y| + 9 / 4)) by
        rw [hdown (-|y| - 9 / 4) (by linarith [abs_nonneg y]),
          hup (|y| + 9 / 4) (by linarith [abs_nonneg y])]
        constructor <;> linarith [neg_abs_le y, le_abs_self y])
    exact ⟨t, ht⟩
  set r : ℝ → ℝ := Function.invFun stretch
  have hr : ∀ t, stretch (r t) = t := fun t => MonotoneInterpolation.apply_invFun (hsurj t)
  have hrs : ContDiff ℝ ∞ r := contDiff_iff_contDiffAt.2 fun t =>
    MonotoneInterpolation.contDiffAt_invFun contDiff_stretch hd (hsurj t)
  set B : ℝ → ℝ := fun t => 9 / 16 * Homotopy.squashLine (16 / 9 * t) with hB
  have hBd : ∀ t, HasDerivAt B (deriv Homotopy.squashLine (16 / 9 * t)) t := fun t => by
    have h := ((Homotopy.contDiff_squashLine.differentiable (by simp)
      (16 / 9 * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul (16 / 9))).const_mul (9 / 16)
    exact h.congr_deriv (by ring)
  have hB1 : ∀ t, |t| ≤ 9 / 4 → B t = t := fun t ht => by
    rw [hB]
    dsimp only
    rw [Homotopy.squashLine_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)]
    ring
  have hr5 : ∀ t, |t| ≤ 5 → |r t| ≤ 9 / 4 := fun t ht => abs_le.2 ⟨hmono.le_iff_le.1 (by
      rw [hr, hdown _ le_rfl]; linarith [(abs_le.1 ht).1]), hmono.le_iff_le.1 (by
      rw [hr, hup _ le_rfl]; linarith [(abs_le.1 ht).2])⟩
  refine ⟨B ∘ r, stretch, ?_, contDiff_stretch, fun t => ?_, hd, fun t ht => ?_, fun t => ?_,
    fun t ht => ?_⟩
  · exact (contDiff_const.mul (Homotopy.contDiff_squashLine.comp
      (contDiff_const.mul contDiff_id))).comp hrs
  · rw [((hBd (r t)).comp t (hrs.differentiable (by simp) t).hasDerivAt).deriv]
    exact mul_pos (Homotopy.deriv_squashLine_pos _)
      (MonotoneInterpolation.deriv_invFun_pos contDiff_stretch hd (hsurj t))
  · have h1 : r t = t := hmono.injective ((hr t).trans (stretch_of_abs_le ht).symm)
    rw [comp_apply, h1, hB1 t (by linarith)]
  · have h1 := Homotopy.abs_squashLine_lt (16 / 9 * r t)
    rw [comp_apply, hB]
    dsimp only
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  · rw [comp_apply, hB1 _ (hr5 t ht), hr]

/-- A function applied to all coordinates of space. -/
def coordMap (s : ℝ → ℝ) (q : R3) : R3 :=
  WithLp.toLp 2 fun k => s (q k)

@[simp]
theorem coordMap_apply (s : ℝ → ℝ) (q : R3) (k : Fin 3) : coordMap s q k = s (q k) :=
  rfl

theorem coordMap_vec (s : ℝ → ℝ) (a b c : ℝ) : coordMap s !₂[a, b, c] = !₂[s a, s b, s c] := by
  ext k
  fin_cases k <;> rfl

theorem contDiff_coordMap {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (coordMap s) :=
  contDiff_euclidean.2 fun k => hs.comp (contDiff_euclidean.1 contDiff_id k)

theorem injective_coordMap {s : ℝ → ℝ} (hs : Injective s) : Injective (coordMap s) := fun _ _ h =>
  PiLp.ext fun k => hs (congrArg (fun r : R3 => r k) h)

/-- The derivative is diagonal. -/
theorem fderiv_coordMap_apply {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (x v : R3) (k : Fin 3) :
    fderiv ℝ (coordMap s) x v k = deriv s (x k) * v k := by
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    ((contDiff_coordMap hs).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
      k).hasFDerivAt Filter.univ_mem
  have h2 := (hs.differentiable (by simp) (x k)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt
  simpa [mul_comm] using congrArg (fun L : R3 →L[ℝ] ℝ => L v) (h1.unique h2)

/-- An increasing function on all coordinates preserves the orientation. -/
theorem preserves_coordMap {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (h : ∀ t, 0 < deriv s t) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (coordMap s) := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (coordMap s) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal fun k => deriv s (x k) := by
    ext i j
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, fderiv_coordMap_apply hs, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  exact Finset.prod_pos fun k _ => h (x k)

/-- **A closed curve gets constant speed** where the function `w` grows along it: where the cut-off
`χ` is one, the new parameter is, up to a factor, the value of `w`. -/
theorem exists_speed {γ : ℝ → R3} (hγ : ContDiff ℝ ∞ γ) (hγ1 : Periodic γ 1) {w χ : R3 → ℝ}
    (hw : ContDiff ℝ ∞ w) (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t, χ (γ t) ≠ 0 → 0 < deriv (fun t => w (γ t)) t) :
    ∃ σ : ℝ → ℝ, ∃ k > 0, ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧ (∀ t, σ (t + 1) = σ t + 1) ∧
      ∀ (l : ℝ → ℝ) (r : ℝ), 0 < r → ContDiff ℝ ∞ l →
        (∀ x, |x| < r → χ (γ (l x)) = 1 ∧ w (γ (l x)) = x) →
          ∃ t₀, ∀ x, |x| < r → σ (t₀ + k * x) = l x := by
  have hwγ : ContDiff ℝ ∞ fun t => w (γ t) := hw.comp hγ
  have hχγ : ContDiff ℝ ∞ fun t => χ (γ t) := hχ.comp hγ
  set ρ : ℝ → ℝ := fun t => χ (γ t) * deriv (fun t => w (γ t)) t + (1 - χ (γ t)) with hρ
  have hd1 : Periodic (deriv fun t => w (γ t)) 1 := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext fun t => congrArg w (hγ1 t))
  obtain ⟨σ, Θ, k, hk, hσ, hσd, hσ1, hσΘ, hΘ⟩ := Homfly.Writhe.exists_speedChange (ρ := ρ)
    ((hχγ.mul (contDiff_infty_iff_deriv.1 hwγ).2).add (contDiff_const.sub hχγ))
    (fun t => by simp only [hρ, hd1 t, hγ1 t]) fun t => by
      rcases eq_or_ne (χ (γ t)) 0 with h | h
      · simp [hρ, h]
      · have h1 := hpos t h
        have h2 := h01 (γ t)
        have h3 : 0 < χ (γ t) := h2.1.lt_of_ne h.symm
        have h4 := mul_pos h3 h1
        simp only [hρ]
        linarith [h2.2]
  refine ⟨σ, k, hk, hσ, hσd, hσ1, fun l r hr hl h => ⟨Θ (l 0), fun x hx => ?_⟩⟩
  -- the new parameter grows with constant speed
  have hder : ∀ y ∈ Ioo (-r) r, HasDerivAt (fun y => Θ (l y) - k * y) 0 y := fun y hy => by
    have hly := (hl.differentiable (by simp) y).hasDerivAt
    have h1 : HasDerivAt (fun y => w (γ (l y))) (deriv (fun t => w (γ t)) (l y) * deriv l y) y :=
      (hwγ.differentiable (by simp) (l y)).hasDerivAt.comp y hly
    have h2 : HasDerivAt (fun y => w (γ (l y))) 1 y :=
      (hasDerivAt_id y).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using (h z (abs_lt.2 hz)).2)
    refine (((hΘ (l y)).comp y hly).sub ((hasDerivAt_id y).const_mul k)).congr_deriv ?_
    rw [hρ]
    dsimp only
    rw [(h y (abs_lt.2 hy)).1, sub_self, add_zero, one_mul, mul_assoc, h1.unique h2]
    ring
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hder y hy).deriv) (abs_lt.1 hx) h0
  rw [← hσΘ (l x)]
  congr 1
  simp only [mul_zero, sub_zero] at hc
  linarith

end SkeinStructure.PlacedSkein
