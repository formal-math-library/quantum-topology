/-
The kink is made upstairs: the helix round the outer loop is isotopic to the band over the
squeezed limaçon.
-/
import Canon.Lemmas.Skein.CoverCoreFamily
import Canon.Lemmas.Skein.CoverGerm
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurlSqueeze
import Canon.Lemmas.Skein.TwicePuncturedDisc.Shell
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# From the helix to the kink

In the coordinates `(z, q, x)` of the collar covering, the band over the curve of slope `(1, 1)`
of the torus shell is a helix round the third axis, and the band `curlBand` over the squeezed
limaçon is a vertical band over a plane curve with one kink.  This file joins them by a family
of germs of bands modulo the lattice of the covering, in three steps:

* the core of the helix, which lies on the cylinder `z² + q² = 1`, is sheared along the third
  axis until its projection to the plane of `(q, x)` is the squeezed limaçon; the band stays
  normal to the cylinder;
* the band is turned from the normal of the cylinder to the direction of the third axis;
* the band is turned from the direction of the third axis to the vertical direction.

The cores are embedded because their first two coordinates are those of the helix; the band is
never tangent to the core because at the two points where the plane curve is tangent to the
circles about the centre, it moves clockwise at the innermost point and counterclockwise at the
outermost point.

## Main results

* `Skein.TwicePuncturedDisc.curlGerm`: the germs of bands.
* `Skein.TwicePuncturedDisc.isotopicB_helix_curlBand`: the framed knots swept out by the images
  of the helix band of slope `(1, 1)` and of `curlBand` under the collar covering are isotopic.
-/

open Real Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### Two lemmas of calculus -/

/-- The velocity of a curve of `ℝ³` is given by the derivatives of its coordinates. -/
theorem hasDerivAt_euclidean_three {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) !₂[f', g', h'] t := by
  have h : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
    · simpa using hh
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t h

/-- A map of the plane into a normed space whose two partial derivatives at a point are linearly
independent has an injective derivative there. -/
theorem injective_fderiv_of_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} {s t : ℝ} (hf : DifferentiableAt ℝ f (s, t)) {T W : V}
    (hT : HasDerivAt (fun r => f (r, t)) T s) (hW : HasDerivAt (fun r => f (s, r)) W t)
    (h : ∀ a b : ℝ, a • T + b • W = 0 → a = 0 ∧ b = 0) :
    Function.Injective (fderiv ℝ f (s, t)) := by
  have e1 : fderiv ℝ f (s, t) (1, 0) = T := fderiv_apply_one_zero_eq hf hT fun _ => rfl
  have e2 : fderiv ℝ f (s, t) (0, 1) = W := fderiv_apply_zero_one_eq hf hW fun _ => rfl
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have ev : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [ev, map_add, map_smul, map_smul, e1, e2] at hv
  obtain ⟨h1, h2⟩ := h _ _ hv
  exact Prod.ext h1 h2

/-! ### The germs -/

/-- The germs of bands between the helix and the kink, in the coordinates `(z, q, x)` of the
collar covering.  The core is the helix `(-cos φ, sin φ, t - 1 / 2)`, sheared along the third
axis by `l₁` times the difference to the angle of the limaçon; the band leaves it in the
direction `(1 - l₂)` times the normal `(-cos φ, sin φ, 0)` of the cylinder, minus `l₂ - l₃`
times the third axis, plus `l₃ / 4` times the vertical direction. -/
def curlGerm (l₁ l₂ l₃ : ℝ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-((1 + (1 - l₂) * (Real.exp x.2 - 1)) * cos (angle x.1)) + l₃ * (x.2 / 4),
    (1 + (1 - l₂) * (Real.exp x.2 - 1)) * sin (angle x.1),
    x.1 - 1 / 2 + l₁ * (curlAngle x.1 / (2 * π) - (x.1 - 1 / 2)) - (l₂ - l₃) * x.2]

/-- The germ at the parameters `(0, 0, 0)` is the helix band of slope `(1, 1)`, half a period
later. -/
theorem curlGerm_zero (x : ℝ × ℝ) : curlGerm 0 0 0 x = helixBand 1 1 (x.1 - 1 / 2, x.2) := by
  have e : 2 * π * ((1 : ℤ) : ℝ) * (x.1 - 1 / 2) = angle x.1 - π := by
    simp only [angle]
    push_cast
    ring
  unfold curlGerm helixBand
  simp only [e, cos_sub_pi, sin_sub_pi]
  congr 1
  ext k
  fin_cases k <;> simp

/-- The germ at the parameters `(1, 1, 1)` is the band over the squeezed limaçon. -/
theorem curlGerm_one (x : ℝ × ℝ) : curlGerm 1 1 1 x = curlBand x := by
  unfold curlGerm curlBand
  congr 1
  ext k
  fin_cases k <;> simp

/-- The germs depend smoothly on their parameters and on the point. -/
theorem contDiff_curlGerm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l₁ l₂ l₃ : X → ℝ} {y : X → ℝ × ℝ} (h₁ : ContDiff ℝ ∞ l₁) (h₂ : ContDiff ℝ ∞ l₂)
    (h₃ : ContDiff ℝ ∞ l₃) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ fun p => curlGerm (l₁ p) (l₂ p) (l₃ p) (y p) := by
  rw [contDiff_euclidean]
  have hs : ContDiff ℝ ∞ fun p => (y p).1 := contDiff_fst.comp hy
  have ht : ContDiff ℝ ∞ fun p => (y p).2 := contDiff_snd.comp hy
  have ha : ContDiff ℝ ∞ fun p => angle (y p).1 := contDiff_angle.comp hs
  have hm : ContDiff ℝ ∞ fun p => 1 + (1 - l₂ p) * (Real.exp (y p).2 - 1) :=
    contDiff_const.add ((contDiff_const.sub h₂).mul
      ((Real.contDiff_exp.comp ht).sub contDiff_const))
  have hc : ContDiff ℝ ∞ fun p => cos (angle (y p).1) := Real.contDiff_cos.comp ha
  have hsn : ContDiff ℝ ∞ fun p => sin (angle (y p).1) := Real.contDiff_sin.comp ha
  have hΘ : ContDiff ℝ ∞ fun p => curlAngle (y p).1 := contDiff_curlAngle.comp hs
  intro i
  fin_cases i
  · simpa [curlGerm] using ((hm.mul hc).neg).add (h₃.mul (ht.div_const 4))
  · simpa [curlGerm] using hm.mul hsn
  · simpa [curlGerm] using ((hs.sub contDiff_const).add
      (h₁.mul ((hΘ.div_const (2 * π)).sub (hs.sub contDiff_const)))).sub ((h₂.sub h₃).mul ht)

/-- Advancing the first variable by `1` translates the germ by the generator of the lattice of
the collar covering. -/
theorem curlGerm_add_one_sub_mem (l₁ l₂ l₃ s t : ℝ) :
    curlGerm l₁ l₂ l₃ (s + 1, t) - curlGerm l₁ l₂ l₃ (s, t) ∈ collarLattice := by
  have hpi := pi_pos
  refine (mem_collarLattice_iff _).2 ⟨1, ?_, ?_, ?_⟩
  · simp [curlGerm, angle_add_one]
  · simp [curlGerm, angle_add_one]
  · simp only [curlGerm, PiLp.sub_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, curlAngle_add_one, Int.cast_one]
    field_simp
    ring

/-- Two points of the core of a germ differ by an element of the lattice only if their
parameters differ by an integer. -/
theorem exists_int_of_curlGerm_sub_mem {l₁ l₂ l₃ s s' : ℝ}
    (h : curlGerm l₁ l₂ l₃ (s, 0) - curlGerm l₁ l₂ l₃ (s', 0) ∈ collarLattice) :
    ∃ k : ℤ, s' = s + k := by
  obtain ⟨k, h0, h1, -⟩ := (mem_collarLattice_iff _).1 h
  have h0' : -cos (angle s) - -cos (angle s') = 0 := by simpa [curlGerm] using h0
  have h1' : sin (angle s) - sin (angle s') = 0 := by simpa [curlGerm] using h1
  unfold angle at h0' h1'
  exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith) (by linarith)

/-- The velocity of the core of a germ, and of the curves parallel to it. -/
theorem hasDerivAt_curlGerm_fst (l₁ l₂ l₃ s t : ℝ) :
    HasDerivAt (fun r => curlGerm l₁ l₂ l₃ (r, t))
      !₂[(1 + (1 - l₂) * (Real.exp t - 1)) * (sin (angle s) * (2 * π)),
        (1 + (1 - l₂) * (Real.exp t - 1)) * (cos (angle s) * (2 * π)),
        1 + l₁ * ((114 + 120 * sin (angle s)) / (89 + 80 * sin (angle s)) - 1)] s := by
  have hpi := pi_pos
  have hc : HasDerivAt (fun r => cos (angle r)) (-sin (angle s) * (2 * π)) s :=
    (Real.hasDerivAt_cos (angle s)).comp s (hasDerivAt_angle s)
  have hs : HasDerivAt (fun r => sin (angle r)) (cos (angle s) * (2 * π)) s :=
    (Real.hasDerivAt_sin (angle s)).comp s (hasDerivAt_angle s)
  have h0 : HasDerivAt
      (fun r => -((1 + (1 - l₂) * (Real.exp t - 1)) * cos (angle r)) + l₃ * (t / 4))
      ((1 + (1 - l₂) * (Real.exp t - 1)) * (sin (angle s) * (2 * π))) s :=
    (((hc.const_mul (1 + (1 - l₂) * (Real.exp t - 1))).neg).add_const
      (l₃ * (t / 4))).congr_deriv (by ring)
  have h1 : HasDerivAt (fun r => (1 + (1 - l₂) * (Real.exp t - 1)) * sin (angle r))
      ((1 + (1 - l₂) * (Real.exp t - 1)) * (cos (angle s) * (2 * π))) s :=
    hs.const_mul _
  have h2 : HasDerivAt
      (fun r => r - 1 / 2 + l₁ * (curlAngle r / (2 * π) - (r - 1 / 2)) - (l₂ - l₃) * t)
      (1 + l₁ * ((114 + 120 * sin (angle s)) / (89 + 80 * sin (angle s)) - 1)) s := by
    have hid : HasDerivAt (fun r : ℝ => r - 1 / 2) 1 s := (hasDerivAt_id s).sub_const (1 / 2)
    have h := (hid.add ((((hasDerivAt_curlAngle s).div_const (2 * π)).sub hid).const_mul
      l₁)).sub_const ((l₂ - l₃) * t)
    refine h.congr_deriv ?_
    field_simp
  exact hasDerivAt_euclidean_three h0 h1 h2

/-- The derivative of a germ across its core and the curves parallel to it. -/
theorem hasDerivAt_curlGerm_snd (l₁ l₂ l₃ s t : ℝ) :
    HasDerivAt (fun r => curlGerm l₁ l₂ l₃ (s, r))
      !₂[-((1 - l₂) * Real.exp t * cos (angle s)) + l₃ / 4,
        (1 - l₂) * Real.exp t * sin (angle s), -(l₂ - l₃)] t := by
  have hm : HasDerivAt (fun r : ℝ => 1 + (1 - l₂) * (Real.exp r - 1))
      ((1 - l₂) * Real.exp t) t :=
    (((Real.hasDerivAt_exp t).sub_const 1).const_mul (1 - l₂)).const_add 1
  have h0 : HasDerivAt
      (fun r : ℝ => -((1 + (1 - l₂) * (Real.exp r - 1)) * cos (angle s)) + l₃ * (r / 4))
      (-((1 - l₂) * Real.exp t * cos (angle s)) + l₃ / 4) t :=
    (((hm.mul_const (cos (angle s))).neg).add
      (((hasDerivAt_id t).div_const 4).const_mul l₃)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun r : ℝ => (1 + (1 - l₂) * (Real.exp r - 1)) * sin (angle s))
      ((1 - l₂) * Real.exp t * sin (angle s)) t := hm.mul_const (sin (angle s))
  have h2 : HasDerivAt
      (fun r : ℝ => s - 1 / 2 + l₁ * (curlAngle s / (2 * π) - (s - 1 / 2)) - (l₂ - l₃) * r)
      (-(l₂ - l₃)) t :=
    (((hasDerivAt_id t).const_mul (l₂ - l₃)).const_sub _).congr_deriv (by ring)
  exact hasDerivAt_euclidean_three h0 h1 h2

/-- The two partial derivatives of a germ are linearly independent, in coordinates (`s` and `c`
are the sine and the cosine of the angle, `m` and `e` the radial factors): either the band
still has a component normal to the cylinder and none along the vertical direction, or the core
is already the squeezed limaçon and the band lies in the plane of the vertical direction and
the third axis.  In the second case the band could only be tangent to the core where the core
is parallel to that plane, and there the third coordinates of the velocity and of the band have
opposite signs. -/
theorem curlGerm_independent {s c m e l₁ l₂ l₃ : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hm : 0 < m)
    (he : 0 < e) (h3 : 0 ≤ l₃) (h3' : l₃ ≤ 1) (h : l₂ < 1 ∧ l₃ = 0 ∨ l₂ = 1 ∧ l₁ = 1) {a b : ℝ}
    (hz : a * (m * (s * (2 * π))) + b * (-((1 - l₂) * e * c) + l₃ / 4) = 0)
    (hq : a * (m * (c * (2 * π))) + b * ((1 - l₂) * e * s) = 0)
    (hx : a * (1 + l₁ * ((114 + 120 * s) / (89 + 80 * s) - 1)) + b * -(l₂ - l₃) = 0) :
    a = 0 ∧ b = 0 := by
  have hpi := pi_pos
  rcases h with ⟨h2, rfl⟩ | ⟨rfl, rfl⟩
  · have ha : a * (m * (2 * π)) = 0 := by
      have h' : a * (m * (2 * π)) * (s ^ 2 + c ^ 2) = 0 := by
        linear_combination s * hz + c * hq
      rwa [hsc, mul_one] at h'
    have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right (by positivity)
    subst ha0
    have hb : b * ((1 - l₂) * e) = 0 := by
      have h' : b * ((1 - l₂) * e) * (s ^ 2 + c ^ 2) = 0 := by
        linear_combination s * hq - c * hz
      rwa [hsc, mul_one] at h'
    exact ⟨rfl, (mul_eq_zero.1 hb).resolve_right (mul_pos (by linarith) he).ne'⟩
  · by_cases ha : a = 0
    · subst ha
      have h1 : b * l₃ = 0 := by linear_combination 4 * hz
      have h2 : b * (1 - l₃) = 0 := by linear_combination -hx
      exact ⟨rfl, by linear_combination h1 + h2⟩
    · exfalso
      have hc : c = 0 := by
        have h' : a * (m * (2 * π)) * c = 0 := by linear_combination hq
        exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero ha (by positivity))
      subst hc
      have hs : s * s = 1 := by linear_combination hsc
      have hK : 0 < 8 * π * m := by positivity
      have key : ∀ ρ : ℝ, 0 < ρ → a * (l₃ * ρ + (1 - l₃) * (8 * π * m)) = 0 → False := by
        intro ρ hρ h'
        have hpos : 0 < l₃ * ρ + (1 - l₃) * (8 * π * m) := by
          rcases h3.eq_or_lt with h0 | h0
          · rw [← h0]
            linarith
          · have e1 : 0 < l₃ * ρ := mul_pos h0 hρ
            have e2 : 0 ≤ (1 - l₃) * (8 * π * m) := mul_nonneg (by linarith) hK.le
            linarith
        exact hpos.ne' ((mul_eq_zero.1 h').resolve_left ha)
      rcases mul_self_eq_one_iff.1 hs with rfl | rfl
      · exact key (234 / 169) (by norm_num)
          (by linear_combination l₃ * hx + 4 * (1 - l₃) * hz)
      · exact key (2 / 3) (by norm_num)
          (by linear_combination (-l₃) * hx - 4 * (1 - l₃) * hz)

/-! ### The family -/

/-- The family of germs of bands from the helix (at `u = 0`) to the band over the squeezed
limaçon (at `u = 1`): the three parameters of `curlGerm` go from `0` to `1` one after the
other. -/
def curlFamily (u : ℝ) : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun _ =>
  curlGerm (smoothTransition (3 * u)) (smoothTransition (3 * u - 1))
    (smoothTransition (3 * u - 2))

/-- The family of germs is jointly smooth. -/
theorem contDiff_curlFamily (i : Fin 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => curlFamily p.1 i p.2 := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => smoothTransition (3 * p.1 - c) :=
    fun c => smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h' := h 0
  simp only [sub_zero] at h'
  exact contDiff_curlGerm h' (h 1) (h 2) contDiff_snd

/-- Every member of the family is a family of germs of bands modulo the lattice of the collar
covering. -/
theorem isBandGermMod_curlFamily (u : ℝ) : IsBandGermMod collarLattice (curlFamily u) := by
  have hpar : smoothTransition (3 * u - 1) < 1 ∧ smoothTransition (3 * u - 2) = 0 ∨
      smoothTransition (3 * u - 1) = 1 ∧ smoothTransition (3 * u) = 1 := by
    rcases lt_or_ge (3 * u - 1) 1 with h | h
    · exact Or.inl ⟨smoothTransition.lt_one_of_lt_one h,
        smoothTransition.zero_of_nonpos (by linarith)⟩
    · exact Or.inr ⟨smoothTransition.one_of_one_le h,
        smoothTransition.one_of_one_le (by linarith)⟩
  refine ⟨fun _ => contDiff_curlGerm contDiff_const contDiff_const contDiff_const contDiff_id,
    fun _ s t => curlGerm_add_one_sub_mem _ _ _ s t, fun _ s => ?_, fun i j s s' h =>
    ⟨Subsingleton.elim i j, exists_int_of_curlGerm_sub_mem h⟩⟩
  refine injective_fderiv_of_hasDerivAt
    ((contDiff_curlGerm contDiff_const contDiff_const contDiff_const contDiff_id).differentiable
      (by simp) _) (hasDerivAt_curlGerm_fst _ _ _ s 0) (hasDerivAt_curlGerm_snd _ _ _ s 0)
    fun a b hab => ?_
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hab) 0
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hab) 1
  have h2 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hab) 2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.exp_zero, sub_self, mul_zero, add_zero, mul_one] at h0 h1 h2
  exact curlGerm_independent (m := 1) (e := 1) (sin_sq_add_cos_sq _) one_pos one_pos
    (smoothTransition.nonneg _) (smoothTransition.le_one _) hpar
    (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)

/-- The germ at the parameters `(0, 0, 0)`, in coordinates. -/
theorem curlGerm_zero_apply (x : ℝ × ℝ) :
    curlGerm 0 0 0 x =
      !₂[-(Real.exp x.2 * cos (angle x.1)), Real.exp x.2 * sin (angle x.1), x.1 - 1 / 2] := by
  unfold curlGerm
  congr 1
  ext k
  fin_cases k <;> simp

/-- The helix band of slope `(1, 1)`, half a period later, is a family of bands modulo the
lattice of the collar covering. -/
theorem isBandFamilyMod_curlGerm_zero :
    IsBandFamilyMod collarLattice fun _ : Fin 1 => curlGerm 0 0 0 := by
  refine ⟨fun _ => contDiff_curlGerm contDiff_const contDiff_const contDiff_const contDiff_id,
    fun _ s t => curlGerm_add_one_sub_mem _ _ _ s t, fun _ s t _ => ?_,
    fun i j s t s' t' _ _ h => ?_⟩
  · refine injective_fderiv_of_hasDerivAt
      ((contDiff_curlGerm contDiff_const contDiff_const contDiff_const
        contDiff_id).differentiable (by simp) _) (hasDerivAt_curlGerm_fst _ _ _ s t)
      (hasDerivAt_curlGerm_snd _ _ _ s t) fun a b hab => ?_
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hab) 0
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hab) 1
    have h2 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) hab) 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    exact curlGerm_independent (m := Real.exp t) (e := Real.exp t) (l₁ := 0) (l₂ := 0)
      (l₃ := 0) (sin_sq_add_cos_sq _) (Real.exp_pos t) (Real.exp_pos t) le_rfl zero_le_one
      (Or.inl ⟨zero_lt_one, rfl⟩) (by linear_combination h0) (by linear_combination h1)
      (by linear_combination h2)
  · obtain ⟨k, h0, h1, h2⟩ := (mem_collarLattice_iff _).1 h
    simp only [curlGerm_zero_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have hs' : s' = s + ((-k : ℤ) : ℝ) := by
      push_cast
      linarith
    have ha : angle s' = angle s + (-k : ℤ) * (2 * π) := by
      rw [hs']
      unfold angle
      push_cast
      ring
    rw [ha, cos_add_int_mul_two_pi] at h0
    rw [ha, sin_add_int_mul_two_pi] at h1
    have he : Real.exp t - Real.exp t' = 0 := by
      have h' : (Real.exp t - Real.exp t') * (sin (angle s) ^ 2 + cos (angle s) ^ 2) = 0 := by
        linear_combination sin (angle s) * h1 - cos (angle s) * h0
      rwa [sin_sq_add_cos_sq, mul_one] at h'
    exact ⟨Subsingleton.elim i j, Real.exp_injective (by linarith), -k, hs'⟩

/-- **The kink is made upstairs.**  The framed knots swept out by the images under the collar
covering of the helix band of slope `(1, 1)` and of the band over the squeezed limaçon are
isotopic. -/
theorem isotopicB_helix_curlBand
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => fun x => collarCover (helixBand 1 1 x))
    (hL' : (L' : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => fun x => collarCover (curlBand x)) :
    L.IsotopicB L' := by
  have e0 : curlFamily 0 = fun _ : Fin 1 => curlGerm 0 0 0 := by
    funext i
    simp [curlFamily, smoothTransition.zero_of_nonpos]
  have e1 : curlFamily 1 = fun _ : Fin 1 => curlBand := by
    funext i x
    have h1 : smoothTransition (3 * 1) = 1 := smoothTransition.one_of_one_le (by norm_num)
    have h2 : smoothTransition (3 * 1 - 1) = 1 := smoothTransition.one_of_one_le (by norm_num)
    have h3 : smoothTransition (3 * 1 - 2) = 1 := smoothTransition.one_of_one_le (by norm_num)
    simp only [curlFamily, h1, h2, h3, curlGerm_one]
  refine isLatticeCover_collarCover.isotopic_of_isBandGermMod (F := curlFamily)
    contDiff_curlFamily (fun u _ => isBandGermMod_curlFamily u) ?_ ?_ ?_ ?_
  · rw [e0]
    exact isBandFamilyMod_curlGerm_zero
  · rw [e1]
    exact isBandFamilyMod_curlBand
  · rw [hL, e0, ← bandSet_comp]
    ext y
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s + 1 / 2, t, ht, by simp [curlGerm_zero]⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s - 1 / 2, t, ht, by simp [curlGerm_zero]⟩
  · rw [hL', e1, ← bandSet_comp]

end Skein.TwicePuncturedDisc
