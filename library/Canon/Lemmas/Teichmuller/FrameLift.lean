/-
Frame lifts: following a field of directions along a curve of the upper half-plane.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Teichmuller.HolonomyLift

/-!
# Frame lifts in the upper half-plane

The group `PSL(2, ℝ)` acts simply transitively on the unit tangent vectors of the upper
half-plane.  So a curve `c` of `ℍ` together with a nowhere vanishing field of directions `u`
along it (a *framed curve*) is followed by a path of Möbius transformations, and this path has a
unique continuous lift to `SL(2, ℝ)` starting at `1`.  The end of the lift is the *frame lift*
of the framed curve.  For the field of velocities of a regular curve this is the matrix of
`Teichmuller.IsTangentLift`; the point of the general notion is that it needs no derivative, so
that it applies to secant directions of curves that are only continuous.

## Main definitions

* `Teichmuller.CarriesFrame A z v w d`: the matrix `A` carries the point `z` to `w` and the
  direction `v` at `z` to the direction `d` at `w`.
* `Teichmuller.IsFrameLiftOn c u a b M`: the matrix `M` ends the lifted path of the curve `c`
  with the field of directions `u`, followed from time `a` to time `b`.

## Main statements

* `Teichmuller.isTangentLift_iff_isFrameLiftOn`: the tangent lift is the frame lift of the field
  of velocities.
* `Teichmuller.IsFrameLiftOn.unique`, `Teichmuller.exists_isFrameLiftOn`: a continuous framed
  curve has exactly one frame lift.
* `Teichmuller.IsFrameLiftOn.trans`: frame lifts multiply along a concatenation.
* `Teichmuller.IsFrameLiftOn.eq_or_eq_neg`: the frame lift is determined up to sign by the two
  end frames.
* `Teichmuller.exists_continuousOn_carriesFrame`: a continuous field of frames on a compact
  convex set has a continuous lift to `SL(2, ℝ)`;
  `Teichmuller.isFrameLiftOn_of_continuousOn_carriesFrame`: along every path in the set the frame
  lift is the quotient of the values of the lift at the two ends.
* `Teichmuller.exists_continuous_isFrameLiftOn`: the frame lifts of a continuous family of
  framed curves form a continuous path of matrices.
* `Teichmuller.IsFrameLiftOn.eq_of_homotopy`, `Teichmuller.isFrameLiftOn_iff_of_homotopy`: along
  a continuous family of framed curves whose end frames are related by one and the same matrix,
  the frame lift does not change.
* `Teichmuller.isFrameLiftOn_add_one_iff`: for a framed curve which is carried to itself by a
  matrix when the time advances by `1`, the frame lift over an interval of length `1` does not
  depend on the interval.
-/

open UpperHalfPlane Set
open scoped MatrixGroups

namespace Teichmuller

/-! ### Matrices carrying a frame to a frame -/

/-- The Möbius transformation of the matrix `A` carries the point `z` of the upper half-plane
to the point `w`, and the vector `v` at `z` to a positive multiple of the vector `d` at `w`: the
derivative of the transformation at `z` is the inverse of the square of its denominator. -/
def CarriesFrame (A : SL(2, ℝ)) (z : ℍ) (v : ℂ) (w : ℍ) (d : ℂ) : Prop :=
  A • z = w ∧ ∃ μ : ℝ, 0 < μ ∧ v = μ * ((A 1 0 : ℝ) * (z : ℂ) + (A 1 1 : ℝ)) ^ 2 * d

/-- The identity matrix carries every frame to itself. -/
theorem carriesFrame_one (z : ℍ) (v : ℂ) : CarriesFrame 1 z v z v :=
  ⟨one_smul _ _, 1, one_pos, by simp⟩

/-- Matrices carrying a first frame to a second and the second to a third: their product
carries the first to the third. -/
theorem CarriesFrame.mul {A B : SL(2, ℝ)} {z w x : ℍ} {v d e : ℂ}
    (hA : CarriesFrame A z v w d) (hB : CarriesFrame B w d x e) :
    CarriesFrame (B * A) z v x e := by
  obtain ⟨hz, μ, hμ, hv⟩ := hA
  obtain ⟨hw, ν, hν, hd⟩ := hB
  refine ⟨by rw [mul_smul, hz, hw], μ * ν, mul_pos hμ hν, ?_⟩
  have h := sl2_denom_mul B A z
  rw [hz] at h
  rw [h, hv, hd]
  push_cast
  ring

/-- The inverse of a matrix carrying a frame to another carries the second back to the
first. -/
theorem CarriesFrame.inv {A : SL(2, ℝ)} {z w : ℍ} {v d : ℂ} (hA : CarriesFrame A z v w d) :
    CarriesFrame A⁻¹ w d z v := by
  obtain ⟨hz, μ, hμ, hv⟩ := hA
  refine ⟨by rw [← hz, inv_smul_smul], μ⁻¹, inv_pos.2 hμ, ?_⟩
  have h := sl2_denom_inv A z
  rw [hz] at h
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  rw [hv]
  push_cast
  calc d = (μ : ℂ)⁻¹ * μ * ((((A⁻¹ 1 0 : ℝ) : ℂ) * (w : ℂ) + ((A⁻¹ 1 1 : ℝ) : ℂ)) *
        (((A 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A 1 1 : ℝ) : ℂ))) ^ 2 * d := by
        rw [h, inv_mul_cancel₀ hμ']
        ring
    _ = _ := by ring

/-- Positive multiples of the two vectors do not matter. -/
theorem CarriesFrame.pos_mul {A : SL(2, ℝ)} {z w : ℍ} {v d : ℂ} (h : CarriesFrame A z v w d)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : CarriesFrame A z (r * v) w (s * d) := by
  obtain ⟨hz, μ, hμ, hv⟩ := h
  refine ⟨hz, r * μ / s, by positivity, ?_⟩
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [hv]
  push_cast
  field_simp

/-- Two matrices carrying a frame with a nonzero vector to the same frame are equal or
opposite. -/
theorem CarriesFrame.eq_or_eq_neg {A B : SL(2, ℝ)} {z w : ℍ} {v d : ℂ}
    (hA : CarriesFrame A z v w d) (hB : CarriesFrame B z v w d) (hv : v ≠ 0) :
    A = B ∨ A = -B := by
  obtain ⟨hz, μ, hμ, hμv⟩ := hA.mul hB.inv
  have hd : ((((B⁻¹ * A) 1 0 : ℝ) : ℂ) * (z : ℂ) + (((B⁻¹ * A) 1 1 : ℝ) : ℂ)) ^ 2 =
      ((μ⁻¹ : ℝ) : ℂ) := by
    have h1 : (μ : ℂ) * ((((B⁻¹ * A) 1 0 : ℝ) : ℂ) * (z : ℂ) +
        (((B⁻¹ * A) 1 1 : ℝ) : ℂ)) ^ 2 = 1 :=
      mul_right_cancel₀ hv (by rw [one_mul]; exact hμv.symm)
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right h1
  rcases sl2_eq_one_or_neg_one_of_fix _ z hz μ⁻¹ (inv_pos.2 hμ) hd with h | h
  · exact Or.inl (inv_mul_eq_one.1 h).symm
  · refine Or.inr ?_
    have h2 := congrArg (fun x => B * x) h
    simpa using h2

/-- The matrix that carries the point `i`, with the direction of the positive real axis, to the
point `z` with the direction of angle `θ`: a rotation about `i`, followed by a dilation and a
translation. -/
noncomputable def frame (z : ℍ) (θ : ℝ) : SL(2, ℝ) :=
  trans z.re * dil (Real.log z.im / 2) * rot (θ / 2)

/-- The matrix of a point and an angle carries the point `i` to this point. -/
theorem frame_smul_I (z : ℍ) (θ : ℝ) : frame z θ • UpperHalfPlane.I = z := by
  apply UpperHalfPlane.ext
  rw [frame, mul_smul, mul_smul, rot_smul_I, trans_smul_coe, dil_smul_coe, UpperHalfPlane.coe_I]
  have h : Real.exp (2 * (Real.log z.im / 2)) = z.im := by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log z.im_pos]
  rw [h]
  apply Complex.ext <;> simp

/-- The matrix of a point `z` and an angle `θ` carries the point `i`, with the direction of the
positive real axis, to `z` with the direction of every vector of argument `θ`. -/
theorem carriesFrame_frame (z : ℍ) (θ : ℝ) {v : ℂ} {r : ℝ} (hr : 0 < r)
    (hv : v = r * Complex.exp (θ * Complex.I)) :
    CarriesFrame (frame z θ) UpperHalfPlane.I 1 z v := by
  refine ⟨frame_smul_I z θ, z.im / r, div_pos z.im_pos hr, ?_⟩
  have e10 : frame z θ 1 0 = -(Real.exp (-(Real.log z.im / 2)) * Real.sin (θ / 2)) := by
    simp [frame, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      trans_apply, dil_apply, rot_apply]
  have e11 : frame z θ 1 1 = Real.exp (-(Real.log z.im / 2)) * Real.cos (θ / 2) := by
    simp [frame, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      trans_apply, dil_apply, rot_apply]
  have hy : ((Real.exp (-(Real.log z.im / 2)) : ℝ) : ℂ) ^ 2 * (z.im : ℂ) = 1 := by
    have h1 : Real.exp (-(Real.log z.im / 2)) ^ 2 * z.im = 1 := by
      rw [← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * -(Real.log z.im / 2) = -Real.log z.im := by push_cast; ring
      rw [h2, Real.exp_neg, Real.exp_log z.im_pos, inv_mul_cancel₀ z.im_pos.ne']
    exact_mod_cast h1
  have hrot : ((Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I) ^ 2 *
      Complex.exp (θ * Complex.I) = 1 := by
    have h1 : (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I =
        Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    rw [h1, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have key : (-(((Real.exp (-(Real.log z.im / 2)) : ℝ) : ℂ) * (Real.sin (θ / 2) : ℂ)) *
      Complex.I + ((Real.exp (-(Real.log z.im / 2)) : ℝ) : ℂ) * (Real.cos (θ / 2) : ℂ)) ^ 2 *
      ((z.im : ℂ) * Complex.exp (θ * Complex.I)) = 1 := by
    calc _ = (((Real.exp (-(Real.log z.im / 2)) : ℝ) : ℂ) ^ 2 * (z.im : ℂ)) *
          (((Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I) ^ 2 *
            Complex.exp (θ * Complex.I)) := by ring
      _ = 1 := by rw [hy, hrot, one_mul]
  rw [e10, e11, hv, UpperHalfPlane.coe_I, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_mul]
  calc (1 : ℂ) = (-(((Real.exp (-(Real.log z.im / 2)) : ℝ) : ℂ) * (Real.sin (θ / 2) : ℂ)) *
        Complex.I + ((Real.exp (-(Real.log z.im / 2)) : ℝ) : ℂ) * (Real.cos (θ / 2) : ℂ)) ^ 2 *
        ((z.im : ℂ) * Complex.exp (θ * Complex.I)) * ((r : ℂ) / r) := by
        rw [key, div_self hr', one_mul]
    _ = _ := by ring

/-- A path of matrices of `SL(2, ℝ)` which at every time of the unit interval is equal or
opposite to a second path: the quotient of the two paths is the same at both ends. -/
theorem sl2_mul_inv_eq_of_eq_or_eq_neg {A B : ℝ → SL(2, ℝ)} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, A s = B s ∨ A s = -B s) :
    A 1 * (B 1)⁻¹ = A 0 * (B 0)⁻¹ := by
  have hρ : Continuous fun s : ℝ => max 0 (min 1 s) := by fun_prop
  have hmem : ∀ s : ℝ, max 0 (min 1 s) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpm : ∀ s ∈ Icc (0 : ℝ) 1, A s * (B s)⁻¹ = 1 ∨ A s * (B s)⁻¹ = -1 := by
    intro s hs
    rcases h s hs with e | e
    · exact Or.inl (by rw [e, mul_inv_cancel])
    · exact Or.inr (by rw [e, neg_mul, mul_inv_cancel])
  have hone := sl2_eq_one_of_path
    (fun s => A (max 0 (min 1 s)) * (B (max 0 (min 1 s)))⁻¹ * (A 0 * (B 0)⁻¹)⁻¹)
    (((hA.comp_continuous hρ hmem).mul (hB.comp_continuous hρ hmem).inv).mul continuous_const)
    (by simp) (fun s _ => by
      have h0 := hpm 0 (by simp)
      rcases hpm _ (hmem s) with e | e <;> rcases h0 with e0 | e0 <;> rw [e, e0] <;> simp)
  have h1 : max (0 : ℝ) (min 1 1) = 1 := by simp
  beta_reduce at hone
  rw [h1] at hone
  exact mul_inv_eq_one.1 hone

/-! ### Frame lifts -/

/-- The matrix `M` is obtained by following the field of directions `u` along the curve `c` of
the upper half-plane from time `a` to time `b`: there is a continuous path `g` in `SL(2, ℝ)`
with `g a = 1` and `g b = M` such that, for every `t` between `a` and `b`, the Möbius
transformation of `g t` carries the point `c a` to `c t` and the vector `u a` to a positive
multiple of `u t`. -/
def IsFrameLiftOn (c : ℝ → ℍ) (u : ℝ → ℂ) (a b : ℝ) (M : SL(2, ℝ)) : Prop :=
  ∃ g : ℝ → SL(2, ℝ), Continuous g ∧ g a = 1 ∧ g b = M ∧
    ∀ t ∈ Icc a b, CarriesFrame (g t) (c a) (u a) (c t) (u t)

/-- Following the direction of a curve (`Teichmuller.IsTangentLift`) is following its field of
velocities. -/
theorem isTangentLift_iff_isFrameLiftOn (c : ℝ → ℍ) (M : SL(2, ℝ)) :
    IsTangentLift c M ↔ IsFrameLiftOn c (deriv fun s => (c s : ℂ)) 0 1 M := by
  have key : ∀ (g : SL(2, ℝ)) (t : ℝ),
      (g • c 0 = c t ∧ ∃ μ : ℝ, 0 < μ ∧
        deriv (fun s => ((g • c s : ℍ) : ℂ)) 0 = μ * deriv (fun s => (c s : ℂ)) t) ↔
      CarriesFrame g (c 0) (deriv (fun s => (c s : ℂ)) 0) (c t)
        (deriv (fun s => (c s : ℂ)) t) := by
    intro g t
    refine and_congr Iff.rfl (exists_congr fun μ => and_congr Iff.rfl ?_)
    by_cases hd : DifferentiableAt ℝ (fun s => (c s : ℂ)) 0
    · exact deriv_sl2_smul_eq_iff g c hd μ _
    · have hd' : ¬DifferentiableAt ℝ (fun s => ((g • c s : ℍ) : ℂ)) 0 := by
        intro h
        apply hd
        have h2 := (hasDerivAt_sl2_smul g⁻¹ (fun s => g • c s) _ 0 h.hasDerivAt).differentiableAt
        simpa using h2
      have hne := pow_ne_zero 2 (sl2_denom_ne_zero g (c 0))
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']
      constructor
      · intro h
        rw [mul_right_comm, ← h, zero_mul]
      · intro h
        rw [mul_right_comm] at h
        exact (mul_eq_zero.1 h.symm).resolve_right hne |>.symm
  constructor
  · rintro ⟨g, hg, h0, h1, H⟩
    exact ⟨g, hg, h0, h1, fun t ht => (key (g t) t).1 (H t ht)⟩
  · rintro ⟨g, hg, h0, h1, H⟩
    exact ⟨g, hg, h0, h1, fun t ht => (key (g t) t).2 (H t ht)⟩

namespace IsFrameLiftOn

variable {c c' : ℝ → ℍ} {u u' : ℝ → ℂ} {a b d : ℝ} {M M' M₁ M₂ T : SL(2, ℝ)}

/-- A framed curve with a nonzero vector at the start has at most one frame lift. -/
theorem unique (hab : a ≤ b) (hu : u a ≠ 0) (h : IsFrameLiftOn c u a b M)
    (h' : IsFrameLiftOn c u a b M') : M = M' := by
  obtain ⟨g, hg, ha, hb, H⟩ := h
  obtain ⟨g', hg', ha', hb', H'⟩ := h'
  have hone := sl2_eq_one_of_path
    (fun s => (g (a + s * (b - a)))⁻¹ * g' (a + s * (b - a)))
    ((hg.comp (by fun_prop)).inv.mul (hg'.comp (by fun_prop))) (by simp [ha, ha'])
    (fun s hs => by
      have ht : a + s * (b - a) ∈ Icc a b :=
        ⟨by nlinarith [hs.1, sub_nonneg.2 hab], by nlinarith [hs.2, sub_nonneg.2 hab]⟩
      rcases (H' _ ht).eq_or_eq_neg (H _ ht) hu with e | e
      · exact Or.inl (by rw [e, inv_mul_cancel])
      · exact Or.inr (by rw [e, mul_neg, inv_mul_cancel]))
  have h1 : a + 1 * (b - a) = b := by ring
  beta_reduce at hone
  rw [h1, hb, hb'] at hone
  exact inv_mul_eq_one.1 hone

/-- The frame lift is equal or opposite to every matrix that carries the frame at the start to
the frame at the end. -/
theorem eq_or_eq_neg (h : IsFrameLiftOn c u a b M) (hab : a ≤ b) (hu : u a ≠ 0)
    (hT : CarriesFrame T (c a) (u a) (c b) (u b)) : M = T ∨ M = -T := by
  obtain ⟨g, -, -, hb, H⟩ := h
  rw [← hb]
  exact (H b ⟨hab, le_rfl⟩).eq_or_eq_neg hT hu

/-- The frame lift depends only on the curve between the two times and on the field of
directions there up to positive factors. -/
theorem congr (h : IsFrameLiftOn c u a b M) (hc : ∀ t ∈ Icc a b, c' t = c t)
    (hu : ∀ t ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ u' t = r * u t) : IsFrameLiftOn c' u' a b M := by
  obtain ⟨g, hg, ha, hb, H⟩ := h
  refine ⟨g, hg, ha, hb, fun t ht => ?_⟩
  have hat : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  obtain ⟨r, hr, e⟩ := hu a hat
  obtain ⟨s, hs, e'⟩ := hu t ht
  rw [hc a hat, hc t ht, e, e']
  exact (H t ht).pos_mul hr hs

/-- An increasing affine change of the parameter does not change the frame lift. -/
theorem comp_affine {p q : ℝ} (hq : 0 ≤ q)
    (h : IsFrameLiftOn c u (p + q * a) (p + q * b) M) :
    IsFrameLiftOn (fun s => c (p + q * s)) (fun s => u (p + q * s)) a b M := by
  obtain ⟨g, hg, ha, hb, H⟩ := h
  exact ⟨fun s => g (p + q * s), hg.comp (by fun_prop), ha, hb, fun s hs =>
    H _ ⟨add_le_add_right (mul_le_mul_of_nonneg_left hs.1 hq) p,
      add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hq) p⟩⟩

/-- Frame lifts multiply along a concatenation: following the field from `a` to `b` and then
from `b` to `d` gives the product of the two matrices, the later one on the left. -/
theorem trans (h₁ : IsFrameLiftOn c u a b M₁) (h₂ : IsFrameLiftOn c u b d M₂) (hab : a ≤ b)
    (hbd : b ≤ d) : IsFrameLiftOn c u a d (M₂ * M₁) := by
  obtain ⟨g₁, hg₁, ha₁, hb₁, H₁⟩ := h₁
  obtain ⟨g₂, hg₂, ha₂, hb₂, H₂⟩ := h₂
  refine ⟨fun t => if t ≤ b then g₁ t else g₂ t * M₁, ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le hg₁ (hg₂.mul continuous_const) continuous_id continuous_const ?_
    intro t ht
    rw [ht, hb₁, ha₂, one_mul]
  · simp [hab, ha₁]
  · by_cases h : d ≤ b
    · have hdb : d = b := le_antisymm h hbd
      subst hdb
      simp [hb₁, ← hb₂, ha₂]
    · simp [h, hb₂]
  · intro t ht
    by_cases h : t ≤ b
    · simp only [h, if_true]
      exact H₁ t ⟨ht.1, h⟩
    · simp only [h, if_false]
      have hb' := H₁ b ⟨hab, le_rfl⟩
      rw [hb₁] at hb'
      exact hb'.mul (H₂ t ⟨(not_le.1 h).le, ht.2⟩)

end IsFrameLiftOn

/-! ### Continuous fields of frames -/

/-- A continuous field of frames on a compact convex set, with nowhere vanishing vectors, has a
continuous lift to `SL(2, ℝ)`: a continuous field of matrices carrying the point `i`, with the
direction of the positive real axis, to the frames of the field. -/
theorem exists_continuousOn_carriesFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) {z : E → ℍ} {v : E → ℂ}
    (hz : ContinuousOn z K) (hv : ContinuousOn v K) (hv0 : ∀ p ∈ K, v p ≠ 0) :
    ∃ G : E → SL(2, ℝ), ContinuousOn G K ∧
      ∀ p ∈ K, CarriesFrame (G p) UpperHalfPlane.I 1 (z p) (v p) := by
  obtain ⟨φ, hφ, hφv⟩ := ContinuousLog.hasLogOn_of_isCompact_convex hK hconv hv hv0
  refine ⟨fun p => frame (z p) (φ p).im, ?_, fun p hp => ?_⟩
  · have k1 : ContinuousOn (fun p => (z p).re) K :=
      UpperHalfPlane.continuous_re.comp_continuousOn hz
    have k2 : ContinuousOn (fun p => Real.log (z p).im / 2) K :=
      ((UpperHalfPlane.continuous_im.comp_continuousOn hz).log
        fun p _ => (z p).im_pos.ne').div_const 2
    have k3 : ContinuousOn (fun p => (φ p).im / 2) K :=
      (Complex.continuous_im.comp_continuousOn hφ).div_const 2
    exact ((continuous_trans.comp_continuousOn k1).mul (continuous_dil.comp_continuousOn k2)).mul
      (continuous_rot.comp_continuousOn k3)
  · refine carriesFrame_frame _ _ (Real.exp_pos (φ p).re) ?_
    rw [hφv p hp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- Along a path in the domain of a continuous lift `G` of a field of frames, the frame lift is
the quotient of the values of `G` at the two ends of the path. -/
theorem isFrameLiftOn_of_continuousOn_carriesFrame {X : Type*} [TopologicalSpace X] {K : Set X}
    {z : X → ℍ} {v : X → ℂ} {G : X → SL(2, ℝ)} (hG : ContinuousOn G K)
    (h : ∀ p ∈ K, CarriesFrame (G p) UpperHalfPlane.I 1 (z p) (v p)) {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (hγK : ∀ t ∈ Icc a b, γ t ∈ K) :
    IsFrameLiftOn (fun t => z (γ t)) (fun t => v (γ t)) a b (G (γ b) * (G (γ a))⁻¹) := by
  have hρ : Continuous fun t : ℝ => max a (min b t) := by fun_prop
  have hmem : ∀ t : ℝ, max a (min b t) ∈ Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hid : ∀ t ∈ Icc a b, max a (min b t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  refine ⟨fun t => G (γ (max a (min b t))) * (G (γ a))⁻¹,
    (hG.comp_continuous (hγ.comp_continuous hρ hmem) fun t => hγK _ (hmem t)).mul
      continuous_const, ?_, ?_, fun t ht => ?_⟩
  · beta_reduce
    rw [hid a ⟨le_rfl, hab⟩, mul_inv_cancel]
  · beta_reduce
    rw [hid b ⟨hab, le_rfl⟩]
  · beta_reduce
    rw [hid t ht]
    exact (h _ (hγK a ⟨le_rfl, hab⟩)).inv.mul (h _ (hγK t ht))

/-- A continuous framed curve with nowhere vanishing vectors has a frame lift. -/
theorem exists_isFrameLiftOn {c : ℝ → ℍ} {u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hu0 : ∀ t ∈ Icc a b, u t ≠ 0) : ∃ M, IsFrameLiftOn c u a b M := by
  obtain ⟨G, hG, h⟩ := exists_continuousOn_carriesFrame isCompact_Icc (convex_Icc a b) hc hu hu0
  exact ⟨_, isFrameLiftOn_of_continuousOn_carriesFrame hG h (γ := id) hab continuousOn_id
    fun t ht => ht⟩

/-- The frame lifts of a continuous family of framed curves, with nowhere vanishing vectors,
form a continuous path of matrices. -/
theorem exists_continuous_isFrameLiftOn {c : ℝ → ℝ → ℍ} {u : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hu0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, u p.1 p.2 ≠ 0) :
    ∃ M : ℝ → SL(2, ℝ), Continuous M ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsFrameLiftOn (c s) (u s) a b (M s) := by
  obtain ⟨G, hG, h⟩ := exists_continuousOn_carriesFrame (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc a b)) hc hu hu0
  have hρ : Continuous fun s : ℝ => max 0 (min 1 s) := by fun_prop
  have hmem : ∀ s : ℝ, max 0 (min 1 s) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hid : ∀ s ∈ Icc (0 : ℝ) 1, max 0 (min 1 s) = s := fun s hs => by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hcont : ∀ t ∈ Icc a b, Continuous fun s : ℝ => G (max 0 (min 1 s), t) := fun t ht =>
    hG.comp_continuous (hρ.prodMk continuous_const) fun s => ⟨hmem s, ht⟩
  refine ⟨fun s => G (max 0 (min 1 s), b) * (G (max 0 (min 1 s), a))⁻¹,
    (hcont b ⟨hab, le_rfl⟩).mul (hcont a ⟨le_rfl, hab⟩).inv, fun s hs => ?_⟩
  beta_reduce
  rw [hid s hs]
  exact isFrameLiftOn_of_continuousOn_carriesFrame hG h (γ := fun t => (s, t)) hab
    (by fun_prop) fun t ht => ⟨hs, ht⟩

/-- Along a continuous family of framed curves whose end frames are related by a continuous
path of matrices `T s`, the quotient of the frame lift by `T s` does not change. -/
theorem IsFrameLiftOn.mul_inv_eq_of_homotopy {c : ℝ → ℝ → ℍ} {u : ℝ → ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hu0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, u p.1 p.2 ≠ 0) {T : ℝ → SL(2, ℝ)}
    (hTc : ContinuousOn T (Icc 0 1))
    (hT : ∀ s ∈ Icc (0 : ℝ) 1, CarriesFrame (T s) (c s a) (u s a) (c s b) (u s b))
    {M₀ M₁ : SL(2, ℝ)} (h₀ : IsFrameLiftOn (c 0) (u 0) a b M₀)
    (h₁ : IsFrameLiftOn (c 1) (u 1) a b M₁) : M₁ * (T 1)⁻¹ = M₀ * (T 0)⁻¹ := by
  obtain ⟨M, hM, HM⟩ := exists_continuous_isFrameLiftOn hab hc hu hu0
  have hua : ∀ s ∈ Icc (0 : ℝ) 1, u s a ≠ 0 := fun s hs => hu0 (s, a) ⟨hs, le_rfl, hab⟩
  have e₀ : M₀ = M 0 := h₀.unique hab (hua 0 (by simp)) (HM 0 (by simp))
  have e₁ : M₁ = M 1 := h₁.unique hab (hua 1 (by simp)) (HM 1 (by simp))
  rw [e₀, e₁]
  exact sl2_mul_inv_eq_of_eq_or_eq_neg hM.continuousOn hTc fun s hs =>
    (HM s hs).eq_or_eq_neg hab (hua s hs) (hT s hs)

/-- Along a continuous family of framed curves whose end frames are related by one and the same
matrix, the frame lift does not change. -/
theorem IsFrameLiftOn.eq_of_homotopy {c : ℝ → ℝ → ℍ} {u : ℝ → ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hu0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, u p.1 p.2 ≠ 0) {T : SL(2, ℝ)}
    (hT : ∀ s ∈ Icc (0 : ℝ) 1, CarriesFrame T (c s a) (u s a) (c s b) (u s b))
    {M₀ M₁ : SL(2, ℝ)} (h₀ : IsFrameLiftOn (c 0) (u 0) a b M₀)
    (h₁ : IsFrameLiftOn (c 1) (u 1) a b M₁) : M₀ = M₁ :=
  (mul_right_cancel
    (IsFrameLiftOn.mul_inv_eq_of_homotopy hab hc hu hu0 continuousOn_const hT h₀ h₁)).symm

/-- Two framed curves joined by a continuous family of framed curves whose end frames are
related by one and the same matrix have the same frame lifts. -/
theorem isFrameLiftOn_iff_of_homotopy {c : ℝ → ℝ → ℍ} {u : ℝ → ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hu0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, u p.1 p.2 ≠ 0) {T : SL(2, ℝ)}
    (hT : ∀ s ∈ Icc (0 : ℝ) 1, CarriesFrame T (c s a) (u s a) (c s b) (u s b))
    (M : SL(2, ℝ)) : IsFrameLiftOn (c 0) (u 0) a b M ↔ IsFrameLiftOn (c 1) (u 1) a b M := by
  obtain ⟨N, -, hN⟩ := exists_continuous_isFrameLiftOn hab hc hu hu0
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e := IsFrameLiftOn.eq_of_homotopy hab hc hu hu0 hT (hN 0 h0) (hN 1 h1)
  constructor
  · intro h
    rw [h.unique hab (hu0 (0, a) ⟨h0, le_rfl, hab⟩) (hN 0 h0), e]
    exact hN 1 h1
  · intro h
    rw [h.unique hab (hu0 (1, a) ⟨h1, le_rfl, hab⟩) (hN 1 h1), ← e]
    exact hN 0 h0

/-- A shift of the parameter carries the frame lifts of a framed curve to those of the shifted
framed curve. -/
theorem isFrameLiftOn_comp_add_iff {c : ℝ → ℍ} {u : ℝ → ℂ} (p a b : ℝ) (M : SL(2, ℝ)) :
    IsFrameLiftOn (fun s => c (p + s)) (fun s => u (p + s)) a b M ↔
      IsFrameLiftOn c u (p + a) (p + b) M := by
  constructor
  · rintro ⟨g, hg, ha, hb, H⟩
    refine ⟨fun s => g (s - p), hg.comp (by fun_prop), by simpa using ha, by simpa using hb,
      fun s hs => ?_⟩
    have h := H (s - p) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa using h
  · rintro ⟨g, hg, ha, hb, H⟩
    exact ⟨fun s => g (p + s), hg.comp (by fun_prop), ha, hb, fun s hs =>
      H _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

/-- Change of base point: for a continuous framed curve with nowhere vanishing vectors whose
frame at every time `t + 1` is the image of its frame at the time `t` by one and the same
matrix, following the field over any interval of length `1` gives the same matrix. -/
theorem isFrameLiftOn_add_one_iff {c : ℝ → ℍ} {u : ℝ → ℂ} (hc : Continuous c)
    (hu : Continuous u) (hu0 : ∀ t, u t ≠ 0) {T : SL(2, ℝ)}
    (hT : ∀ t, CarriesFrame T (c t) (u t) (c (t + 1)) (u (t + 1))) (p : ℝ) (M : SL(2, ℝ)) :
    IsFrameLiftOn c u p (p + 1) M ↔ IsFrameLiftOn c u 0 1 M := by
  have key := isFrameLiftOn_iff_of_homotopy (c := fun s t => c (s * p + t))
    (u := fun s t => u (s * p + t)) zero_le_one
    (hc.comp (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 * p + q.2)).continuousOn
    (hu.comp (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 * p + q.2)).continuousOn
    (fun _ _ => hu0 _) (T := T) (fun s _ => by
      have h := hT (s * p)
      simpa using h) M
  simp only [zero_mul, zero_add, one_mul] at key
  rw [key, isFrameLiftOn_comp_add_iff, add_zero]

end Teichmuller
