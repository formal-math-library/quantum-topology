/-
A radial scaling isotopy of the plane.
-/
import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A radial scaling isotopy of the plane

For `0 < c ≤ 1` and `0 < r < R` there is an isotopy of the plane, through diffeomorphisms that
move every point along its ray from the origin, which starts at the identity, is the identity
outside the disc of radius `R` at all times, and at time `1` is the homothety of ratio `c` on the
disc of radius `r`.

At time `t` the point `x` goes to `m • x`, where the factor `m` depends on `t` and on `‖x‖ ^ 2` and
is nondecreasing in `‖x‖ ^ 2`.  Such a radial map is strongly monotone, hence injective with
injective derivatives, and it is onto by the intermediate value theorem on each ray.

## Main results

* `PlaneIsotopy.inner_radial_sub_ge`: strong monotonicity of a radial map with nondecreasing
  factor.
* `PlaneIsotopy.exists_equiv_hasFDerivAt_of_le`: a differentiable map of a finite-dimensional
  space that expands distances has invertible derivatives.
* `PlaneIsotopy.exists_radial_isotopy`: the radial scaling isotopy.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace PlaneIsotopy

section Monotone

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A radial map `x ↦ m (‖x‖ ^ 2) • x` whose factor `m` is nondecreasing and at least `c` is
strongly monotone with constant `c`. -/
theorem inner_radial_sub_ge {m : ℝ → ℝ} {c : ℝ} (hm : Monotone m) (hc : ∀ u, c ≤ m u) (x y : F) :
    c * ‖y - x‖ ^ 2 ≤ ⟪m (‖y‖ ^ 2) • y - m (‖x‖ ^ 2) • x, y - x⟫ := by
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · have h := this y x (le_of_not_ge hxy)
    have e1 : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    have e2 : ⟪m (‖x‖ ^ 2) • x - m (‖y‖ ^ 2) • y, x - y⟫ =
        ⟪m (‖y‖ ^ 2) • y - m (‖x‖ ^ 2) • x, y - x⟫ := by
      rw [← neg_sub (m (‖y‖ ^ 2) • y), ← neg_sub y x, inner_neg_neg]
    rwa [e1, e2] at h
  have hab : m (‖x‖ ^ 2) ≤ m (‖y‖ ^ 2) := hm (pow_le_pow_left₀ (norm_nonneg x) hxy 2)
  have ha := hc (‖x‖ ^ 2)
  have hxy' := real_inner_le_norm x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  simp only [conj_trivial]
  set a := m (‖x‖ ^ 2)
  set b := m (‖y‖ ^ 2)
  have key : 0 ≤ (‖y‖ - ‖x‖) * ((b - c) * ‖y‖ - (a - c) * ‖x‖) := by
    apply mul_nonneg (sub_nonneg.2 hxy)
    nlinarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a - c) + (b - c)) (sub_nonneg.2 hxy')]

/-- A radial map whose factor is nondecreasing and at least `c > 0` expands distances by at least
the factor `c`. -/
theorem le_norm_radial_sub {m : ℝ → ℝ} {c : ℝ} (hm : Monotone m) (hc : ∀ u, c ≤ m u) (x y : F) :
    c * ‖y - x‖ ≤ ‖m (‖y‖ ^ 2) • y - m (‖x‖ ^ 2) • x‖ := by
  rcases eq_or_ne y x with rfl | hne
  · simp
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 := inner_radial_sub_ge hm hc x y
  have h2 := real_inner_le_norm (m (‖y‖ ^ 2) • y - m (‖x‖ ^ 2) • x) (y - x)
  have h3 : c * ‖y - x‖ * ‖y - x‖ ≤ ‖m (‖y‖ ^ 2) • y - m (‖x‖ ^ 2) • x‖ * ‖y - x‖ := by
    calc c * ‖y - x‖ * ‖y - x‖ = c * ‖y - x‖ ^ 2 := by ring
      _ ≤ _ := h1.trans h2
  exact le_of_mul_le_mul_right h3 hpos

/-- A radial map whose factor is nondecreasing and at least `c > 0` is injective. -/
theorem radial_injective {m : ℝ → ℝ} {c : ℝ} (hc0 : 0 < c) (hm : Monotone m) (hc : ∀ u, c ≤ m u) :
    Function.Injective fun x : F => m (‖x‖ ^ 2) • x := by
  intro x y hxy
  have h := le_norm_radial_sub hm hc x y
  simp only at hxy
  rw [hxy, sub_self, norm_zero] at h
  have h0 : ‖y - x‖ ≤ 0 := by
    by_contra hcon
    exact absurd h (not_le.2 (mul_pos hc0 (not_le.1 hcon)))
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm

/-- A radial map whose factor is continuous and at least `c > 0` is surjective. -/
theorem radial_surjective {m : ℝ → ℝ} {c : ℝ} (hc0 : 0 < c) (hmc : Continuous m)
    (hc : ∀ u, c ≤ m u) : Function.Surjective fun x : F => m (‖x‖ ^ 2) • x := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hg : Continuous fun s : ℝ => m (s ^ 2) * s := by fun_prop
  have hmem : ‖y‖ ∈ Set.Icc ((fun s : ℝ => m (s ^ 2) * s) 0)
      ((fun s : ℝ => m (s ^ 2) * s) (‖y‖ / c)) := by
    refine ⟨by simp, ?_⟩
    have h1 : c * (‖y‖ / c) ≤ m ((‖y‖ / c) ^ 2) * (‖y‖ / c) :=
      mul_le_mul_of_nonneg_right (hc _) (by positivity)
    have h2 : c * (‖y‖ / c) = ‖y‖ := by field_simp
    linarith
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ ‖y‖ / c by positivity)
    hg.continuousOn hmem
  have hgs' : m (s ^ 2) * s = ‖y‖ := hgs
  refine ⟨(s / ‖y‖) • y, ?_⟩
  have hn : ‖(s / ‖y‖) • y‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hy'.le), div_mul_cancel₀ _ hy'.ne']
  have h1 : m (s ^ 2) * (s / ‖y‖) = 1 := by
    rw [← mul_div_assoc, hgs', div_self hy'.ne']
  simp only [hn]
  rw [smul_smul, h1, one_smul]

/-- If a map of a normed space expands distances by at least a factor `c > 0`, then each of its
derivatives is injective. -/
theorem injective_of_hasFDerivAt_of_le {f : F → F} {f' : F →L[ℝ] F} {x : F} {c : ℝ} (hc : 0 < c)
    (hf : HasFDerivAt f f' x) (hle : ∀ y z, c * ‖y - z‖ ≤ ‖f y - f z‖) : Function.Injective f' := by
  refine (injective_iff_map_eq_zero f').2 fun v hv => ?_
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hγ : HasDerivAt (fun s : ℝ => f (x + s • v)) (f' v) 0 := by
    have hf' : HasFDerivAt f f' (x + (0 : ℝ) • v) := by simpa using hf
    exact hf'.comp_hasDerivAt 0 hline
  rw [hv] at hγ
  have hlim := hγ.tendsto_slope_zero
  have hnorm : Filter.Tendsto (fun s : ℝ => ‖s⁻¹ • (f (x + (0 + s) • v) - f (x + (0 : ℝ) • v))‖)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using hlim.norm
  have hge : ∀ᶠ s : ℝ in 𝓝[≠] 0,
      c * ‖v‖ ≤ ‖s⁻¹ • (f (x + (0 + s) • v) - f (x + (0 : ℝ) • v))‖ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    have h1 := hle (x + (0 + s) • v) (x + (0 : ℝ) • v)
    have h2 : x + (0 + s) • v - (x + (0 : ℝ) • v) = s • v := by
      rw [zero_add, zero_smul, add_zero, add_sub_cancel_left]
    rw [h2, norm_smul] at h1
    rw [norm_smul, norm_inv]
    have hs' : 0 < ‖s‖ := norm_pos_iff.2 hs0
    rw [le_inv_mul_iff₀ hs']
    linarith
  have h0 : c * ‖v‖ ≤ 0 := ge_of_tendsto hnorm hge
  have hv0 : ‖v‖ ≤ 0 := by
    by_contra hcon
    exact absurd h0 (not_le.2 (mul_pos hc (not_le.1 hcon)))
  exact norm_le_zero_iff.1 hv0

/-- If a differentiable map of a finite-dimensional normed space expands distances by at least a
factor `c > 0`, then each of its derivatives is a continuous linear equivalence. -/
theorem exists_equiv_hasFDerivAt_of_le [FiniteDimensional ℝ F] {f : F → F} {f' : F →L[ℝ] F} {x : F}
    {c : ℝ} (hc : 0 < c) (hf : HasFDerivAt f f' x) (hle : ∀ y z, c * ‖y - z‖ ≤ ‖f y - f z‖) :
    ∃ e : F ≃L[ℝ] F, HasFDerivAt f (e : F →L[ℝ] F) x := by
  have hinj : Function.Injective (f' : F →ₗ[ℝ] F) := injective_of_hasFDerivAt_of_le hc hf hle
  refine ⟨(LinearEquiv.ofInjectiveEndo (f' : F →ₗ[ℝ] F) hinj).toContinuousLinearEquiv, ?_⟩
  convert hf using 1
  ext v
  rfl

end Monotone

/-- The factor of the radial isotopy at time `t` and squared radius `u`: it is `1` at time `0` and
for `u ≥ R²`, and `c` at time `1` for `u ≤ r²`. -/
def radialFactor (c r R t u : ℝ) : ℝ :=
  (1 - Real.smoothTransition t * (1 - c)) +
    Real.smoothTransition t * (1 - c) * Real.smoothTransition ((u - r ^ 2) / (R ^ 2 - r ^ 2))

/-- The factor of the radial isotopy is at least `c`. -/
theorem le_radialFactor {c r R : ℝ} (hc1 : c ≤ 1) (t u : ℝ) : c ≤ radialFactor c r R t u := by
  have h1 := Real.smoothTransition.nonneg t
  have h1' := Real.smoothTransition.le_one t
  have h2 := Real.smoothTransition.nonneg ((u - r ^ 2) / (R ^ 2 - r ^ 2))
  have h3 : 0 ≤ Real.smoothTransition t * (1 - c) := mul_nonneg h1 (by linarith)
  unfold radialFactor
  nlinarith

/-- The factor of the radial isotopy is nondecreasing in the squared radius. -/
theorem monotone_radialFactor {c r R : ℝ} (hc1 : c ≤ 1) (hrR : r ^ 2 < R ^ 2) (t : ℝ) :
    Monotone (radialFactor c r R t) := by
  intro u v huv
  have h1 := Real.smoothTransition.nonneg t
  have h3 : 0 ≤ Real.smoothTransition t * (1 - c) := mul_nonneg h1 (by linarith)
  have h4 : (u - r ^ 2) / (R ^ 2 - r ^ 2) ≤ (v - r ^ 2) / (R ^ 2 - r ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h5 := Real.smoothTransition.monotone h4
  unfold radialFactor
  nlinarith

/-- The factor of the radial isotopy is continuous in the squared radius. -/
theorem continuous_radialFactor (c r R t : ℝ) : Continuous (radialFactor c r R t) := by
  unfold radialFactor
  exact continuous_const.add (continuous_const.mul
    (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)))

/-- At time `0` the factor of the radial isotopy is `1`. -/
theorem radialFactor_zero (c r R u : ℝ) : radialFactor c r R 0 u = 1 := by
  simp [radialFactor, Real.smoothTransition.zero]

/-- For squared radius at least `R ^ 2` the factor of the radial isotopy is `1`. -/
theorem radialFactor_of_le {c r R : ℝ} (hrR : r ^ 2 < R ^ 2) (t : ℝ) {u : ℝ} (hu : R ^ 2 ≤ u) :
    radialFactor c r R t u = 1 := by
  have h : 1 ≤ (u - r ^ 2) / (R ^ 2 - r ^ 2) := by
    rw [one_le_div (by linarith)]
    linarith
  rw [radialFactor, Real.smoothTransition.one_of_one_le h]
  ring

/-- At time `1` and for squared radius at most `r ^ 2` the factor of the radial isotopy is `c`. -/
theorem radialFactor_one_of_le {c r R : ℝ} (hrR : r ^ 2 < R ^ 2) {u : ℝ} (hu : u ≤ r ^ 2) :
    radialFactor c r R 1 u = c := by
  have h : (u - r ^ 2) / (R ^ 2 - r ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [radialFactor, Real.smoothTransition.zero_of_nonpos h, Real.smoothTransition.one]
  ring

/-- The radial isotopy `(t, x) ↦ m • x`, with `m` the factor at time `t` and squared radius
`‖x‖ ^ 2`, is smooth in `(t, x)`. -/
theorem contDiff_radialFactor_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c r R : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × F => radialFactor c r R q.1 (‖q.2‖ ^ 2) • q.2 := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ ∞ fun q : ℝ × F => Real.smoothTransition q.1 := hσ.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × F => ‖q.2‖ ^ 2 := contDiff_norm_sq ℝ |>.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun q : ℝ × F =>
      Real.smoothTransition ((‖q.2‖ ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2)) :=
    hσ.comp ((h2.sub contDiff_const).div_const _)
  have h4 : ContDiff ℝ ∞ fun q : ℝ × F => radialFactor c r R q.1 (‖q.2‖ ^ 2) := by
    unfold radialFactor
    exact (contDiff_const.sub (h1.mul contDiff_const)).add ((h1.mul contDiff_const).mul h3)
  exact h4.smul contDiff_snd

/-- The radial scaling isotopy of the plane.  For `0 < c ≤ 1` and `0 < r < R` there is a
diffeomorphism `G` of `ℝ × ℝ²` that preserves the first coordinate (the time), is the identity at
time `0` and, at all times, outside the closed disc of radius `R`, is the homothety of ratio `c` on
the closed disc of radius `r` at time `1`, and moves every point to a positive multiple of
itself. -/
theorem exists_radial_isotopy {c r R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hrR : r < R) :
    ∃ G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
        (ℝ × EuclideanSpace ℝ (Fin 2)),
      (∀ q, (G q).1 = q.1) ∧ (∀ x, G (0, x) = (0, x)) ∧
      (∀ t, ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, G (t, x) = (t, x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, G (1, x) = (1, c • x)) ∧
      ∀ t x, ∃ a : ℝ, 0 < a ∧ (G (t, x)).2 = a • x := by
  have hsq : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hrR hr.le (by norm_num)
  have hle : ∀ (t : ℝ) (y z : EuclideanSpace ℝ (Fin 2)),
      c * ‖y - z‖ ≤ ‖radialFactor c r R t (‖y‖ ^ 2) • y - radialFactor c r R t (‖z‖ ^ 2) • z‖ :=
    fun t y z => le_norm_radial_sub (monotone_radialFactor hc1 hsq t) (le_radialFactor hc1 t) z y
  obtain ⟨G, hG⟩ := exists_isotopy_of_bijective
    (h := fun t (x : EuclideanSpace ℝ (Fin 2)) => radialFactor c r R t (‖x‖ ^ 2) • x)
    (contDiff_radialFactor_smul c r R)
    (fun t => ⟨radial_injective hc (monotone_radialFactor hc1 hsq t) (le_radialFactor hc1 t),
      radial_surjective hc (continuous_radialFactor c r R t) (le_radialFactor hc1 t)⟩)
    (fun t x => by
      have hsmooth : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) =>
          radialFactor c r R t (‖x‖ ^ 2) • x :=
        (contDiff_radialFactor_smul c r R).comp (contDiff_const.prodMk contDiff_id)
      exact exists_equiv_hasFDerivAt_of_le hc
        ((hsmooth.differentiable (by simp)) x).hasFDerivAt (hle t))
  refine ⟨G, fun q => ?_, fun x => ?_, fun t x hx => ?_, fun x hx => ?_, fun t x => ?_⟩
  · obtain ⟨t, x⟩ := q
    rw [hG]
  · rw [hG, radialFactor_zero, one_smul]
  · rw [hG, radialFactor_of_le hsq, one_smul]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact pow_le_pow_left₀ (hr.le.trans hrR.le) hx.le 2
  · rw [hG, radialFactor_one_of_le hsq]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  · exact ⟨radialFactor c r R t (‖x‖ ^ 2), hc.trans_le (le_radialFactor hc1 t _), by rw [hG]⟩

end PlaneIsotopy
