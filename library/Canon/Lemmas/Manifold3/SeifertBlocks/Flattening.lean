/-
A coordinate on the pants of Seifert blocks in which the orbifold structure of the base is standard.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Profile
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Flattening the pants

The pants of Seifert blocks are mapped onto the plane without `0` and `1`. On the circle with
parameter `u` around an end of multiplicity `k` the map is radial, with the radius of
`Manifold3.SeifertBlocks.innerProfile` or `Manifold3.SeifertBlocks.outerProfile`; so for `u ≤ 0` the
coordinate at the end is a multiple of `e^(k u)` times the angle.

## Main results

* `Manifold3.SeifertBlocks.flatten`: the map.
* `Manifold3.SeifertBlocks.flatten_ring`: its values on the circles.
* `Manifold3.SeifertBlocks.bijOn_flatten`, `contDiffOn_flatten`, `bijective_fderiv_flatten`: it is
  a diffeomorphism onto the plane without `0` and `1`.
* `Manifold3.SeifertBlocks.contDiffOn_unflatten`: the inverse is smooth.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The change of the radius at an inner end. -/
def innerStretch (k r : ℝ) : ℝ :=
  if 8 * r ^ 2 < 1 then innerProfile k (innerLog r) else r

/-- The change of the radius at the outer end. -/
def outerStretch (k R : ℝ) : ℝ :=
  if 16 < 7 * R ^ 2 then outerProfile k (outerLog R) else R

/-- The displacement of a radial map about `c` with the profile `h`. -/
def radialShift (h : ℝ → ℝ) (c z : ℂ) : ℂ :=
  (((h ‖z - c‖ - ‖z - c‖) / ‖z - c‖ : ℝ) : ℂ) * (z - c)

/-- The pants flattened onto the plane without `0` and `1`. -/
def flatten (β : Fin 3 → ℤ) (z : ℂ) : ℂ :=
  ((4 / 3 : ℝ) : ℂ) * (z + radialShift (outerStretch (β 0)) 0 z +
    radialShift (innerStretch (β 1)) 0 z + radialShift (innerStretch (β 2)) ((3 / 4 : ℝ) : ℂ) z)

/-- The inverse of the flattening. -/
def unflatten (β : Fin 3 → ℤ) : ℂ → ℂ :=
  invFunOn (flatten β) domain

/-- The image of the circle with parameter `u` around the `i`-th end. -/
def flatCircle (β : Fin 3 → ℤ) (i : Fin 3) (u χ : ℝ) : ℂ :=
  ![((4 / 3 * outerProfile (β 0) u : ℝ) : ℂ) * Complex.exp ((χ : ℂ) * Complex.I),
    ((4 / 3 * innerProfile (β 1) u : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I),
    1 + ((4 / 3 * innerProfile (β 2) u : ℝ) : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I)] i

/-- The parts of the pants in which the circles around the ends run. -/
def NearEnd (i : Fin 3) (z : ℂ) : Prop :=
  ![16 < 7 * ‖z‖ ^ 2, 8 * ‖z‖ ^ 2 < 1, 8 * ‖z - ((3 / 4 : ℝ) : ℂ)‖ ^ 2 < 1] i

/-- A point of the unit circle has norm one. -/
theorem norm_exp_neg_mul_I (χ : ℝ) : ‖Complex.exp (-(χ : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- A number is its norm times the exponential of its argument. -/
theorem norm_mul_exp_neg_arg (w : ℂ) :
    (‖w‖ : ℂ) * Complex.exp (-((-w.arg : ℝ) : ℂ) * Complex.I) = w := by
  rw [Complex.ofReal_neg, neg_neg]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- A point near two ends is near one. -/
theorem NearEnd.eq {i j : Fin 3} {z : ℂ} (hi : NearEnd i z) (hj : NearEnd j z) : i = j := by
  have h1 := norm_add_le (z - ((3 / 4 : ℝ) : ℂ)) ((3 / 4 : ℝ) : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h1
  have h2 := norm_sub_le z (z - ((3 / 4 : ℝ) : ℂ))
  rw [sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h2
  have h0 := norm_nonneg z
  have h0' := norm_nonneg (z - ((3 / 4 : ℝ) : ℂ))
  revert i j
  simp only [NearEnd, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val]
  have hA : 16 < 7 * ‖z‖ ^ 2 → 3 / 2 < ‖z‖ := fun h => by nlinarith
  have hB : 8 * ‖z‖ ^ 2 < 1 → ‖z‖ < 3 / 8 := fun h => by nlinarith
  have hC : 8 * ‖z - ((3 / 4 : ℝ) : ℂ)‖ ^ 2 < 1 → ‖z - ((3 / 4 : ℝ) : ℂ)‖ < 3 / 8 :=
    fun h => by nlinarith
  refine ⟨⟨?_, ?_, ?_, trivial⟩, ⟨?_, ?_, ?_, trivial⟩, ⟨?_, ?_, ?_, trivial⟩, trivial⟩ <;>
    intro ha hb <;>
    first
      | trivial
      | (exfalso
         first
           | linarith [hA ha, hB hb] | linarith [hA ha, hC hb] | linarith [hB ha, hA hb]
           | linarith [hB ha, hC hb] | linarith [hC ha, hA hb] | linarith [hC ha, hB hb])

/-- Near an end every point of the pants lies on a circle around it. -/
theorem exists_ring_eq_of_nearEnd {i : Fin 3} {z : ℂ} (hz : z ∈ domain) (h : NearEnd i z) :
    ∃ u χ, ring i u χ = z := by
  have h4 : ‖z‖ < 4 := mem_ball_zero_iff.1 hz.1
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 fun h0 => hz.2 (Or.inl h0)
  have h34 : 0 < ‖z - ((3 / 4 : ℝ) : ℂ)‖ :=
    norm_pos_iff.2 fun h0 => hz.2 (Or.inr (sub_eq_zero.1 h0))
  revert i
  simp only [NearEnd, ring, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val, and_true]
  refine ⟨fun h => ⟨outerLog ‖z‖, z.arg, ?_⟩, fun h => ⟨innerLog ‖z‖, -z.arg, ?_⟩, fun h =>
    ⟨innerLog ‖z - ((3 / 4 : ℝ) : ℂ)‖, -(z - ((3 / 4 : ℝ) : ℂ)).arg, ?_⟩⟩
  · rw [outerRadius_outerLog h0 h4 h]
    exact Complex.norm_mul_exp_arg_mul_I z
  · rw [innerRadius_innerLog h0 h]
    exact norm_mul_exp_neg_arg z
  · rw [innerRadius_innerLog h34 h, norm_mul_exp_neg_arg]
    ring

/-- A radial displacement vanishes where the profile keeps the radius. -/
theorem radialShift_eq_zero {h : ℝ → ℝ} {c z : ℂ} (hh : h ‖z - c‖ = ‖z - c‖) :
    radialShift h c z = 0 := by
  simp [radialShift, hh]

/-- A radial map at the point of radius `ρ` and direction `e`. -/
theorem add_radialShift {h : ℝ → ℝ} {c e : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (he : ‖e‖ = 1) :
    c + (ρ : ℂ) * e + radialShift h c (c + (ρ : ℂ) * e) = c + ((h ρ : ℝ) : ℂ) * e := by
  rw [radialShift, add_sub_cancel_left, norm_mul, he, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, add_assoc, add_right_inj]
  push_cast
  have : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  field_simp
  ring

/-- Outside the disc of an inner end nothing changes. -/
theorem innerStretch_of_le (k : ℝ) {r : ℝ} (h : 1 ≤ 8 * r ^ 2) : innerStretch k r = r :=
  if_neg h.not_gt

/-- Inside the circle of the outer end nothing changes. -/
theorem outerStretch_of_le (k : ℝ) {R : ℝ} (h : 7 * R ^ 2 ≤ 16) : outerStretch k R = R :=
  if_neg h.not_gt

/-- The flattening turns the circles around the ends into circles. -/
theorem flatten_ring (β : Fin 3 → ℤ) (i : Fin 3) (u χ : ℝ) :
    flatten β (ring i u χ) = flatCircle β i u χ := by
  obtain ⟨hR, -⟩ := outerRadius_mem u
  obtain ⟨hρ, hρ'⟩ := innerRadius_mem u
  have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  set R : ℝ := outerRadius u
  set ρ : ℝ := innerRadius u
  set e := Complex.exp ((χ : ℂ) * Complex.I)
  set e' := Complex.exp (-(χ : ℂ) * Complex.I)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I χ
  have he' : ‖e'‖ = 1 := norm_exp_neg_mul_I χ
  have hRe : ‖(R : ℂ) * e‖ = R := norm_mul_exp (le_trans (by norm_num) hR.le) χ
  have hρe : ‖(ρ : ℂ) * e'‖ = ρ := by
    rw [norm_mul, he', mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hin : ∀ k : ℝ, innerStretch k ρ = innerProfile k u := fun k => by
    rw [innerStretch, if_pos (eight_mul_innerRadius_sq_lt u), innerLog_innerRadius]
  have hout : ∀ k : ℝ, outerStretch k R = outerProfile k u := fun k => by
    rw [outerStretch, if_pos (lt_seven_mul_outerRadius_sq u), outerLog_outerRadius]
  revert i
  simp only [flatten, flatCircle, ring, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, and_true]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := add_radialShift (h := outerStretch (β 0)) (c := 0) (e := e)
      (ρ := R) (by linarith) he
    rw [zero_add] at h0
    have h2 := norm_sub_norm_le ((R : ℂ) * e) ((3 / 4 : ℝ) : ℂ)
    rw [hRe, h34] at h2
    rw [h0, zero_add, hout, radialShift_eq_zero, radialShift_eq_zero]
    · push_cast
      ring
    · exact innerStretch_of_le _ (by nlinarith)
    · rw [sub_zero, hRe]
      exact innerStretch_of_le _ (by nlinarith)
  · have h0 := add_radialShift (h := innerStretch (β 1)) (c := 0) (e := e') hρ he'
    rw [zero_add] at h0
    have h2 := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) ((ρ : ℂ) * e')
    rw [hρe, h34, norm_sub_rev] at h2
    rw [radialShift_eq_zero (h := outerStretch (β 0)), add_zero, h0, zero_add, hin,
      radialShift_eq_zero]
    · push_cast
      ring
    · exact innerStretch_of_le _ (by nlinarith)
    · rw [sub_zero, hρe]
      exact outerStretch_of_le _ (by nlinarith)
  · have h0 := add_radialShift (h := innerStretch (β 2)) (c := ((3 / 4 : ℝ) : ℂ)) (e := e') hρ he'
    have h1 := norm_add_le ((3 / 4 : ℝ) : ℂ) ((ρ : ℂ) * e')
    rw [hρe, h34] at h1
    have h2 := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) (-((ρ : ℂ) * e'))
    rw [sub_neg_eq_add, norm_neg, hρe, h34] at h2
    rw [radialShift_eq_zero (h := outerStretch (β 0)),
      radialShift_eq_zero (h := innerStretch (β 1)), add_zero, add_zero, h0, hin]
    · push_cast
      ring
    · rw [sub_zero]
      exact innerStretch_of_le _ (by nlinarith)
    · rw [sub_zero]
      exact outerStretch_of_le _ (by nlinarith [norm_nonneg (((3 / 4 : ℝ) : ℂ) + (ρ : ℂ) * e')])

variable {β : Fin 3 → ℤ} (hβ : ∀ i, 0 < β i)

include hβ in
/-- The flattened circles are near the same end of the plane scaled by `3/4`. -/
theorem nearEnd_flatCircle (i : Fin 3) (u χ : ℝ) :
    NearEnd i (((3 / 4 : ℝ) : ℂ) * flatCircle β i u χ) := by
  have hk : ∀ j, (0 : ℝ) < β j := fun j => by exact_mod_cast hβ j
  have key : ∀ p : ℝ, 0 ≤ p → ∀ e : ℂ, ‖e‖ = 1 →
      ‖((3 / 4 : ℝ) : ℂ) * (((4 / 3 * p : ℝ) : ℂ) * e)‖ = p := fun p hp e he => by
    rw [norm_mul, norm_mul, he, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by positivity)]
    ring
  revert i
  simp only [NearEnd, flatCircle, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val, and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [key _ (outerProfile_mem (hk 0) u).1.le _ (Complex.norm_exp_ofReal_mul_I χ)]
    exact (outerProfile_mem (hk 0) u).2
  · rw [key _ (innerProfile_mem (hk 1) u).1.le _ (norm_exp_neg_mul_I χ)]
    exact (innerProfile_mem (hk 1) u).2
  · rw [mul_add, mul_one, add_sub_cancel_left,
      key _ (innerProfile_mem (hk 2) u).1.le _ (norm_exp_neg_mul_I χ)]
    exact (innerProfile_mem (hk 2) u).2

include hβ in
/-- The flattened circles avoid `0` and `1`. -/
theorem flatCircle_mem (i : Fin 3) (u χ : ℝ) : flatCircle β i u χ ∈ ({0, 1}ᶜ : Set ℂ) := by
  have hk : ∀ j, (0 : ℝ) < β j := fun j => by exact_mod_cast hβ j
  have h := nearEnd_flatCircle hβ i u χ
  have h0 : ∀ p : ℝ, 0 < p → ∀ e : ℂ, ‖e‖ = 1 → ((4 / 3 * p : ℝ) : ℂ) * e ≠ 0 := fun p hp e he =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (norm_ne_zero_iff.1 (by simp [he]))
  refine fun hmem => ?_
  have hn : NearEnd 1 (((3 / 4 : ℝ) : ℂ) * (0 : ℂ)) := by simp [NearEnd]
  have hn' : NearEnd 2 (((3 / 4 : ℝ) : ℂ) * (1 : ℂ)) := by simp [NearEnd]
  rcases hmem with he | he <;> rw [he] at h
  · obtain rfl := h.eq hn
    simp only [flatCircle, Matrix.cons_val] at he
    exact h0 _ (innerProfile_mem (hk 1) u).1 _ (norm_exp_neg_mul_I χ) he
  · obtain rfl := h.eq hn'
    replace he : flatCircle β 2 u χ = 1 := he
    simp only [flatCircle, Matrix.cons_val, add_eq_left] at he
    exact h0 _ (innerProfile_mem (hk 2) u).1 _ (norm_exp_neg_mul_I χ) he

/-- Away from the ends the flattening is a scaling. -/
theorem flatten_of_forall_not_nearEnd (β : Fin 3 → ℤ) {z : ℂ} (h : ∀ i, ¬NearEnd i z) :
    flatten β z = ((4 / 3 : ℝ) : ℂ) * z := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [NearEnd, Matrix.cons_val, not_lt] at h0 h1 h2
  rw [flatten, radialShift_eq_zero, radialShift_eq_zero, radialShift_eq_zero, add_zero, add_zero,
    add_zero]
  · exact innerStretch_of_le _ h2
  · exact innerStretch_of_le _ (by rwa [sub_zero])
  · exact outerStretch_of_le _ (by rwa [sub_zero])

include hβ in
/-- The flattening is injective on the pants. -/
theorem injOn_flatten : InjOn (flatten β) domain := by
  have hk : ∀ j, (0 : ℝ) < β j := fun j => by exact_mod_cast hβ j
  have hsc : ((3 / 4 : ℝ) : ℂ) * ((4 / 3 : ℝ) : ℂ) = 1 := by push_cast; norm_num
  have hout : ∀ z ∈ domain, ∀ i u χ, (∀ j, ¬NearEnd j z) →
      flatten β z ≠ flatten β (ring i u χ) := by
    intro z _ i u χ hz he
    rw [flatten_ring, flatten_of_forall_not_nearEnd β hz] at he
    have h := nearEnd_flatCircle hβ i u χ
    rw [← he, ← mul_assoc, hsc, one_mul] at h
    exact hz i h
  intro z hz w hw he
  by_cases hzn : ∃ i, NearEnd i z
  · obtain ⟨i, hi⟩ := hzn
    obtain ⟨u, χ, rfl⟩ := exists_ring_eq_of_nearEnd hz hi
    by_cases hwn : ∃ j, NearEnd j w
    · obtain ⟨j, hj⟩ := hwn
      obtain ⟨v, ψ, rfl⟩ := exists_ring_eq_of_nearEnd hw hj
      rw [flatten_ring, flatten_ring] at he
      have hnj := nearEnd_flatCircle hβ j v ψ
      rw [← he] at hnj
      obtain rfl := (nearEnd_flatCircle hβ i u χ).eq hnj
      have hn : ∀ p q : ℝ, 0 < p → 0 < q → ∀ e e' : ℂ, ‖e‖ = 1 → ‖e'‖ = 1 →
          ((4 / 3 * p : ℝ) : ℂ) * e = ((4 / 3 * q : ℝ) : ℂ) * e' → p = q ∧ e = e' := by
        intro p q hp hq e e' he1 he2 hpq
        have h := congrArg (‖·‖) hpq
        simp only [norm_mul, he1, he2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
          abs_of_pos hq, abs_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)] at h
        obtain rfl : p = q := by linarith
        exact ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) hpq⟩
      revert i
      simp only [ring, flatCircle, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Matrix.cons_val, and_true]
      refine ⟨fun _ _ _ he _ _ => ?_, fun _ _ _ he _ _ => ?_, fun _ _ _ he _ _ => ?_⟩
      · obtain ⟨hp, he'⟩ := hn _ _ (outerProfile_mem (hk 0) u).1 (outerProfile_mem (hk 0) v).1 _ _
          (Complex.norm_exp_ofReal_mul_I χ) (Complex.norm_exp_ofReal_mul_I ψ) he
        rw [(strictAnti_outerProfile (hk 0)).injective hp, he']
      · obtain ⟨hp, he'⟩ := hn _ _ (innerProfile_mem (hk 1) u).1 (innerProfile_mem (hk 1) v).1 _ _
          (norm_exp_neg_mul_I χ) (norm_exp_neg_mul_I ψ) he
        rw [(strictMono_innerProfile (hk 1)).injective hp, he']
      · obtain ⟨hp, he'⟩ := hn _ _ (innerProfile_mem (hk 2) u).1 (innerProfile_mem (hk 2) v).1 _ _
          (norm_exp_neg_mul_I χ) (norm_exp_neg_mul_I ψ) (add_left_cancel he)
        rw [(strictMono_innerProfile (hk 2)).injective hp, he']
    · exact absurd he.symm (hout w hw i u χ (not_exists.1 hwn))
  · by_cases hwn : ∃ j, NearEnd j w
    · obtain ⟨j, hj⟩ := hwn
      obtain ⟨v, ψ, rfl⟩ := exists_ring_eq_of_nearEnd hw hj
      exact absurd he (hout z hz j v ψ (not_exists.1 hzn))
    · rw [flatten_of_forall_not_nearEnd β (not_exists.1 hzn),
        flatten_of_forall_not_nearEnd β (not_exists.1 hwn)] at he
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) he

include hβ in
/-- The flattening maps the pants onto the plane without `0` and `1`. -/
theorem bijOn_flatten : BijOn (flatten β) domain {0, 1}ᶜ := by
  have hk : ∀ j, (0 : ℝ) < β j := fun j => by exact_mod_cast hβ j
  have hsc : ((4 / 3 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ) = 1 := by push_cast; norm_num
  refine ⟨fun z hz => ?_, injOn_flatten hβ, fun y hy => ?_⟩
  · by_cases hzn : ∃ i, NearEnd i z
    · obtain ⟨i, hi⟩ := hzn
      obtain ⟨u, χ, rfl⟩ := exists_ring_eq_of_nearEnd hz hi
      rw [flatten_ring]
      exact flatCircle_mem hβ i u χ
    · rw [flatten_of_forall_not_nearEnd β (not_exists.1 hzn)]
      rintro (h | h)
      · exact hz.2 (Or.inl ((mul_eq_zero.1 h).resolve_left
          (Complex.ofReal_ne_zero.2 (by norm_num))))
      · refine hz.2 (Or.inr ?_)
        calc z = ((3 / 4 : ℝ) : ℂ) * (((4 / 3 : ℝ) : ℂ) * z) := by
              rw [← mul_assoc, mul_comm _ ((4 / 3 : ℝ) : ℂ), hsc, one_mul]
          _ = _ := by rw [h, mul_one]
  · set w := ((3 / 4 : ℝ) : ℂ) * y
    have hw : ((4 / 3 : ℝ) : ℂ) * w = y := by rw [← mul_assoc, hsc, one_mul]
    have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (by norm_num)) fun h => hy (Or.inl h)
    have hw1 : w ≠ ((3 / 4 : ℝ) : ℂ) := fun h => hy (Or.inr (by
      rw [Set.mem_singleton_iff, ← hw, h, hsc]))
    by_cases hwn : ∃ i, NearEnd i w
    · obtain ⟨i, hi⟩ := hwn
      suffices h : ∃ u χ, flatCircle β i u χ = y by
        obtain ⟨u, χ, h⟩ := h
        exact ⟨ring i u χ, ring_mem_domain i u χ, (flatten_ring β i u χ).trans h⟩
      revert i
      simp only [NearEnd, flatCircle, Fin.forall_fin_succ, Fin.forall_fin_zero,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, and_true]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨u, hu⟩ := exists_outerProfile_eq (hk 0) (norm_pos_iff.2 hw0) h
        refine ⟨u, w.arg, ?_⟩
        rw [hu, Complex.ofReal_mul, mul_assoc, Complex.norm_mul_exp_arg_mul_I, hw]
      · obtain ⟨u, hu⟩ := exists_innerProfile_eq (hk 1) (norm_pos_iff.2 hw0) h
        refine ⟨u, -w.arg, ?_⟩
        rw [hu, Complex.ofReal_mul, mul_assoc, norm_mul_exp_neg_arg, hw]
      · obtain ⟨u, hu⟩ := exists_innerProfile_eq (hk 2) (norm_pos_iff.2 (sub_ne_zero.2 hw1)) h
        refine ⟨u, -(w - ((3 / 4 : ℝ) : ℂ)).arg, ?_⟩
        rw [hu, Complex.ofReal_mul, mul_assoc, norm_mul_exp_neg_arg, mul_sub, hw, hsc]
        ring
    · have hn := not_exists.1 hwn
      refine ⟨w, ⟨mem_ball_zero_iff.2 ?_, fun h => h.elim hw0 hw1⟩,
        (flatten_of_forall_not_nearEnd β hn).trans hw⟩
      have h0 := hn 0
      simp only [NearEnd, Matrix.cons_val, not_lt] at h0
      nlinarith [norm_nonneg w]

include hβ in
/-- The stretch of an inner end is smooth at positive radii, and is the identity near radii
outside the disc. -/
theorem contDiffAt_innerStretch (i : Fin 3) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ∞ (innerStretch (β i)) r ∧
      (1 ≤ 8 * r ^ 2 → innerStretch (β i) =ᶠ[𝓝 r] id) := by
  have hk : (0 : ℝ) < β i := by exact_mod_cast hβ i
  have hid : 1 ≤ 8 * r ^ 2 → innerStretch (β i) =ᶠ[𝓝 r] id := by
    intro h
    set r₀ := innerRadius (1 / (4 * (β i : ℝ)))
    have hr₀ : r₀ < r := by
      nlinarith [eight_mul_innerRadius_sq_lt (1 / (4 * (β i : ℝ))),
        (innerRadius_mem (1 / (4 * (β i : ℝ)))).1]
    filter_upwards [Ioi_mem_nhds hr₀] with s hs
    have hs0 : 0 < s := (innerRadius_mem _).1.trans hs
    rw [id, innerStretch]
    split_ifs with h8
    · have hle : 1 / (4 * (β i : ℝ)) ≤ innerLog s := by
        rw [← strictMono_innerRadius.le_iff_le, innerRadius_innerLog hs0 h8]
        exact le_of_lt hs
      rw [innerProfile_of_le hk hle, innerRadius_innerLog hs0 h8]
    · rfl
  refine ⟨?_, hid⟩
  rcases lt_or_ge (8 * r ^ 2) 1 with h | h
  · have he : innerStretch (β i) =ᶠ[𝓝 r] fun s => innerProfile (β i) (innerLog s) := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun s : ℝ => 8 * s ^ 2)
        continuous_const).mem_nhds h] with s hs
      rw [innerStretch, if_pos hs]
    refine ((contDiff_innerProfile _).contDiffAt.comp r ?_).congr_of_eventuallyEq he
    refine ((ContDiffAt.div (by fun_prop) (by fun_prop) (by linarith)).log ?_).div_const _
    exact (div_pos (by positivity) (by linarith)).ne'
  · exact contDiffAt_id.congr_of_eventuallyEq (hid h)

include hβ in
/-- The stretch of the outer end is smooth at the radii in `(0, 4)`, and is the identity near
radii inside the circle. -/
theorem contDiffAt_outerStretch {R : ℝ} (hR : 0 < R) (hR4 : R < 4) :
    ContDiffAt ℝ ∞ (outerStretch (β 0)) R ∧
      (7 * R ^ 2 ≤ 16 → outerStretch (β 0) =ᶠ[𝓝 R] id) := by
  have hk : (0 : ℝ) < β 0 := by exact_mod_cast hβ 0
  have hid : 7 * R ^ 2 ≤ 16 → outerStretch (β 0) =ᶠ[𝓝 R] id := by
    intro h
    have hR₀ : R < outerRadius (1 / (4 * (β 0 : ℝ))) := by
      nlinarith [lt_seven_mul_outerRadius_sq (1 / (4 * (β 0 : ℝ))),
        (outerRadius_mem (1 / (4 * (β 0 : ℝ)))).1]
    filter_upwards [Iio_mem_nhds hR₀, Ioi_mem_nhds hR] with s hs hs0
    rw [id, outerStretch]
    split_ifs with h7
    · have hs4 : s < 4 := lt_trans hs (outerRadius_mem _).2
      have hle : 1 / (4 * (β 0 : ℝ)) ≤ outerLog s := by
        rw [← strictAnti_outerRadius.le_iff_ge, outerRadius_outerLog hs0 hs4 h7]
        exact le_of_lt hs
      rw [outerProfile_of_le hk hle, outerRadius_outerLog hs0 hs4 h7]
    · rfl
  refine ⟨?_, hid⟩
  rcases lt_or_ge 16 (7 * R ^ 2) with h | h
  · have he : outerStretch (β 0) =ᶠ[𝓝 R] fun s => outerProfile (β 0) (outerLog s) := by
      filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun s : ℝ => 7 * s ^ 2)).mem_nhds h] with s hs
      rw [outerStretch, if_pos hs]
    refine ((contDiff_outerProfile _).contDiffAt.comp R ?_).congr_of_eventuallyEq he
    refine ((ContDiffAt.div (by fun_prop) (by fun_prop) (by linarith)).log ?_).div_const _
    exact (div_pos (by nlinarith) (by linarith)).ne'
  · exact contDiffAt_id.congr_of_eventuallyEq (hid h)

/-- A radial displacement is smooth off its centre where the profile is. -/
theorem contDiffAt_radialShift {h : ℝ → ℝ} {c z : ℂ} (hz : z ≠ c)
    (hh : ContDiffAt ℝ ∞ h ‖z - c‖) : ContDiffAt ℝ ∞ (radialShift h c) z := by
  have hn : ContDiffAt ℝ ∞ (fun w => ‖w - c‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hz)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (((hh.comp z hn).sub hn).div hn
    (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)))).mul (contDiffAt_id.sub contDiffAt_const)

include hβ in
/-- The flattening is smooth. -/
theorem contDiffAt_flatten {z : ℂ} (hz : z ∈ domain) : ContDiffAt ℝ ∞ (flatten β) z := by
  have h0 : z ≠ 0 := fun h => hz.2 (Or.inl h)
  have h1 : z ≠ ((3 / 4 : ℝ) : ℂ) := fun h => hz.2 (Or.inr h)
  have hp : 0 < ‖z - (0 : ℂ)‖ := by simpa using h0
  have h4 : ‖z - (0 : ℂ)‖ < 4 := by simpa using mem_ball_zero_iff.1 hz.1
  exact contDiffAt_const.mul (((contDiffAt_id.add
    (contDiffAt_radialShift h0 (contDiffAt_outerStretch hβ hp h4).1)).add
    (contDiffAt_radialShift h0 (contDiffAt_innerStretch hβ 1 hp).1)).add
    (contDiffAt_radialShift h1
      (contDiffAt_innerStretch hβ 2 (norm_pos_iff.2 (sub_ne_zero.2 h1))).1))

include hβ in
/-- Near points away from the ends the flattening is a scaling. -/
theorem flatten_eventuallyEq {z : ℂ} (hz : z ∈ domain) (h : ∀ i, ¬NearEnd i z) :
    flatten β =ᶠ[𝓝 z] fun w => ((4 / 3 : ℝ) : ℂ) * w := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [NearEnd, Matrix.cons_val, not_lt] at h0 h1 h2
  have hp : 0 < ‖z‖ := norm_pos_iff.2 fun h => hz.2 (Or.inl h)
  have hp1 : 0 < ‖z - ((3 / 4 : ℝ) : ℂ)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hz.2 (Or.inr h))
  have e0 := (continuous_norm.tendsto z).eventually
    ((contDiffAt_outerStretch hβ hp (mem_ball_zero_iff.1 hz.1)).2 h0)
  have e1 := (continuous_norm.tendsto z).eventually ((contDiffAt_innerStretch hβ 1 hp).2 h1)
  have e2 := ((continuous_id.sub continuous_const).norm.tendsto z).eventually
    ((contDiffAt_innerStretch hβ 2 hp1).2 h2)
  filter_upwards [e0, e1, e2] with w w0 w1 w2
  rw [flatten, radialShift_eq_zero, radialShift_eq_zero, radialShift_eq_zero, add_zero, add_zero,
    add_zero]
  · exact w2
  · simpa using w1
  · simpa using w0

/-- Polar coordinates about `c`, with the radius `p` and the angle `s χ`, have an injective
differential where `p` and its derivative are nonzero. -/
theorem exists_hasFDerivAt_polar {p : ℝ → ℝ} {p' s u χ : ℝ} {c : ℂ} (hp : HasDerivAt p p' u)
    (hp' : p' ≠ 0) (hp0 : p u ≠ 0) (hs : s ≠ 0) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ, Injective L ∧ HasFDerivAt
      (fun q : ℝ × ℝ => c + ((p q.1 : ℝ) : ℂ) * Complex.exp (((s * q.2 : ℝ) : ℂ) * Complex.I))
      L (u, χ) := by
  have hA := Complex.ofRealCLM.hasFDerivAt.comp (u, χ)
    (hp.hasFDerivAt.comp (f := Prod.fst) (u, χ) hasFDerivAt_fst)
  have hB := ((Complex.ofRealCLM.hasFDerivAt.comp (u, χ)
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((u, χ) : ℝ × ℝ))).const_mul s)).mul_const Complex.I).cexp
  refine ⟨_, (injective_iff_map_eq_zero _).2 fun q hq => ?_, (hA.mul hB).const_add c⟩
  obtain ⟨x, y⟩ := q
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, Function.comp_apply,
    smul_eq_mul] at hq
  set E := Complex.exp (((s * χ : ℝ) : ℂ) * Complex.I)
  have h : E * (((x * p' : ℝ) : ℂ) + ((p u * (s * y) : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [← hq]
    push_cast
    ring
  have hab := (mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _)
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
  exact Prod.ext ((mul_eq_zero.1 (by linarith : x * p' = 0)).resolve_right hp')
    ((mul_eq_zero.1 ((mul_eq_zero.1 (by linarith : p u * (s * y) = 0)).resolve_left hp0)
      ).resolve_left hs)

include hβ in
/-- The flattened circles are polar coordinates with injective differential. -/
theorem exists_hasFDerivAt_flatCircle (i : Fin 3) (u χ : ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ, Injective L ∧
      HasFDerivAt (fun q : ℝ × ℝ => flatCircle β i q.1 q.2) L (u, χ) := by
  have hk : ∀ j, (0 : ℝ) < β j := fun j => by exact_mod_cast hβ j
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    and_true]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d, hd, h⟩ := hasDerivAt_outerProfile (hk 0) u
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_polar (c := 0) (χ := χ) (h.const_mul (4 / 3 : ℝ))
      (mul_ne_zero (by norm_num) hd.ne)
      (mul_ne_zero (by norm_num) (outerProfile_mem (hk 0) u).1.ne') one_ne_zero
    exact ⟨L, hL, by simpa [flatCircle] using hL'⟩
  · obtain ⟨d, hd, h⟩ := hasDerivAt_innerProfile (hk 1) u
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_polar (c := 0) (χ := χ) (h.const_mul (4 / 3 : ℝ))
      (mul_ne_zero (by norm_num) hd.ne')
      (mul_ne_zero (by norm_num) (innerProfile_mem (hk 1) u).1.ne') (neg_ne_zero.2 one_ne_zero)
    exact ⟨L, hL, by simpa [flatCircle] using hL'⟩
  · obtain ⟨d, hd, h⟩ := hasDerivAt_innerProfile (hk 2) u
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_polar (c := 1) (χ := χ) (h.const_mul (4 / 3 : ℝ))
      (mul_ne_zero (by norm_num) hd.ne')
      (mul_ne_zero (by norm_num) (innerProfile_mem (hk 2) u).1.ne') (neg_ne_zero.2 one_ne_zero)
    exact ⟨L, hL, by simpa [flatCircle] using hL'⟩

/-- The circles around an end are differentiable in both variables. -/
theorem differentiableAt_ring (i : Fin 3) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => ring i q.1 q.2) p := by
  have hi : DifferentiableAt ℝ (fun q : ℝ × ℝ => innerRadius q.1) p :=
    ((hasDerivAt_innerRadius p.1).differentiableAt).comp p differentiableAt_fst
  have ho : DifferentiableAt ℝ (fun q : ℝ × ℝ => outerRadius q.1) p := by
    obtain ⟨d, -, h⟩ := exists_hasDerivAt_outerRadius p.1
    exact h.differentiableAt.comp p differentiableAt_fst
  revert i
  simp only [ring, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val, and_true]
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

include hβ in
/-- The differential of the flattening is bijective. -/
theorem bijective_fderiv_flatten {z : ℂ} (hz : z ∈ domain) :
    Bijective (fderiv ℝ (flatten β) z) := by
  by_cases hzn : ∃ i, NearEnd i z
  · obtain ⟨i, hi⟩ := hzn
    obtain ⟨u, χ, rfl⟩ := exists_ring_eq_of_nearEnd hz hi
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_flatCircle hβ i u χ
    have hc : HasFDerivAt (flatten β ∘ fun q : ℝ × ℝ => ring i q.1 q.2) _ (u, χ) :=
      ((contDiffAt_flatten hβ (ring_mem_domain i u χ)).differentiableAt (by simp)).hasFDerivAt.comp
        (u, χ) (differentiableAt_ring i (u, χ)).hasFDerivAt
    simp only [comp_def, flatten_ring] at hc
    have he := hc.unique hL'
    have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
      simp [Complex.finrank_real_complex]
    have hsurj : Surjective (fderiv ℝ (flatten β) (ring i u χ)) := fun y => by
      obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := (L : ℝ × ℝ →ₗ[ℝ] ℂ))).1 hL y
      refine ⟨fderiv ℝ (fun q : ℝ × ℝ => ring i q.1 q.2) (u, χ) x, ?_⟩
      exact (congrArg (fun F : ℝ × ℝ →L[ℝ] ℂ => F x) he).trans hx
    exact ⟨(LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (flatten β) (ring i u χ) : ℂ →ₗ[ℝ] ℂ))).2 hsurj, hsurj⟩
  · rw [(flatten_eventuallyEq hβ hz (not_exists.1 hzn)).fderiv_eq,
      fderiv_const_mul differentiableAt_id, fderiv_fun_id]
    have h0 : ((4 / 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num)
    exact ⟨fun x y h => mul_left_cancel₀ h0 h, fun y => ⟨y / ((4 / 3 : ℝ) : ℂ), by
      change ((4 / 3 : ℝ) : ℂ) * (y / ((4 / 3 : ℝ) : ℂ)) = y
      field_simp⟩⟩

include hβ in
/-- The flattening is smooth on the pants. -/
theorem contDiffOn_flatten : ContDiffOn ℝ ∞ (flatten β) domain :=
  fun _ hz => (contDiffAt_flatten hβ hz).contDiffWithinAt

include hβ in
/-- The inverse of the flattening is smooth. -/
theorem contDiffOn_unflatten : ContDiffOn ℝ ∞ (unflatten β) {0, 1}ᶜ := by
  rw [← (bijOn_flatten hβ).image_eq]
  exact (Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_domain (contDiffOn_flatten hβ)
    (injOn_flatten hβ) fun z hz => bijective_fderiv_flatten hβ hz).2

include hβ in
/-- The flattening of an inverse image. -/
theorem flatten_unflatten {y : ℂ} (hy : y ∈ ({0, 1}ᶜ : Set ℂ)) :
    unflatten β y ∈ domain ∧ flatten β (unflatten β y) = y := by
  have h : y ∈ flatten β '' domain := by rwa [(bijOn_flatten hβ).image_eq]
  exact ⟨invFunOn_mem h, invFunOn_eq h⟩

include hβ in
/-- The inverse of the flattening takes the flattened circles back. -/
theorem unflatten_flatCircle (i : Fin 3) (u χ : ℝ) :
    unflatten β (flatCircle β i u χ) = ring i u χ := by
  rw [← flatten_ring]
  exact (injOn_flatten hβ).leftInvOn_invFunOn (ring_mem_domain i u χ)

end Manifold3.SeifertBlocks
