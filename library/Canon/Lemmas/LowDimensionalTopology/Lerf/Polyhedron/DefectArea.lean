/-
The area of a hyperbolic triangle is at most a multiple of its angle defect.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Klein
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Defect
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.VisualSphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The area of a triangle and its angle defect

A triangle of hyperbolic 3-space is the set of points whose vectors of the hyperboloid model are
nonnegative combinations of those of the three vertices. With one vertex at `(0, 1)` the spatial
part of the hyperboloid vector is a map that does not decrease distances, and it carries the
triangle into a rectangle of area a multiple of `√gram`. For short sides this is a multiple of
the defect. In general one halves the longest side: the defect is additive and the sum of the
three numbers `cosh - 1` of the sides drops by the factor `13/16`.

## Main definitions

* `LowDimensionalTopology.HyperbolicTriangle.triangle`: the triangle on three points.
* `LowDimensionalTopology.HyperbolicTriangle.triangleDefect`: its defect.

## Main results

* `LowDimensionalTopology.HyperbolicTriangle.triangle_eq_preimage_klein`: the convex hull in Klein
  coordinates.
* `LowDimensionalTopology.HyperbolicTriangle.gram_dist_nonneg`: the Gram quantity of three points.
* `LowDimensionalTopology.HyperbolicTriangle.hausdorffMeasure_triangle_le`: the area is at most `448` times
  the defect.
-/

open MeasureTheory Set Hyperbolic Hyperbolic.UpperHalfSpace Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.HyperbolicTriangle

/-- The triangle on three points. -/
def triangle (p q r : UpperHalfSpace) : Set UpperHalfSpace :=
  {u | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
    toHyperboloid u = α • toHyperboloid p + β • toHyperboloid q + γ • toHyperboloid r}

/-- The defect of the triangle on three points. -/
def triangleDefect (p q r : UpperHalfSpace) : ℝ :=
  defect (cosh (dist q r)) (cosh (dist p r)) (cosh (dist p q))

theorem triangle_rotate (p q r : UpperHalfSpace) : triangle q r p = triangle p q r := by
  ext u
  constructor <;> rintro ⟨α, β, γ, hα, hβ, hγ, h⟩
  · exact ⟨γ, α, β, hγ, hα, hβ, by rw [h]; abel⟩
  · exact ⟨β, γ, α, hβ, hγ, hα, by rw [h]; abel⟩

theorem triangle_swap (p q r : UpperHalfSpace) : triangle p r q = triangle p q r := by
  ext u
  constructor <;> rintro ⟨α, β, γ, hα, hβ, hγ, h⟩ <;>
    exact ⟨α, γ, β, hα, hγ, hβ, by rw [h]; abel⟩

theorem triangleDefect_rotate (p q r : UpperHalfSpace) :
    triangleDefect q r p = triangleDefect p q r := by
  simp only [triangleDefect, dist_comm r p, dist_comm q p]
  exact defect_rotate _ _ _

theorem triangleDefect_nonneg (p q r : UpperHalfSpace) : 0 ≤ triangleDefect p q r :=
  defect_nonneg (cosh_pos _).le (cosh_pos _).le (cosh_pos _).le

/-- An isometry carries a triangle into the triangle on the images of the vertices. -/
theorem image_triangle_subset (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p q r : UpperHalfSpace) :
    g '' triangle p q r ⊆ triangle (g p) (g q) (g r) := by
  rintro _ ⟨u, ⟨α, β, γ, hα, hβ, hγ, h⟩, rfl⟩
  refine ⟨α, β, γ, hα, hβ, hγ, sub_eq_zero.1 ?_⟩
  have h0 : toHyperboloid u -
      (α • toHyperboloid p + β • toHyperboloid q + γ • toHyperboloid r) = 0 := sub_eq_zero.2 h
  refine eq_zero_of_lorentz_timelike (lorentz_toHyperboloid_self (g p)) ?_ ?_
  · have e : lorentz (toHyperboloid u -
        (α • toHyperboloid p + β • toHyperboloid q + γ • toHyperboloid r)) (toHyperboloid p)
            = 0 := by
      rw [h0, map_zero, LinearMap.zero_apply]
    simpa [map_sub, map_add, map_smul, lorentz_toHyperboloid, g.dist_eq] using e
  · have e : lorentz (toHyperboloid u -
        (α • toHyperboloid p + β • toHyperboloid q + γ • toHyperboloid r)) (toHyperboloid u -
        (α • toHyperboloid p + β • toHyperboloid q + γ • toHyperboloid r)) = 0 := by
      rw [h0, map_zero]
    simpa [map_sub, map_add, map_smul, lorentz_toHyperboloid, g.dist_eq] using e

/-- The spatial part of a vector of the hyperboloid model. -/
private def spatial (u : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[toHyperboloid u 1, toHyperboloid u 2, toHyperboloid u 3]

private theorem time_eq (u : UpperHalfSpace) : toHyperboloid u 0 = cosh (dist basePoint u) := by
  have h := lorentz_toHyperboloid basePoint u
  rw [lorentz_apply, toHyperboloid_basePoint] at h
  simp at h
  linarith

private theorem inner_spatial (u w : UpperHalfSpace) :
    ⟪spatial u, spatial w⟫ =
      cosh (dist basePoint u) * cosh (dist basePoint w) - cosh (dist u w) := by
  have h := lorentz_toHyperboloid u w
  rw [lorentz_apply, time_eq, time_eq] at h
  simp [spatial, PiLp.inner_apply, Fin.sum_univ_three]
  linarith

private theorem norm_sq_spatial (u : UpperHalfSpace) :
    ‖spatial u‖ ^ 2 = cosh (dist basePoint u) ^ 2 - 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_spatial, dist_self, cosh_zero, sq]

private theorem dist_le_norm_sub_spatial (u w : UpperHalfSpace) :
    dist u w ≤ ‖spatial u - spatial w‖ := by
  have h := norm_sub_sq_real (spatial u) (spatial w)
  rw [norm_sq_spatial, norm_sq_spatial, inner_spatial] at h
  have h1 : 1 + dist u w ^ 2 / 2 ≤ cosh (dist u w) := by
    have h2 := cosh_two_mul (dist u w / 2)
    rw [cosh_sq, mul_div_cancel₀ _ two_ne_zero] at h2
    nlinarith [pow_le_pow_left₀ (by positivity) (self_le_sinh_iff.2 (by positivity :
      (0 : ℝ) ≤ dist u w / 2)) 2]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  nlinarith [sq_nonneg (cosh (dist basePoint u) - cosh (dist basePoint w))]

private theorem exists_spatial_eq (v : EuclideanSpace ℝ (Fin 3)) : ∃ u, spatial u = v := by
  obtain ⟨u, hu⟩ := exists_toHyperboloid_eq (X := ![√(1 + ‖v‖ ^ 2), v 0, v 1, v 2]) (by
    rw [lorentz_apply]
    simp [mul_self_sqrt, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      show 0 ≤ 1 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) by positivity]
    ring) (by simp; positivity)
  refine ⟨u, ?_⟩
  ext i
  fin_cases i <;> simp [spatial, hu]

private theorem exists_isometry_centre (p : UpperHalfSpace) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, g p = basePoint :=
  let ⟨_, _, _, h⟩ := exists_similarity_apply_eq p basePoint
  ⟨_, h⟩

/-- The Gram quantity of three points is nonnegative. -/
theorem gram_dist_nonneg (p q r : UpperHalfSpace) :
    0 ≤ gram (cosh (dist q r)) (cosh (dist p r)) (cosh (dist p q)) := by
  obtain ⟨g, hg⟩ := exists_isometry_centre p
  rw [← g.dist_eq q r, ← g.dist_eq p r, ← g.dist_eq p q, hg]
  have h := real_inner_mul_inner_self_le (spatial (g q)) (spatial (g r))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sq_spatial, norm_sq_spatial,
    inner_spatial] at h
  simp only [gram]
  nlinarith

private theorem hausdorffMeasure_centred_le {q r : UpperHalfSpace}
    (hle : ‖spatial r‖ ≤ ‖spatial q‖) :
    μH[2] (triangle basePoint q r) ≤
      ENNReal.ofReal (32 * √(gram (cosh (dist q r)) (cosh (dist basePoint r))
        (cosh (dist basePoint q)))) := by
  set y := spatial q with hy
  set z := spatial r with hz
  set l := ⟪y, z⟫ / ‖y‖ ^ 2 with hl
  set ρ := z - l • y with hρ
  set e₁ := ‖y‖⁻¹ • y
  set e₂ := ‖ρ‖⁻¹ • ρ
  have hy1 : ‖y‖ • e₁ = y := by
    rcases eq_or_ne y 0 with h | h
    · simp [e₁, h]
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  have hy2 : ‖ρ‖ • e₂ = ρ := by
    rcases eq_or_ne ρ 0 with h | h
    · simp [e₂, h]
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  have he : ∀ x : EuclideanSpace ℝ (Fin 3), ‖‖x‖⁻¹ • x‖ ≤ 1 := fun x => by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hl1 : |l| ≤ 1 := by
    rw [hl, abs_div, abs_of_nonneg (sq_nonneg ‖y‖)]
    refine div_le_one_of_le₀ ((abs_real_inner_le_norm _ _).trans ?_) (sq_nonneg _)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have harea : (‖y‖ * ‖ρ‖) ^ 2 =
      gram (cosh (dist q r)) (cosh (dist basePoint r)) (cosh (dist basePoint q)) := by
    have h1 : (‖y‖ * ‖ρ‖) ^ 2 = ‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫ ^ 2 := by
      rcases eq_or_ne y 0 with h | h
      · simp [h]
      · rw [mul_pow, hρ, norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm y z,
          mul_pow, Real.norm_eq_abs, sq_abs, hl]
        field_simp [norm_ne_zero_iff.2 h]
        ring
    rw [h1, hy, hz, norm_sq_spatial, norm_sq_spatial, inner_spatial]
    simp only [gram]
    ring
  choose f hf using exists_spatial_eq
  let φ : (Fin 2 → ℝ) → UpperHalfSpace := fun x => f (x 0 • e₁ + x 1 • e₂)
  have hφ : LipschitzWith 2 φ := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    refine (dist_le_norm_sub_spatial _ _).trans ?_
    rw [hf, hf, add_sub_add_comm, ← sub_smul, ← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [NNReal.coe_ofNat, two_mul]
    refine add_le_add
      ((norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (he y)).trans ?_))
      ((norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (he ρ)).trans ?_))
    · rw [← dist_eq_norm]; exact dist_le_pi_dist x x' 0
    · rw [← dist_eq_norm]; exact dist_le_pi_dist x x' 1
  set w : Fin 2 → ℝ := ![2 * ‖y‖, ‖ρ‖]
  have hsub : triangle basePoint q r ⊆ φ '' Icc (-w) w := by
    rintro u ⟨α, β, γ, hα, hβ, hγ, h⟩
    refine ⟨![(β + γ * l) * ‖y‖, γ * ‖ρ‖], ?_, toHyperboloid_injective ?_⟩
    · have hsum : α + β + γ ≤ 1 := by
        have h1 := lorentz_toHyperboloid_self u
        rw [h] at h1
        simp [map_add, map_smul, lorentz_toHyperboloid, dist_comm q basePoint,
          dist_comm r basePoint, dist_comm r q] at h1
        nlinarith [mul_le_mul_of_nonneg_left (one_le_cosh (dist basePoint q)) (mul_nonneg hα hβ),
          mul_le_mul_of_nonneg_left (one_le_cosh (dist basePoint r)) (mul_nonneg hα hγ),
          mul_le_mul_of_nonneg_left (one_le_cosh (dist q r)) (mul_nonneg hβ hγ)]
      have hγ1 : γ ≤ 1 := by linarith
      have hb : |β + γ * l| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hβ, abs_of_nonneg hγ]
        nlinarith [mul_le_mul hγ1 hl1 (abs_nonneg l) zero_le_one]
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      rw [mem_Icc, Pi.le_def, Pi.le_def]
      constructor <;> intro i <;> fin_cases i <;>
        simp [w] <;> nlinarith [norm_nonneg y, norm_nonneg ρ]
    · have hsp : spatial u = β • y + γ • z := by
        ext i
        fin_cases i <;>
          simp [spatial, y, z, h, toHyperboloid_basePoint, Matrix.vecHead, Matrix.vecTail]
      have hφu : spatial (φ ![(β + γ * l) * ‖y‖, γ * ‖ρ‖]) = spatial u := by
        rw [hf, hsp]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_smul, mul_smul, hy1, hy2, hρ]
        module
      have hd := dist_le_norm_sub_spatial (φ ![(β + γ * l) * ‖y‖, γ * ‖ρ‖]) u
      rw [hφu, sub_self, norm_zero] at hd
      rw [dist_eq_zero.1 (le_antisymm hd dist_nonneg)]
  refine (measure_mono hsub).trans ((hφ.hausdorffMeasure_image_le (by norm_num) _).trans ?_)
  have hvol : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin 2)
  rw [hvol, Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by
    simp [w]), ← harea, sqrt_sq (by positivity)]
  rw [show ((2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 4 by
    rw [ENNReal.rpow_two]; norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp [w]
  ring

/-- The area of every triangle is at most `32` times the root of its Gram quantity. -/
theorem hausdorffMeasure_triangle_le_sqrt_gram (p q r : UpperHalfSpace) :
    μH[2] (triangle p q r) ≤
      ENNReal.ofReal (32 * √(gram (cosh (dist q r)) (cosh (dist p r)) (cosh (dist p q)))) := by
  obtain ⟨g, hg⟩ := exists_isometry_centre p
  rw [← g.hausdorffMeasure_image 2, ← g.dist_eq q r, ← g.dist_eq p r, ← g.dist_eq p q, hg]
  refine (measure_mono (image_triangle_subset g p q r)).trans ?_
  rw [hg]
  rcases le_total ‖spatial (g r)‖ ‖spatial (g q)‖ with h | h
  · exact hausdorffMeasure_centred_le h
  · have h' := hausdorffMeasure_centred_le h
    rwa [triangle_swap, dist_comm, gram_swap] at h'

/-- Halving the side opposite the first vertex. -/
theorem exists_bisect {p q r : UpperHalfSpace} (hb : dist p r ≤ dist q r)
    (hc : dist p q ≤ dist q r) :
    ∃ m : UpperHalfSpace, triangle p q r ⊆ triangle p q m ∪ triangle p m r ∧
      triangleDefect p q m + triangleDefect p m r = triangleDefect p q r ∧
      16 * ((cosh (dist q m) - 1) + (cosh (dist p m) - 1) + (cosh (dist p q) - 1)) ≤
        13 * ((cosh (dist q r) - 1) + (cosh (dist p r) - 1) + (cosh (dist p q) - 1)) ∧
      16 * ((cosh (dist m r) - 1) + (cosh (dist p r) - 1) + (cosh (dist p m) - 1)) ≤
        13 * ((cosh (dist q r) - 1) + (cosh (dist p r) - 1) + (cosh (dist p q) - 1)) := by
  set a := cosh (dist q r) with ha
  set b := cosh (dist p r) with hbdef
  set c := cosh (dist p q) with hcdef
  have ha1 : 1 ≤ a := one_le_cosh _
  set s := √(2 * (1 + a)) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 2 * (1 + a) := sq_sqrt (by linarith)
  obtain ⟨m, hm⟩ := exists_toHyperboloid_eq
    (X := s⁻¹ • (toHyperboloid q + toHyperboloid r)) (by
      simp [map_add, map_smul, lorentz_toHyperboloid, dist_comm r q, ← ha]
      field_simp
      linarith) (by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact mul_pos (inv_pos.2 hs0)
        (add_pos (toHyperboloid_zero_pos q) (toHyperboloid_zero_pos r)))
  have hdist : ∀ x : UpperHalfSpace, cosh (dist x m) = (cosh (dist x q) + cosh (dist x r)) / s := by
    intro x
    have h := lorentz_toHyperboloid x m
    rw [hm] at h
    simp [map_add, lorentz_toHyperboloid] at h
    field_simp at h ⊢
    linarith
  have hqm : cosh (dist q m) = s / 2 := by
    rw [hdist, dist_self, cosh_zero, ← ha]
    field_simp
    linarith
  have hmr : cosh (dist m r) = s / 2 := by
    rw [dist_comm, hdist, dist_self, cosh_zero, dist_comm, ← ha]
    field_simp
    linarith
  have hpm : cosh (dist p m) = (b + c) / s := by
    rw [hdist, ← hbdef, ← hcdef, add_comm]
  have hb1 : 1 ≤ b := one_le_cosh _
  have hc1 : 1 ≤ c := one_le_cosh _
  refine ⟨m, ?_, ?_, ?_⟩
  · rintro u ⟨α, β, γ, hα, hβ, hγ, h⟩
    have hqr : toHyperboloid q + toHyperboloid r = s • toHyperboloid m := by
      rw [hm, smul_inv_smul₀ hs0.ne']
    rcases le_total γ β with hle | hle
    · refine Or.inl ⟨α, β - γ, γ * s, hα, sub_nonneg.2 hle, by positivity, ?_⟩
      rw [h, mul_smul, ← hqr]
      module
    · refine Or.inr ⟨α, β * s, γ - β, hα, by positivity, sub_nonneg.2 hle, ?_⟩
      rw [h, mul_smul, ← hqr]
      module
  · simp only [triangleDefect, hqm, hmr, hpm, ← ha, ← hbdef, ← hcdef]
    rw [defect_swap (s / 2) ((b + c) / s) b]
    exact defect_bisect ha1 hb1 hc1 (gram_dist_nonneg p q r) hs0 hs2
  · have hba : b ≤ a := cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg,
      abs_of_nonneg dist_nonneg])
    have hca : c ≤ a := cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg,
      abs_of_nonneg dist_nonneg])
    rw [hqm, hmr, hpm]
    have hs1 : 2 ≤ s := by nlinarith
    have key : ∀ v w : ℝ, 1 ≤ v → 1 ≤ w → v ≤ a → w ≤ a → v + w = b + c →
        16 * ((s / 2 - 1) + ((b + c) / s - 1) + (w - 1)) ≤
          13 * ((a - 1) + (v - 1) + (w - 1)) := by
      intro v w hv hw hva hwa hvw
      rw [← hvw]
      have e1 : s / 2 - 1 + ((v + w) / s - 1) = (s - 2) ^ 2 / (2 * s) + (v + w - 2) / s := by
        field_simp
        ring
      have e2 : (s - 2) ^ 2 / (2 * s) ≤ (a - 1) / 8 := by
        rw [div_le_iff₀ (by positivity), show a - 1 = (s ^ 2 - 4) / 2 by linarith]
        nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sq_nonneg (s - 3))]
      have e3 : (v + w - 2) / s ≤ (v + w - 2) / 2 :=
        div_le_div_of_nonneg_left (by linarith) two_pos hs1
      linarith
    refine ⟨key b c hb1 hc1 hba hca rfl, ?_⟩
    have h := key c b hc1 hb1 hca hba (add_comm c b)
    linarith

/-- **The area of a triangle is at most a multiple of its defect.** -/
theorem hausdorffMeasure_triangle_le (p q r : UpperHalfSpace) :
    μH[2] (triangle p q r) ≤ ENNReal.ofReal (448 * triangleDefect p q r) := by
  suffices H : ∀ n : ℕ, ∀ p q r : UpperHalfSpace,
      (cosh (dist q r) - 1) + (cosh (dist p r) - 1) + (cosh (dist p q) - 1) ≤ (16 / 13) ^ n →
      μH[2] (triangle p q r) ≤ ENNReal.ofReal (448 * triangleDefect p q r) by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      ((cosh (dist q r) - 1) + (cosh (dist p r) - 1) + (cosh (dist p q) - 1))
      (by norm_num : (1 : ℝ) < 16 / 13)
    exact H n p q r hn.le
  intro n
  induction n with
  | zero =>
    intro p q r h
    rw [pow_zero] at h
    have h1 := one_le_cosh (dist q r)
    have h2 := one_le_cosh (dist p r)
    have h3 := one_le_cosh (dist p q)
    refine (hausdorffMeasure_triangle_le_sqrt_gram p q r).trans (ENNReal.ofReal_le_ofReal ?_)
    have := sqrt_gram_le_defect h1 h2 h3 (by linarith) (by linarith) (by linarith)
      (gram_dist_nonneg p q r)
    rw [triangleDefect]
    linarith
  | succ n ih =>
    -- the case that the side opposite the first vertex is the longest
    have step : ∀ p q r : UpperHalfSpace, dist p r ≤ dist q r → dist p q ≤ dist q r →
        (cosh (dist q r) - 1) + (cosh (dist p r) - 1) + (cosh (dist p q) - 1) ≤
          (16 / 13) ^ (n + 1) →
        μH[2] (triangle p q r) ≤ ENNReal.ofReal (448 * triangleDefect p q r) := by
      intro p q r hb hc h
      obtain ⟨m, hsub, hdef, h1, h2⟩ := exists_bisect hb hc
      rw [pow_succ] at h
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [← hdef, mul_add, ENNReal.ofReal_add
        (mul_nonneg (by norm_num) (triangleDefect_nonneg _ _ _))
        (mul_nonneg (by norm_num) (triangleDefect_nonneg _ _ _))]
      exact add_le_add (ih p q m (by linarith)) (ih p m r (by linarith))
    intro p q r h
    rcases le_total (dist p r) (dist q r) with h1 | h1
    · rcases le_total (dist p q) (dist q r) with h2 | h2
      · exact step p q r h1 h2 h
      · rw [← triangle_rotate, ← triangleDefect_rotate, ← triangle_rotate, ← triangleDefect_rotate]
        refine step r p q (by rw [dist_comm r q]; linarith) (by rw [dist_comm r p]; linarith) ?_
        rw [dist_comm r q, dist_comm r p]
        linarith
    · rcases le_total (dist p q) (dist p r) with h2 | h2
      · rw [← triangle_rotate, ← triangleDefect_rotate]
        refine step q r p (by rw [dist_comm q p, dist_comm r p]; linarith)
          (by rw [dist_comm r p]; linarith) ?_
        rw [dist_comm q p, dist_comm r p]
        linarith
      · rw [← triangle_rotate, ← triangleDefect_rotate, ← triangle_rotate, ← triangleDefect_rotate]
        refine step r p q (by rw [dist_comm r q]; linarith) (by rw [dist_comm r p]; linarith) ?_
        rw [dist_comm r q, dist_comm r p]
        linarith

/-- In Klein coordinates a triangle is the convex hull of its vertices. -/
theorem triangle_eq_preimage_klein (p q r : UpperHalfSpace) :
    triangle p q r = klein ⁻¹' convexHull ℝ {klein p, klein q, klein r} := by
  have hsm : ∀ x : UpperHalfSpace, toHyperboloid x 0 • klein x = spatial x := fun x => by
    have := (toHyperboloid_zero_pos x).ne'
    ext i
    fin_cases i <;> simp [klein, spatial, mul_div_cancel₀, this]
  have hu' : ∀ x : UpperHalfSpace, 0 < toHyperboloid x 0 := toHyperboloid_zero_pos
  ext u
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, h⟩
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ ![α * toHyperboloid p 0, β * toHyperboloid q 0, γ * toHyperboloid r 0] i /
          toHyperboloid u 0 := by
      intro i _
      fin_cases i <;> simp <;> have := hu' p <;> have := hu' q <;> have := hu' r <;>
        have := hu' u <;> positivity
    rw [mem_preimage, show klein u = ∑ i, (![α * toHyperboloid p 0, β * toHyperboloid q 0,
        γ * toHyperboloid r 0] i / toHyperboloid u 0) • ![klein p, klein q, klein r] i from ?_]
    · refine (convex_convexHull ℝ _).sum_mem hw ?_ (fun i _ => ?_)
      · rw [← Finset.sum_div, div_eq_one_iff_eq (hu' u).ne', Fin.sum_univ_three]
        simp [h]
      · refine subset_convexHull ℝ _ ?_
        fin_cases i <;> simp
    · refine smul_right_injective _ (hu' u).ne' ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_add, smul_smul, mul_div_cancel₀ _ (hu' u).ne', hsm]
      simp only [mul_smul, hsm]
      ext i
      fin_cases i <;> simp [spatial, h]
  · intro hu
    have hsub : convexHull ℝ {klein p, klein q, klein r} ⊆ {v | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        0 ≤ c ∧ a + b + c = 1 ∧ v = a • klein p + b • klein q + c • klein r} := by
      refine convexHull_min ?_ ?_
      · rintro _ (rfl | rfl | rfl)
        exacts [⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨0, 0, 1, by simp⟩]
      · rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩ _ ⟨a', b', c', ha', hb', hc', hs', rfl⟩ x y hx hy
          hxy
        refine ⟨x * a + y * a', x * b + y * b', x * c + y * c', by positivity, by positivity,
          by positivity, by linear_combination x * hs + y * hs' + hxy, ?_⟩
        module
    obtain ⟨a, b, c, ha, hb, hc, hs, h⟩ := hsub hu
    have := hu' p
    have := hu' q
    have := hu' r
    have := hu' u
    refine ⟨toHyperboloid u 0 * a / toHyperboloid p 0, toHyperboloid u 0 * b / toHyperboloid q 0,
      toHyperboloid u 0 * c / toHyperboloid r 0, by positivity, by positivity, by positivity, ?_⟩
    have h' : spatial u = (toHyperboloid u 0 * a / toHyperboloid p 0) • spatial p +
        (toHyperboloid u 0 * b / toHyperboloid q 0) • spatial q +
        (toHyperboloid u 0 * c / toHyperboloid r 0) • spatial r := by
      rw [← hsm u, h, ← hsm p, ← hsm q, ← hsm r]
      simp only [smul_add, smul_smul, div_mul_cancel₀ _ (hu' _).ne']
    funext i
    fin_cases i
    · simp
      field_simp
      linear_combination -hs
    · simpa [spatial] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
    · simpa [spatial] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
    · simpa [spatial] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'

end LowDimensionalTopology.HyperbolicTriangle
