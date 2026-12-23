/-
Images of pictures of a crossing under the radial and the axis-scaling isotopies of the plane.
-/
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Images of pictures under the radial and the axis-scaling isotopies

A *picture* is a subset of the plane that coincides with the cross `{x | x 0 = 0 ∨ x 1 = 0}`
outside the open disc of radius `2`.  The time-one map of an isotopy of the plane, given as a
diffeomorphism of `ℝ × ℝ²` that preserves the time, is a bijection of the plane.  If it is a
linear map on a closed disc, it maps the disc onto its linear image and the complement onto the
complement; and outside the disc a picture is the cross, which is preserved by a map that moves
every point along its ray, or that scales the two coordinates by positive factors.

## Main results

* `PlaneIsotopy.timeMap_injective`, `PlaneIsotopy.timeMap_surjective`: the time-`t` map of a
  time-preserving bijection of `ℝ × X` is a bijection of `X`.
* `PlaneIsotopy.image_eq_smul_of_radial`: a ray-preserving isotopy whose time-one map is the
  homothety of ratio `c` on the closed disc of radius `2` maps a picture `P` onto `c • P`.
* `PlaneIsotopy.image_smul_eq_of_axis_scaling`: an axis-preserving isotopy whose time-one map
  scales the axes by `a` and `b` on the closed disc of radius `r ≥ 2 * c` maps `c • P` onto its
  image under that scaling.
-/

open scoped Manifold ContDiff Pointwise

namespace PlaneIsotopy

section TimeMap

variable {X : Type*}

/-- The time-`t` map of a bijection of `ℝ × X` that preserves the time is injective. -/
theorem timeMap_injective (G : ℝ × X ≃ ℝ × X) (hG : ∀ q, (G q).1 = q.1) (t : ℝ) :
    Function.Injective fun x => (G (t, x)).2 := by
  intro x y h
  have h' : G (t, x) = G (t, y) := Prod.ext (by rw [hG, hG]) h
  simpa using G.injective h'

/-- The time-`t` map of a bijection of `ℝ × X` that preserves the time is surjective. -/
theorem timeMap_surjective (G : ℝ × X ≃ ℝ × X) (hG : ∀ q, (G q).1 = q.1) (t : ℝ) :
    Function.Surjective fun x => (G (t, x)).2 := by
  intro y
  obtain ⟨⟨s, x⟩, hq⟩ := G.surjective (t, y)
  have hs : s = t := by
    have h := hG (s, x)
    rw [hq] at h
    exact h.symm
  subst hs
  exact ⟨x, by simp [hq]⟩

end TimeMap

/-- A point of the plane outside the closed disc of radius `2 * c`, divided by `c > 0`, lies
outside the open disc of radius `2`. -/
theorem inv_smul_notMem_ball {c r : ℝ} (hc : 0 < c) (hcr : 2 * c ≤ r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :
    c⁻¹ • x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [Metric.mem_ball, dist_zero_right, not_lt, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hc), le_inv_mul_iff₀ hc]
  linarith

/-- A set of the plane that is the cross outside the open disc of radius `2`, scaled by `c > 0`,
is the cross outside the closed disc of radius `r ≥ 2 * c`. -/
theorem mem_smul_iff_of_notMem_closedBall {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, (x ∈ P ↔ x 0 = 0 ∨ x 1 = 0))
    {c r : ℝ} (hc : 0 < c) (hcr : 2 * c ≤ r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) :
    x ∈ c • P ↔ x 0 = 0 ∨ x 1 = 0 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', hP _ (inv_smul_notMem_ball hc hcr hx)]
  simp [hc.ne']

/-- A ray-preserving isotopy of the plane whose time-one map is the homothety of ratio `c` on the
closed disc of radius `2` carries a set that is the cross outside the open disc of radius `2`
onto its homothetic image. -/
theorem image_eq_smul_of_radial {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, (x ∈ P ↔ x 0 = 0 ∨ x 1 = 0))
    {c : ℝ} (hc : 0 < c)
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hG1 : ∀ q, (G q).1 = q.1)
    (hGc : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, G (1, x) = (1, c • x))
    (hGray : ∀ t x, ∃ a : ℝ, 0 < a ∧ (G (t, x)).2 = a • x) :
    (fun x => (G (1, x)).2) '' P = c • P := by
  have hinj : Function.Injective fun x => (G (1, x)).2 := timeMap_injective G.toEquiv hG1 1
  have hsurj : Function.Surjective fun x => (G (1, x)).2 := timeMap_surjective G.toEquiv hG1 1
  have hin : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, (G (1, x)).2 = c • x :=
    fun x hx => by rw [hGc x hx]
  -- points outside the disc go outside the scaled disc
  have hout : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      (G (1, x)).2 ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * c) := by
    intro x hx hgx
    apply hx
    have hmem : c⁻¹ • (G (1, x)).2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hgx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
      linarith
    have heq : (G (1, c⁻¹ • (G (1, x)).2)).2 = (G (1, x)).2 := by
      rw [hin _ hmem, smul_inv_smul₀ hc.ne']
    rw [← hinj heq]
    exact hmem
  ext y
  constructor
  · rintro ⟨x, hxP, rfl⟩
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    · change (G (1, x)).2 ∈ c • P
      rw [hin x hx]
      exact Set.smul_mem_smul_set hxP
    · have hxb : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
        fun h => hx (Metric.ball_subset_closedBall h)
      have hcross := (hP x hxb).1 hxP
      obtain ⟨a, ha, hax⟩ := hGray 1 x
      change (G (1, x)).2 ∈ c • P
      rw [mem_smul_iff_of_notMem_closedBall hP hc le_rfl (hout x hx), hax]
      simpa [ha.ne'] using hcross
  · intro hy
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, ?_, rfl⟩
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    · change (G (1, x)).2 ∈ c • P at hy
      rw [hin x hx] at hy
      exact (Set.smul_mem_smul_set_iff₀ hc.ne' _ _).1 hy
    · have hxb : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
        fun h => hx (Metric.ball_subset_closedBall h)
      obtain ⟨a, ha, hax⟩ := hGray 1 x
      change (G (1, x)).2 ∈ c • P at hy
      rw [mem_smul_iff_of_notMem_closedBall hP hc le_rfl (hout x hx), hax] at hy
      rw [hP x hxb]
      simpa [ha.ne'] using hy

/-- An axis-preserving isotopy of the plane whose time-one map is the scaling of the two axes by
`a` and `b` on the closed disc of radius `r` carries the homothetic image `c • P`, `2 * c ≤ r`, of
a set `P` that is the cross outside the open disc of radius `2`, onto its image under that
scaling. -/
theorem image_smul_eq_of_axis_scaling {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, (x ∈ P ↔ x 0 = 0 ∨ x 1 = 0))
    {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcr : 2 * c ≤ r)
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hG1 : ∀ q, (G q).1 = q.1)
    (hGr : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      (G (1, x)).2 0 = a * x 0 ∧ (G (1, x)).2 1 = b * x 1)
    (hGax : ∀ t x, ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (G (t, x)).2 0 = α * x 0 ∧
      (G (t, x)).2 1 = β * x 1) :
    (fun x => (G (1, x)).2) '' (c • P) =
      {x | (!₂[x 0 / a, x 1 / b] : EuclideanSpace ℝ (Fin 2)) ∈ c • P} := by
  have hinj : Function.Injective fun x => (G (1, x)).2 := timeMap_injective G.toEquiv hG1 1
  have hsurj : Function.Surjective fun x => (G (1, x)).2 := timeMap_surjective G.toEquiv hG1 1
  -- the inverse of the scaling, after the time-one map, is the identity on the disc
  have hin : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      (!₂[(G (1, x)).2 0 / a, (G (1, x)).2 1 / b] : EuclideanSpace ℝ (Fin 2)) = x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hGr x hx
    ext i
    fin_cases i
    · simp [h0, ha.ne']
    · simp [h1, hb.ne']
  -- points outside the disc go outside the scaled disc
  have hout : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      (!₂[(G (1, x)).2 0 / a, (G (1, x)).2 1 / b] : EuclideanSpace ℝ (Fin 2)) ∉
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro x hx hz
    apply hx
    obtain ⟨h0, h1⟩ := hGr _ hz
    have heq : (G (1, (!₂[(G (1, x)).2 0 / a, (G (1, x)).2 1 / b] :
        EuclideanSpace ℝ (Fin 2)))).2 = (G (1, x)).2 := by
      ext i
      fin_cases i
      · simp [h0, ha.ne', mul_div_cancel₀]
      · simp [h1, hb.ne', mul_div_cancel₀]
    rw [← hinj heq]
    exact hz
  ext y
  constructor
  · rintro ⟨x, hxP, rfl⟩
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
    · change (!₂[(G (1, x)).2 0 / a, (G (1, x)).2 1 / b] : EuclideanSpace ℝ (Fin 2)) ∈ c • P
      rw [hin x hx]
      exact hxP
    · have hcross := (mem_smul_iff_of_notMem_closedBall hP hc hcr hx).1 hxP
      obtain ⟨α, β, hα, hβ, h0, h1⟩ := hGax 1 x
      change (!₂[(G (1, x)).2 0 / a, (G (1, x)).2 1 / b] : EuclideanSpace ℝ (Fin 2)) ∈ c • P
      rw [mem_smul_iff_of_notMem_closedBall hP hc hcr (hout x hx)]
      simpa [h0, h1, hα.ne', hβ.ne', ha.ne', hb.ne'] using hcross
  · intro hy
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, ?_, rfl⟩
    change (!₂[(G (1, x)).2 0 / a, (G (1, x)).2 1 / b] : EuclideanSpace ℝ (Fin 2)) ∈ c • P at hy
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
    · rwa [hin x hx] at hy
    · obtain ⟨α, β, hα, hβ, h0, h1⟩ := hGax 1 x
      rw [mem_smul_iff_of_notMem_closedBall hP hc hcr (hout x hx)] at hy
      rw [mem_smul_iff_of_notMem_closedBall hP hc hcr hx]
      simpa [h0, h1, hα.ne', hβ.ne', ha.ne', hb.ne'] using hy

end PlaneIsotopy
