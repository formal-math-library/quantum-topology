/-
The doubled triangle is a sphere.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Pillow
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The pillow is a sphere

The pillow is the boundary of a bounded convex set of space with inner points, the points between
its two sides.

## Main results

* `FundamentalShadowLink.Pillow.nonempty_homeomorph_sphere`: it is homeomorphic to the unit sphere.
-/

open Set Topology Metric

namespace FundamentalShadowLink.Pillow

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The barycentric coordinates of the projection to the plane of the triangle. -/
private noncomputable def coords (y : E3) : Fin 3 → ℝ :=
  ![1 / 3 + y 0, 1 / 3 + y 1, 1 / 3 - y 0 - y 1]

/-- The points between the sides of the pillow. -/
private def inside : Set E3 := {y | ∀ k, |y 2| ≤ coords y k}

private theorem continuous_coords (k : Fin 3) : Continuous fun y => coords y k := by
  unfold coords
  fin_cases k <;> simp <;> fun_prop

private theorem coords_combo (a b : ℝ) (y z : E3) (h : a + b = 1) (k : Fin 3) :
    coords (a • y + b • z) k = a * coords y k + b * coords z k := by
  obtain rfl : b = 1 - a := by linarith
  fin_cases k <;> simp [coords] <;> ring

private theorem convex_inside : Convex ℝ inside := by
  intro y hy z hz a b ha hb hab k
  rw [coords_combo a b y z hab]
  calc |(a • y + b • z) 2| ≤ |a * y 2| + |b * z 2| := by simpa using abs_add_le (a * y 2) (b * z 2)
    _ = a * |y 2| + b * |z 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hy k) ha) (mul_le_mul_of_nonneg_left (hz k) hb)

private theorem isClosed_inside : IsClosed inside := by
  simp only [inside, Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le (by fun_prop) (continuous_coords k)

private theorem mem_interior_inside {y : E3} (h : ∀ k, |y 2| < coords y k) :
    y ∈ interior inside := by
  refine mem_interior.2 ⟨{z | ∀ k, |z 2| < coords z k}, fun z hz k => (hz k).le, ?_, h⟩
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) (continuous_coords k)

private theorem zero_mem_interior : (0 : E3) ∈ interior inside :=
  mem_interior_inside fun k => by fin_cases k <;> simp [coords]

private theorem isBounded_inside : Bornology.IsBounded inside := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨3, fun y hy => ?_⟩
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  simp only [coords, Matrix.cons_val] at h0 h1 h2
  have h3 := abs_nonneg (y 2)
  have h4 : |y 0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h5 : |y 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : |y 2| ≤ 1 := by linarith
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]

private theorem mem_frontier_iff {y : E3} :
    y ∈ frontier inside ↔ y ∈ inside ∧ ∃ k, coords y k = |y 2| := by
  rw [isClosed_inside.frontier_eq, mem_sdiff]
  refine and_congr_right fun hy => ?_
  constructor
  · intro h
    by_contra! h'
    exact h (mem_interior_inside fun k => lt_of_le_of_ne (hy k) (h' k).symm)
  · rintro ⟨k, hk⟩ h
    have hc : Filter.Tendsto (fun t : ℝ => (1 + t) • y + (-t) • (0 : E3)) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun t : ℝ => (1 + t) • y + (-t) • (0 : E3) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht'⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 h)).and
      self_mem_nhdsWithin).exists
    have h1 := ht k
    rw [coords_combo _ _ _ _ (by ring), hk] at h1
    have h2 : coords 0 k = 1 / 3 := by fin_cases k <;> simp [coords]
    have h3 : ((1 + t) • y + (-t) • (0 : E3)) 2 = (1 + t) * y 2 := by simp
    have ht0 : (0 : ℝ) < t := ht'
    rw [h2, h3, abs_mul, abs_of_pos (by linarith)] at h1
    linarith

/-- **The pillow is a sphere.** -/
theorem nonempty_homeomorph_sphere : Nonempty (sphere (0 : E3) 1 ≃ₜ Pillow) := by
  obtain ⟨h, -, -, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_inside ⟨0, zero_mem_interior⟩ isBounded_inside
  let f : frontier inside ≃ₜ Pillow :=
    { toFun := fun y => ⟨(coords y, y.1 2), fun k => (mem_frontier_iff.1 y.2).1 k,
        (mem_frontier_iff.1 y.2).2, by simp [Fin.sum_univ_three, coords]; ring⟩
      invFun := fun x => ⟨!₂[x.1.1 0 - 1 / 3, x.1.1 1 - 1 / 3, x.1.2], by
        have h1 : coords !₂[x.1.1 0 - 1 / 3, x.1.1 1 - 1 / 3, x.1.2] = x.1.1 := by
          have := x.2.2.2
          rw [Fin.sum_univ_three] at this
          funext k
          fin_cases k
          · simp [coords]
          · simp [coords]
          · simp [coords]
            linarith
        refine mem_frontier_iff.2 ⟨fun k => ?_, ?_⟩
        · rw [h1]
          exact x.2.1 k
        · rw [h1]
          exact x.2.2.1⟩
      left_inv := fun y => by
        refine Subtype.ext ?_
        ext k
        fin_cases k <;> simp [coords]
      right_inv := fun x => by
        have := x.2.2.2
        rw [Fin.sum_univ_three] at this
        refine Subtype.ext (Prod.ext (funext fun k => ?_) rfl)
        fin_cases k
        · simp [coords]
        · simp [coords]
        · simp [coords]
          linarith
      continuous_toFun := (((continuous_pi continuous_coords).comp continuous_subtype_val).prodMk
        (by fun_prop)).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun x : Pillow => x.1 := continuous_subtype_val
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
        fin_cases k
        · exact ((continuous_apply 0).comp h1.fst).sub continuous_const
        · exact ((continuous_apply 1).comp h1.fst).sub continuous_const
        · exact h1.snd }
  exact ⟨((h.image _).trans (Homeomorph.setCongr hf)).symm.trans f⟩

end FundamentalShadowLink.Pillow
