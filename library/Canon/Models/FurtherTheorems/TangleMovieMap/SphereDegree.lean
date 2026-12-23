/-
The parity and the degree of a sphere, as a cobordism of tangles.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Models
import Canon.Models.FurtherTheorems.TangleMovie.DiscValues
import Canon.Models.FurtherTheorems.TangleMovieMap.RoundCircle

/-!
# The degree of a sphere

The cobordism `roundSphere`, in which a circle is born and dies, is a sphere: its two halves are the
disc `discMap`, run through in half the time.  So its parity is `0` and its degree `2 (n - 1)`.

## Main results

* `FurtherTheorems.TangleMovieMap.parityShift_roundSphere`
* `FurtherTheorems.TangleMovieMap.degreeShift_roundSphere`
-/

open Set AlgebraicTopology FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleMovieMap

open FurtherNotions.AnnularCobordism (sphere eulerCharacteristic_sphere isCompact_sphere)

theorem mem_surface_roundSphere {p : (ℝ × ℝ × ℝ) × ℝ} : p ∈ roundSphere.surface ↔
    p.1.2.1 = 0 ∧ (p.1.1 - 3) ^ 2 + (p.1.2.2 - 1 / 2) ^ 2 = sphereRadius p.2 := by
  constructor
  · exact fun h => (mem_flatSurface_roundFun p).1 h.1
  · rintro ⟨hy, h⟩
    refine ⟨(mem_flatSurface_roundFun p).2 ⟨hy, h⟩, subset_closure
      (mem_openBox_of_circle hy (h.le.trans (isSquaredRadius_sphereRadius.le _))), ?_⟩
    by_contra hp
    refine absurd (h ▸ sphereRadius_neg (t := p.2) ?_) (not_lt.2 (by positivity))
    by_contra! hp'
    exact hp ⟨by linarith, by linarith⟩

/-- The parametrization of the sphere by the unit sphere, whose two halves go to a disc each. -/
noncomputable def sphereMap (q : ℂ × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  ((discMap q.1).1, if q.2 ≤ 0 then (discMap q.1).2 / 2 else 1 - (discMap q.1).2 / 2)

theorem continuous_sphereMap : Continuous fun q : sphere => sphereMap q := by
  have h : Continuous fun q : sphere => discMap q.1.1 := continuous_discMap.comp (by fun_prop)
  refine (continuous_fst.comp h).prodMk (Continuous.if_le ((continuous_snd.comp h).div_const 2)
    (continuous_const.sub ((continuous_snd.comp h).div_const 2))
    (continuous_snd.comp continuous_subtype_val) continuous_const fun q hq => ?_)
  have h1 : ‖q.1.1‖ ^ 2 + q.1.2 ^ 2 = 1 := q.2
  have h2 : ‖q.1.1‖ = 1 := by
    rw [show q.1.2 = 0 from hq] at h1
    nlinarith [norm_nonneg q.1.1]
  show (1 + ‖q.1.1‖) / 2 / 2 = 1 - (1 + ‖q.1.1‖) / 2 / 2
  rw [h2]
  norm_num

/-- The surface is a sphere. -/
theorem nonempty_homeomorph_roundSphere : Nonempty (sphere ≃ₜ roundSphere.surface) := by
  have : CompactSpace sphere := isCompact_iff_compactSpace.1 isCompact_sphere
  refine nonempty_homeomorph_of_range_eq continuous_sphereMap ?_ (Set.ext fun p => ?_)
  · rintro ⟨⟨v, s⟩, hv : ‖v‖ ^ 2 + s ^ 2 = 1⟩ ⟨⟨w, t⟩, hw : ‖w‖ ^ 2 + t ^ 2 = 1⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hd : ∀ v, (discMap v).2 = (1 + ‖v‖) / 2 := fun _ => rfl
    have hv1 : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
    have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
    have key : (discMap v).2 = (discMap w).2 → v = w := fun e => discMap_injective (Prod.ext h1 e)
    simp only [sphereMap] at h2
    split_ifs at h2 with hs ht ht
    · obtain rfl := key (by linarith)
      obtain rfl : s = t := by nlinarith
      rfl
    · rw [hd, hd] at h2
      nlinarith
    · rw [hd, hd] at h2
      nlinarith
    · obtain rfl := key (by linarith)
      obtain rfl : s = t := by nlinarith
      rfl
  · have hd := fun p => Set.ext_iff.1 image_discMap p
    rw [mem_surface_roundSphere]
    constructor
    · rintro ⟨⟨⟨v, s⟩, hv : ‖v‖ ^ 2 + s ^ 2 = 1⟩, rfl⟩
      obtain ⟨hy, ht, h⟩ := (hd _).1
        ⟨v, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg v]), rfl⟩
      refine ⟨hy, h.trans ?_⟩
      simp only [sphereMap]
      split_ifs
      · rw [sphereRadius_of_le (by linarith [ht.2])]
        congr 1
        ring
      · rw [sphereRadius_of_ge (by linarith [ht.2])]
        congr 1
        ring
    · rintro ⟨hy, h⟩
      have h0 : ¬ (p.2 < 1 / 4 ∨ 3 / 4 < p.2) := fun h' =>
        (h ▸ sphereRadius_neg h').not_ge (by positivity)
      push Not at h0
      rcases le_or_gt p.2 (1 / 2) with ht | ht
      · obtain ⟨v, hv, e⟩ := (hd (p.1, 2 * p.2)).2 ⟨hy, ⟨by linarith, by linarith⟩, by
          rw [h, sphereRadius_of_le (by linarith)]⟩
        rw [mem_closedBall_zero_iff] at hv
        have hr : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
        refine ⟨⟨(v, -√(1 - ‖v‖ ^ 2)), ?_⟩, ?_⟩
        · show ‖v‖ ^ 2 + (-√(1 - ‖v‖ ^ 2)) ^ 2 = 1
          rw [neg_sq, Real.sq_sqrt hr, add_sub_cancel]
        · simp only [sphereMap, e]
          rw [if_pos (neg_nonpos.2 (Real.sqrt_nonneg _))]
          exact Prod.ext rfl (by simp)
      · obtain ⟨v, hv, e⟩ := (hd (p.1, 2 - 2 * p.2)).2 ⟨hy, ⟨by linarith, by linarith⟩, by
          rw [h, sphereRadius_of_ge (by linarith)]⟩
        have hv' : (1 + ‖v‖) / 2 = 2 - 2 * p.2 := congrArg Prod.snd e
        have hr : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
        refine ⟨⟨(v, √(1 - ‖v‖ ^ 2)), ?_⟩, ?_⟩
        · show ‖v‖ ^ 2 + √(1 - ‖v‖ ^ 2) ^ 2 = 1
          rw [Real.sq_sqrt hr.le, add_sub_cancel]
        · simp only [sphereMap, e]
          rw [if_neg (Real.sqrt_pos.2 hr).not_ge]
          exact Prod.ext rfl (by ring)

theorem parityShift_roundSphere : roundSphere.parityShift = 0 := by
  rw [TangleCobordism.parityShift_eq roundSphere fun i => i.elim0]
  simp

theorem degreeShift_roundSphere (n : ℕ) : roundSphere.degreeShift n = 2 * (n - 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_roundSphere
  rw [TangleCobordism.degreeShift, ← eulerCharacteristic_eq_of_homeomorph e,
    eulerCharacteristic_sphere]
  push_cast
  ring

end FurtherTheorems.TangleMovieMap
