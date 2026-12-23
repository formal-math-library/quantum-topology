/-
Increasing bijections of the unit interval with prescribed values.
-/
import Canon.Lemmas.Topology.ChordRescaling
import Mathlib.Data.Finset.Sort

/-!
# Increasing maps of the unit interval through given knots

Finitely many points of the open unit interval are moved to any points in the same order by an
increasing continuous map of the interval fixing both ends.

## Main results

* `Knots.exists_strictMonoOn_unitInterval`
-/

open Set

namespace Knots

/-- An increasing continuous bijection of the unit interval through given knots. -/
theorem exists_strictMonoOn_unitInterval {ι : Type*} [Finite ι] {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1)
    (hpq : ∀ i j, p i < p j → q i < q j) (hpq' : ∀ i j, p i = p j → q i = q j) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ i, φ (p i) = q i := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset ℝ := Finset.univ.image p
  let e := S.orderEmbOfFin rfl
  have hmem : ∀ j, ∃ i, p i = e j := fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (S.orderEmbOfFin_mem rfl j)
    exact ⟨i, hi⟩
  choose c hc using hmem
  have hp' : StrictMono fun j => 2 * p (c j) - 1 := fun j k h => by
    have := e.strictMono h
    simp only [hc]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left this zero_lt_two) _
  have hq' : StrictMono fun j => 2 * q (c j) - 1 := fun j k h => by
    have := hpq (c j) (c k) (by rw [hc, hc]; exact e.strictMono h)
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left this zero_lt_two) _
  obtain ⟨h0, h1, hmono, hval⟩ := interpolate_withEnds hp' hq'
    (fun j => ⟨by linarith [(hp (c j)).1], by linarith [(hp (c j)).2]⟩)
    fun j => ⟨by linarith [(hq (c j)).1], by linarith [(hq (c j)).2]⟩
  refine ⟨fun t => (interpolate (withEnds fun j => 2 * p (c j) - 1)
    (withEnds fun j => 2 * q (c j) - 1) (2 * t - 1) + 1) / 2,
    (((continuous_interpolate _ _).comp (by fun_prop)).add continuous_const).div_const _,
    fun x hx y hy hxy => ?_, by norm_num [h0], by norm_num [h1], fun i => ?_⟩
  · have := hmono (show 2 * x - 1 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.1], sub_le_iff_le_add.2
      ((two_mul _).trans_le (add_le_add hx.2 hx.2))⟩)
      (show 2 * y - 1 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hy.1], sub_le_iff_le_add.2
          ((two_mul _).trans_le (add_le_add hy.2 hy.2))⟩)
      (sub_lt_sub_right (mul_lt_mul_of_pos_left hxy zero_lt_two) _)
    simp only
    linarith
  · obtain ⟨j, hj⟩ : p i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem p (Finset.mem_univ i))
    have hpc : p (c j) = p i := (hc j).trans hj
    have := hval j
    rw [hpc, hpq' (c j) i hpc] at this
    simp only [this]
    ring

end Knots
