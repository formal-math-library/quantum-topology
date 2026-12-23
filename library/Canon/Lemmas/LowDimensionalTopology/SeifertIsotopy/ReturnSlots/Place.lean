/-
The place of a point of the dividing circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CutTimes

/-!
# Places on the dividing circle

The dividing circle of a level has two gaps, one on the lines of spots of either parity. Seen from
a strip, read the place of a point in the blown-up gap upwards on the left edge and downwards on
the right one, modulo a period. From the next strip the places are the negatives.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.dividingPlace`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_dividingPlace_succ`
* `Manifold3.SeifertIsotopy.LevelFrame.injOn_dividingPlace`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function

noncomputable section

namespace Manifold3.SeifertIsotopy

open Blowup

open Classical in
/-- The place in its gap of a point on a line of spots, seen from the strip `k`. -/
def stripPlace (k : ℤ) (z : ℂ) : ℝ :=
  Int.fract ((if ∃ m : ℤ, z.re = k / 2 + m then 1 else -1) *
    ((liftPoint z).2 - ⌊z.im⌋ - 3 / 4))

theorem stripPlace_add_lattice {z : ℂ} (hz : z ∉ spots) (k m n : ℤ) :
    stripPlace k (z + (m + n * Complex.I)) = stripPlace k z := by
  classical
  have hiff : (∃ l : ℤ, (z + (m + n * Complex.I)).re = k / 2 + l) ↔
      ∃ l : ℤ, z.re = k / 2 + l := by
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨fun ⟨l, h⟩ => ⟨l - m, by push_cast; linarith⟩,
      fun ⟨l, h⟩ => ⟨l + m, by push_cast; linarith⟩⟩
  simp only [stripPlace, hiff, liftPoint_add_int hz, show (z + (m + n * Complex.I)).im = z.im + n by
    simp, Int.floor_add_intCast]
  push_cast
  congr 2
  ring

/-- From the strip on an edge the place is read upwards on the left, downwards on the right. -/
theorem stripPlace_edge {k : ℤ} {r : Bool} {z : ℂ} (hz : z.re = edgeX k r) :
    stripPlace k z = Int.fract ((if r then -1 else 1) * ((liftPoint z).2 - ⌊z.im⌋ - 3 / 4)) := by
  classical
  unfold stripPlace
  cases r
  · rw [if_pos ⟨0, by simp [hz, edgeX_false]⟩]
    simp
  · rw [if_neg]
    · simp
    · rintro ⟨m, hm⟩
      rw [hz, edgeX_true] at hm
      have : ((2 * m - 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      have : 2 * m - 1 = 0 := by exact_mod_cast this
      omega

/-- From the next strip the place is the negative one. -/
theorem exists_stripPlace_succ {z : ℂ} {m : ℤ} (hz : z.re = m / 2) (k : ℤ) :
    ∃ n : ℤ, stripPlace (k + 1) z = -stripPlace k z + n := by
  classical
  have key : ∀ j : ℤ, (∃ l : ℤ, z.re = j / 2 + l) ↔ Even (m - j) := fun j => by
    rw [hz]
    refine ⟨fun ⟨l, h⟩ => ⟨l, ?_⟩, fun ⟨l, h⟩ => ⟨l, ?_⟩⟩
    · exact_mod_cast (show ((m - j : ℤ) : ℝ) = ((l + l : ℤ) : ℝ) by push_cast; linarith)
    · have : ((m - j : ℤ) : ℝ) = ((l + l : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith
  set g : ℝ := (liftPoint z).2 - ⌊z.im⌋ - 3 / 4
  have hiff : Even (m - (k + 1)) ↔ ¬Even (m - k) := by
    simp only [Int.even_sub, Int.even_add, Int.not_even_one, iff_false]
    tauto
  unfold stripPlace
  simp only [key]
  by_cases h : Even (m - k)
  · rw [if_pos h, if_neg (fun h' => hiff.1 h' h)]
    refine ⟨-⌊g⌋ - ⌊-g⌋, ?_⟩
    simp only [one_mul, neg_one_mul, Int.fract]
    push_cast
    ring
  · rw [if_neg h, if_pos (hiff.2 h)]
    refine ⟨-⌊g⌋ - ⌊-g⌋, ?_⟩
    simp only [one_mul, neg_one_mul, Int.fract]
    push_cast
    ring

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- The place of a point of the dividing circle, seen from the strip `k`. -/
def dividingPlace (k : ℤ) (x : M) : ℝ :=
  stripPlace k (invFunOn F.chart spotsᶜ x)

theorem dividingPlace_chart (k : ℤ) {z : ℂ} (hz : z ∉ spots) :
    F.dividingPlace k (F.chart z) = stripPlace k z := by
  have h : ∃ w ∈ (spotsᶜ : Set ℂ), F.chart w = F.chart z := ⟨z, hz, rfl⟩
  obtain ⟨m, n, hw⟩ := (F.chart_eq_iff z hz _ (invFunOn_mem h)).1 (invFunOn_eq h).symm
  rw [dividingPlace, hw, stripPlace_add_lattice hz]

/-- From the next strip the places are the negative ones. -/
theorem exists_dividingPlace_succ (k : ℤ) {x : M} (hx : x ∈ L) (hD : x ∉ D) (hD' : x ∈ D') :
    ∃ n : ℤ, F.dividingPlace (k + 1) x = -F.dividingPlace k x + n := by
  obtain ⟨z, hz, rfl⟩ := F.image_chart.ge ⟨hx, hD⟩
  obtain ⟨m, hm⟩ := (F.chart_mem_dividing z hz).1 hD'
  rw [F.dividingPlace_chart _ hz, F.dividingPlace_chart _ hz]
  exact exists_stripPlace_succ hm k

/-- **The place tells the point.** -/
theorem injOn_dividingPlace (k : ℤ) : InjOn (F.dividingPlace k) ((L \ D) ∩ D') := by
  rintro x ⟨hx, hxD'⟩ y ⟨hy, hyD'⟩ he
  obtain ⟨z, hz, rfl⟩ := F.image_chart.ge hx
  obtain ⟨w, hw, rfl⟩ := F.image_chart.ge hy
  rw [F.dividingPlace_chart k hz, F.dividingPlace_chart k hw] at he
  -- move both to the edges of the strip
  have key : ∀ {z : ℂ}, z ∉ spots → F.chart z ∈ D' → ∃ (z' : ℂ) (r : Bool), z' ∉ spots ∧
      F.chart z' = F.chart z ∧ z'.re = edgeX k r ∧ ⌊z'.im⌋ = 0 ∧
        stripPlace k z' = stripPlace k z := by
    intro z hz hd
    obtain ⟨j, hj⟩ := (F.chart_mem_dividing z hz).1 hd
    obtain ⟨m, r, hmr⟩ : ∃ (m : ℤ) (r : Bool), j + 2 * m = k + if r then 1 else 0 := by
      rcases Int.even_or_odd (k - j) with ⟨l, hl⟩ | ⟨l, hl⟩
      · exact ⟨l, false, by simp; omega⟩
      · exact ⟨l + 1, true, by simp; omega⟩
    have hre : (z + ((m : ℤ) + ((-⌊z.im⌋ : ℤ) : ℂ) * Complex.I)).re = edgeX k r := by
      rw [edgeX_eq, ← hmr]
      simp [hj]
      ring
    have hns : z + ((m : ℤ) + ((-⌊z.im⌋ : ℤ) : ℂ) * Complex.I) ∉ spots := fun ⟨a, b, ha, hb⟩ =>
      hz ⟨a - 2 * m, b + ⌊z.im⌋, by simp at ha ⊢; linarith, by simp at hb ⊢; linarith⟩
    refine ⟨_, r, hns, ((F.chart_eq_iff z hz _ hns).2 ⟨_, _, rfl⟩).symm, hre, ?_,
      stripPlace_add_lattice hz k _ _⟩
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> simp <;>
      linarith [Int.floor_le z.im, Int.lt_floor_add_one z.im]
  obtain ⟨z', r, hz', hzc, hzr, hzf, hzp⟩ := key hz hxD'
  obtain ⟨w', s, hw', hwc, hwr, hwf, hwp⟩ := key hw hyD'
  rw [← hzp, ← hwp, stripPlace_edge hzr, stripPlace_edge hwr] at he
  obtain ⟨g1, g2⟩ := liftPoint_sub_mem (hzr.trans (edgeX_eq k r))
    (isGap_of_notMem_spots (hzr.trans (edgeX_eq k r)) hz')
  obtain ⟨g3, g4⟩ := liftPoint_sub_mem (hwr.trans (edgeX_eq k s))
    (isGap_of_notMem_spots (hwr.trans (edgeX_eq k s)) hw')
  simp only [hzf, hwf, Int.cast_zero, sub_zero] at he g1 g2 g3 g4
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 he
  obtain ⟨rfl, h2⟩ : r = s ∧ (liftPoint z').2 = (liftPoint w').2 := by
    cases r <;> cases s <;> simp at hn
    all_goals
      have e1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
      have e2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
      obtain rfl : n = 0 := by omega
      push_cast at hn
      first
      | exact ⟨rfl, by linarith⟩
      | (exfalso; linarith)
  rw [← hzc, ← hwc]
  congr 1
  refine Complex.ext (hzr.trans hwr.symm) ?_
  rw [← collapse_liftPoint z', ← collapse_liftPoint w', hzr, hwr, h2]

end LevelFrame

end Manifold3.SeifertIsotopy

end
