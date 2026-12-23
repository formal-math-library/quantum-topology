/-
The 2–3 move on the figure-eight complement keeps the truncation triangles.
-/
import Canon.Lemmas.ThreeDIndex.BipyramidHomeo

/-!
# The truncated corners under the 2–3 move

The homeomorphism between the spaces glued from two and from three tetrahedra carries the points
with a weight `2 / 3`, those of the truncation triangles, onto each other.

## Main results

* `TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid.bend_two_thirds`, `unbend_two_thirds`.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

private theorem middle_spec (u : Fin 5 → ℝ) :
    middle u ≤ u 1 ∧ middle u ≤ u 2 ∧ middle u ≤ u 3 :=
  middle_le u

private theorem middle_nonneg {u : Fin 5 → ℝ} (h : IsOldPoint u) : 0 ≤ middle u :=
  le_min (h.2.1 1).1 (le_min (h.2.1 2).1 (h.2.1 3).1)

private theorem le_newGauge (w : Fin 5 → ℝ) :
    (3 / 2 * w 1 ≤ newGauge w ∧ 3 / 2 * w 2 ≤ newGauge w ∧ 3 / 2 * w 3 ≤ newGauge w) ∧
      6 * w 0 - 3 ≤ newGauge w ∧ 6 * w 4 - 3 ≤ newGauge w := by
  simp [newGauge]

private theorem newGauge_le {w : Fin 5 → ℝ} {K : ℝ}
    (h1 : 3 / 2 * w 1 ≤ K ∧ 3 / 2 * w 2 ≤ K ∧ 3 / 2 * w 3 ≤ K)
    (h0 : 1 - 2 * w 0 ≤ K ∧ 6 * w 0 - 3 ≤ K) (h4 : 1 - 2 * w 4 ≤ K ∧ 6 * w 4 - 3 ≤ K) :
    newGauge w ≤ K := by
  simp only [newGauge, max_le_iff]
  exact ⟨h1, h0, h4⟩

/-- A weight `2 / 3` is kept by the slide to the three tetrahedra. -/
theorem bend_two_thirds {u : Fin 5 → ℝ} (h : IsOldPoint u) {i : Fin 5} (hi : u i = 2 / 3) :
    bend u i = 2 / 3 := by
  have hG : oldGauge u = 1 := by
    refine le_antisymm (oldGauge_mem h).2 ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;>
      simp [oldGauge, hi] <;> norm_num
  obtain ⟨hs, hb, h0⟩ := h
  obtain ⟨m1, m2, m3⟩ := middle_spec u
  have hm := middle_nonneg ⟨hs, hb, h0⟩
  rw [Fin.sum_univ_five] at hs
  have b0 := (hb 0).1
  have b4 := (hb 4).1
  have t0 : toNew u 0 = u 0 + 3 / 2 * middle u := rfl
  have t1 : toNew u 1 = u 1 - middle u := rfl
  have t2 : toNew u 2 = u 2 - middle u := rfl
  have t3 : toNew u 3 = u 3 - middle u := rfl
  have t4 : toNew u 4 = u 4 + 3 / 2 * middle u := rfl
  obtain ⟨⟨g1, g2, g3⟩, g0, g4⟩ := le_newGauge (toNew u)
  simp only [t0, t1, t2, t3, t4] at g0 g1 g2 g3 g4
  have hle : ∀ K : ℝ,
      (3 / 2 * (u 1 - middle u) ≤ K ∧ 3 / 2 * (u 2 - middle u) ≤ K ∧
        3 / 2 * (u 3 - middle u) ≤ K) →
      (1 - 2 * (u 0 + 3 / 2 * middle u) ≤ K ∧ 6 * (u 0 + 3 / 2 * middle u) - 3 ≤ K) →
      (1 - 2 * (u 4 + 3 / 2 * middle u) ≤ K ∧ 6 * (u 4 + 3 / 2 * middle u) - 3 ≤ K) →
      newGauge (toNew u) ≤ K := fun K a b c => newGauge_le (by rw [t1, t2, t3]; exact a)
        (by rw [t0]; exact b) (by rw [t4]; exact c)
  simp only [bend, slide, hG]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, newCentre_apply] at hi ⊢ <;>
    simp only [Fin.reduceEq, or_false, false_or, if_true, if_false, or_self, t0, t1, t2, t3, t4,
      zero_add, sub_zero] at ⊢
  · have e : u 4 = 0 := h0.resolve_left (by rw [hi]; norm_num)
    rw [show newGauge (toNew u) = 1 + 9 * middle u from le_antisymm
      (hle _ (by constructor <;> [linarith; constructor <;> linarith]) (by constructor <;> linarith)
        (by constructor <;> linarith)) (by linarith), hi]
    have : 1 + 9 * middle u ≠ 0 := by linarith
    field_simp
    ring
  · rw [show newGauge (toNew u) = 1 - 3 / 2 * middle u from le_antisymm
      (hle _ (by constructor <;> [linarith; constructor <;> linarith]) (by constructor <;> linarith)
        (by constructor <;> linarith)) (by linarith), hi]
    have : 1 - 3 / 2 * middle u ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_eq_iff this]
    ring
  · rw [show newGauge (toNew u) = 1 - 3 / 2 * middle u from le_antisymm
      (hle _ (by constructor <;> [linarith; constructor <;> linarith]) (by constructor <;> linarith)
        (by constructor <;> linarith)) (by linarith), hi]
    have : 1 - 3 / 2 * middle u ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_eq_iff this]
    ring
  · rw [show newGauge (toNew u) = 1 - 3 / 2 * middle u from le_antisymm
      (hle _ (by constructor <;> [linarith; constructor <;> linarith]) (by constructor <;> linarith)
        (by constructor <;> linarith)) (by linarith), hi]
    have : 1 - 3 / 2 * middle u ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_eq_iff this]
    ring
  · have e : u 0 = 0 := h0.resolve_right (by rw [hi]; norm_num)
    rw [show newGauge (toNew u) = 1 + 9 * middle u from le_antisymm
      (hle _ (by constructor <;> [linarith; constructor <;> linarith]) (by constructor <;> linarith)
        (by constructor <;> linarith)) (by linarith), hi]
    have : 1 + 9 * middle u ≠ 0 := by linarith
    field_simp
    ring

private theorem le_oldGauge (w : Fin 5 → ℝ) :
    (1 - 3 * w 1 ≤ oldGauge w ∧ 1 - 3 * w 2 ≤ oldGauge w ∧ 1 - 3 * w 3 ≤ oldGauge w) ∧
      (3 * w 1 - 1 ≤ oldGauge w ∧ 3 * w 2 - 1 ≤ oldGauge w ∧ 3 * w 3 - 1 ≤ oldGauge w) ∧
      3 / 2 * w 0 ≤ oldGauge w ∧ 3 / 2 * w 4 ≤ oldGauge w := by
  have a : 3 * |w 1 - 1 / 3| ≤ oldGauge w ∧ 3 * |w 2 - 1 / 3| ≤ oldGauge w ∧
      3 * |w 3 - 1 / 3| ≤ oldGauge w := by simp [oldGauge]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by simp [oldGauge], by simp [oldGauge]⟩ <;>
    linarith [le_abs_self (w 1 - 1 / 3), neg_abs_le (w 1 - 1 / 3), le_abs_self (w 2 - 1 / 3),
      neg_abs_le (w 2 - 1 / 3), le_abs_self (w 3 - 1 / 3), neg_abs_le (w 3 - 1 / 3)]

private theorem oldGauge_le {w : Fin 5 → ℝ} {K : ℝ}
    (hl : 1 - 3 * w 1 ≤ K ∧ 1 - 3 * w 2 ≤ K ∧ 1 - 3 * w 3 ≤ K)
    (hu : 3 * w 1 - 1 ≤ K ∧ 3 * w 2 - 1 ≤ K ∧ 3 * w 3 - 1 ≤ K)
    (h : 3 / 2 * w 0 ≤ K ∧ 3 / 2 * w 4 ≤ K) : oldGauge w ≤ K := by
  have key : ∀ x : ℝ, 1 - 3 * x ≤ K → 3 * x - 1 ≤ K → 3 * |x - 1 / 3| ≤ K := fun x a b => by
    rcases abs_cases (x - 1 / 3) with e | e <;> rw [e.1] <;> linarith
  simp only [oldGauge, max_le_iff]
  exact ⟨⟨key _ hl.1 hu.1, key _ hl.2.1 hu.2.1, key _ hl.2.2 hu.2.2⟩, h⟩

-- five cases of linear arithmetic in the five weights
set_option maxHeartbeats 400000 in
/-- A weight `2 / 3` is kept by the slide to the two tetrahedra. -/
theorem unbend_two_thirds {v : Fin 5 → ℝ} (h : IsNewPoint v) {i : Fin 5} (hi : v i = 2 / 3) :
    unbend v i = 2 / 3 := by
  have hH : newGauge v = 1 := by
    refine le_antisymm (newGauge_mem h).2 ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;>
      simp [newGauge, hi] <;> norm_num
  obtain ⟨hs, hb, h0⟩ := h
  rw [Fin.sum_univ_five] at hs
  have b1 := (hb 1).1
  have b2 := (hb 2).1
  have b3 := (hb 3).1
  have b0 := (hb 0).1
  have b4 := (hb 4).1
  have m0 := min_le_left (v 0) (v 4)
  have m4 := min_le_right (v 0) (v 4)
  have hm : 0 ≤ min (v 0) (v 4) := le_min b0 b4
  have hz : min (v 0) (v 4) = v 0 ∨ min (v 0) (v 4) = v 4 := min_choice _ _
  have t0 : toOld v 0 = v 0 - min (v 0) (v 4) := rfl
  have t1 : toOld v 1 = v 1 + 2 / 3 * min (v 0) (v 4) := rfl
  have t2 : toOld v 2 = v 2 + 2 / 3 * min (v 0) (v 4) := rfl
  have t3 : toOld v 3 = v 3 + 2 / 3 * min (v 0) (v 4) := rfl
  have t4 : toOld v 4 = v 4 - min (v 0) (v 4) := rfl
  generalize hμ : min (v 0) (v 4) = μ at m0 m4 hm hz t0 t1 t2 t3 t4
  obtain ⟨⟨l1, l2, l3⟩, ⟨u1, u2, u3⟩, g0, g4⟩ := le_oldGauge (toOld v)
  simp only [t0, t1, t2, t3, t4] at l1 l2 l3 u1 u2 u3 g0 g4
  have hle : ∀ K : ℝ,
      (1 - 3 * toOld v 1 ≤ K ∧ 1 - 3 * toOld v 2 ≤ K ∧ 1 - 3 * toOld v 3 ≤ K) →
      (3 * toOld v 1 - 1 ≤ K ∧ 3 * toOld v 2 - 1 ≤ K ∧ 3 * toOld v 3 - 1 ≤ K) →
      (3 / 2 * toOld v 0 ≤ K ∧ 3 / 2 * toOld v 4 ≤ K) → oldGauge (toOld v) ≤ K :=
    fun K => oldGauge_le
  simp only [t0, t1, t2, t3, t4] at hle
  simp only [unbend, slide, hH]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, oldCentre_apply] at hi ⊢ <;>
    simp only [Fin.reduceEq, or_false, false_or, if_true, if_false, or_self, t0, t1, t2, t3, t4,
      zero_add, sub_zero] at ⊢
  · have hv : μ = v 4 := by rcases hz with e | e <;> linarith
    rw [show oldGauge (toOld v) = 1 - 3 / 2 * μ from le_antisymm
      (hle _ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩) (by linarith), hi]
    have : 1 - 3 / 2 * μ ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_eq_iff this]
    ring
  · rw [show oldGauge (toOld v) = 1 + 2 * μ from le_antisymm
      (hle _ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩) (by linarith), hi]
    have : 1 + 2 * μ ≠ 0 := by linarith
    field_simp
    ring
  · rw [show oldGauge (toOld v) = 1 + 2 * μ from le_antisymm
      (hle _ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩) (by linarith), hi]
    have : 1 + 2 * μ ≠ 0 := by linarith
    field_simp
    ring
  · rw [show oldGauge (toOld v) = 1 + 2 * μ from le_antisymm
      (hle _ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩) (by linarith), hi]
    have : 1 + 2 * μ ≠ 0 := by linarith
    field_simp
    ring
  · have hv : μ = v 0 := by rcases hz with e | e <;> linarith
    rw [show oldGauge (toOld v) = 1 - 3 / 2 * μ from le_antisymm
      (hle _ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩) (by linarith), hi]
    have : 1 - 3 / 2 * μ ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_eq_iff this]
    ring

end TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

end
