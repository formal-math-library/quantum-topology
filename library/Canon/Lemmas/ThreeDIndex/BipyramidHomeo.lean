/-
One space for the figure-eight triangulation and its 2–3 neighbour.
-/
import Canon.Lemmas.ThreeDIndex.Models
import Canon.Lemmas.TuraevViro.IdealExamples
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# The spaces glued by two and by three tetrahedra

The two tetrahedra of `figureEight` and the three of `figureEightThree` fill the same bipyramid,
with different corners cut off.  Both truncated bipyramids are starlike from the centre of the
middle triangle, so sliding the points along the rays from there carries one to the other and fixes
the outer sides.

* `IsOldPoint`, `IsNewPoint`: five weights of a point of the bipyramid in the two subdivisions,
  the poles having the numbers `0` and `4`.
* `bend`, `unbend`: the slides.
* `figureEightHomeo`: the homeomorphism of the two glued spaces.
-/

noncomputable section

open Set Filter Topology

namespace TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

open IdealExamples

/-- Weights of a point in one of the two truncated tetrahedra at the middle triangle. -/
def IsOldPoint (u : Fin 5 → ℝ) : Prop :=
  ∑ i, u i = 1 ∧ (∀ i, 0 ≤ u i ∧ u i ≤ 2 / 3) ∧ (u 0 = 0 ∨ u 4 = 0)

/-- Weights of a point in one of the three truncated tetrahedra at the axis. -/
def IsNewPoint (v : Fin 5 → ℝ) : Prop :=
  ∑ i, v i = 1 ∧ (∀ i, 0 ≤ v i ∧ v i ≤ 2 / 3) ∧ (v 1 = 0 ∨ v 2 = 0 ∨ v 3 = 0)

/-- The centre, with weights on the middle triangle. -/
def oldCentre : Fin 5 → ℝ := ![0, 1 / 3, 1 / 3, 1 / 3, 0]

/-- The centre, with weights on the axis. -/
def newCentre : Fin 5 → ℝ := ![1 / 2, 0, 0, 0, 1 / 2]

/-- The least weight on the middle triangle. -/
def middle (u : Fin 5 → ℝ) : ℝ := min (u 1) (min (u 2) (u 3))

/-- Weights in the subdivision around the axis from weights in that along the middle triangle. -/
def toNew (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![u 0 + 3 / 2 * middle u, u 1 - middle u, u 2 - middle u, u 3 - middle u,
    u 4 + 3 / 2 * middle u]

/-- Weights in the subdivision along the middle triangle from weights in that around the axis. -/
def toOld (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![v 0 - min (v 0) (v 4), v 1 + 2 / 3 * min (v 0) (v 4), v 2 + 2 / 3 * min (v 0) (v 4),
    v 3 + 2 / 3 * min (v 0) (v 4), v 4 - min (v 0) (v 4)]

/-- The gauge of the two truncated tetrahedra from the centre. -/
def oldGauge (u : Fin 5 → ℝ) : ℝ :=
  max (max (3 * |u 1 - 1 / 3|) (max (3 * |u 2 - 1 / 3|) (3 * |u 3 - 1 / 3|)))
    (max (3 / 2 * u 0) (3 / 2 * u 4))

/-- The gauge of the three truncated tetrahedra from the centre. -/
def newGauge (v : Fin 5 → ℝ) : ℝ :=
  max (max (3 / 2 * v 1) (max (3 / 2 * v 2) (3 / 2 * v 3)))
    (max (max (1 - 2 * v 0) (6 * v 0 - 3)) (max (1 - 2 * v 4) (6 * v 4 - 3)))

/-- The point on the ray from `c` through `v` at `r` times the distance. -/
def slide (c : Fin 5 → ℝ) (r : ℝ) (v : Fin 5 → ℝ) : Fin 5 → ℝ := fun i => c i + r * (v i - c i)

/-- The slide from the two tetrahedra to the three. -/
def bend (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  slide newCentre (oldGauge u / newGauge (toNew u)) (toNew u)

/-- The slide from the three tetrahedra to the two. -/
def unbend (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  slide oldCentre (newGauge v / oldGauge (toOld v)) (toOld v)

theorem newGauge_slide {r : ℝ} (hr : 0 ≤ r) (v : Fin 5 → ℝ) :
    newGauge (slide newCentre r v) = r * newGauge v := by
  simp only [newGauge, slide, newCentre, mul_max_of_nonneg _ _ hr, Matrix.cons_val]
  refine congrArg₂ max (congrArg₂ max ?_ (congrArg₂ max ?_ ?_))
    (congrArg₂ max (congrArg₂ max ?_ ?_) (congrArg₂ max ?_ ?_)) <;> ring

theorem oldGauge_slide {r : ℝ} (hr : 0 ≤ r) (u : Fin 5 → ℝ) :
    oldGauge (slide oldCentre r u) = r * oldGauge u := by
  simp only [oldGauge, slide, oldCentre, mul_max_of_nonneg _ _ hr, Matrix.cons_val]
  refine congrArg₂ max (congrArg₂ max ?_ (congrArg₂ max ?_ ?_)) (congrArg₂ max ?_ ?_) <;>
    first | ring1 | (rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr]; ring)

theorem toOld_slide {r : ℝ} (hr : 0 ≤ r) (v : Fin 5 → ℝ) :
    toOld (slide newCentre r v) = slide oldCentre r (toOld v) := by
  have h : min (1 / 2 + r * (v 0 - 1 / 2)) (1 / 2 + r * (v 4 - 1 / 2)) =
      1 / 2 + r * (min (v 0) (v 4) - 1 / 2) := by
    rw [← min_sub_sub_right, mul_min_of_nonneg _ _ hr, min_add_add_left]
  funext i
  fin_cases i <;> simp [toOld, slide, newCentre, oldCentre] at h ⊢ <;> rw [h] <;> ring

theorem toNew_slide {r : ℝ} (hr : 0 ≤ r) (u : Fin 5 → ℝ) :
    toNew (slide oldCentre r u) = slide newCentre r (toNew u) := by
  have h : middle (slide oldCentre r u) = 1 / 3 + r * (middle u - 1 / 3) := by
    simp [middle, slide, oldCentre, ← min_sub_sub_right, mul_min_of_nonneg _ _ hr,
      min_add_add_left]
  funext i
  fin_cases i <;> simp [toNew, h] <;> simp [slide, newCentre, oldCentre] <;> ring

theorem middle_le (u : Fin 5 → ℝ) :
    middle u ≤ u 1 ∧ middle u ≤ u 2 ∧ middle u ≤ u 3 := by
  simp [middle]

theorem toOld_toNew {u : Fin 5 → ℝ} (h : IsOldPoint u) : toOld (toNew u) = u := by
  have hm : min (u 0 + 3 / 2 * middle u) (u 4 + 3 / 2 * middle u) = 3 / 2 * middle u := by
    rw [min_add_add_right]
    rcases h.2.2 with h0 | h0 <;> simp [h0, (h.2.1 0).1, (h.2.1 4).1]
  funext i
  fin_cases i <;> simp [toOld, toNew] <;> rw [hm] <;> ring

theorem toNew_toOld {v : Fin 5 → ℝ} (h : IsNewPoint v) : toNew (toOld v) = v := by
  have hm : middle (toOld v) = 2 / 3 * min (v 0) (v 4) := by
    have h1 := (h.2.1 1).1
    have h2 := (h.2.1 2).1
    have h3 := (h.2.1 3).1
    simp only [middle, toOld, Matrix.cons_val, min_add_add_right]
    rcases h.2.2 with h0 | h0 | h0 <;> simp [h0, h1, h2, h3]
  funext i
  fin_cases i <;> simp [toNew, hm] <;> simp [toOld] <;> ring

/-- Weights around the axis of a point of the two tetrahedra are weights, one on the middle
triangle zero. -/
theorem toNew_spec {u : Fin 5 → ℝ} (h : IsOldPoint u) :
    ∑ i, toNew u i = 1 ∧ (∀ i, 0 ≤ toNew u i) ∧
      (toNew u 1 = 0 ∨ toNew u 2 = 0 ∨ toNew u 3 = 0) := by
  obtain ⟨hs, hu, -⟩ := h
  obtain ⟨m1, m2, m3⟩ := middle_le u
  have hm : 0 ≤ middle u := le_min (hu 1).1 (le_min (hu 2).1 (hu 3).1)
  refine ⟨?_, fun i => ?_, ?_⟩
  · simp [toNew, Fin.sum_univ_five] at hs ⊢
    linarith
  · fin_cases i <;> simp [toNew] <;> linarith [(hu 0).1, (hu 4).1]
  · simp only [toNew, Matrix.cons_val, sub_eq_zero]
    rcases min_choice (u 1) (min (u 2) (u 3)) with e | e
    · exact .inl e.symm
    · rcases min_choice (u 2) (u 3) with e' | e'
      · exact .inr (.inl (e.trans e').symm)
      · exact .inr (.inr (e.trans e').symm)

/-- Weights along the middle triangle of a point of the three tetrahedra are weights, one pole
zero. -/
theorem toOld_spec {v : Fin 5 → ℝ} (h : IsNewPoint v) :
    ∑ i, toOld v i = 1 ∧ (∀ i, 0 ≤ toOld v i) ∧ (toOld v 0 = 0 ∨ toOld v 4 = 0) := by
  obtain ⟨hs, hv, -⟩ := h
  have hm : 0 ≤ min (v 0) (v 4) := le_min (hv 0).1 (hv 4).1
  refine ⟨?_, fun i => ?_, ?_⟩
  · simp [toOld, Fin.sum_univ_five] at hs ⊢
    linarith
  · fin_cases i <;> simp [toOld] <;> linarith [(hv 1).1, (hv 2).1, (hv 3).1]
  · simp only [toOld, Matrix.cons_val, sub_eq_zero]
    rcases min_choice (v 0) (v 4) with e | e
    · exact .inl e.symm
    · exact .inr e.symm

/-- Displacements from the centre are at most the gauge. -/
theorem abs_sub_newCentre_le {v : Fin 5 → ℝ} (h : ∀ i, 0 ≤ v i) (i : Fin 5) :
    |v i - newCentre i| ≤ newGauge v := by
  have a : 3 / 2 * v 1 ≤ newGauge v := by simp [newGauge]
  have b : 3 / 2 * v 2 ≤ newGauge v := by simp [newGauge]
  have c : 3 / 2 * v 3 ≤ newGauge v := by simp [newGauge]
  have d : 1 - 2 * v 0 ≤ newGauge v := by simp [newGauge]
  have d' : 6 * v 0 - 3 ≤ newGauge v := by simp [newGauge]
  have e : 1 - 2 * v 4 ≤ newGauge v := by simp [newGauge]
  have e' : 6 * v 4 - 3 ≤ newGauge v := by simp [newGauge]
  generalize newGauge v = H at *
  rw [abs_le]
  fin_cases i <;> simp [newCentre] <;> constructor <;>
    linarith [h 0, h 1, h 2, h 3, h 4]

theorem abs_sub_oldCentre_le {u : Fin 5 → ℝ} (h : ∀ i, 0 ≤ u i) (i : Fin 5) :
    |u i - oldCentre i| ≤ oldGauge u := by
  have a : 3 * |u 1 - 1 / 3| ≤ oldGauge u := by simp [oldGauge]
  have b : 3 * |u 2 - 1 / 3| ≤ oldGauge u := by simp [oldGauge]
  have c : 3 * |u 3 - 1 / 3| ≤ oldGauge u := by simp [oldGauge]
  have d : 3 / 2 * u 0 ≤ oldGauge u := by simp [oldGauge]
  have e : 3 / 2 * u 4 ≤ oldGauge u := by simp [oldGauge]
  generalize oldGauge u = G at *
  simp only [one_div] at a b c
  fin_cases i <;> simp [oldCentre] <;>
    first
    | linarith [abs_nonneg (u 1 - 3⁻¹), abs_nonneg (u 2 - 3⁻¹), abs_nonneg (u 3 - 3⁻¹)]
    | (rw [abs_of_nonneg (h _)]; linarith [h 0, h 4])

theorem eq_newCentre {v : Fin 5 → ℝ} (h : ∀ i, 0 ≤ v i) (h0 : newGauge v = 0) : v = newCentre :=
  funext fun i => sub_eq_zero.1 (abs_nonpos_iff.1 (h0 ▸ abs_sub_newCentre_le h i))

theorem eq_oldCentre {u : Fin 5 → ℝ} (h : ∀ i, 0 ≤ u i) (h0 : oldGauge u = 0) : u = oldCentre :=
  funext fun i => sub_eq_zero.1 (abs_nonpos_iff.1 (h0 ▸ abs_sub_oldCentre_le h i))

theorem oldCentre_apply (i : Fin 5) : oldCentre i = if i = 0 ∨ i = 4 then 0 else 1 / 3 := by
  fin_cases i <;> rfl

theorem newCentre_apply (i : Fin 5) : newCentre i = if i = 0 ∨ i = 4 then 1 / 2 else 0 := by
  fin_cases i <;> rfl

theorem toOld_newCentre : toOld newCentre = oldCentre := by
  funext i
  fin_cases i <;> simp +decide [toOld, newCentre_apply, oldCentre_apply] <;> norm_num

theorem toNew_oldCentre : toNew oldCentre = newCentre := by
  funext i
  fin_cases i <;> simp +decide [toNew, middle, newCentre_apply, oldCentre_apply] <;> norm_num

theorem oldGauge_toOld_newCentre : oldGauge (toOld newCentre) = 0 := by
  rw [toOld_newCentre]
  simp +decide [oldGauge, oldCentre_apply]

theorem newGauge_toNew_oldCentre : newGauge (toNew oldCentre) = 0 := by
  rw [toNew_oldCentre]
  simp +decide [newGauge, newCentre_apply]; norm_num

theorem oldGauge_mem {u : Fin 5 → ℝ} (h : IsOldPoint u) : 0 ≤ oldGauge u ∧ oldGauge u ≤ 1 := by
  refine ⟨(abs_nonneg _).trans (abs_sub_oldCentre_le (fun i => (h.2.1 i).1) 1), ?_⟩
  simp only [oldGauge, max_le_iff]
  refine ⟨⟨?_, ?_, ?_⟩, by linarith [(h.2.1 0).2], by linarith [(h.2.1 4).2]⟩ <;>
  · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 3), abs_le]
    constructor <;> linarith [(h.2.1 1).1, (h.2.1 1).2, (h.2.1 2).1, (h.2.1 2).2, (h.2.1 3).1,
      (h.2.1 3).2]

theorem newGauge_mem {v : Fin 5 → ℝ} (h : IsNewPoint v) : 0 ≤ newGauge v ∧ newGauge v ≤ 1 := by
  refine ⟨(abs_nonneg _).trans (abs_sub_newCentre_le (fun i => (h.2.1 i).1) 1), ?_⟩
  simp only [newGauge, max_le_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [(h.2.1 0).1, (h.2.1 0).2, (h.2.1 1).2, (h.2.1 2).2, (h.2.1 3).2, (h.2.1 4).1,
      (h.2.1 4).2]

theorem newGauge_bend {u : Fin 5 → ℝ} (h : IsOldPoint u) : newGauge (bend u) = oldGauge u := by
  obtain ⟨-, hn, -⟩ := toNew_spec h
  have h0 : 0 ≤ newGauge (toNew u) := (abs_nonneg _).trans (abs_sub_newCentre_le hn 1)
  rw [bend, newGauge_slide (div_nonneg (oldGauge_mem h).1 h0), div_mul_cancel_of_imp]
  intro h0
  rw [← toOld_toNew h, eq_newCentre hn h0, oldGauge_toOld_newCentre]

theorem oldGauge_unbend {v : Fin 5 → ℝ} (h : IsNewPoint v) : oldGauge (unbend v) = newGauge v := by
  obtain ⟨-, hn, -⟩ := toOld_spec h
  have h0 : 0 ≤ oldGauge (toOld v) := (abs_nonneg _).trans (abs_sub_oldCentre_le hn 1)
  rw [unbend, oldGauge_slide (div_nonneg (newGauge_mem h).1 h0), div_mul_cancel_of_imp]
  intro h0
  rw [← toNew_toOld h, eq_oldCentre hn h0, newGauge_toNew_oldCentre]

theorem isNewPoint_bend {u : Fin 5 → ℝ} (h : IsOldPoint u) : IsNewPoint (bend u) := by
  have hG := newGauge_bend h ▸ (oldGauge_mem h).2
  obtain ⟨hs, hn, h0⟩ := toNew_spec h
  have hr : 0 ≤ oldGauge u / newGauge (toNew u) :=
    div_nonneg (oldGauge_mem h).1 ((abs_nonneg _).trans (abs_sub_newCentre_le hn 1))
  simp only [newGauge, max_le_iff] at hG
  refine ⟨?_, fun i => ?_, h0.imp ?_ (Or.imp ?_ ?_)⟩
  · simp only [bend, slide, Fin.sum_univ_five] at hs ⊢
    simp [newCentre]
    linear_combination (oldGauge u / newGauge (toNew u)) * hs
  · have : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 3 → 0 ≤ bend u i := by
      rintro i (rfl | rfl | rfl) <;>
      · simp only [bend, slide, newCentre, Matrix.cons_val, sub_zero, zero_add]
        exact mul_nonneg hr (hn _)
    fin_cases i <;> constructor <;>
      first
      | exact this _ (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hG ⊢; linarith)
  all_goals
    intro e
    simp only [bend, slide, e]
    simp [newCentre]

theorem isOldPoint_unbend {v : Fin 5 → ℝ} (h : IsNewPoint v) : IsOldPoint (unbend v) := by
  have hG := oldGauge_unbend h ▸ (newGauge_mem h).2
  obtain ⟨hs, hn, h0⟩ := toOld_spec h
  have hr : 0 ≤ newGauge v / oldGauge (toOld v) :=
    div_nonneg (newGauge_mem h).1 ((abs_nonneg _).trans (abs_sub_oldCentre_le hn 1))
  simp only [oldGauge, max_le_iff] at hG
  obtain ⟨⟨a, b, c⟩, d, e⟩ := hG
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 3), abs_le] at a b c
  refine ⟨?_, fun i => ?_, h0.imp ?_ ?_⟩
  · simp only [unbend, slide, Fin.sum_univ_five] at hs ⊢
    simp [oldCentre]
    linear_combination (newGauge v / oldGauge (toOld v)) * hs
  · have : ∀ i : Fin 5, i = 0 ∨ i = 4 → 0 ≤ unbend v i := by
      rintro i (rfl | rfl) <;>
      · simp only [unbend, slide, oldCentre, Matrix.cons_val, sub_zero, zero_add]
        exact mul_nonneg hr (hn _)
    fin_cases i <;> constructor <;>
      first
      | exact this _ (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *; linarith)
  all_goals
    intro e
    simp only [unbend, slide, e]
    simp [oldCentre]

theorem unbend_bend {u : Fin 5 → ℝ} (h : IsOldPoint u) : unbend (bend u) = u := by
  obtain ⟨-, hn, -⟩ := toNew_spec h
  have hu : ∀ i, 0 ≤ u i := fun i => (h.2.1 i).1
  rw [unbend, newGauge_bend h, bend]
  by_cases hG : oldGauge u = 0
  · rw [hG, zero_div, eq_oldCentre hu hG]
    funext i
    simp [slide]
  · have hH : newGauge (toNew u) ≠ 0 := fun h0 => hG <| by
      rw [← toOld_toNew h, eq_newCentre hn h0, oldGauge_toOld_newCentre]
    have hr : 0 ≤ oldGauge u / newGauge (toNew u) :=
      div_nonneg (oldGauge_mem h).1 ((abs_nonneg _).trans (abs_sub_newCentre_le hn 1))
    rw [toOld_slide hr, toOld_toNew h, oldGauge_slide hr]
    funext i
    simp only [slide]
    field_simp
    ring

theorem bend_unbend {v : Fin 5 → ℝ} (h : IsNewPoint v) : bend (unbend v) = v := by
  obtain ⟨-, hn, -⟩ := toOld_spec h
  have hv : ∀ i, 0 ≤ v i := fun i => (h.2.1 i).1
  rw [bend, oldGauge_unbend h, unbend]
  by_cases hG : newGauge v = 0
  · rw [hG, zero_div, eq_newCentre hv hG]
    funext i
    simp [slide]
  · have hH : oldGauge (toOld v) ≠ 0 := fun h0 => hG <| by
      rw [← toNew_toOld h, eq_oldCentre hn h0, newGauge_toNew_oldCentre]
    have hr : 0 ≤ newGauge v / oldGauge (toOld v) :=
      div_nonneg (newGauge_mem h).1 ((abs_nonneg _).trans (abs_sub_oldCentre_le hn 1))
    rw [toNew_slide hr, toNew_toOld h, newGauge_slide hr]
    funext i
    simp only [slide]
    field_simp
    ring

/-- The outer sides are fixed. -/
theorem bend_eq_self {u : Fin 5 → ℝ} (h : IsOldPoint u) (hk : u 1 = 0 ∨ u 2 = 0 ∨ u 3 = 0) :
    bend u = u := by
  obtain ⟨hs, hu, h0⟩ := h
  have hm : middle u = 0 := le_antisymm
    (by rcases hk with e | e | e <;> linarith [middle_le u |>.1, middle_le u |>.2.1,
      middle_le u |>.2.2])
    (le_min (hu 1).1 (le_min (hu 2).1 (hu 3).1))
  have hn : toNew u = u := by
    funext i
    fin_cases i <;> simp [toNew, hm]
  have h1 : oldGauge u = 1 := by
    refine le_antisymm (oldGauge_mem ⟨hs, hu, h0⟩).2 ?_
    rcases hk with e | e | e <;> simp [oldGauge, e]
  have h2 : newGauge u = 1 := by
    refine le_antisymm (newGauge_mem ⟨hs, hu, hk⟩).2 ?_
    rcases h0 with e | e <;> simp [newGauge, e]
  funext i
  simp [bend, slide, hn, h1, h2]

/-- The outer sides are fixed. -/
theorem unbend_eq_self {v : Fin 5 → ℝ} (h : IsNewPoint v) (hk : v 0 = 0 ∨ v 4 = 0) :
    unbend v = v := by
  have hv : IsOldPoint v := ⟨h.1, h.2.1, hk⟩
  conv_lhs => rw [← bend_eq_self hv h.2.2]
  exact unbend_bend hv

/-- A slide by a gauge is continuous. -/
theorem continuous_slide {X : Type*} [TopologicalSpace X] (c : Fin 5 → ℝ) {g h : X → ℝ}
    {w : X → Fin 5 → ℝ} (hg : Continuous g) (hh : Continuous h) (hw : Continuous w)
    (hle : ∀ x i, |w x i - c i| ≤ h x) (hg0 : ∀ x, h x = 0 → g x = 0) :
    Continuous fun x => slide c (g x / h x) (w x) := by
  refine continuous_pi fun i => continuous_iff_continuousAt.2 fun x => ?_
  have hf : (fun x => slide c (g x / h x) (w x) i) =
      fun x => c i + g x * ((w x i - c i) / h x) := funext fun x => by
    rw [slide]
    ring
  rw [hf]
  refine continuousAt_const.add ?_
  by_cases hx : h x = 0
  · have hbound : ∀ y, ‖g y * ((w y i - c i) / h y)‖ ≤ |g y| := fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      have h0 : 0 ≤ h y := (abs_nonneg _).trans (hle y i)
      rw [abs_div, abs_of_nonneg h0]
      exact div_le_one_of_le₀ (hle y i) h0
    have h2 : Tendsto (fun y => |g y|) (𝓝 x) (𝓝 0) := by
      simpa [hg0 x hx] using (hg.abs.tendsto x)
    show Tendsto _ _ (𝓝 (g x * _))
    rw [hg0 x hx, zero_mul]
    exact squeeze_zero_norm hbound h2
  · exact hg.continuousAt.mul
      ((((continuous_apply i).comp hw).continuousAt.sub continuousAt_const).div hh.continuousAt hx)

theorem continuous_oldGauge : Continuous oldGauge := by
  unfold oldGauge; fun_prop

theorem continuous_newGauge : Continuous newGauge := by
  unfold newGauge; fun_prop

theorem continuous_toNew : Continuous toNew := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [toNew, middle] <;> fun_prop

theorem continuous_toOld : Continuous toOld := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [toOld] <;> fun_prop

theorem continuous_bend : Continuous fun u : {u // IsOldPoint u} => bend u.1 := by
  refine continuous_slide newCentre ?_ ?_ ?_ (fun u i => abs_sub_newCentre_le (toNew_spec u.2).2.1 i)
    (fun u h => ?_)
  · exact continuous_oldGauge.comp continuous_subtype_val
  · exact continuous_newGauge.comp (continuous_toNew.comp continuous_subtype_val)
  · exact continuous_toNew.comp continuous_subtype_val
  · rw [← toOld_toNew u.2, eq_newCentre (toNew_spec u.2).2.1 h, oldGauge_toOld_newCentre]

theorem continuous_unbend : Continuous fun v : {v // IsNewPoint v} => unbend v.1 := by
  refine continuous_slide oldCentre ?_ ?_ ?_ (fun v i => abs_sub_oldCentre_le (toOld_spec v.2).2.1 i)
    (fun v h => ?_)
  · exact continuous_newGauge.comp continuous_subtype_val
  · exact continuous_oldGauge.comp (continuous_toOld.comp continuous_subtype_val)
  · exact continuous_toOld.comp continuous_subtype_val
  · rw [← toNew_toOld v.2, eq_oldCentre (toOld_spec v.2).2.1 h, newGauge_toNew_oldCentre]

/-! ### The points of the tetrahedra -/

/-- A truncated tetrahedron with all vertices ideal. -/
abbrev Piece : Set (Fin 4 → ℝ) := truncatedTetrahedron fun _ => True

/-- The space glued from two tetrahedra. -/
abbrev TwoSpace : Type := GluedSpace figureEightSide figureEightPerm fun _ _ => True

/-- The space glued from three tetrahedra. -/
abbrev ThreeSpace : Type := GluedSpace figureEightThreeSide figureEightThreePerm fun _ _ => True

/-- The weights of a point of one of the two tetrahedra. -/
def oldWeights (t : Bool) (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  if t then ![0, x 1, x 3, x 2, x 0] else ![x 0, x 1, x 2, x 3, 0]

/-- The weights of a point of one of the three tetrahedra. -/
def newWeights (k : Fin 3) (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![![x 0, 0, x 1, x 2, x 3], ![x 1, x 0, 0, x 2, x 3], ![x 0, x 1, x 2, 0, x 3]] k

theorem isOldPoint_oldWeights (t : Bool) (x : Piece) : IsOldPoint (oldWeights t x.1) := by
  obtain ⟨x, ⟨h0, hs⟩, h⟩ := x
  rw [Fin.sum_univ_four] at hs
  refine ⟨?_, fun i => ?_, by cases t <;> simp [oldWeights]⟩
  · cases t <;> simp [oldWeights, Fin.sum_univ_five] <;> linarith
  · cases t <;> fin_cases i <;>
      first | exact ⟨h0 _, h _ trivial⟩ | exact ⟨le_rfl, div_nonneg zero_le_two zero_le_three⟩

theorem isNewPoint_newWeights (k : Fin 3) (x : Piece) : IsNewPoint (newWeights k x.1) := by
  obtain ⟨x, ⟨h0, hs⟩, h⟩ := x
  rw [Fin.sum_univ_four] at hs
  refine ⟨?_, fun i => ?_, by fin_cases k <;> simp [newWeights]⟩
  · fin_cases k <;> simp [newWeights, Fin.sum_univ_five] <;> linarith
  · fin_cases k <;> fin_cases i <;>
      first | exact ⟨h0 _, h _ trivial⟩ | exact ⟨le_rfl, div_nonneg zero_le_two zero_le_three⟩

/-- A point of a tetrahedron from its weights. -/
def piece (v : Fin 5 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 2 / 3) (p : Fin 4 → Fin 5)
    (hp : ∑ a, v (p a) = 1) : Piece :=
  ⟨fun a => v (p a), ⟨fun _ => (hv _).1, hp⟩, fun _ _ => (hv _).2⟩

theorem sum_skip {v : Fin 5 → ℝ} (hs : ∑ i, v i = 1) :
    (v 1 = 0 → ∑ a, v (![0, 2, 3, 4] a) = 1) ∧ (v 2 = 0 → ∑ a, v (![1, 0, 3, 4] a) = 1) ∧
    (v 3 = 0 → ∑ a, v (![0, 1, 2, 4] a) = 1) ∧ (v 4 = 0 → ∑ a, v (![0, 1, 2, 3] a) = 1) ∧
    (v 0 = 0 → ∑ a, v (![4, 1, 3, 2] a) = 1) := by
  rw [Fin.sum_univ_five] at hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [Fin.sum_univ_four, h] at hs ⊢ <;> linarith

open Classical in
/-- The point of the space of three tetrahedra with the given weights. -/
def landNew (v : {v // IsNewPoint v}) : ThreeSpace :=
  if h1 : v.1 1 = 0 then Quot.mk _ ⟨0, piece v.1 v.2.2.1 ![0, 2, 3, 4] ((sum_skip v.2.1).1 h1)⟩
  else if h2 : v.1 2 = 0 then
    Quot.mk _ ⟨1, piece v.1 v.2.2.1 ![1, 0, 3, 4] ((sum_skip v.2.1).2.1 h2)⟩
  else Quot.mk _ ⟨2, piece v.1 v.2.2.1 ![0, 1, 2, 4]
    ((sum_skip v.2.1).2.2.1 ((v.2.2.2.resolve_left h1).resolve_left h2))⟩

open Classical in
/-- The point of the space of two tetrahedra with the given weights. -/
def landOld (u : {u // IsOldPoint u}) : TwoSpace :=
  if h4 : u.1 4 = 0 then Quot.mk _ ⟨false, piece u.1 u.2.2.1 ![0, 1, 2, 3] ((sum_skip u.2.1).2.2.2.1 h4)⟩
  else Quot.mk _ ⟨true, piece u.1 u.2.2.1 ![4, 1, 3, 2]
    ((sum_skip u.2.1).2.2.2.2 (u.2.2.2.resolve_right h4))⟩

theorem landNew_zero (v : {v // IsNewPoint v}) (h1 : v.1 1 = 0) :
    landNew v = Quot.mk _ ⟨0, piece v.1 v.2.2.1 ![0, 2, 3, 4] ((sum_skip v.2.1).1 h1)⟩ :=
  dif_pos h1

theorem landNew_one (v : {v // IsNewPoint v}) (h2 : v.1 2 = 0) :
    landNew v = Quot.mk _ ⟨1, piece v.1 v.2.2.1 ![1, 0, 3, 4] ((sum_skip v.2.1).2.1 h2)⟩ := by
  by_cases h1 : v.1 1 = 0
  · rw [landNew_zero v h1]
    refine Quot.sound ⟨(1 : Fin 6), rfl, h2, rfl, funext fun a => ?_⟩
    fin_cases a <;> first | rfl | exact h1.trans h2.symm
  · exact (dif_neg h1).trans (dif_pos h2)

theorem landNew_two (v : {v // IsNewPoint v}) (h3 : v.1 3 = 0) :
    landNew v = Quot.mk _ ⟨2, piece v.1 v.2.2.1 ![0, 1, 2, 4] ((sum_skip v.2.1).2.2.1 h3)⟩ := by
  by_cases h1 : v.1 1 = 0
  · rw [landNew_zero v h1]
    refine Quot.sound ⟨(2 : Fin 6), rfl, h3, rfl, funext fun a => ?_⟩
    fin_cases a <;> first | rfl | exact h1.trans h3.symm
  · by_cases h2 : v.1 2 = 0
    · rw [landNew_one v h2]
      refine Quot.sound ⟨(5 : Fin 6), rfl, h3, rfl, funext fun a => ?_⟩
      fin_cases a <;> first | rfl | exact h2.trans h3.symm
    · exact (dif_neg h1).trans (dif_neg h2)

theorem landOld_false (u : {u // IsOldPoint u}) (h4 : u.1 4 = 0) :
    landOld u = Quot.mk _ ⟨false, piece u.1 u.2.2.1 ![0, 1, 2, 3] ((sum_skip u.2.1).2.2.2.1 h4)⟩ :=
  dif_pos h4

theorem landOld_true (u : {u // IsOldPoint u}) (h0 : u.1 0 = 0) :
    landOld u = Quot.mk _ ⟨true, piece u.1 u.2.2.1 ![4, 1, 3, 2] ((sum_skip u.2.1).2.2.2.2 h0)⟩ := by
  by_cases h4 : u.1 4 = 0
  · rw [landOld_false u h4]
    refine Quot.sound ⟨(0 : Fin 4), rfl, h0, rfl, funext fun a => ?_⟩
    fin_cases a <;> first | rfl | exact h0.trans h4.symm | exact h4.trans h0.symm
  · exact dif_neg h4

theorem continuous_piece {X : Type*} [TopologicalSpace X] {v : X → Fin 5 → ℝ} (hv : Continuous v)
    (h : ∀ x i, 0 ≤ v x i ∧ v x i ≤ 2 / 3) (p : Fin 4 → Fin 5) (hp : ∀ x, ∑ a, v x (p a) = 1) :
    Continuous fun x => piece (v x) (h x) p (hp x) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun a => (continuous_apply _).comp hv

theorem continuous_landNew : Continuous landNew := by
  have hc : ∀ i, IsClosed {v : {v // IsNewPoint v} | v.1 i = 0} := fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hu : (univ : Set {v // IsNewPoint v}) =
      {v | v.1 1 = 0} ∪ ({v | v.1 2 = 0} ∪ {v | v.1 3 = 0}) :=
    (eq_univ_of_forall fun v => v.2.2.2).symm
  rw [← continuousOn_univ, hu]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ (hc 2) (hc 3))
    (hc 1) ((hc 2).union (hc 3)) <;> rw [continuousOn_iff_continuous_domRestrict]
  · refine Continuous.congr ?_ fun v => (landNew_zero v.1 v.2).symm
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_piece (by fun_prop) _ _ _))
  · refine Continuous.congr ?_ fun v => (landNew_one v.1 v.2).symm
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_piece (by fun_prop) _ _ _))
  · refine Continuous.congr ?_ fun v => (landNew_two v.1 v.2).symm
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_piece (by fun_prop) _ _ _))

theorem continuous_landOld : Continuous landOld := by
  have hc : ∀ i, IsClosed {u : {u // IsOldPoint u} | u.1 i = 0} := fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hu : (univ : Set {u // IsOldPoint u}) = {u | u.1 0 = 0} ∪ {u | u.1 4 = 0} :=
    (eq_univ_of_forall fun u => u.2.2.2).symm
  rw [← continuousOn_univ, hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hc 0) (hc 4) <;>
    rw [continuousOn_iff_continuous_domRestrict]
  · refine Continuous.congr ?_ fun u => (landOld_true u.1 u.2).symm
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_piece (by fun_prop) _ _ _))
  · refine Continuous.congr ?_ fun u => (landOld_false u.1 u.2).symm
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_piece (by fun_prop) _ _ _))

/-! ### The homeomorphism -/

/-- Where a point of the two tetrahedra goes. -/
def forth (p : Σ _ : Bool, Piece) : ThreeSpace :=
  landNew ⟨bend (oldWeights p.1 p.2.1), isNewPoint_bend (isOldPoint_oldWeights p.1 p.2)⟩

/-- Where a point of the three tetrahedra goes. -/
def back (q : Σ _ : Fin 3, Piece) : TwoSpace :=
  landOld ⟨unbend (newWeights q.1 q.2.1), isOldPoint_unbend (isNewPoint_newWeights q.1 q.2)⟩

theorem continuous_coord (a : Fin 4) : Continuous fun x : Piece => x.1 a :=
  (continuous_apply a).comp continuous_subtype_val

theorem continuous_oldWeights (t : Bool) : Continuous fun x : Piece => oldWeights t x.1 := by
  refine continuous_pi fun i => ?_
  cases t <;> fin_cases i <;>
    first
    | exact continuous_const
    | exact continuous_coord 0
    | exact continuous_coord 1
    | exact continuous_coord 2
    | exact continuous_coord 3

theorem continuous_newWeights (k : Fin 3) : Continuous fun x : Piece => newWeights k x.1 := by
  refine continuous_pi fun i => ?_
  fin_cases k <;> fin_cases i <;>
    first
    | exact continuous_const
    | exact continuous_coord 0
    | exact continuous_coord 1
    | exact continuous_coord 2
    | exact continuous_coord 3

theorem continuous_forth : Continuous forth :=
  continuous_sigma fun t => continuous_landNew.comp
    ((continuous_bend.comp ((continuous_oldWeights t).subtype_mk
      fun x => isOldPoint_oldWeights t x)).subtype_mk
      fun x => isNewPoint_bend (isOldPoint_oldWeights t x))

theorem continuous_back : Continuous back :=
  continuous_sigma fun k => continuous_landOld.comp
    ((continuous_unbend.comp ((continuous_newWeights k).subtype_mk
      fun x => isNewPoint_newWeights k x)).subtype_mk
      fun x => isOldPoint_unbend (isNewPoint_newWeights k x))

theorem landNew_bend {u : Fin 5 → ℝ} (h : IsOldPoint u) (hk : u 1 = 0 ∨ u 2 = 0 ∨ u 3 = 0) :
    landNew ⟨bend u, isNewPoint_bend h⟩ = landNew ⟨u, h.1, h.2.1, hk⟩ :=
  congrArg landNew (Subtype.ext (bend_eq_self h hk))

theorem landOld_unbend {v : Fin 5 → ℝ} (h : IsNewPoint v) (hk : v 0 = 0 ∨ v 4 = 0) :
    landOld ⟨unbend v, isOldPoint_unbend h⟩ = landOld ⟨v, h.1, h.2.1, hk⟩ :=
  congrArg landOld (Subtype.ext (unbend_eq_self h hk))

theorem forth_eq_of_glueStep (p q : Σ _ : Bool, Piece)
    (h : GlueStep figureEightSide figureEightPerm (fun _ _ => True) p q) : forth p = forth q := by
  obtain ⟨t, x, hx⟩ := p
  obtain ⟨t', y, hy⟩ := q
  obtain ⟨f, rfl, h0, rfl, hxy⟩ := h
  have hP := isOldPoint_oldWeights false ⟨x, hx⟩
  have hQ := isOldPoint_oldWeights true ⟨y, hy⟩
  have hy' : ∀ a, y a = x ((figureEightPerm f).symm a) := congrFun hxy
  simp only [forth]
  fin_cases f <;> simp [figureEightPerm] at h0 hy'
  · refine congrArg landNew (Subtype.ext (congrArg bend ?_))
    funext i
    fin_cases i <;> simp [oldWeights, figureEightSide, hy', h0]
  · refine (landNew_bend hP (by simp [oldWeights, h0])).trans
      (Eq.trans ?_ (landNew_bend hQ (by simp [oldWeights, hy', h0])).symm)
    refine (landNew_zero _ (by simp [oldWeights, h0])).trans
      (Eq.trans ?_ (landNew_two _ (by simp [oldWeights, hy', h0])).symm)
    refine Quot.sound ⟨(3 : Fin 6), rfl, ?_, rfl, funext fun a => ?_⟩
    · simp [piece, oldWeights, h0]
    · fin_cases a <;> simp [piece, oldWeights,
        figureEightThreePerm, FigureEightCusp.ofValues, hy', h0]
  · refine (landNew_bend hP (by simp [oldWeights, h0])).trans
      (Eq.trans ?_ (landNew_bend hQ (by simp [oldWeights, hy', h0])).symm)
    refine (landNew_one _ (by simp [oldWeights, h0])).trans
      (Eq.trans ?_ (landNew_zero _ (by simp [oldWeights, hy', h0])).symm)
    refine (Quot.sound ⟨(0 : Fin 6), rfl, ?_, rfl, funext fun a => ?_⟩).symm
    · simp [piece, oldWeights, hy', h0]
    · fin_cases a <;> simp [piece, oldWeights,
        figureEightThreePerm, FigureEightCusp.ofValues, hy', h0]
  · refine (landNew_bend hP (by simp [oldWeights, h0])).trans
      (Eq.trans ?_ (landNew_bend hQ (by simp [oldWeights, hy', h0])).symm)
    refine (landNew_two _ (by simp [oldWeights, h0])).trans
      (Eq.trans ?_ (landNew_one _ (by simp [oldWeights, hy', h0])).symm)
    refine (Quot.sound ⟨(4 : Fin 6), rfl, ?_, rfl, funext fun a => ?_⟩).symm
    · simp [piece, oldWeights, hy', h0]
    · fin_cases a <;> simp [piece, oldWeights,
        figureEightThreePerm, FigureEightCusp.ofValues, hy', h0]

theorem back_eq_of_glueStep (p q : Σ _ : Fin 3, Piece)
    (h : GlueStep figureEightThreeSide figureEightThreePerm (fun _ _ => True) p q) :
    back p = back q := by
  obtain ⟨t, x, hx⟩ := p
  obtain ⟨t', y, hy⟩ := q
  obtain ⟨f, rfl, h0, rfl, hxy⟩ := h
  have hy' : ∀ a, y a = x ((figureEightThreePerm f).symm a) := congrFun hxy
  simp only [back]
  fin_cases f <;> simp [figureEightThreePerm, FigureEightCusp.ofValues] at h0 hy'
  · have hP := isNewPoint_newWeights 0 ⟨x, hx⟩
    have hQ := isNewPoint_newWeights 1 ⟨y, hy⟩
    refine (landOld_unbend hP (by simp [newWeights, h0])).trans
      (Eq.trans ?_ (landOld_unbend hQ (by simp [newWeights, hy', h0])).symm)
    refine (landOld_true _ (by simp [newWeights, h0])).trans
      (Eq.trans ?_ (landOld_false _ (by simp [newWeights, hy', h0])).symm)
    refine (Quot.sound ⟨(2 : Fin 4), rfl, ?_, rfl, funext fun a => ?_⟩).symm
    · simp [piece, newWeights, hy', h0]
    · fin_cases a <;> simp [piece, newWeights,
        figureEightPerm, hy', h0]
  · refine congrArg landOld (Subtype.ext (congrArg unbend ?_))
    funext i
    fin_cases i <;> simp [newWeights, figureEightThreeSide, hy', h0]
  · refine congrArg landOld (Subtype.ext (congrArg unbend ?_))
    funext i
    fin_cases i <;> simp [newWeights, figureEightThreeSide, hy', h0]
  · have hP := isNewPoint_newWeights 0 ⟨x, hx⟩
    have hQ := isNewPoint_newWeights 2 ⟨y, hy⟩
    refine (landOld_unbend hP (by simp [newWeights, h0])).trans
      (Eq.trans ?_ (landOld_unbend hQ (by simp [newWeights, hy', h0])).symm)
    refine (landOld_false _ (by simp [newWeights, h0])).trans
      (Eq.trans ?_ (landOld_true _ (by simp [newWeights, hy', h0])).symm)
    refine Quot.sound ⟨(1 : Fin 4), rfl, ?_, rfl, funext fun a => ?_⟩
    · simp [piece, newWeights, h0]
    · fin_cases a <;> simp [piece, newWeights,
        figureEightPerm, hy', h0]
  · have hP := isNewPoint_newWeights 1 ⟨x, hx⟩
    have hQ := isNewPoint_newWeights 2 ⟨y, hy⟩
    refine (landOld_unbend hP (by simp [newWeights, h0])).trans
      (Eq.trans ?_ (landOld_unbend hQ (by simp [newWeights, hy', h0])).symm)
    refine (landOld_true _ (by simp [newWeights, h0])).trans
      (Eq.trans ?_ (landOld_false _ (by simp [newWeights, hy', h0])).symm)
    refine (Quot.sound ⟨(3 : Fin 4), rfl, ?_, rfl, funext fun a => ?_⟩).symm
    · simp [piece, newWeights, hy', h0]
    · fin_cases a <;> simp [piece, newWeights,
        figureEightPerm, hy', h0]
  · refine congrArg landOld (Subtype.ext (congrArg unbend ?_))
    funext i
    fin_cases i <;> simp [newWeights, figureEightThreeSide, hy', h0]

/-- The map of the glued spaces from two tetrahedra to three. -/
def forthMap : TwoSpace → ThreeSpace := Quot.lift forth forth_eq_of_glueStep

/-- The map of the glued spaces from three tetrahedra to two. -/
def backMap : ThreeSpace → TwoSpace := Quot.lift back back_eq_of_glueStep

theorem backMap_landNew (v : {v // IsNewPoint v}) :
    backMap (landNew v) = landOld ⟨unbend v.1, isOldPoint_unbend v.2⟩ := by
  obtain ⟨v, hv⟩ := v
  rcases hv.2.2 with h | h | h
  · rw [landNew_zero ⟨v, hv⟩ h]
    refine congrArg landOld (Subtype.ext (congrArg unbend ?_))
    funext i
    fin_cases i <;> simp [newWeights, piece, h]
  · rw [landNew_one ⟨v, hv⟩ h]
    refine congrArg landOld (Subtype.ext (congrArg unbend ?_))
    funext i
    fin_cases i <;> simp [newWeights, piece, h]
  · rw [landNew_two ⟨v, hv⟩ h]
    refine congrArg landOld (Subtype.ext (congrArg unbend ?_))
    funext i
    fin_cases i <;> simp [newWeights, piece, h]

theorem forthMap_landOld (u : {u // IsOldPoint u}) :
    forthMap (landOld u) = landNew ⟨bend u.1, isNewPoint_bend u.2⟩ := by
  obtain ⟨u, hu⟩ := u
  rcases hu.2.2 with h | h
  · rw [landOld_true ⟨u, hu⟩ h]
    refine congrArg landNew (Subtype.ext (congrArg bend ?_))
    funext i
    fin_cases i <;> simp [oldWeights, piece, h]
  · rw [landOld_false ⟨u, hu⟩ h]
    refine congrArg landNew (Subtype.ext (congrArg bend ?_))
    funext i
    fin_cases i <;> simp [oldWeights, piece, h]

theorem landOld_oldWeights (t : Bool) (x : Piece) :
    landOld ⟨oldWeights t x.1, isOldPoint_oldWeights t x⟩ = Quot.mk _ ⟨t, x⟩ := by
  cases t
  · rw [landOld_false _ (by simp [oldWeights])]
    refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
    fin_cases a <;> simp [piece, oldWeights]
  · rw [landOld_true _ (by simp [oldWeights])]
    refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
    fin_cases a <;> simp [piece, oldWeights]

theorem landNew_newWeights (k : Fin 3) (x : Piece) :
    landNew ⟨newWeights k x.1, isNewPoint_newWeights k x⟩ = Quot.mk _ ⟨k, x⟩ := by
  fin_cases k
  · rw [landNew_zero _ (by simp [newWeights])]
    refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
    fin_cases a <;> simp [piece, newWeights]
  · rw [landNew_one _ (by simp [newWeights])]
    refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
    fin_cases a <;> simp [piece, newWeights]
  · rw [landNew_two _ (by simp [newWeights])]
    refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
    fin_cases a <;> simp [piece, newWeights]

/-- The figure-eight triangulation and its 2–3 neighbour glue homeomorphic spaces. -/
def figureEightHomeo : TwoSpace ≃ₜ ThreeSpace where
  toFun := forthMap
  invFun := backMap
  left_inv p := by
    induction p using Quot.ind with
    | _ p =>
      show backMap (landNew _) = _
      rw [backMap_landNew]
      simp only [unbend_bend (isOldPoint_oldWeights p.1 p.2), landOld_oldWeights]
      rfl
  right_inv q := by
    induction q using Quot.ind with
    | _ q =>
      show forthMap (landOld _) = _
      rw [forthMap_landOld]
      simp only [bend_unbend (isNewPoint_newWeights q.1 q.2), landNew_newWeights]
      rfl
  continuous_toFun := continuous_quot_lift _ continuous_forth
  continuous_invFun := continuous_quot_lift _ continuous_back

end TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

end
