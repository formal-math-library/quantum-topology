/-
A torus with two punctures, cut into four ideal triangles by six arcs.
-/
import Canon.Lemmas.Surface.PuncturedTorusTriangulation

/-!
# The twice-punctured torus as a triangulated surface

The double cover `(z, w) ↦ (z², w)` of the torus turns the two triangles of the once-punctured
torus into four triangles of the torus without `(1, 1)` and `(-1, 1)`: in the strip
`[0, 2] × [0, 1]` the two squares are cut along their diagonals.

## Main definitions

* `Surface.twicePuncturedTorus`: the torus without `(1, 1)` and `(-1, 1)`.
* `Surface.IdealTriangulation.twicePuncturedTorus`: its triangulation with four faces and six
  edges; the edge `(e, j)` lies over the edge `e` of the once-punctured torus in the square `j`.
-/

open Topology Set

noncomputable section

namespace Surface

/-- The two punctures `(1, 1)` and `(-1, 1)`. -/
def torusTwoPoints : Set (Circle × Circle) :=
  {1, (Circle.exp Real.pi, 1)}

/-- The torus without two points. -/
abbrev twicePuncturedTorus : Set (Circle × Circle) :=
  torusTwoPointsᶜ

namespace IdealTriangulation

/-- The sides: below the diagonal of the square `j` they are its bottom, its right side, which is
the left side of the square `j + 1`, and the diagonal; above they are the diagonal, the top,
which is the bottom, and the left side. -/
def doubleSide (q : Fin 2 × Fin 2) : Fin 3 → Fin 3 × Fin 2 :=
  if q.1 = 0 then ![(0, q.2), (1, q.2 + 1), (2, q.2)] else ![(2, q.2), (0, q.2), (1, q.2)]

/-- The triangle `f` of the square `j`. -/
def doubleMap (q : Fin 2 × Fin 2) (x : stdSimplex ℝ (Fin 3)) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * ((((unitSquareMap q.1 x).1 : ℝ) + q.2.val) / 2)),
    Circle.exp (2 * Real.pi * ((unitSquareMap q.1 x).2 : ℝ)))

/-- The triangle maps are continuous. -/
theorem continuous_doubleMap (q : Fin 2 × Fin 2) : Continuous (doubleMap q) := by
  have h := continuous_unitSquareMap q.1
  unfold doubleMap
  fun_prop

/-- The half of a point of one of the two squares. -/
theorem doubleFst_mem (a : unitInterval) (j : Fin 2) :
    ((a : ℝ) + j.val) / 2 ∈ Icc (0 : ℝ) 1 := by
  have h0 := a.2.1
  have h1 := a.2.2
  fin_cases j <;> constructor <;> simp <;> linarith

/-- The four triangles cover the torus. -/
theorem doubleMap_cover (y : Circle × Circle) : ∃ q x, doubleMap q x = y := by
  obtain ⟨a, ha, e1⟩ := exists_circle_exp_two_pi_mul y.1
  obtain ⟨b, hb, e2⟩ := exists_circle_exp_two_pi_mul y.2
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, 2 * a - j.val ∈ Icc (0 : ℝ) 1 := by
    rcases le_total (2 * a) 1 with h | h
    · exact ⟨0, by simp; exact ⟨ha.1, h⟩⟩
    · exact ⟨1, by simp; exact ⟨h, by linarith [ha.2]⟩⟩
  obtain ⟨f, x, hx⟩ := unitSquareMap_cover (⟨_, hj⟩, ⟨b, hb⟩)
  refine ⟨(f, j), x, ?_⟩
  rw [doubleMap, hx]
  simp only [sub_add_cancel, mul_div_cancel_left₀ a two_ne_zero, e1, e2]

/-- A point goes to a puncture exactly when it is a vertex. -/
theorem doubleMap_mem_iff (q : Fin 2 × Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    doubleMap q x ∈ torusTwoPoints ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  rw [← unitSquareMap_mem_corners q.1 x]
  obtain ⟨f, j⟩ := q
  simp only [doubleMap]
  generalize unitSquareMap f x = p
  obtain ⟨a, b⟩ := p
  have h1 := circle_exp_two_pi_mul_eq_one_iff (doubleFst_mem a j)
  have h3 := circle_exp_two_pi_mul_eq_iff (doubleFst_mem a j) (b := (1 / 2 : ℝ))
    ⟨by norm_num, by norm_num⟩
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring] at h3
  show (Circle.exp _, Circle.exp _) ∈ ({1, (Circle.exp Real.pi, 1)} : Set (Circle × Circle)) ↔ _
  rw [mem_insert_iff, mem_singleton_iff, Prod.mk_eq_one, Prod.mk.injEq, h1, h3,
    circle_exp_two_pi_mul_eq_one_iff b.2]
  show _ ↔ ((a : ℝ) = 0 ∨ (a : ℝ) = 1) ∧ ((b : ℝ) = 0 ∨ (b : ℝ) = 1)
  have := a.2.1
  have := a.2.2
  constructor
  · rintro (⟨ha | ha, hb⟩ | ⟨ha | ⟨ha, h⟩ | ⟨ha, h⟩, hb⟩) <;> refine ⟨?_, hb⟩ <;>
      fin_cases j <;>
        simp only [Nat.cast_zero,
          Nat.cast_one, add_zero] at ha <;>
        first | (left; linarith) | (right; linarith)
  · rintro ⟨ha | ha, hb⟩ <;> fin_cases j <;>
      simp only [Nat.cast_zero,
        Nat.cast_one, add_zero] <;>
      first
        | exact Or.inl ⟨Or.inl (by linarith), hb⟩
        | exact Or.inl ⟨Or.inr (by linarith), hb⟩
        | exact Or.inr ⟨Or.inl (by linarith), hb⟩

/-- The points with the same image. -/
theorem doubleMap_eq_doubleMap (p q : Fin 2 × Fin 2) (x y : stdSimplex ℝ (Fin 3)) :
    doubleMap p x = doubleMap q y ↔
      ((((unitSquareMap p.1 x).1 : ℝ) + p.2.val = (unitSquareMap q.1 y).1 + q.2.val ∨
        (((unitSquareMap p.1 x).1 : ℝ) + p.2.val = 0 ∧
          ((unitSquareMap q.1 y).1 : ℝ) + q.2.val = 2) ∨
        (((unitSquareMap p.1 x).1 : ℝ) + p.2.val = 2 ∧
          ((unitSquareMap q.1 y).1 : ℝ) + q.2.val = 0)) ∧
      (((unitSquareMap p.1 x).2 : ℝ) = (unitSquareMap q.1 y).2 ∨
        (((unitSquareMap p.1 x).2 : ℝ) = 0 ∧ ((unitSquareMap q.1 y).2 : ℝ) = 1) ∨
        (((unitSquareMap p.1 x).2 : ℝ) = 1 ∧ ((unitSquareMap q.1 y).2 : ℝ) = 0))) := by
  rw [doubleMap, doubleMap, Prod.mk.injEq,
    circle_exp_two_pi_mul_eq_iff (doubleFst_mem _ _) (doubleFst_mem _ _),
    circle_exp_two_pi_mul_eq_iff (unitSquareMap p.1 x).2.2 (unitSquareMap q.1 y).2.2]
  refine and_congr_left' ?_
  constructor <;> rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩) <;>
    first
      | (left; linarith)
      | (right; left; constructor <;> linarith)
      | (right; right; constructor <;> linarith)

/-- Two points go to the same point exactly when they are equal or glued. -/
theorem doubleMap_eq_iff (p q : (_ : Fin 2 × Fin 2) × idealTriangle) :
    doubleMap p.1 (toSimplex p.2) = doubleMap q.1 (toSimplex q.2) ↔
      p = q ∨ SideGlued doubleSide p q := by
  obtain ⟨⟨f, i⟩, x⟩ := p
  obtain ⟨⟨f', i'⟩, y⟩ := q
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, d0, d1, d2⟩ := idealTriangle_facts y
  rw [doubleMap_eq_doubleMap]
  constructor
  · fin_cases f <;> fin_cases f' <;> fin_cases i <;> fin_cases i' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, (unitSquareMap_zero _).1,
        (unitSquareMap_zero _).2, (unitSquareMap_one _).1, (unitSquareMap_one _).2, toSimplex_apply,
        Nat.cast_zero, Nat.cast_one] <;>
      rintro ⟨hu | ⟨hu, hu'⟩ | ⟨hu, hu'⟩, hv | ⟨hv, hv'⟩ | ⟨hv, hv'⟩⟩ <;>
      first
        | (exfalso; linarith)
        | (left
           rw [idealTriangle_ext (x := x) (y := y) (by linarith) (by linarith) (by linarith)]
          )
        | (refine Or.inr ⟨2, 0, by simp, by simp [doubleSide], ?_, ?_, ?_, ?_⟩ <;>
            simp <;> linarith)
        | (refine Or.inr ⟨0, 2, by simp, by simp [doubleSide], ?_, ?_, ?_, ?_⟩ <;>
            simp <;> linarith)
        | (refine Or.inr ⟨0, 1, by simp, by simp [doubleSide], ?_, ?_, ?_, ?_⟩ <;>
            simp <;> linarith)
        | (refine Or.inr ⟨1, 0, by simp, by simp [doubleSide], ?_, ?_, ?_, ?_⟩ <;>
            simp <;> linarith)
        | (refine Or.inr ⟨1, 2, by simp, by simp [doubleSide], ?_, ?_, ?_, ?_⟩ <;>
            simp <;> linarith)
        | (refine Or.inr ⟨2, 1, by simp, by simp [doubleSide], ?_, ?_, ?_, ?_⟩ <;>
            simp <;> linarith)
  · rintro (h | h)
    · rw [Sigma.mk.injEq] at h
      obtain ⟨h, h'⟩ := h
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [eq_of_heq h']
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
      fin_cases f <;> fin_cases f' <;> fin_cases i <;> fin_cases i' <;> fin_cases k <;>
        fin_cases l <;>
        first
          | (exfalso; simp [doubleSide] at hs hne; done)
          | (simp at hp hq h1 h2
             simp [(unitSquareMap_zero _).1, (unitSquareMap_zero _).2, (unitSquareMap_one _).1,
               (unitSquareMap_one _).2]
             constructor <;>
               first
                 | (left; linarith)
                 | (right; left; constructor <;> linarith)
                 | (right; right; constructor <;> linarith))

/-- Every edge is a side. -/
theorem doubleSide_surjective : ∀ e : Fin 3 × Fin 2, ∃ q k, doubleSide q k = e := by
  decide

/-- No edge is a side three times. -/
theorem doubleSide_le_two : SideLeTwo doubleSide := by
  intro p q r
  revert p q r
  decide

/-- The torus without two points, cut into four ideal triangles by six arcs. -/
def twicePuncturedTorus :
    IdealTriangulation Surface.twicePuncturedTorus (Fin 2 × Fin 2) (Fin 3 × Fin 2) :=
  ofClosed torusTwoPoints doubleSide doubleSide_surjective doubleSide_le_two doubleMap
    continuous_doubleMap (fun y _ => doubleMap_cover y) doubleMap_mem_iff doubleMap_eq_iff

end IdealTriangulation

end Surface

end
