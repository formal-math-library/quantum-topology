/-
The triangles of a toric Calabi-Yau threefold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricThreefold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The triangles and their common sides

Every triangle has area one half at each of its vertices, so the two triangles of an interior side
differ, the class of the side is a relation among the ray generators, and the convexity of the
height function makes its degree positive.

## Main results

* `GromovWitten.ToricTriangulation.curveClass_mem_secondHomology`: curves have classes in `H₂`.
* `GromovWitten.ToricTriangulation.exists_degree_pos`: a degree positive on the curves.
-/

namespace GromovWitten.ToricTriangulation

variable (X : ToricTriangulation)

/-- The determinant is one at every vertex of a triangle. -/
theorem det_rotate (σ : Fin X.numTriangles) (i : Fin 3) :
    planeDet (X.vertex σ (i + 1) - X.vertex σ i) (X.vertex σ (i + 2) - X.vertex σ i) = 1 := by
  have h := X.det_eq_one σ
  fin_cases i <;> simp only [planeDet, Prod.fst_sub, Prod.snd_sub, Fin.isValue] at h ⊢ <;>
    simp <;> linarith

/-- The three vertices of a triangle differ. -/
theorem vertex_injective (σ : Fin X.numTriangles) :
    Function.Injective (X.vertex σ) := by
  intro m m' h
  by_contra hne
  have hd := X.det_rotate σ m
  have key : ∀ a b : Fin 3, ¬a = b → b = a + 1 ∨ b = a + 2 := by decide
  have hm := key m m' hne
  rcases hm with rfl | rfl <;> simp [planeDet, ← h] at hd

/-- The two triangles of an interior side differ. -/
theorem source_ne_target (e : X.InteriorSide) :
    e.source.1 ≠ e.target.1 := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  intro h
  simp only [InteriorSide.source, InteriorSide.target] at h h1 h2
  subst h
  have key : ∀ a b : Fin 3, a = b + 1 → a + 1 = b → False := by decide
  exact key i j (X.vertex_injective σ h1) (X.vertex_injective σ h2)

/-- Exchanging source and target negates the framing. -/
theorem framing_swap (e : X.InteriorSide) :
    e.swap.framing = -e.framing := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  have hσ := X.det_rotate σ i
  have hτ := X.det_rotate τ j
  simp only [InteriorSide.framing, InteriorSide.swap, InteriorSide.finish, InteriorSide.start,
    InteriorSide.source, InteriorSide.target, apex, planeDet, Prod.fst_sub, Prod.snd_sub,
    ← h1, ← h2] at hσ hτ h1 h2 ⊢
  ring

/-- The class does not depend on the orientation of the side. -/
theorem curveClass_swap (e : X.InteriorSide) :
    curveClass e.swap = curveClass e := by
  have hn := X.framing_swap e
  have h1 : e.swap.start = e.finish := e.2.2.symm
  have h2 : e.swap.finish = e.start := e.2.1.symm
  simp only [curveClass, h1, h2, InteriorSide.normalDegree, hn]
  rw [show e.swap.source = e.target from rfl, show e.swap.target = e.source from rfl, neg_neg]
  rw [add_comm (Finsupp.single (X.apex e.target) 1), add_right_comm]

/-- A curve class is a relation among the ray generators. -/
theorem curveClass_mem_secondHomology (e : X.InteriorSide) :
    curveClass e ∈ X.secondHomology := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  refine ⟨fun p hp => ?_, ?_⟩
  · simp [curveClass, InteriorSide.start, InteriorSide.finish, InteriorSide.source,
      InteriorSide.target, apex, hp]
  · have hσ := X.det_rotate σ i
    have hτ := X.det_rotate τ j
    simp only [curveClass, map_add, Finsupp.linearCombination_single, InteriorSide.start,
      InteriorSide.finish, InteriorSide.source, InteriorSide.target, InteriorSide.normalDegree,
      InteriorSide.framing, apex, planeDet, Prod.fst_sub, Prod.snd_sub] at *
    simp only [← h1, ← h2] at hτ ⊢
    ext <;> simp
    · linear_combination
        ((X.vertex σ i).1 - (X.vertex σ (i + 2)).1) * hτ +
          ((X.vertex σ (i + 1)).1 - (X.vertex τ (j + 2)).1) * hσ
    · linear_combination
        ((X.vertex σ i).2 - (X.vertex σ (i + 2)).2) * hτ +
          ((X.vertex σ (i + 1)).2 - (X.vertex τ (j + 2)).2) * hσ
    · ring

/-- Every interior side has positive degree on the divisor of the height function. -/
theorem exists_degree_pos :
    ∃ h : ℤ × ℤ → ℤ, ∀ e : X.InteriorSide,
      0 < Finsupp.linearCombination ℤ h (curveClass e) := by
  obtain ⟨h, hh⟩ := X.exists_height
  refine ⟨h, fun e => ?_⟩
  have hrel := (X.curveClass_mem_secondHomology e).2
  have hne := X.source_ne_target e
  have hswap := X.det_rotate e.target.1 e.target.2
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  simp only [InteriorSide.source, InteriorSide.target] at hne hswap h1 h2
  obtain ⟨a, b, c, hon, hoff⟩ := hh σ
  have hout : X.vertex τ (j + 2) ∉ Set.range (X.vertex σ) := by
    rintro ⟨k, hk⟩
    refine hne (X.range_injective ?_)
    have hcard : ∀ m : Fin 3, X.vertex τ m ∈ Set.range (X.vertex σ) := by
      intro m
      have : m = j ∨ m = j + 1 ∨ m = j + 2 := by
        fin_cases j <;> fin_cases m <;> simp
      rcases this with rfl | rfl | rfl
      · exact ⟨_, h2⟩
      · exact ⟨_, h1⟩
      · exact ⟨k, hk⟩
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_range _)).symm
    · rintro _ ⟨m, rfl⟩
      exact hcard m
    · simp [Set.ncard_range_of_injective, X.vertex_injective _]
  have hlt := hoff τ (j + 2) hout
  have e0 := hon i
  have e1 := hon (i + 1)
  have e2 := hon (i + 2)
  simp only [curveClass, map_add, Finsupp.linearCombination_single, InteriorSide.start,
    InteriorSide.finish, InteriorSide.source, InteriorSide.target, apex, Prod.ext_iff, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero]
    at hrel ⊢
  obtain ⟨⟨r1, r2⟩, r3⟩ := hrel
  rw [← e0, ← e1, ← e2]
  nlinarith [congrArg (a * ·) r1, congrArg (b * ·) r2, congrArg (c * ·) r3]

end GromovWitten.ToricTriangulation
