/-
Drawings in the plane of the complete graph on five points and of the utility graph.
-/
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Two graphs that cannot be drawn in the plane

For two edges of a plane graph without common end, the difference of their points is a map of a
square to the punctured plane, so the turns of one edge seen from the ends of the other satisfy
one linear equation.  For the complete graph on five points and for the utility graph the sum of
these equations says that an odd number is even.  Edges are any paths; only edges without
common end have to be disjoint.

## Main results

* `SkeinStructure.Guts.exists_turns`: the equations.
* `SkeinStructure.Guts.false_of_paths_k5`, `SkeinStructure.Guts.false_of_paths_k33`.
-/

open Set Complex
open scoped Real

noncomputable section

namespace SkeinStructure.Guts

/-- Two continuous logarithms of one function change by the same amount. -/
theorem log_change_eq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, exp (f x) = exp (g x)) (x y : ℝ) : f y - f x = g y - g x := by
  have key := congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hf
    (g₂ := fun z => g z + (f x - g x)) (by fun_prop) (funext fun z => ?_) x (by ring)) y
  · rw [key]
    ring
  · refine Subtype.ext ?_
    show exp (f z) = exp (g z + (f x - g x))
    rw [exp_add, exp_sub, h x, div_self (exp_ne_zero _), mul_one, h z]

/-- A function without zeros on the plane has a continuous logarithm. -/
theorem exists_log {f : ℝ × ℝ → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ x, exp (g x) = f x := by
  have : ContractibleSpace ↥(univ : Set (ℝ × ℝ)) :=
    (convex_univ (𝕜 := ℝ)).contractibleSpace univ_nonempty
  have hU : IsSimplyConnected (univ : Set (ℝ × ℝ)) :=
    inferInstanceAs (SimplyConnectedSpace ↥(univ : Set (ℝ × ℝ)))
  obtain ⟨g, hg, h⟩ := exists_continuousOn_eqOn_exp_comp hU isOpen_univ hf.continuousOn
    (by rintro ⟨x, -, hx⟩; exact h0 x hx)
  exact ⟨g, continuousOn_univ.1 hg, fun x => h (mem_univ x)⟩

variable {n k : ℕ}

/-- One if the second point comes before the first. -/
def turnBit (u v : Fin n) : ℤ :=
  if v < u then 1 else 0

/-- Exchanging two different points flips the bit. -/
theorem turnBit_symm {u v : Fin n} (h : u ≠ v) : turnBit v u = 1 - turnBit u v := by
  rcases h.lt_or_gt with h | h <;> simp [turnBit, h, h.not_gt]

/-- In a drawing, two edges without common end give one equation between the numbers of turns. -/
theorem exists_turns (ends : Fin k → Fin n × Fin n) (p : Fin n → ℂ) (hp : Function.Injective p)
    (e : ∀ s, Path (p (ends s).1) (p (ends s).2))
    (hv : ∀ s v, v ≠ (ends s).1 → v ≠ (ends s).2 → ∀ x, e s x ≠ p v)
    (he : ∀ s t, (ends s).1 ≠ (ends t).1 → (ends s).1 ≠ (ends t).2 → (ends s).2 ≠ (ends t).1 →
      (ends s).2 ≠ (ends t).2 → ∀ x y, e s x ≠ e t y) :
    ∃ N : Fin n → Fin k → ℤ, ∀ s t, (ends s).1 ≠ (ends t).1 → (ends s).1 ≠ (ends t).2 →
      (ends s).2 ≠ (ends t).1 → (ends s).2 ≠ (ends t).2 →
      N (ends s).1 t + N (ends t).2 s - N (ends t).1 s - N (ends s).2 t +
        (turnBit (ends s).1 (ends t).2 - turnBit (ends s).1 (ends t).1 +
          turnBit (ends t).2 (ends s).2 - turnBit (ends t).1 (ends s).2) = 0 := by
  classical
  let ℓ : Fin n → Fin n → ℂ := fun u v => log (p (max u v) - p (min u v))
  have hℓ : ∀ u v, ℓ v u = ℓ u v := fun u v => by simp only [ℓ, max_comm, min_comm]
  let φ : Fin n → Fin n → ℂ := fun u v => ℓ u v + turnBit u v * (π * I)
  have hφ : ∀ {u v}, u ≠ v → exp (φ u v) = p v - p u := by
    intro u v h
    simp only [φ, ℓ, exp_add]
    rcases h.lt_or_gt with h | h
    · rw [max_eq_right h.le, min_eq_left h.le, exp_log (sub_ne_zero.2 (hp.ne h.ne'))]
      simp [turnBit, h.not_gt]
    · rw [max_eq_left h.le, min_eq_right h.le, exp_log (sub_ne_zero.2 (hp.ne h.ne'))]
      simp [turnBit, h, exp_pi_mul_I]
  -- the turns of an edge seen from a point
  have hturn : ∀ v s, ∃ N : ℤ, v ≠ (ends s).1 → v ≠ (ends s).2 → ∀ f : ℝ → ℂ, Continuous f →
      (∀ x, exp (f x) = e s (projIcc 0 1 zero_le_one x) - p v) →
      f 1 - f 0 = φ v (ends s).2 - φ v (ends s).1 + N * (2 * π * I) := by
    intro v s
    by_cases h : v ≠ (ends s).1 ∧ v ≠ (ends s).2
    · obtain ⟨G, hG, hGe⟩ := exists_log
        (f := fun q : ℝ × ℝ => e s (projIcc 0 1 zero_le_one q.1) - p v) (by fun_prop)
        fun q => sub_ne_zero.2 (hv s v h.1 h.2 _)
      obtain ⟨N, hN⟩ := exp_eq_exp_iff_exists_int.1
        (show exp (G (1, 0) - G (0, 0)) = exp (φ v (ends s).2 - φ v (ends s).1) by
          rw [exp_sub, exp_sub, hGe, hGe, hφ h.1, hφ h.2]
          simp)
      refine ⟨N, fun _ _ f hf hfe => ?_⟩
      rw [log_change_eq hf (g := fun x => G (x, 0)) (by fun_prop) (fun x => by rw [hfe, hGe]),
        hN]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose N hN using hturn
  refine ⟨N, fun s t h11 h12 h21 h22 => ?_⟩
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_log
    (f := fun q : ℝ × ℝ => e t (projIcc 0 1 zero_le_one q.2) - e s (projIcc 0 1 zero_le_one q.1))
    (by fun_prop) fun q => sub_ne_zero.2 (he s t h11 h12 h21 h22 _ _).symm
  set a := (ends s).1 with ha
  set b := (ends s).2 with hb
  set a' := (ends t).1 with ha'
  set b' := (ends t).2 with hb'
  have l0 := hN a t h11 h12 (fun y => Λ (0, y)) (by fun_prop) fun y => by simp [hΛe, ha]
  have l1 := hN b t h21 h22 (fun y => Λ (1, y)) (by fun_prop) fun y => by simp [hΛe, hb]
  have m0 := hN a' s h11.symm h21.symm (fun x => Λ (x, 0) + π * I) (by fun_prop) fun x => by
    simp [exp_add, hΛe, exp_pi_mul_I, ha']
  have m1 := hN b' s h12.symm h22.symm (fun x => Λ (x, 1) + π * I) (by fun_prop) fun x => by
    simp [exp_add, hΛe, exp_pi_mul_I, hb']
  simp only [φ] at l0 l1 m0 m1
  rw [← ha', ← hb'] at l0 l1
  rw [← ha, ← hb] at m0 m1
  rw [hℓ a a', hℓ b a', turnBit_symm h11, turnBit_symm h21] at m0
  rw [hℓ a b', hℓ b b', turnBit_symm h12, turnBit_symm h22] at m1
  refine (Int.cast_eq_zero (α := ℂ)).1 (mul_left_cancel₀ two_pi_I_ne_zero ?_)
  rw [mul_zero, turnBit_symm h22, turnBit_symm h21]
  push_cast at l0 l1 m0 m1 ⊢
  linear_combination m0 - m1 - l0 + l1

/-- The ten edges of the complete graph on five points. -/
def endsK5 : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The nine edges of the utility graph. -/
def endsK33 : Fin 9 → Fin 6 × Fin 6 :=
  ![(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

/-- The complete graph on five points cannot be drawn in the plane. -/
theorem false_of_paths_k5 (p : Fin 5 → ℂ) (hp : Function.Injective p)
    (e : ∀ s, Path (p (endsK5 s).1) (p (endsK5 s).2))
    (hv : ∀ s v, v ≠ (endsK5 s).1 → v ≠ (endsK5 s).2 → ∀ x, e s x ≠ p v)
    (he : ∀ s t, (endsK5 s).1 ≠ (endsK5 t).1 → (endsK5 s).1 ≠ (endsK5 t).2 →
      (endsK5 s).2 ≠ (endsK5 t).1 → (endsK5 s).2 ≠ (endsK5 t).2 → ∀ x y, e s x ≠ e t y) :
    False := by
  obtain ⟨N, h⟩ := exists_turns endsK5 p hp e hv he
  have := h 0 7
  have := h 0 8
  have := h 0 9
  have := h 1 5
  have := h 1 6
  have := h 1 9
  have := h 2 4
  have := h 2 6
  have := h 2 8
  have := h 3 4
  have := h 3 5
  have := h 3 7
  have := h 4 9
  have := h 5 8
  have := h 6 7
  simp [endsK5, turnBit] at *
  omega

/-- The utility graph cannot be drawn in the plane. -/
theorem false_of_paths_k33 (p : Fin 6 → ℂ) (hp : Function.Injective p)
    (e : ∀ s, Path (p (endsK33 s).1) (p (endsK33 s).2))
    (hv : ∀ s v, v ≠ (endsK33 s).1 → v ≠ (endsK33 s).2 → ∀ x, e s x ≠ p v)
    (he : ∀ s t, (endsK33 s).1 ≠ (endsK33 t).1 → (endsK33 s).1 ≠ (endsK33 t).2 →
      (endsK33 s).2 ≠ (endsK33 t).1 → (endsK33 s).2 ≠ (endsK33 t).2 → ∀ x y, e s x ≠ e t y) :
    False := by
  obtain ⟨N, h⟩ := exists_turns endsK33 p hp e hv he
  have := h 0 4
  have := h 0 5
  have := h 0 7
  have := h 0 8
  have := h 1 3
  have := h 1 5
  have := h 1 6
  have := h 1 8
  have := h 2 3
  have := h 2 4
  have := h 2 6
  have := h 2 7
  have := h 3 7
  have := h 3 8
  have := h 4 6
  have := h 4 8
  have := h 5 6
  have := h 5 7
  simp [endsK33, turnBit] at *
  omega

end SkeinStructure.Guts

end
