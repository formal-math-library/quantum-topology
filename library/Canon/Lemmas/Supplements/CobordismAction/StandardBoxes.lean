import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Every box is joined to the standard one

Every box is a face of a box whose last vertex is the standard box with the same numbers of
intervals.

## Main definitions

* `Supplements.mixBox J`: the box whose intervals move from those of `J` to the standard ones.

## Main results

* `Supplements.exists_restrictParam_standard`
-/

open HigherBord HigherFusion

noncomputable section

namespace Supplements

/-- The coordinate that tells how far a box has moved: `0` on the last face and `1` at the last
vertex. -/
def mixTime {l : ℕ} (s : ExtSimplex (l + 1)) : ℝ :=
  Real.smoothTransition (s.1 (Fin.last _))

/-- The time lies between `0` and `1`. -/
theorem mixTime_mem {l : ℕ} (s : ExtSimplex (l + 1)) : mixTime s ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The motion of a function on the last face to a constant is smooth. -/
theorem isSmooth_mix {l : ℕ} {g : ExtSimplex l → ℝ} (hg : ExtSimplex.IsSmooth g) (c : ℝ) :
    ExtSimplex.IsSmooth fun s : ExtSimplex (l + 1) =>
      (1 - mixTime s) * g (ExtSimplex.map (Fin.snoc id 0) s) + mixTime s * c := by
  have h : ExtSimplex.IsSmooth (mixTime (l := l)) :=
    (ExtSimplex.isSmooth_coord _).comp_contDiff Real.smoothTransition.contDiff
  exact (((ExtSimplex.isSmooth_const 1).sub h).mul (hg.comp_map _)).add
    (h.mul (ExtSimplex.isSmooth_const c))

/-- Strict inequalities survive the motion. -/
theorem mix_lt_mix {t x y x' y' : ℝ} (ht : t ∈ Set.Icc 0 1) (h : x < y) (h' : x' < y') :
    (1 - t) * x + t * x' < (1 - t) * y + t * y' := by
  rcases ht.1.eq_or_lt with rfl | h₀
  · simpa using h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 ht.2))
      (mul_lt_mul_of_pos_left h' h₀)

/-- Inequalities survive the motion. -/
theorem mix_le_mix {t x y x' y' : ℝ} (ht : t ∈ Set.Icc 0 1) (h : x ≤ y) (h' : x' ≤ y') :
    (1 - t) * x + t * x' ≤ (1 - t) * y + t * y' :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.2 ht.2)) (mul_le_mul_of_nonneg_left h' ht.1)

/-- The box whose intervals move from those of `J` to the standard ones. -/
def mixBox (J : Cell) : Cell :=
  ⟨J.dim + 1, J.len, fun i =>
    { a j s := (1 - mixTime s) * (J.I i).a j (ExtSimplex.map (Fin.snoc id 0) s) +
        mixTime s * (4 * (j : ℕ) - 3)
      b j s := (1 - mixTime s) * (J.I i).b j (ExtSimplex.map (Fin.snoc id 0) s) +
        mixTime s * (4 * (j : ℕ) - 1)
      smooth_a j := isSmooth_mix ((J.I i).smooth_a j) _
      smooth_b j := isSmooth_mix ((J.I i).smooth_b j) _
      lt j s := mix_lt_mix (mixTime_mem s) ((J.I i).lt j _) (by linarith)
      a_mono j j' h s := mix_le_mix (mixTime_mem s) ((J.I i).a_mono j j' h _) (by
        gcongr
        exact h)
      b_mono j j' h s := mix_le_mix (mixTime_mem s) ((J.I i).b_mono j j' h _) (by
        gcongr
        exact h) }, fun i j j' h s => mix_lt_mix (mixTime_mem s) (J.separated i h _) (by
    have h' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
    linarith)⟩

/-- On the last face nothing has moved. -/
theorem mix_map_castSucc {l : ℕ} (g : ExtSimplex l → ℝ) (c : ℝ) (s : ExtSimplex l) :
    (1 - mixTime (ExtSimplex.map Fin.castSucc s)) *
      g (ExtSimplex.map (Fin.snoc id 0) (ExtSimplex.map Fin.castSucc s)) +
        mixTime (ExtSimplex.map Fin.castSucc s) * c = g s := by
  have h : (ExtSimplex.map Fin.castSucc s).1 (Fin.last _) = 0 := by
    rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
    exact Finset.sum_eq_zero fun i hi =>
      absurd (Finset.mem_filter.1 hi).2 (Fin.castSucc_ne_last i)
  have h' : (Fin.snoc id 0 : Fin (l + 2) → Fin (l + 1)) ∘ Fin.castSucc = id :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => Fin (l + 1)) _ _ i
  rw [mixTime, h, Real.smoothTransition.zero, ← ExtSimplex.map_comp, h', ExtSimplex.map_id,
    sub_zero, one_mul, zero_mul, add_zero]

/-- At the last vertex everything has moved. -/
theorem mix_map_last {l : ℕ} (x c : ℝ) (s : ExtSimplex 0) :
    (1 - mixTime (ExtSimplex.map (fun _ => Fin.last (l + 1)) s)) * x +
      mixTime (ExtSimplex.map (fun _ => Fin.last (l + 1)) s) * c = c := by
  have h : mixTime (ExtSimplex.map (fun _ => Fin.last (l + 1)) s) = 1 := by
    rw [Subsingleton.elim s (ExtSimplex.vertex 0), ExtSimplex.map_vertex, mixTime]
    exact (congrArg Real.smoothTransition (Pi.single_eq_same _ _)).trans Real.smoothTransition.one
  rw [h, sub_self, zero_mul, one_mul, zero_add]

/-- **Every box is a face of a box whose last vertex is the standard box with the same numbers of
intervals.** -/
theorem exists_restrictParam_standard (J : Cell) :
    ∃ (N : Cell) (θ : Fin (J.dim + 1) →o Fin (N.dim + 1)) (v : Fin 1 →o Fin (N.dim + 1)),
      N.restrictParam θ = J ∧ N.restrictParam v = Cell.standard J.len := by
  refine ⟨mixBox J, Fin.castSuccOrderEmb.toOrderHom, OrderHom.const _ (Fin.last _), ?_, ?_⟩
  · refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i =>
      IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_))))))
    exacts [mix_map_castSucc ((J.I i).a j) _ s, mix_map_castSucc ((J.I i).b j) _ s]
  · refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i =>
      IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_))))))
    exacts [mix_map_last _ _ s, mix_map_last _ _ s]

end Supplements

end
