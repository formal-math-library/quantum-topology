/-
The series of a coloured tripod.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Strutless
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval

/-!
# The series of a coloured tripod

Modulo the relations AS and IHX a tripod alternates in the colours of its legs, and these colours
are told apart up to rotations.

## Main results

* `Supplements.LMOFunctor.ofDiagram_tripod_comp`: the tripod alternates in its colours.
* `Supplements.LMOFunctor.ofDiagram_tripod_eq_iff`: when two coloured tripods are equal.
-/

namespace Supplements.LMOFunctor

open FiniteTypeFoundations Jacobi

variable {C : Type}

/-- Two colourings of one diagram give proportional series exactly if they give proportional
classes. -/
theorem ofDiagram_eq_smul_iff {V L : Type} [Fintype V] [Fintype L] {G : Diagram V L} {u u' : L → C}
    {r : ℚ} : JacobiSeries.ofDiagram ℚ G u = r • JacobiSeries.ofDiagram ℚ G u' ↔
      DiagramSpace.of ℚ G u = r • DiagramSpace.of ℚ G u' := by
  have h (v : L → C) : GradedCompletion.component _ ((Fintype.card V + Fintype.card L) / 2)
      (JacobiSeries.ofDiagram ℚ G v) = DiagramSpace.of ℚ G v :=
    (GradedCompletion.component_ofHomogeneous _ _ _).trans (if_pos rfl)
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← h, ← h, e, map_smul]
  · rw [JacobiSeries.ofDiagram, JacobiSeries.ofDiagram, ← map_smul]
    exact congrArg _ (Subtype.ext e)

/-- Two legs of the tripod exchange their places as two half-edges at its vertex do. -/
theorem map_swap_tripod (i j : Fin 3) :
    Diagram.tripod.map (Equiv.sumCongr (Equiv.prodCongr (.refl (Fin 1)) (.refl (Fin 3)))
      (Equiv.swap i j)) = Diagram.tripod.conj (Equiv.swap (Sum.inl (0, i)) (Sum.inl (0, j))) := by
  refine Diagram.ext fun x => ?_
  revert i j x
  decide

/-- **The tripod alternates in its colours.** -/
theorem ofDiagram_tripod_comp (col : Fin 3 → C) (σ : Equiv.Perm (Fin 3)) :
    JacobiSeries.ofDiagram ℚ Diagram.tripod (col ∘ σ) =
      ((σ.sign : ℤ) : ℚ) • JacobiSeries.ofDiagram ℚ Diagram.tripod col := by
  rw [ofDiagram_eq_smul_iff]
  induction σ using Equiv.Perm.swap_induction_on generalizing col with
  | one => simp
  | swap_mul σ i j hij ih =>
    have h : DiagramSpace.of ℚ Diagram.tripod (col ∘ Equiv.swap i j) =
        -DiagramSpace.of ℚ Diagram.tripod col := by
      rw [← DiagramSpace.of_swap_slots Diagram.tripod col 0 hij, ← map_swap_tripod]
      exact (DiagramSpace.of_map Diagram.tripod (.refl _) (Equiv.swap i j) _ col fun l => rfl).symm
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, h, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij]
    simp

open Classical in
/-- The value of a coloured tripod at the dual basis of three different colours `col`: the sign of
the rearrangement, or zero. -/
theorem crossEval_tripod_of_injective {col : Fin 3 → C} (hcol : Function.Injective col)
    {u : Fin 3 → C} {c : Fin 3 → Fin 3} (hu : u = col ∘ c) :
    DiagramSpace.crossEval ℚ (fun x a => if x = col a then 1 else 0)
      (DiagramSpace.of ℚ Diagram.tripod u) = epsilonInt (c 0) (c 1) (c 2) := by
  rw [DiagramSpace.crossEval_tripod, Finset.sum_eq_single c]
  · simp [hu, Jacobi.epsilon]
  · intro d _ hd
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hd
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun e => hl (hcol (by simp_all))), zero_mul]
  · exact fun h => absurd (Finset.mem_univ c) h

/-- The tripod is zero exactly if two of its colours agree. -/
theorem ofDiagram_tripod_eq_zero_iff {col : Fin 3 → C} :
    JacobiSeries.ofDiagram ℚ Diagram.tripod col = 0 ↔ ¬ Function.Injective col := by
  constructor
  · intro h hcol
    have e := ofDiagram_eq_smul_iff.1 (h.trans (zero_smul ℚ _).symm :
      JacobiSeries.ofDiagram ℚ Diagram.tripod col =
        (0 : ℚ) • JacobiSeries.ofDiagram ℚ Diagram.tripod col)
    have e' := crossEval_tripod_of_injective hcol (Function.comp_id col).symm
    rw [e, zero_smul, map_zero, id, id, id, epsilonInt_zero_one_two] at e'
    norm_num at e'
  · intro h
    obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.1 h
    have h2 := ofDiagram_tripod_comp col (Equiv.swap i j)
    rw [show col ∘ Equiv.swap i j = col from funext fun l => by
      rcases eq_or_ne l i with rfl | hi
      · simp [e]
      rcases eq_or_ne l j with rfl | hj
      · simp [e]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj], Equiv.Perm.sign_swap hij] at h2
    have h3 : (2 : ℚ) • JacobiSeries.ofDiagram ℚ Diagram.tripod col = 0 := by
      rw [two_smul]
      nth_rw 1 [h2]
      simp
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- **When two coloured tripods are equal**: the colours arise from each other by a rotation, or two
colours agree in both, which are then zero. -/
theorem ofDiagram_tripod_eq_iff {col col' : Fin 3 → C} :
    JacobiSeries.ofDiagram ℚ Diagram.tripod col = JacobiSeries.ofDiagram ℚ Diagram.tripod col' ↔
      (∃ r, ∀ i, col' i = col (i + r)) ∨
        ¬ Function.Injective col ∧ ¬ Function.Injective col' := by
  classical
  constructor
  · intro h
    by_cases hcol : Function.Injective col
    · refine .inl ?_
      have e := congrArg (DiagramSpace.crossEval ℚ fun x a => if x = col a then 1 else 0)
        (ofDiagram_eq_smul_iff.1 (h.trans (one_smul ℚ _).symm))
      rw [crossEval_tripod_of_injective hcol (Function.comp_id col).symm, one_smul] at e
      have hne : DiagramSpace.crossEval ℚ (fun x a => if x = col a then 1 else 0)
          (DiagramSpace.of ℚ Diagram.tripod col') ≠ 0 := by
        rw [← e]
        decide
      rw [DiagramSpace.crossEval_tripod] at hne
      obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hc : col' = col ∘ c := funext fun l => by
        by_contra hl
        exact hc (by rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl), zero_mul])
      rw [crossEval_tripod_of_injective hcol hc] at e
      have key : ∀ c : Fin 3 → Fin 3, epsilonInt 0 1 2 = epsilonInt (c 0) (c 1) (c 2) →
          ∃ r, ∀ i, c i = i + r := by decide
      obtain ⟨r, hr⟩ := key c (Int.cast_injective e)
      exact ⟨r, fun i => (congrFun hc i).trans (congrArg col (hr i))⟩
    · exact .inr ⟨hcol, ofDiagram_tripod_eq_zero_iff.1
        (h.symm.trans (ofDiagram_tripod_eq_zero_iff.2 hcol))⟩
  · rintro (⟨r, hr⟩ | ⟨h, h'⟩)
    · have hr : col' = col ∘ Equiv.addRight r := funext hr
      have hs : ∀ r : Fin 3, (Equiv.addRight r).sign = 1 := by decide
      rw [hr, ofDiagram_tripod_comp, hs]
      simp
    · rw [ofDiagram_tripod_eq_zero_iff.2 h, ofDiagram_tripod_eq_zero_iff.2 h']

end Supplements.LMOFunctor
