/-
An explicit ribbon diagram without free ends: two coupons joined by one ribbon.
-/
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Two coupons joined by a ribbon

The diagram `RibbonGraphB.Diagram.dumbbell` has two flat coupons, one above the other, and one
vertical ribbon from the top base of the lower coupon to the bottom base of the upper one. It has
no free end, so it is a diagram between two boundaries without points for both directions of
the ribbon.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The ribbon graph of two coupons joined by one ribbon of direction `ε`: the bottom base of
the ribbon is attached to the top base of the coupon `0` and its top base to the bottom base of
the coupon `1`. -/
abbrev dumbbellGraph (ε : Bool) : RibbonGraphB where
  ribbons := 1
  coupons := 2
  dir := fun _ => ε
  annular := fun _ => false
  legs := fun c top => if c = 0 ∧ top = true then [(0, false)] else
    if c = 1 ∧ top = false then [(0, true)] else []
  legs_nodup := fun c top => by
    split_ifs <;> simp
  legs_disjoint := fun c top c' top' h => by
    fin_cases c <;> fin_cases c' <;> cases top <;> cases top' <;> simp at h ⊢
  annular_not_leg := fun _ _ _ _ h => by simp at h

theorem dumbbellGraph_legs_zero_true (ε : Bool) :
    (dumbbellGraph ε).legs 0 true = [(0, false)] := rfl

theorem dumbbellGraph_legs_one_false (ε : Bool) :
    (dumbbellGraph ε).legs 1 false = [(0, true)] := rfl

/-- No base of the ribbon of the dumbbell graph is free. -/
theorem dumbbellGraph_not_isFree (ε : Bool) (b : Fin 1 × Bool) : ¬ (dumbbellGraph ε).IsFree b := by
  rintro ⟨-, h⟩
  obtain ⟨r, e⟩ := b
  have hr : r = 0 := Subsingleton.elim r 0
  subst hr
  cases e
  · exact h 0 true (by rw [dumbbellGraph_legs_zero_true]; simp)
  · exact h 1 false (by rw [dumbbellGraph_legs_one_false]; simp)

/-- Every ribbon attached to a coupon of the dumbbell graph is directed upwards there exactly
when the ribbon has the direction `+`. -/
theorem dumbbellGraph_upward (ε : Bool) {c : Fin 2} {top : Bool} {b : Fin 1 × Bool}
    (hb : b ∈ (dumbbellGraph ε).legs c top) : (dumbbellGraph ε).upward b (!top) = ε := by
  fin_cases c <;> cases top <;> cases ε <;> simp_all [RibbonGraphB.upward]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The rectangles of the two coupons of the dumbbell: in the plane of first coordinate `1 / 2`,
between the second coordinates `1 / 4` and `3 / 4`, the lower one between the heights `1 / 6` and
`1 / 3` and the upper one between the heights `2 / 3` and `5 / 6`. -/
def dumbbellPlaque (c : Fin 2) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (1 / 2, 1 / 4, if c = 0 then 1 / 6 else 2 / 3) (1 / 2) (1 / 6)

theorem dumbbellPlaque_apply (c : Fin 2) (q : ℝ × ℝ) :
    dumbbellPlaque c q =
      (1 / 2, 1 / 4 + 1 / 2 * q.1, (if c = 0 then 1 / 6 else 2 / 3) + 1 / 6 * q.2) :=
  rfl

/-- The ribbon of the dumbbell: the vertical segment over the centre of the square from the
height `1 / 3` to the height `2 / 3`. -/
def dumbbellStrand : ℝ → ℝ × ℝ × ℝ :=
  vsegment (1 / 2, 1 / 2) (1 / 3) (2 / 3)

theorem dumbbellStrand_apply (s : ℝ) : dumbbellStrand s = (1 / 2, 1 / 2, 1 / 3 + 1 / 3 * s) := by
  simp only [dumbbellStrand, vsegment]
  norm_num

/-- Two flat coupons joined by a vertical ribbon of direction `ε`, coloured by `col`, between
two boundaries without points. Everything lies in the plane of first coordinate `1 / 2`; the
ribbon is framed by the first coordinate direction. -/
def dumbbell {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) : Diagram A B where
  graph := dumbbellGraph ε
  colouring := col
  strand := fun _ => dumbbellStrand
  framing := fun _ _ => (1, 0, 0)
  plaque := dumbbellPlaque
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := by
    intro c q _
    rw [dumbbellPlaque, fderiv_flatPlaque]
    norm_num
  strand_contDiff := fun _ => contDiff_vsegment _ _ _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := by
    intro r s _
    show LinearIndependent ℝ ![deriv (vsegment (1 / 2, 1 / 2) (1 / 3) (2 / 3)) s, _]
    rw [deriv_vsegment]
    exact linearIndependent_vertical (v := (1, 0)) (by simp) (by norm_num)
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' _ _ h
    exact ⟨Subsingleton.elim r r', Or.inl (vsegment_injective _ (by norm_num) h)⟩
  plaque_injective := by
    intro c c' q q' hq hq' h
    have h3 : (if c = 0 then (1 / 6 : ℝ) else 2 / 3) + 1 / 6 * q.2 =
        (if c' = 0 then (1 / 6 : ℝ) else 2 / 3) + 1 / 6 * q'.2 := by
      rw [dumbbellPlaque_apply, dumbbellPlaque_apply] at h
      exact congrArg (fun z => z.2.2) h
    have hc : c = c' := by
      fin_cases c <;> fin_cases c'
      · rfl
      · exfalso
        simp at h3
        linarith [hq.2.2, hq'.2.1]
      · exfalso
        simp at h3
        linarith [hq.2.1, hq'.2.2]
      · rfl
    subst hc
    exact ⟨rfl, flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque := by
    intro r c s q hs hq h
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have h' : dumbbellStrand s = dumbbellPlaque c q := h
    rw [dumbbellStrand_apply, dumbbellPlaque_apply] at h'
    have h3 : 1 / 3 + 1 / 3 * s = (if c = 0 then (1 / 6 : ℝ) else 2 / 3) + 1 / 6 * q.2 :=
      congrArg (fun z => z.2.2) h'
    fin_cases c
    · simp at h3
      refine ⟨false, true, List.mem_singleton_self ((0 : Fin 1), false), ?_, ?_⟩
      · simp only [level, Bool.false_eq_true, if_false]
        linarith [hs.1, hq.2.2]
      · simp only [level, if_true]
        linarith [hs.1, hq.2.2]
    · simp at h3
      refine ⟨true, false, List.mem_singleton_self ((0 : Fin 1), true), ?_, ?_⟩
      · simp only [level, if_true]
        linarith [hs.2, hq.2.1]
      · simp only [level, Bool.false_eq_true, if_false]
        linarith [hs.2, hq.2.1]
  legs_attached := by
    intro c top
    fin_cases c <;> cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    · refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
      show List.Forall₂ _ [((0 : Fin 1), false)] [(1 / 2 : ℝ)]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      refine isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) false true _
        (by norm_num) (by norm_num) (by simp [level]; norm_num) (by simp [outward]; norm_num)
    · refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
      show List.Forall₂ _ [((0 : Fin 1), true)] [(1 / 2 : ℝ)]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      refine isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) true false _
        (by norm_num) (by norm_num) (by simp [level]) (by simp [outward]; norm_num)
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
  strand_mem_openCube := by
    intro r s hs _
    show dumbbellStrand s ∈ openCube
    rw [dumbbellStrand_apply]
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    refine ⟨⟨by norm_num, by norm_num⟩, by linarith [hs.1], by linarith [hs.2]⟩
  plaque_mem_openCube := by
    intro c q hq
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · fin_cases c <;>
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] <;> norm_num
    · fin_cases c <;>
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] <;> norm_num
  free_end := fun b hb => absurd hb (dumbbellGraph_not_isFree ε b)

end Diagram

end RibbonGraphB

end
