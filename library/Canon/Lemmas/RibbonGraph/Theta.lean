/-
An explicit ribbon diagram without free ends: the theta graph, two trivalent coupons joined by
three ribbons.
-/
import Canon.Lemmas.RibbonGraph.Dumbbell

/-!
# The theta graph: two trivalent coupons joined by three ribbons

The diagram `RibbonGraphB.Diagram.theta` is the theta graph seen as a ribbon graph with a coupon
at each of its two trivalent vertices: two flat coupons, one above the other, and three vertical
ribbons from the top base of the lower coupon to the bottom base of the upper one. It has no free
end, so it is a diagram between two boundaries without points, for all directions of the
ribbons.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The theta graph: two coupons joined by three ribbons of directions `ε 0`, `ε 1`, `ε 2`. The
bottom bases of the three ribbons are attached, in this order, to the top base of the coupon
`0`, and their top bases, in the same order, to the bottom base of the coupon `1`: both coupons
are trivalent. -/
abbrev thetaGraph (ε : Fin 3 → Bool) : RibbonGraphB where
  ribbons := 3
  coupons := 2
  dir := ε
  annular := fun _ => false
  legs := fun c top => if c = 0 ∧ top = true then [(0, false), (1, false), (2, false)] else
    if c = 1 ∧ top = false then [(0, true), (1, true), (2, true)] else []
  legs_nodup := fun c top => by
    split_ifs <;> decide
  legs_disjoint := fun c top c' top' h => by
    fin_cases c <;> fin_cases c' <;> cases top <;> cases top' <;> simp at h ⊢
  annular_not_leg := fun _ _ _ _ h => by simp at h

theorem thetaGraph_legs_zero_true (ε : Fin 3 → Bool) :
    (thetaGraph ε).legs 0 true = [(0, false), (1, false), (2, false)] := rfl

theorem thetaGraph_legs_one_false (ε : Fin 3 → Bool) :
    (thetaGraph ε).legs 1 false = [(0, true), (1, true), (2, true)] := rfl

/-- Both coupons of the theta graph are trivalent: three bases of ribbons are attached to each
of them. -/
theorem thetaGraph_length_legs (ε : Fin 3 → Bool) (c : Fin 2) :
    ((thetaGraph ε).legs c false).length + ((thetaGraph ε).legs c true).length = 3 := by
  fin_cases c <;> rfl

/-- No base of a ribbon of the theta graph is free. -/
theorem thetaGraph_not_isFree (ε : Fin 3 → Bool) (b : Fin 3 × Bool) :
    ¬ (thetaGraph ε).IsFree b := by
  rintro ⟨-, h⟩
  obtain ⟨r, e⟩ := b
  cases e
  · refine h 0 true ?_
    rw [thetaGraph_legs_zero_true]
    fin_cases r <;> simp
  · refine h 1 false ?_
    rw [thetaGraph_legs_one_false]
    fin_cases r <;> simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The second coordinates of the three ribbons of the theta graph. -/
def thetaY (r : Fin 3) : ℝ := ![3 / 8, 1 / 2, 5 / 8] r

theorem thetaY_injective : Function.Injective thetaY := by
  intro r r' h
  fin_cases r <;> fin_cases r' <;> simp [thetaY] at h ⊢ <;> norm_num at h

theorem thetaY_mem (r : Fin 3) : 1 / 4 < thetaY r ∧ thetaY r < 3 / 4 := by
  fin_cases r <;> simp [thetaY] <;> norm_num

/-- The ribbons of the theta graph: the vertical segments over the points `(1 / 2, 3 / 8)`,
`(1 / 2, 1 / 2)` and `(1 / 2, 5 / 8)` of the square, from the height `1 / 3` to the height
`2 / 3`. -/
def thetaStrand (r : Fin 3) : ℝ → ℝ × ℝ × ℝ :=
  vsegment (1 / 2, thetaY r) (1 / 3) (2 / 3)

theorem thetaStrand_apply (r : Fin 3) (s : ℝ) :
    thetaStrand r s = (1 / 2, thetaY r, 1 / 3 + 1 / 3 * s) := by
  simp only [thetaStrand, vsegment]
  norm_num

/-- The theta graph drawn in the cube: two flat coupons, the rectangles of the dumbbell, joined
by three vertical ribbons of directions `ε`, coloured by `col`, between two boundaries without
points. Everything lies in the plane of first coordinate `1 / 2`; the ribbons are framed by the
first coordinate direction, and they meet the bases of the coupons at a quarter, a half and
three quarters of their length. -/
def theta {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Fin 3 → Bool)
    (col : (thetaGraph ε).Colouring C) : Diagram A B where
  graph := thetaGraph ε
  colouring := col
  strand := thetaStrand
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
    show LinearIndependent ℝ ![deriv (vsegment (1 / 2, thetaY r) (1 / 3) (2 / 3)) s, _]
    rw [deriv_vsegment]
    exact linearIndependent_vertical (v := (1, 0)) (by simp) (by norm_num)
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' _ _ h
    have h' : thetaStrand r s = thetaStrand r' s' := h
    have hr : r = r' := by
      rw [thetaStrand_apply, thetaStrand_apply] at h'
      exact thetaY_injective (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h')
    subst hr
    exact ⟨rfl, Or.inl (vsegment_injective _ (by norm_num) h')⟩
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
    have h' : thetaStrand r s = dumbbellPlaque c q := h
    rw [thetaStrand_apply, dumbbellPlaque_apply] at h'
    have h3 : 1 / 3 + 1 / 3 * s = (if c = 0 then (1 / 6 : ℝ) else 2 / 3) + 1 / 6 * q.2 :=
      congrArg (fun z => z.2.2) h'
    fin_cases c
    · simp at h3
      refine ⟨false, true, ?_, ?_, ?_⟩
      · show (r, false) ∈ [((0 : Fin 3), false), (1, false), (2, false)]
        fin_cases r <;> simp
      · simp only [level, Bool.false_eq_true, if_false]
        linarith [hs.1, hq.2.2]
      · simp only [level, if_true]
        linarith [hs.1, hq.2.2]
    · simp at h3
      refine ⟨true, false, ?_, ?_, ?_⟩
      · show (r, true) ∈ [((0 : Fin 3), true), (1, true), (2, true)]
        fin_cases r <;> simp
      · simp only [level, if_true]
        linarith [hs.2, hq.2.1]
      · simp only [level, Bool.false_eq_true, if_false]
        linarith [hs.2, hq.2.1]
  legs_attached := by
    intro c top
    fin_cases c <;> cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    · refine ⟨[1 / 4, 1 / 2, 3 / 4], by simp [List.sortedLT_iff_pairwise]; norm_num,
        by norm_num, ?_⟩
      show List.Forall₂ _ [((0 : Fin 3), false), (1, false), (2, false)]
        [(1 / 4 : ℝ), 1 / 2, 3 / 4]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
      all_goals
        refine isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) false true _
          (by norm_num) (by simp [thetaY]; norm_num) (by simp [level]; norm_num)
          (by simp [outward]; norm_num)
    · refine ⟨[1 / 4, 1 / 2, 3 / 4], by simp [List.sortedLT_iff_pairwise]; norm_num,
        by norm_num, ?_⟩
      show List.Forall₂ _ [((0 : Fin 3), true), (1, true), (2, true)]
        [(1 / 4 : ℝ), 1 / 2, 3 / 4]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
      all_goals
        refine isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) true false _
          (by norm_num) (by simp [thetaY]; norm_num) (by simp [level])
          (by simp [outward]; norm_num)
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
  strand_mem_openCube := by
    intro r s hs _
    show thetaStrand r s ∈ openCube
    rw [thetaStrand_apply]
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    have hy := thetaY_mem r
    refine ⟨⟨⟨by norm_num, by norm_num⟩, by linarith [hy.1], by linarith [hy.2]⟩,
      by linarith [hs.1], by linarith [hs.2]⟩
  plaque_mem_openCube := by
    intro c q hq
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · fin_cases c <;>
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] <;> norm_num
    · fin_cases c <;>
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] <;> norm_num
  free_end := fun b hb => absurd hb (thetaGraph_not_isFree ε b)

end Diagram

end RibbonGraphB

end
