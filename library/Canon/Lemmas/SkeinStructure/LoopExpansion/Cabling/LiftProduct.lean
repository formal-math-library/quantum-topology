import Canon.Jacobi.Algebra
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.Wheeling.Kernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.LiftPairing

/-!
# Lifting products

Lifting the legs to other sites respects stacking, and the disjoint union with an open diagram at
a colour with a single copy.

## Main statements

* `SkeinStructure.LoopExpansion.liftSites_mul`, `liftSites_one`: lifting is multiplicative.
* `SkeinStructure.LoopExpansion.liftSites_union`: the union at a colour with one copy is kept.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {k : Type*} [CommRing k] {S T : Type} [DecidableEq S] [Fintype T] [DecidableEq T]
  {f : T → Option S} {κ : S → SiteKind} {κ' : T → SiteKind}
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
  (hf : ∀ t s, f t = some s → κ' t = κ s)

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
/-- A lift of a stack is a lift of each factor. -/
theorem isSiteLift_stack {D E : TangleDiagram S} {g : D.L ⊕ E.L → T} :
    IsSiteLift f (D.stack E) g ↔
      IsSiteLift f D (g ∘ Sum.inl) ∧ IsSiteLift f E (g ∘ Sum.inr) := by
  constructor
  · exact fun h => ⟨fun s l hl => h s _ (List.mem_append_left _ (List.mem_map_of_mem hl)),
      fun s l hl => h s _ (List.mem_append_right _ (List.mem_map_of_mem hl))⟩
  · rintro ⟨hD, hE⟩ s (l | l) hl <;> rcases List.mem_append.mp hl with hl | hl <;>
      obtain ⟨l', hl', he⟩ := List.mem_map.mp hl <;> cases he
    · exact hD s l hl'
    · exact hE s l hl'

omit [DecidableEq S] [Fintype T] in
/-- The legs of a lifted stack. -/
theorem liftDiagram_stack {D E : TangleDiagram S} {g : D.L ⊕ E.L → T}
    (h : IsSiteLift f (D.stack E) g) :
    liftDiagram f (D.stack E) g h =
      (liftDiagram f D (g ∘ Sum.inl) (isSiteLift_stack.mp h).1).stack
        (liftDiagram f E (g ∘ Sum.inr) (isSiteLift_stack.mp h).2) := by
  refine mk_legs_congr _ (funext fun t => ?_) ..
  change ((f t).elim [] fun s => (D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).filter
      (fun l => decide (g l = t)) =
    (liftedLegs f D (g ∘ Sum.inl) t).map (Sum.inl (β := E.L)) ++
      (liftedLegs f E (g ∘ Sum.inr) t).map (Sum.inr (α := D.L))
  unfold liftedLegs
  cases f t with
  | none => rfl
  | some s =>
    simp only [Option.elim_some, List.filter_append, List.filter_map]
    rfl

/-- Lifts of a product are products of lifts. -/
theorem liftSites_mul [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
    [Fact (∀ t, κ' t = SiteKind.interval ∨ κ' t = SiteKind.asterisk)]
    (a b : TangleSpace k κ) :
    liftSites k κ κ' f hκ hf (a * b) =
      liftSites k κ κ' f hκ hf a * liftSites k κ κ' f hκ hf b := by
  classical
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of, liftSites_of, liftSites_of, liftSites_of, liftSum, liftSum, liftSum,
        sum_dite_eq_sum_subtype, sum_dite_eq_sum_subtype, sum_dite_eq_sum_subtype,
        Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      let e : {g : (D.stack E).L → T // IsSiteLift f (D.stack E) g} ≃
          {g : D.L → T // IsSiteLift f D g} × {g : E.L → T // IsSiteLift f E g} :=
        { toFun := fun g => (⟨g.1 ∘ Sum.inl, (isSiteLift_stack.mp g.2).1⟩,
            ⟨g.1 ∘ Sum.inr, (isSiteLift_stack.mp g.2).2⟩)
          invFun := fun g => ⟨Sum.elim g.1.1 g.2.1, isSiteLift_stack.mpr ⟨g.1.2, g.2.2⟩⟩
          left_inv := fun g => Subtype.ext (Sum.elim_comp_inl_inr g.1)
          right_inv := fun g => rfl }
      refine Fintype.sum_equiv e _ _ fun g => ?_
      rw [of_mul_of]
      exact congrArg (of k κ') (liftDiagram_stack g.2)
    | hadd b c hb hc => simp only [mul_add, map_add, hb, hc]
    | hsmul r b hb => simp only [mul_smul_comm, map_smul, hb]
  | hadd a c ha hc => simp only [add_mul, map_add, ha, hc]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]

/-- Lifting keeps the unit. -/
theorem liftSites_one [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
    [Fact (∀ t, κ' t = SiteKind.interval ∨ κ' t = SiteKind.asterisk)] :
    liftSites k κ κ' f hκ hf 1 = 1 := by
  classical
  rw [stack_one_def, stack_one_def, liftSites_of, liftSum, sum_dite_eq_sum_subtype]
  have : IsEmpty (TangleDiagram.empty S).L := inferInstanceAs (IsEmpty Empty)
  have h : IsSiteLift f (TangleDiagram.empty S) isEmptyElim := fun _ l _ => isEmptyElim l
  rw [Fintype.sum_eq_single ⟨isEmptyElim, h⟩ fun g hg =>
    absurd (Subtype.ext (funext fun l => isEmptyElim l)) hg]
  refine congrArg (of k κ') (mk_legs_congr _ (funext fun t => ?_) ..)
  change ((f t).elim [] fun _ => ([] : List Empty)).filter _ = []
  cases f t <;> rfl

variable [Invertible (2 : k)] {x : S} {x' : T}

/-- **Lifting commutes with the union at a colour with one copy.** -/
theorem liftSites_union (hfx : f x' = some x) (hux : ∀ t, f t = some x → t = x')
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    (hx' : κ' x' = SiteKind.asterisk ∨ κ' x' = SiteKind.circledAsterisk)
    (c : OpenSpace k) (y : TangleSpace k κ) :
    liftSites k κ κ' f hκ hf (union k κ x hx c y) =
      union k κ' x' hx' c (liftSites k κ κ' f hκ hf y) := by
  classical
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction y using induction_on with
    | h0 => simp
    | hof D =>
      rw [union_of_of, liftSites_of, liftSites_of, liftSum, liftSum, sum_dite_eq_sum_subtype,
        sum_dite_eq_sum_subtype, map_sum]
      have hC : ∀ g : C.L ⊕ D.L → T, IsSiteLift f (unionAt x C D) g → ∀ l, g (Sum.inl l) = x' :=
        fun g hg l => hux _ (hg x _ (List.mem_append_left _ (by
          rw [if_pos rfl]
          exact List.mem_map_of_mem (mem_legs_unit C l))))
      have hout : ∀ g : D.L → T, IsSiteLift f D g →
          IsSiteLift f (unionAt x C D) (Sum.elim (fun _ => x') g) := by
        rintro g hg s (l | l) hl <;> rcases List.mem_append.mp hl with hl | hl
        · obtain rfl : s = x := by
            by_contra e
            rw [if_neg e] at hl
            exact List.not_mem_nil hl
          exact hfx
        · obtain ⟨l', -, he⟩ := List.mem_map.mp hl
          cases he
        · split_ifs at hl
          · obtain ⟨l', -, he⟩ := List.mem_map.mp hl
            cases he
          · exact absurd hl List.not_mem_nil
        · obtain ⟨l', hl', he⟩ := List.mem_map.mp hl
          cases he
          exact hg s l hl'
      let e : {g : (unionAt x C D).L → T // IsSiteLift f (unionAt x C D) g} ≃
          {g : D.L → T // IsSiteLift f D g} :=
        { toFun := fun g => ⟨fun l => g.1 (Sum.inr l), fun s l hl =>
            g.2 s _ (List.mem_append_right _ (List.mem_map_of_mem hl))⟩
          invFun := fun g => ⟨Sum.elim (fun _ => x') g.1, hout g.1 g.2⟩
          left_inv := fun g => Subtype.ext (funext fun l => by
            rcases l with l | l
            · exact (hC g.1 g.2 l).symm
            · rfl)
          right_inv := fun g => rfl }
      refine Fintype.sum_equiv e _ _ fun g => ?_
      rw [union_of_of]
      refine congrArg (of k κ') (mk_legs_congr _ (funext fun t => ?_) ..)
      change ((f t).elim [] fun s =>
          (if s = x then (C.legs ()).map (Sum.inl (β := D.L)) else []) ++
            (D.legs s).map (Sum.inr (α := C.L))).filter (fun l => decide (g.1 l = t)) =
        (if t = x' then (C.legs ()).map (Sum.inl (β := D.L)) else []) ++
          (liftedLegs f D (fun l => g.1 (Sum.inr l)) t).map (Sum.inr (α := C.L))
      unfold liftedLegs
      rcases hft : f t with _ | s
      · rw [if_neg fun e : t = x' => by simp [e, hfx] at hft]
        rfl
      · refine (List.filter_append ..).trans (congrArg₂ (· ++ ·) ?_ ?_)
        rotate_left
        · exact List.filter_map ..
        by_cases hs : s = x
        · subst hs
          rw [if_pos rfl, if_pos (hux t hft)]
          refine List.filter_eq_self.mpr fun l hl => ?_
          obtain ⟨l', -, rfl⟩ := List.mem_map.mp hl
          simp [hC g.1 g.2 l', hux t hft]
        · rw [if_neg hs, if_neg fun e : t = x' => hs (Option.some.inj (hft.symm.trans (e ▸ hfx)))]
          rfl
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end SkeinStructure.LoopExpansion

end
