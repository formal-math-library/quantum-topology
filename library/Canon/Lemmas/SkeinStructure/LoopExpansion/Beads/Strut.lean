/-
Moving a strut of the new colour across the legs on a strand.
-/
import Canon.Lemmas.Jacobi.LegSlide
import Canon.Lemmas.Jacobi.Wheeling.Strut
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Shift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Expand

/-!
# A strut passing a diagram

In the stacking algebra the commutator of one strut between the strand `z` and the new colour
with a diagram is minus the sum, over the legs on `z`, of the diagrams with one more vertex next
to that leg.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.colourStrut k κ z`: one strut from `z` to the new colour.

## Main results

* `SkeinStructure.LoopExpansion.Beads.colourStrut_mul_term_sub`: the commutator.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

namespace SkeinStructure.LoopExpansion.Beads

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind) (z : S)

/-- One strut between the strand `z` and the new colour, as a diagram. -/
abbrev colourStrutDiagram : TangleDiagram (Option S) :=
  TangleDiagram.struts (some z) none (Option.some_ne_none z) 1

/-- One strut between the strand `z` and the new colour. -/
def colourStrut : TangleSpace k (withColour κ) :=
  TangleSpace.of k _ (colourStrutDiagram z)

variable {κ z} (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ)

/-- The strut in front of the diagram. -/
abbrev strutStack (z : S) : TangleDiagram (Option S) := (colourStrutDiagram z).stack (attach D n)

/-- The legs on `z` with the strut in front. -/
theorem strutStack_legs_self :
    (strutStack D n z).legs (some z) =
      Sum.inl (Sum.inl 0) :: (D.legs z).map (fun q => Sum.inr (Sum.inl q)) := by
  change ((colourStrutDiagram z).legs (some z)).map Sum.inl ++
    ((attach D n).legs (some z)).map Sum.inr = _
  rw [TangleDiagram.struts_legs_left]
  exact congrArg (_ :: ·) (List.map_map (f := Sum.inl) (g := Sum.inr) (l := D.legs z))

/-- Moved behind all legs, the strut stands after the diagram. -/
theorem iso_strutStack_setLegs :
    TangleDiagram.Iso (withColour κ)
      ((strutStack D n z).setLegs (some z)
        ((D.legs z).map (fun q => Sum.inr (Sum.inl q)) ++ [Sum.inl (Sum.inl 0)]))
      ((attach D n).stack (colourStrutDiagram z)) := by
  refine TangleDiagram.Iso.of_pair (Equiv.sumComm _ _) (Equiv.sumComm _ _) (fun x => ?_) fun s => ?_
  · rcases x with ⟨v | v, i⟩ | l | l
    · exact v.elim
    · change ((attach D n).graph.sum (colourStrutDiagram z).graph).pair
        (sumEquiv _ _ _ _ (Sum.inl (Sum.inl (v, i)))) = _
      rw [sum_pair_inl]
      change _ = halfEdgeEquiv _ _ (((colourStrutDiagram z).graph.sum (attach D n).graph).pair
        (sumEquiv _ _ _ _ (Sum.inr (Sum.inl (v, i)))))
      rw [sum_pair_inr]
      rcases (attach D n).graph.pair (Sum.inl (v, i)) with ⟨w, j⟩ | m <;> rfl
    · change ((attach D n).graph.sum (colourStrutDiagram z).graph).pair
        (sumEquiv _ _ _ _ (Sum.inr (Sum.inr l))) = _
      rw [sum_pair_inr]
      change _ = halfEdgeEquiv _ _ (((colourStrutDiagram z).graph.sum (attach D n).graph).pair
        (sumEquiv _ _ _ _ (Sum.inl (Sum.inr l))))
      rw [sum_pair_inl]
      rcases (colourStrutDiagram z).graph.pair (Sum.inr l) with ⟨w, j⟩ | m <;> rfl
    · change ((attach D n).graph.sum (colourStrutDiagram z).graph).pair
        (sumEquiv _ _ _ _ (Sum.inl (Sum.inr l))) = _
      rw [sum_pair_inl]
      change _ = halfEdgeEquiv _ _ (((colourStrutDiagram z).graph.sum (attach D n).graph).pair
        (sumEquiv _ _ _ _ (Sum.inr (Sum.inr l))))
      rw [sum_pair_inr]
      rcases (attach D n).graph.pair (Sum.inr l) with ⟨w, j⟩ | m <;> rfl
  · have hperm : List.Perm (α := (strutStack D n z).L)
        ((D.legs z).map (fun q => Sum.inr (Sum.inl q)) ++ [Sum.inl (Sum.inl 0)])
        ((strutStack D n z).legs (some z)) :=
      (List.perm_append_singleton _ _).trans (List.Perm.of_eq (strutStack_legs_self D n).symm)
    rcases s with _ | s
    · rw [setLegs_legs_of_ne (strutStack D n z) (s := some z) _ (Option.some_ne_none z).symm]
      change List.Perm (((attach D n).legs none).map Sum.inl ++
        ((colourStrutDiagram z).legs none).map Sum.inr)
        ((((colourStrutDiagram z).legs none).map Sum.inl ++
          ((attach D n).legs none).map Sum.inr).map (Equiv.sumComm _ _))
      rw [List.map_append, List.map_map, List.map_map]
      exact List.perm_append_comm
    · refine SiteKind.SameLegs.of_eq _ ?_
      by_cases hs : s = z
      · subst hs
        rw [setLegs_legs_self _ hperm]
        refine Eq.trans ?_ List.map_append.symm
        refine congrArg₂ (· ++ ·) ?_ ?_
        · exact (List.map_map (f := Sum.inl) (g := Sum.inl) (l := D.legs s)).trans
            (List.map_map (f := fun q => (Sum.inr (Sum.inl q) : (strutStack D n s).L))
              (g := Equiv.sumComm _ _) (l := D.legs s)).symm
        · rw [TangleDiagram.struts_legs_left]
          rfl
      · rw [setLegs_legs_of_ne (strutStack D n z) (s := some z) _ (fun h => hs (Option.some.inj h))]
        change ((D.legs s).map Sum.inl).map Sum.inl ++
          ((colourStrutDiagram z).legs (some s)).map Sum.inr =
          (((colourStrutDiagram z).legs (some s)).map Sum.inl ++
            ((D.legs s).map Sum.inl).map Sum.inr).map (Equiv.sumComm _ _)
        rw [TangleDiagram.struts_legs_of_ne _ _ _ _ (fun h => hs (Option.some.inj h))
          (Option.some_ne_none s)]
        simp [List.map_map, Function.comp_def]

/-- The legs of the new colour with the strut in front. -/
theorem mem_strutStack_none {c : (strutStack D n z).L} :
    c ∈ (strutStack D n z).legs none ↔
      c = Sum.inl (Sum.inr 0) ∨ ∃ b, c = Sum.inr (Sum.inr b) := by
  refine List.mem_append.trans (or_congr ?_ ?_)
  · rw [TangleDiagram.struts_legs_right]
    exact ⟨fun h => List.mem_singleton.1 h, fun h => List.mem_singleton.2 h⟩
  · constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨b, Finset.mem_toList.2 (Finset.mem_univ b),
          rfl⟩, rfl⟩

/-- A renaming followed by dropping and renaming is a renaming. -/
theorem map_filterMap_map_map {α β γ δ ε : Type*} (g : γ → δ) (f : β → Option γ) (e : ε → β)
    (e' : α → ε) (h : α → δ) (l : List α) (hx : ∀ x, ∃ c, f (e (e' x)) = some c ∧ g c = h x) :
    (((l.map e').map e).filterMap f).map g = l.map h := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨c, hc, hg⟩ := hx x
    simp only [List.map_cons, List.filterMap_cons, hc, ih, hg]

variable (q : D.L)

/-- The vertices of the strut merged into the leg `q`. -/
def mergedVertex : Option (Empty ⊕ (D.V ⊕ Bead n)) ≃ D.V ⊕ Bead (incr n (Sum.inr q)) where
  toFun
    | none => Sum.inr (shiftEquiv n _ none)
    | some (Sum.inl v) => v.elim
    | some (Sum.inr (Sum.inl v)) => Sum.inl v
    | some (Sum.inr (Sum.inr b)) => Sum.inr (shiftEquiv n _ (some b))
  invFun
    | Sum.inl v => some (Sum.inr (Sum.inl v))
    | Sum.inr b => ((shiftEquiv n _).symm b).map fun b' => Sum.inr (Sum.inr b')
  left_inv := by rintro (_ | v | v | b) <;> first | exact v.elim | simp
  right_inv := by
    rintro (v | b)
    · rfl
    · obtain ⟨_ | b, rfl⟩ := (shiftEquiv n (Sum.inr q)).surjective b <;> simp

/-- The legs left by the strut merged into the leg `q`. -/
def mergedLeg : {l : (Fin 1 ⊕ Fin 1) ⊕ (D.L ⊕ Bead n) // l ≠ Sum.inl (Sum.inl 0)} ≃
    D.L ⊕ Bead (incr n (Sum.inr q)) where
  toFun
    | ⟨Sum.inl (Sum.inl i), h⟩ => (h (by rw [Subsingleton.elim i 0])).elim
    | ⟨Sum.inl (Sum.inr _), _⟩ => Sum.inr (shiftEquiv n _ none)
    | ⟨Sum.inr (Sum.inl l), _⟩ => Sum.inl l
    | ⟨Sum.inr (Sum.inr b), _⟩ => Sum.inr (shiftEquiv n _ (some b))
  invFun
    | Sum.inl l => ⟨Sum.inr (Sum.inl l), by simp⟩
    | Sum.inr b => ((shiftEquiv n _).symm b).elim ⟨Sum.inl (Sum.inr 0), by simp⟩
        fun b' => ⟨Sum.inr (Sum.inr b'), by simp⟩
  left_inv := by
    rintro ⟨(i | i) | l | b, h⟩
    · exact (h (by rw [Subsingleton.elim i 0])).elim
    · obtain rfl := Subsingleton.elim i 0
      simp
    · rfl
    · simp
  right_inv := by
    rintro (l | b)
    · rfl
    · obtain ⟨_ | b, rfl⟩ := (shiftEquiv n (Sum.inr q)).surjective b <;> simp

omit [DecidableEq S] in
/-- Two exchanges of half-edges at a vertex that together turn it. -/
theorem pair_turn {T : TangleDiagram S} (v : T.V) (y : HalfEdge T.V T.L) :
    ((T.swapSlots v 0 2).swapSlots v 1 2).graph.pair y =
      Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))
        (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 2)) (T.graph.pair
          (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 2))
            (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) y)))) :=
  (swapSlots_pair (T.swapSlots v 0 2) v 1 2 y).trans
    (congrArg _ (swapSlots_pair T v 0 2 _))

/-- The strut merged into the leg `q` is one more vertex next to `q`, turned. -/
theorem iso_fuse_strutStack :
    TangleDiagram.Iso (withColour κ)
      ((strutStack D n z).fuse (Sum.inr (Sum.inl q)) (Sum.inl (Sum.inl 0)) Sum.inr_ne_inl)
      (((attach D (incr n (Sum.inr q))).swapSlots (Sum.inr (newBead n (Sum.inr q))) 0 2).swapSlots
        (Sum.inr (newBead n (Sum.inr q))) 1 2) := by
  set b : (attach D (incr n (Sum.inr q))).V := Sum.inr (newBead n (Sum.inr q)) with hb
  let f := mergedVertex D n q
  let g := mergedLeg D n q
  let T := attach D (incr n (Sum.inr q))
  let τ₁ : Equiv.Perm (HalfEdge T.V T.L) := Equiv.swap (Sum.inl (b, 0)) (Sum.inl (b, 2))
  let τ₂ : Equiv.Perm (HalfEdge T.V T.L) := Equiv.swap (Sum.inl (b, 1)) (Sum.inl (b, 2))
  let ρ : HalfEdge (strutStack D n z).V (strutStack D n z).L → HalfEdge T.V T.L := fun x =>
    τ₁ (τ₂ (halfEdgeEquiv f g
      (fuseEquiv (Sum.inr (Sum.inl q)) (Sum.inl (Sum.inl 0)) Sum.inr_ne_inl (Sum.inl x))))
  have hne : ∀ (v w : T.V) (i j : Fin 3), v ≠ w ∨ i ≠ j →
      (Sum.inl (v, i) : HalfEdge T.V T.L) ≠ Sum.inl (w, j) := fun v w i j h e =>
    h.elim (fun h => h (congrArg Prod.fst (Sum.inl_injective e)))
      fun h => h (congrArg Prod.snd (Sum.inl_injective e))
  have hvert : ∀ (v : T.V) (i : Fin 3), v ≠ b → τ₁ (τ₂ (Sum.inl (v, i))) = Sum.inl (v, i) :=
    fun v i hv => (congrArg τ₁ (Equiv.swap_apply_of_ne_of_ne (hne _ _ _ _ (Or.inl hv))
      (hne _ _ _ _ (Or.inl hv)))).trans
        (Equiv.swap_apply_of_ne_of_ne (hne _ _ _ _ (Or.inl hv)) (hne _ _ _ _ (Or.inl hv)))
  have hleg₀ : ∀ l : T.L, τ₁ (τ₂ (Sum.inr l)) = Sum.inr l := fun l =>
    (congrArg τ₁ (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl)).trans
      (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl)
  have h1 : τ₁ (τ₂ (Sum.inl (b, 1))) = Sum.inl (b, 0) :=
    (congrArg τ₁ (Equiv.swap_apply_left _ _)).trans (Equiv.swap_apply_right _ _)
  have h2 : τ₁ (τ₂ (Sum.inl (b, 2))) = Sum.inl (b, 1) :=
    (congrArg τ₁ (Equiv.swap_apply_right _ _)).trans
      (Equiv.swap_apply_of_ne_of_ne (hne _ _ _ _ (Or.inr (by decide)))
        (hne _ _ _ _ (Or.inr (by decide))))
  have hother : ∀ (l : (strutStack D n z).L) (hl : l ≠ Sum.inl (Sum.inl 0))
      (_ : l ≠ Sum.inr (Sum.inl q)), ρ (Sum.inr l) = Sum.inr (g ⟨l, hl⟩) := fun l hl hl' =>
    (congrArg (fun y => τ₁ (τ₂ (halfEdgeEquiv f g y)))
      (fuseEquiv_inl_inr_of_ne _ _ Sum.inr_ne_inl hl hl')).trans (hleg₀ _)
  have hend : ρ (Sum.inr (Sum.inl (Sum.inl 0))) = Sum.inl (b, 0) :=
    (congrArg (fun y => τ₁ (τ₂ (halfEdgeEquiv f g y)))
      (fuseEquiv_inl_inr_right _ _ Sum.inr_ne_inl)).trans h1
  have hleg : ρ (Sum.inr (Sum.inl (Sum.inr 0))) = Sum.inr (Sum.inr (newBead n (Sum.inr q))) :=
    hother _ (fun h => Sum.inr_ne_inl (Sum.inl_injective h)) Sum.inl_ne_inr
  have hold : ∀ y : BeadedHalfEdge n, ρ (sumEquiv _ _ _ _ (Sum.inr y)) = shiftHalf n _ y := by
    rintro (⟨v | c, i⟩ | l | c)
    · refine (hvert (Sum.inl v) i Sum.inl_ne_inr).trans ?_
      change _ = shiftOld n (Sum.inr q) (Sum.inl (v, i))
      rw [shiftOld, if_neg Sum.inl_ne_inr]
      rfl
    · exact hvert _ i fun h => Option.some_ne_none c
        ((shiftEquiv n (Sum.inr q)).injective (Sum.inr_injective h))
    · by_cases hl : l = q
      · subst hl
        exact ((congrArg (fun y => τ₁ (τ₂ (halfEdgeEquiv f g y)))
          (fuseEquiv_inl_inr_left _ _ Sum.inr_ne_inl)).trans h2).trans (if_pos rfl).symm
      · exact (hother _ Sum.inr_ne_inl fun h => hl (Sum.inl_injective (Sum.inr_injective h))).trans
          (if_neg fun h => hl (Sum.inr_injective h)).symm
    · exact hother _ Sum.inr_ne_inl fun h => Sum.inr_ne_inl (Sum.inr_injective h)
  have key : ∀ x, attachFun D.graph _ (ρ x) = ρ ((strutStack D n z).graph.pair x) := by
    intro x
    obtain ⟨(⟨v, _⟩ | i | i) | y, rfl⟩ := (sumEquiv _ _ _ _).surjective x
    · exact v.elim
    · obtain rfl := Subsingleton.elim i 0
      refine (congrArg _ hend).trans ?_
      refine Eq.trans ?_ (congrArg ρ (sum_pair_inl (colourStrutDiagram z).graph
        (attach D n).graph _)).symm
      exact hleg.symm
    · obtain rfl := Subsingleton.elim i 0
      refine (congrArg _ hleg).trans ?_
      refine Eq.trans ?_ (congrArg ρ (sum_pair_inl (colourStrutDiagram z).graph
        (attach D n).graph _)).symm
      exact hend.symm
    · refine (congrArg _ (hold y)).trans ((attachFun_shiftHalf n _ D.graph y).trans ?_)
      exact ((congrArg ρ (sum_pair_inr (colourStrutDiagram z).graph
        (attach D n).graph y)).trans (hold _)).symm
  refine Iso.of_fuse (strutStack D n z) Sum.inr_ne_inl f g (fun x => ?_) ?_ fun s => ?_
  · refine (pair_turn (T := T) b _).trans ?_
    refine (congrArg (fun y => τ₂ (τ₁ y)) (key x)).trans ?_
    exact (congrArg τ₂ (Equiv.swap_apply_self _ _ _)).trans (Equiv.swap_apply_self _ _ _)
  · refine (pair_turn (T := T) b _).trans ?_
    have e : τ₁ (τ₂ (Sum.inl (f none, 0))) = Sum.inl (b, 2) :=
      (congrArg τ₁ (Equiv.swap_apply_of_ne_of_ne (hne b b _ _ (Or.inr (by decide)))
        (hne b b _ _ (Or.inr (by decide))))).trans (Equiv.swap_apply_left _ _)
    refine (congrArg (fun y => τ₂ (τ₁ (attachFun D.graph _ y))) e).trans ?_
    refine (congrArg (fun y => τ₂ (τ₁ y)) (attachFun_newBead n _ D.graph)).trans ?_
    exact (congrArg τ₂ (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl)).trans
      (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl)
  · rcases s with _ | s
    · change List.Perm _ _
      refine (List.perm_ext_iff_of_nodup ((attach D _).legs_nodup none)
        ((((strutStack D n z).fuse _ _ _).legs_nodup none).map g.injective)).2 fun l => ?_
      constructor <;> intro hl
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
        refine List.mem_map.2 ⟨g.symm (Sum.inr c), List.mem_filterMap.2
          ⟨(g.symm (Sum.inr c)).1, ?_, dif_pos _⟩, g.apply_symm_apply _⟩
        obtain ⟨_ | c, rfl⟩ := (shiftEquiv n (Sum.inr q)).surjective c
        · rw [show g.symm (Sum.inr (shiftEquiv n (Sum.inr q) none)) =
            ⟨Sum.inl (Sum.inr 0), fun h => Sum.inr_ne_inl (Sum.inl_injective h)⟩ from
            g.symm_apply_eq.2 rfl]
          exact (mem_strutStack_none D n).2 (Or.inl rfl)
        · rw [show g.symm (Sum.inr (shiftEquiv n (Sum.inr q) (some c))) =
            ⟨Sum.inr (Sum.inr c), Sum.inr_ne_inl⟩ from g.symm_apply_eq.2 rfl]
          exact (mem_strutStack_none D n).2 (Or.inr ⟨c, rfl⟩)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
        obtain ⟨c', hc', hcc⟩ := List.mem_filterMap.1 hc
        refine List.mem_map.2 ?_
        rcases (mem_strutStack_none D n).1 hc' with rfl | ⟨i, rfl⟩
        · obtain rfl := Option.some.inj
            ((dif_pos fun h => Sum.inr_ne_inl (Sum.inl_injective h)).symm.trans hcc)
          exact ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
        · obtain rfl := Option.some.inj ((dif_pos Sum.inr_ne_inl).symm.trans hcc)
          exact ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · refine SiteKind.SameLegs.of_eq _ ?_
      have e : ∀ l ∈ (colourStrutDiagram z).legs (some s), l = Sum.inl 0 := fun l hl => by
        by_cases hs : s = z
        · subst hs
          rw [TangleDiagram.struts_legs_left] at hl
          exact List.mem_singleton.1 hl
        · rw [TangleDiagram.struts_legs_of_ne _ _ _ _ (fun h => hs (Option.some.inj h))
            (Option.some_ne_none s)] at hl
          exact absurd hl List.not_mem_nil
      refine Eq.trans ?_ (congrArg (List.map g) List.filterMap_append).symm
      refine Eq.trans ?_ List.map_append.symm
      refine (List.nil_append _).symm.trans (congrArg₂ (· ++ ·) ?_ ?_)
      · refine (congrArg (List.map g) (List.filterMap_eq_nil_iff.2 fun l hl => ?_)).symm
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        rw [e l' hl']
        exact dif_neg fun h => h rfl
      · refine (map_filterMap_map_map (g : _ → D.L ⊕ Bead (incr n (Sum.inr q))) _ Sum.inr Sum.inl
          Sum.inl (D.legs s) fun l => ?_).symm
        exact ⟨⟨Sum.inr (Sum.inl l), Sum.inr_ne_inl⟩, dif_pos Sum.inr_ne_inl, rfl⟩

variable [Fact (∀ s, withColour κ s = SiteKind.interval ∨ withColour κ s = SiteKind.asterisk)]

/-- **A strut passing a diagram.** The commutator is minus the sum over the legs on the strand of
the diagrams with one more vertex next to the leg. -/
theorem colourStrut_mul_term_sub (hz : κ z = SiteKind.interval) :
    colourStrut k κ z * term k κ D n - term k κ D n * colourStrut k κ z =
      - ∑ q ∈ (D.legs z).toFinset, term k κ D (incr n (Sum.inr q)) := by
  have hE := strutStack_legs_self (z := z) D n
  set r : List (strutStack D n z).L := (D.legs z).map (fun q => Sum.inr (Sum.inl q)) with hr
  set a : (strutStack D n z).L := Sum.inl (Sum.inl 0) with ha
  have hperm : (a :: (r ++ [])).Perm ((strutStack D n z).legs (some z)) := by
    rw [List.append_nil]
    exact List.Perm.of_eq hE.symm
  have h := of_setLegs_slide (k := k) (κ := withColour κ) (strutStack D n z) (s := some z)
    (Or.inl hz) a r [] [] hperm
  rw [List.nil_append, List.nil_append, List.append_nil] at h
  have e₁ : TangleSpace.of k (withColour κ) ((strutStack D n z).setLegs (some z) (a :: r)) =
      colourStrut k κ z * term k κ D n := by
    rw [show a :: r = (strutStack D n z).legs (some z) from hE.symm, setLegs_self]
    exact (TangleSpace.of_mul_of k _ _ _).symm
  have e₂ : TangleSpace.of k (withColour κ) ((strutStack D n z).setLegs (some z) (r ++ [a])) =
      term k κ D n * colourStrut k κ z :=
    (TangleSpace.of_iso (iso_strutStack_setLegs D n)).symm.trans
      (TangleSpace.of_mul_of k _ _ _).symm
  rw [← e₁, ← e₂, h, List.sum_toFinset _ (D.legs_nodup z)]
  refine congrArg (fun l : List _ => -l.sum) ((List.map_map).trans
    (List.map_congr_left fun q _ => ?_))
  have hq : (Sum.inr (Sum.inl q) : (strutStack D n z).L) ≠ a := Sum.inr_ne_inl
  change slideTerm k _ _ _ a _ (Sum.inr (Sum.inl q)) = _
  refine (show slideTerm k (withColour κ) (strutStack D n z) (some z) a _ (Sum.inr (Sum.inl q)) = _
    from dif_pos hq).trans ?_
  have hkeep : r.filterMap ((strutStack D n z).keepLeg a) =
      ((strutStack D n z).legs (some z)).filterMap ((strutStack D n z).keepLeg a) := by
    refine Eq.trans ?_ (congrArg (List.filterMap _) hE.symm)
    exact (List.filterMap_cons_none (f := (strutStack D n z).keepLeg a) (keepLeg_self _ a)).symm
  have hfuse : (strutStack D n z).fuseSetLegs (some z) _ a hq
      (r.filterMap ((strutStack D n z).keepLeg a)) = (strutStack D n z).fuse _ a hq := by
    rw [hkeep]
    exact setLegs_self ((strutStack D n z).fuse _ a hq) (some z)
  refine (congrArg (TangleSpace.of k _) hfuse).trans
    ((TangleSpace.of_iso (iso_fuse_strutStack D n q)).symm.trans ?_)
  exact (TangleSpace.of_swapSlots _ _ (by decide)).trans ((congrArg Neg.neg
    (TangleSpace.of_swapSlots (attach D _) _ (by decide))).trans (neg_neg _))

end SkeinStructure.LoopExpansion.Beads

end
