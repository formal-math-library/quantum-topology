/-
Turning one of two tangle diagrams of a union is a mutation in a disc.
-/
import Canon.Lemmas.Links5.Proofs.DiagramMutation.OfDisc
import Canon.Lemmas.Links5.Proofs.DiagramMutation.UnionCircle

/-!
# Turning a tangle diagram of a union is a mutation in a disc

Let `S` and `T` be tangle diagrams with four ends whose arcs at the ends lead to crossings.  The
unions of `S` with `T` and with `T` turned about one of the three axes (`Published5.turnTangle`)
differ by a mutation in a disc (`Diagram.PD.DiscMutation`).

## Main definition

* `Links5.DiagramMutation.ofUnion`.
-/

namespace Links5.DiagramMutation

open Equiv Diagram Published5

variable {S T : TangleB.PD 2 2} {x : Fin 2 ⊕ Fin 2 → S.Crossing × ZMod 4}
  {y : Fin 2 ⊕ Fin 2 → T.Crossing × ZMod 4} (a : Fin 3)

/-- The darts at the crossings of a tangle diagram under a half turn. -/
def turnPerm (T : TangleB.PD 2 2) :
    T.Crossing × ZMod 4 ≃ (turnTangle a T).Crossing × ZMod 4 :=
  Function.Involutive.toPerm (Prod.map id fun i => if a = 2 then i else -i) fun t =>
    Sum.inl_injective (turnDart_turnDart a (.inl t))

/-- The darts of a union when the second tangle diagram is turned. -/
noncomputable def unionTurn (S T : TangleB.PD 2 2) :
    (numerator (tangleSum S T)).Dart ≃ (numerator (tangleSum S (turnTangle a T))).Dart :=
  (Equiv.ofBijective _ (bijective_union_dart (S := S) (T := T))).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (turnPerm a T)).trans
      (Equiv.ofBijective _ (bijective_union_dart (S := S) (T := turnTangle a T))))

/-- The darts of the first tangle diagram are kept. -/
theorem unionTurn_unionLeft (s : S.Crossing × ZMod 4) :
    unionTurn a S T (unionLeft S T s) = unionLeft S (turnTangle a T) s :=
  congrArg ((Equiv.sumCongr (Equiv.refl _) (turnPerm a T)).trans (Equiv.ofBijective _
    (bijective_union_dart (S := S) (T := turnTangle a T))))
    (Equiv.symm_apply_apply (Equiv.ofBijective _ (bijective_union_dart (S := S) (T := T))) (.inl s))

/-- The darts of the second tangle diagram are turned. -/
theorem unionTurn_unionRight (t : T.Crossing × ZMod 4) :
    unionTurn a S T (unionRight S T t) = unionRight S (turnTangle a T) (turnPerm a T t) :=
  congrArg ((Equiv.sumCongr (Equiv.refl _) (turnPerm a T)).trans (Equiv.ofBijective _
    (bijective_union_dart (S := S) (T := turnTangle a T))))
    (Equiv.symm_apply_apply (Equiv.ofBijective _ (bijective_union_dart (S := S) (T := T))) (.inr t))

/-- The cyclic orders at the turned crossings. -/
theorem turnPerm_rot (t : T.Crossing × ZMod 4) : turnPerm a T (t.1, t.2 + 1) =
    if decide (a ≠ 2) then ((turnPerm a T t).1, (turnPerm a T t).2 - 1)
    else ((turnPerm a T t).1, (turnPerm a T t).2 + 1) := by
  show (t.1, if a = 2 then t.2 + 1 else -(t.2 + 1)) = if decide (a ≠ 2) then
    (t.1, (if a = 2 then t.2 else -t.2) - 1) else (t.1, (if a = 2 then t.2 else -t.2) + 1)
  by_cases h : a = 2
  · simp [h]
  · simp [h, sub_eq_add_neg, add_comm]

/-- The upper strands at the turned crossings. -/
theorem isOver_turnPerm (t : T.Crossing × ZMod 4) :
    (turnTangle a T).isOver (turnPerm a T t) = (T.isOver t != decide (a ≠ 2)) := by
  show (decide ((if a = 2 then t.2 else -t.2) = 1 ∨ (if a = 2 then t.2 else -t.2) = 3) ==
    if a = 2 then T.oddOver t.1 else !T.oddOver t.1) = ((decide (t.2 = 1 ∨ t.2 = 3) ==
      T.oddOver t.1) != decide (a ≠ 2))
  by_cases h : a = 2
  · simp [h]
  · rw [if_neg h, if_neg h, decide_eq_true h]
    exact (by decide : ∀ (i : ZMod 4) (o : Bool), (decide (-i = 1 ∨ -i = 3) == !o) =
      ((decide (i = 1 ∨ i = 3) == o) != true)) _ _

variable (hx : ∀ p : Fin 2 ⊕ Fin 2, S.edge (.inr (p.map Fin.rev Fin.rev)) = .inl (x p))
  (hy : ∀ p, T.edge (.inr p) = .inl (y p))

include hy in
/-- The arcs at the ends of the turned tangle diagram. -/
theorem edge_turnTangle_end (p : Fin 2 ⊕ Fin 2) :
    (turnTangle a T).edge (.inr p) = .inl (turnPerm a T (y (turnEnd a p))) :=
  congrArg (turnDart a) (hy (turnEnd a p))

/-- The arcs between the crossings of the turned tangle diagram. -/
theorem edge_turnTangle_inl {t t' : T.Crossing × ZMod 4} (ht : T.edge (.inl t) = .inl t') :
    (turnTangle a T).edge (.inl (turnPerm a T t)) = .inl (turnPerm a T t') := by
  show turnDart a (T.edge (turnDart a (turnDart a (.inl t)))) = turnDart a (.inl t')
  rw [turnDart_turnDart, ht]

/-- **Turning one tangle diagram of a union** is a mutation in a disc. -/
noncomputable def ofUnion : (numerator (tangleSum S T)).DiscMutation
    (numerator (tangleSum S (turnTangle a T))) where
  crossing := Equiv.refl _
  dart := unionTurn a S T
  inside := inSecond S T
  innerEnd k := unionRight S T (y (endAt k))
  outerEnd k := unionLeft S T (x (endAt k))
  perm k := point (turnEnd a (endAt k))
  reverses := decide (a ≠ 2)
  axis := by
    revert a
    decide
  dart_fst d := by
    obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := exists_union_dart d
    · rw [unionTurn_unionLeft]
      rfl
    · rw [unionTurn_unionRight]
      rfl
  dart_rot d := by
    obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := exists_union_dart d
    · rw [inSecond_unionLeft, Bool.false_and, if_neg Bool.false_ne_true, unionTurn_unionLeft]
      exact unionTurn_unionLeft a (s.1, s.2 + 1)
    · rw [inSecond_unionRight, Bool.true_and, unionTurn_unionRight]
      refine (unionTurn_unionRight a (t.1, t.2 + 1)).trans ?_
      rw [turnPerm_rot]
      split_ifs <;> rfl
  isOver_dart d := by
    obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := exists_union_dart d
    · rw [inSecond_unionLeft, Bool.false_and, unionTurn_unionLeft, isOver_unionLeft,
        isOver_unionLeft, Bool.bne_false]
    · rw [inSecond_unionRight, Bool.true_and, unionTurn_unionRight, isOver_unionRight,
        isOver_unionRight, isOver_turnPerm]
  innerEnd_injective := (unionCircle hx hy).innerEnd_injective
  inside_innerEnd k := inSecond_unionRight _
  inside_outerEnd k := inSecond_unionLeft _
  edge_innerEnd k := edge_unionRight_ends hx hy _
  edge_crossing d hd := by
    obtain ⟨p, h⟩ := edge_union_cases hx hy d hd
    obtain ⟨k, rfl⟩ := (TangleB.PD.boundaryEquiv 2 2).symm.surjective p
    exact ⟨k, h⟩
  edge_dart_innerEnd k := by
    have h := edge_unionRight_ends hx (edge_turnTangle_end a hy) (turnEnd a (endAt k))
    rw [(by decide : ∀ (a : Fin 3) p, turnEnd a (turnEnd a p) = p)] at h
    rw [unionTurn_unionRight, unionTurn_unionLeft, h]
    exact congrArg (fun p => unionLeft S (turnTangle a T) (x p)) ((by decide :
      ∀ p, p = endAt (point p)) _)
  edge_dart d hd := by
    obtain ⟨s, rfl⟩ | ⟨t, rfl⟩ := exists_union_dart d
    · rcases hs : S.edge (.inl s) with s' | q
      · rw [edge_unionLeft hs, unionTurn_unionLeft, unionTurn_unionLeft, edge_unionLeft hs]
      · rw [eq_end_left hx hs, edge_across (hx _) (hy _), inSecond_unionLeft,
          inSecond_unionRight] at hd
        exact absurd hd.symm Bool.false_ne_true
    · rcases ht : T.edge (.inl t) with t' | q
      · rw [edge_unionRight ht, unionTurn_unionRight, unionTurn_unionRight]
        exact edge_unionRight (edge_turnTangle_inl a ht)
      · rw [eq_end_right hy ht, edge_unionRight_ends hx hy, inSecond_unionLeft,
          inSecond_unionRight] at hd
        exact absurd hd Bool.false_ne_true
  exists_colouring := exists_colouring_union hx hy
  sameFace k := sameFace_union hx hy k
  sameFace_dart k := by
    have hy' := edge_turnTangle_end a hy
    have hadj : ∀ p, (numerator (tangleSum S (turnTangle a T))).Adj
        (unionLeft S (turnTangle a T) (x p)).1
          (unionRight S (turnTangle a T) (turnPerm a T (y (turnEnd a p)))).1 := fun p =>
      ⟨_, congrArg Prod.fst (edge_across (hx p) (hy' p))⟩
    simp only [unionTurn_unionLeft, unionTurn_unionRight]
    rw [← (by decide : ∀ p, p = endAt (point p))]
    exact (sameFace_union hx hy' k).imp_right fun hn hr => hn
      (((Relation.ReflTransGen.single (PD.adj_symm _ (hadj _))).trans hr).tail (hadj _))
  loops_eq := by
    have hS : ∀ p, ∃ x, S.edge (.inr p) = .inl x := fun p => by
      have h := hx (p.map Fin.rev Fin.rev)
      rw [Sum.map_map, Fin.rev_involutive.comp_self, Sum.map_id_id, id] at h
      exact ⟨_, h⟩
    rw [loops_union hS, loops_union hS]
    rfl

end Links5.DiagramMutation
