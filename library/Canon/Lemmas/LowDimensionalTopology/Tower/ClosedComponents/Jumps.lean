/-
Base nodes of the insides and jumps along their frontiers.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Basic

/-!
# Jumps

In every inside one node of its frontier, on the outer side, is the base; all nodes of the inside
are retracted to it.  A crossing of the frontier becomes a jump: a short walk on the outer side of
the closed component between the crossing and the base.

## Main definitions

* `PatternedComplex.Pattern.base`, `PatternedComplex.Pattern.jump`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- The two ends of a step along the surface are vertices of one cell. -/
theorem SurfaceStep.cellFill {p q : Point P.count} (h : P.SurfaceStep p q) :
    pointVertex q ∈ C.cellVertices p.1 := by
  rcases h with rfl | rfl | rfl
  · exact vertexOf_mem_cellVertices (cellSetoid_of_sameRegion (P.sameRegion_arc p))
  · rw [pointVertex, fst_flipPoint]
    exact vertexOf_flip_mem_cellVertices (Setoid.refl' _ _)
  · exact pointVertex_gluePoint_mem (Setoid.refl' _ _)

/-- A step in the split graph stays in a cell. -/
theorem SplitStep.cellFill {s : Point P.count → Bool} {u v : P.SplitNode}
    (h : P.SplitStep s u v) : C.CellFill (P.nodeVertex u) (P.nodeVertex u) (P.nodeVertex v) := by
  rcases h with ⟨p, q, b, h, rfl, rfl⟩ | ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hp := vertexOf_mem_cellVertices (C := C) (Setoid.refl' C.cellSetoid p.1)
    exact ⟨p.1, hp, hp, h.cellFill⟩
  all_goals exact ⟨x.1, by simp [nodeVertex_seg_mem]⟩

/-- The sides of a dropped point are those of its neighbours. -/
theorem IsInside.surface {s : Point P.count → Bool} {In : P.SplitNode → Prop}
    (hIn : P.IsInside s In) {p q : Point P.count} (h : P.SurfaceStep p q) (b : Bool) :
    (In (.inl (p, b)) ↔ In (.inl (q, b))) ∧ (P.IsDropped In p ↔ P.IsDropped In q) :=
  have hstep : ∀ c, In (.inl (p, c)) ↔ In (.inl (q, c)) := fun c =>
    hIn.step_iff _ _ (Or.inl ⟨p, q, c, h, rfl, rfl⟩)
  ⟨hstep b, ⟨fun ⟨c, hc⟩ => ⟨c, (hstep c).1 hc⟩, fun ⟨c, hc⟩ => ⟨c, (hstep c).2 hc⟩⟩⟩

/-- The points that are kept form a union of components. -/
theorem IsInside.isPartition {s : Point P.count → Bool} {In : P.SplitNode → Prop}
    (hIn : P.IsInside s In) : P.IsPartition fun p => ¬ P.IsDropped In p where
  arc _ := not_congr (hIn.surface (Or.inl rfl) true).2.symm
  flip _ := not_congr (hIn.surface (Or.inr (Or.inl rfl)) true).2.symm
  glue _ := not_congr (hIn.surface (Or.inr (Or.inr rfl)) true).2.symm

variable {s : Point P.count → Bool} {In : P.SplitNode → Prop}

/-- Steps in an inside go both ways. -/
theorem IsInside.insideStep_symm (hIn : P.IsInside s In) {u v : P.SplitNode}
    (h : P.InsideStep s In u v) : P.InsideStep s In v u := by
  rcases h with ⟨h, hu⟩ | ⟨p, q, b, h, hp, rfl, rfl⟩ | ⟨p, b, hp, rfl, rfl⟩
  · exact Or.inl ⟨h.symm, (hIn.step_iff _ _ h).1 hu⟩
  · exact Or.inr (Or.inl ⟨q, p, b, h.symm, (hIn.surface h b).2.1 hp, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, !b, hp, rfl, by simp⟩)

variable (P s In) in
/-- An outer node of the frontier in the class of a node, if there is one. -/
noncomputable def classBase (c : Quotient (Relation.EqvGen.setoid (P.InsideStep s In))) :
    Option P.SplitNode :=
  open Classical in
  if h : ∃ (p : Point P.count) (b : Bool), P.IsDropped In p ∧ ¬ In (.inl (p, b)) ∧
      Quotient.mk _ (Sum.inl (p, b) : P.SplitNode) = c then
    some (.inl (h.choose, h.choose_spec.choose))
  else none

variable (P s In) in
/-- The base of the inside of a node, the node itself outside. -/
noncomputable def base (u : P.SplitNode) : P.SplitNode :=
  open Classical in
  if In u then (classBase P s In (Quotient.mk _ u)).getD u else u

/-- Outside a node is its own base. -/
theorem base_of_not {u : P.SplitNode} (h : ¬ In u) : base P s In u = u :=
  if_neg h

/-- Inside the base is an outer node of the frontier, reached in the inside. -/
theorem IsInside.exists_base (hIn : P.IsInside s In) {u : P.SplitNode} (h : In u) :
    ∃ q c, base P s In u = .inl (q, c) ∧ P.IsDropped In q ∧ ¬ In (.inl (q, c)) ∧
      Relation.ReflTransGen (P.InsideStep s In) u (.inl (q, c)) := by
  classical
  obtain ⟨p, b, hp, hb, hreach⟩ := hIn.exists_exposed u h
  have hex : ∃ (p : Point P.count) (b : Bool), P.IsDropped In p ∧ ¬ In (.inl (p, b)) ∧
      Quotient.mk (Relation.EqvGen.setoid (P.InsideStep s In)) (Sum.inl (p, b) : P.SplitNode) =
        Quotient.mk _ u :=
    ⟨p, b, hp, hb, (Quotient.sound (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hreach)).symm⟩
  obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec.choose_spec
  refine ⟨hex.choose, hex.choose_spec.choose, ?_, h₁, h₂, ?_⟩
  · rw [base, if_pos h, classBase, dif_pos hex]
    rfl
  · have : Std.Symm (P.InsideStep s In) := ⟨fun _ _ => hIn.insideStep_symm⟩
    rw [← Relation.EqvGen.eqvGen_eq_reflTransGen (r := P.InsideStep s In)]
    exact Relation.EqvGen.symm _ _ (Quotient.exact h₃)

/-- The nodes of one inside have one base. -/
theorem IsInside.base_eq (hIn : P.IsInside s In) {u v : P.SplitNode} (hu : In u) (hv : In v)
    (h : P.InsideStep s In u v) : base P s In u = base P s In v := by
  have e : Quotient.mk (Relation.EqvGen.setoid (P.InsideStep s In)) u = Quotient.mk _ v :=
    Quotient.sound (Relation.EqvGen.rel _ _ h)
  obtain ⟨p, b, hp, hb, hreach⟩ := hIn.exists_exposed u hu
  have hsome : ∃ x, classBase P s In (Quotient.mk _ u) = some x :=
    ⟨_, dif_pos ⟨p, b, hp, hb,
      (Quotient.sound (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hreach)).symm⟩⟩
  obtain ⟨x, hx⟩ := hsome
  rw [base, base, if_pos hu, if_pos hv, ← e, hx]
  rfl

/-- Along a walk on the surface the sides and the dropped points stay. -/
theorem IsInside.surface_chain (hIn : P.IsInside s In) (b : Bool) :
    ∀ {l : List (Point P.count)} {p : Point P.count}, l.head? = some p →
      l.IsChain P.SurfaceStep → ∀ x ∈ l, (In (.inl (p, b)) ↔ In (.inl (x, b))) ∧
        (P.IsDropped In p ↔ P.IsDropped In x)
  | [], _, h, _, _, _ => by simp at h
  | [a], p, h, _, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at h
    simp only [List.mem_singleton] at hx
    subst h hx
    exact ⟨Iff.rfl, Iff.rfl⟩
  | a :: a' :: l, p, h, hl, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 hl
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨e₁, e₂⟩ := IsInside.surface_chain hIn b (l := a' :: l) rfl h₂ x hx
      exact ⟨(hIn.surface h₁ b).1.trans e₁, (hIn.surface h₁ b).2.trans e₂⟩

/-- A crossed frontier has a short walk along the surface to the base. -/
theorem IsInside.exists_jumpPath (hIn : P.IsInside s In) {p : Point P.count} {b : Bool}
    (hp : In (.inl (p, b))) (hout : ¬ In (.inl (p, !b))) :
    ∃ l : List (Point P.count), ∃ q, l.head? = some p ∧ l.getLast? = some q ∧
      l.IsChain P.SurfaceStep ∧ l.length ≤ Fintype.card (Point P.count) ∧
      base P s In (.inl (p, b)) = .inl (q, !b) := by
  obtain ⟨q, c, he, hq, hc, hreach⟩ := hIn.exists_base hp
  have hreach' : Relation.ReflTransGen (P.InsideStep s In) (.inl (p, !b)) (.inl (q, c)) :=
    .head (Or.inr (Or.inr ⟨p, !b, ⟨b, hp⟩, rfl, by simp⟩)) hreach
  have hsurf := Relation.EqvGen.reflTransGen_le_eqvGen P.SurfaceStep _ _
    (hIn.connected p q (!b) c ⟨b, hp⟩ hq hout hc hreach')
  obtain ⟨l, h₀, h₁, h₂, h₃⟩ := exists_chain_length_le_card (fun _ _ => SurfaceStep.symm) hsurf
  refine ⟨l, q, h₀, h₁, h₂, h₃, ?_⟩
  have hb := (hIn.surface_chain b h₀ h₂ q (List.mem_of_getLast? h₁)).1.1 hp
  obtain rfl : c = !b := by
    cases b <;> cases c <;> simp_all
  exact he

variable (P s In) in
/-- A chosen walk along the surface from a crossing of a frontier to the base. -/
noncomputable def jumpPath (p : Point P.count) (b : Bool) : List (Point P.count) :=
  open Classical in
  if h : ∃ l : List (Point P.count), ∃ q, l.head? = some p ∧ l.getLast? = some q ∧
      l.IsChain P.SurfaceStep ∧ l.length ≤ Fintype.card (Point P.count) ∧
      base P s In (.inl (p, b)) = .inl (q, !b) then h.choose
  else [p]

/-- The chosen walk. -/
theorem IsInside.jumpPath_spec (hIn : P.IsInside s In) {p : Point P.count} {b : Bool}
    (hp : In (.inl (p, b))) (hout : ¬ In (.inl (p, !b))) :
    ∃ q, (jumpPath P s In p b).head? = some p ∧ (jumpPath P s In p b).getLast? = some q ∧
      (jumpPath P s In p b).IsChain P.SurfaceStep ∧
      (jumpPath P s In p b).length ≤ Fintype.card (Point P.count) ∧
      base P s In (.inl (p, b)) = .inl (q, !b) := by
  rw [jumpPath, dif_pos (hIn.exists_jumpPath hp hout)]
  exact (hIn.exists_jumpPath hp hout).choose_spec

variable (P s In) in
/-- The crossing at a point from the side `b` to the other, between the bases. -/
noncomputable def jump (p : Point P.count) (b : Bool) : List P.SplitNode :=
  open Classical in
  if In (.inl (p, b)) ∧ ¬ In (.inl (p, !b)) then
    ((jumpPath P s In p b).map fun x => Sum.inl (x, !b)).reverse
  else if ¬ In (.inl (p, b)) ∧ In (.inl (p, !b)) then
    (jumpPath P s In p (!b)).map fun x => Sum.inl (x, b)
  else [base P s In (.inl (p, b)), base P s In (.inl (p, !b))]

/-- A crossing backwards. -/
theorem jump_not (p : Point P.count) (b : Bool) :
    jump P s In p (!b) = (jump P s In p b).reverse := by
  by_cases h : In (.inl (p, b)) <;> by_cases h' : In (.inl (p, !b)) <;>
    simp [jump, h, h', Bool.not_not]

/-- Where a crossing that is no crossing of a frontier goes. -/
theorem jump_of_iff {p : Point P.count} {b : Bool}
    (h : In (.inl (p, b)) ↔ In (.inl (p, !b))) :
    jump P s In p b = [base P s In (.inl (p, b)), base P s In (.inl (p, !b))] := by
  rw [jump, if_neg (by tauto), if_neg (by tauto)]

/-- The crossing of a frontier from outside. -/
theorem jump_of_out {p : Point P.count} {b : Bool} (h : ¬ In (.inl (p, b)))
    (h' : In (.inl (p, !b))) :
    jump P s In p b = (jumpPath P s In p (!b)).map fun x => Sum.inl (x, b) := by
  rw [jump, if_neg (fun e => h e.1), if_pos ⟨h, h'⟩]

/-- The ends and steps of a crossing. -/
theorem IsInside.jump_spec (hIn : P.IsInside s In) (p : Point P.count) (b : Bool) :
    (jump P s In p b).head? = some (base P s In (.inl (p, b))) ∧
      (jump P s In p b).getLast? = some (base P s In (.inl (p, !b))) ∧
      (P.IsDropped In p → (jump P s In p b).IsChain fun u v => P.SplitStep s u v ∨ u = v) ∧
      (jump P s In p b).length ≤ Fintype.card (Point P.count) + 2 ∧
      (jump P s In p b).IsChain fun u v =>
        C.CellFill (P.nodeVertex u) (P.nodeVertex u) (P.nodeVertex v) := by
  -- the crossing of a frontier from outside
  have hout : ∀ b, ¬ In (.inl (p, b)) → In (.inl (p, !b)) →
      (jump P s In p b).head? = some (base P s In (.inl (p, b))) ∧
      (jump P s In p b).getLast? = some (base P s In (.inl (p, !b))) ∧
      (jump P s In p b).IsChain (P.SplitStep s) ∧
      (jump P s In p b).length ≤ Fintype.card (Point P.count) + 2 := by
    intro b h h'
    obtain ⟨q, h₀, h₁, h₂, h₃, he⟩ := hIn.jumpPath_spec h' (by rwa [Bool.not_not])
    rw [Bool.not_not] at he
    rw [jump_of_out h h', base_of_not h, he, List.head?_map, h₀, List.getLast?_map, h₁]
    exact ⟨rfl, rfl, (List.isChain_map _).2 (h₂.imp fun x y e => Or.inl ⟨x, y, b, e, rfl, rfl⟩),
      by rw [List.length_map]; omega⟩
  by_cases hiff : In (.inl (p, b)) ↔ In (.inl (p, !b))
  · have hcell : ∀ u v : P.SplitNode, P.nodeVertex u = P.nodeVertex v →
        C.CellFill (P.nodeVertex u) (P.nodeVertex u) (P.nodeVertex v) := fun u v e =>
      e ▸ cellFill_self _
    rw [jump_of_iff hiff]
    refine ⟨rfl, rfl, fun hd => List.isChain_pair.2 (Or.inr ?_), by simp,
      List.isChain_pair.2 (hcell _ _ ?_)⟩
    · have hp : In (.inl (p, b)) := by
        obtain ⟨c, hc⟩ := hd
        cases b <;> cases c <;> simp_all
      exact hIn.base_eq hp (hiff.1 hp) (Or.inr (Or.inr ⟨p, b, hd, rfl, rfl⟩))
    · by_cases hp : In (.inl (p, b))
      · rw [hIn.base_eq hp (hiff.1 hp) (Or.inr (Or.inr ⟨p, b, ⟨b, hp⟩, rfl, rfl⟩))]
      · rw [base_of_not hp, base_of_not (hiff.not.1 hp)]
        rfl
  by_cases hp : In (.inl (p, b))
  · have hp' : ¬ In (.inl (p, !b)) := by tauto
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hout (!b) hp' (by rwa [Bool.not_not])
    rw [Bool.not_not] at h₁
    have hr : jump P s In p b = (jump P s In p (!b)).reverse := by
      rw [jump_not, List.reverse_reverse]
    rw [hr, List.head?_reverse, List.getLast?_reverse]
    exact ⟨h₁, h₀, fun _ => List.isChain_reverse.2 (h₂.imp fun _ _ e => Or.inl e.symm),
      by rwa [List.length_reverse], List.isChain_reverse.2 (h₂.imp fun _ _ e => e.symm.cellFill)⟩
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := hout b hp (by tauto)
    exact ⟨h₀, h₁, fun _ => h₂.imp fun _ _ e => Or.inl e, h₃, h₂.imp fun _ _ e => e.cellFill⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
