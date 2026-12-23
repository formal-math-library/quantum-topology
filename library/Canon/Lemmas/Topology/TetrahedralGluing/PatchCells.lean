/-
Vertices and edges of a gluing assembled from a patch with named corners.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Cells

/-!
# Cells of assembled gluings

When the corners of a patch carry names that agree across the inner faces and at the ports, the
vertices and edges of an assembled gluing, together with the pairs of names that do not occur in
the patch, are the classes of pairs of outer corners and pairs of names under the identifications
of the surroundings.  Patches with the same names at the ports have the same such classes.
-/

noncomputable section

open Equiv Function

namespace TetrahedralGluing

/-- A quotient and the points outside the image of a map make another quotient, when the map
carries the one relation to the other and every related pair comes from a related pair. -/
def quotSumCompl {X S : Type} (r : X → X → Prop) (r' : S → S → Prop) (f : X → S)
    (push : ∀ x y, r x y → Quot.mk r' (f x) = Quot.mk r' (f y))
    (pull : ∀ s s', r' s s' → ∃ x y, f x = s ∧ f y = s' ∧ Quot.mk r x = Quot.mk r y)
    (same : ∀ x y, f x = f y → Quot.mk r x = Quot.mk r y) :
    Quot r ⊕ {s // s ∉ Set.range f} ≃ Quot r' where
  toFun := Sum.elim (Quot.lift (fun x => Quot.mk r' (f x)) push) fun s => Quot.mk r' s.1
  invFun := open Classical in
    Quot.lift (fun s => if h : s ∈ Set.range f then .inl (Quot.mk r h.choose) else .inr ⟨s, h⟩)
      fun s s' h => by
        obtain ⟨x, y, rfl, rfl, e⟩ := pull s s' h
        have hx : f x ∈ Set.range f := ⟨x, rfl⟩
        have hy : f y ∈ Set.range f := ⟨y, rfl⟩
        simp only [dif_pos hx, dif_pos hy]
        exact congrArg Sum.inl
          ((same _ _ hx.choose_spec).trans (e.trans (same _ _ hy.choose_spec).symm))
  left_inv := by
    rintro (q | s)
    · induction q using Quot.ind with
      | mk x =>
        have hx : f x ∈ Set.range f := ⟨x, rfl⟩
        simp only [Sum.elim_inl, dif_pos hx]
        exact congrArg Sum.inl (same _ _ hx.choose_spec)
    · simp only [Sum.elim_inr, dif_neg s.2, Subtype.coe_eta]
  right_inv q := by
    induction q using Quot.ind with
    | mk s =>
      by_cases h : s ∈ Set.range f
      · simp only [dif_pos h, Sum.elim_inl]
        exact congrArg (Quot.mk r') h.choose_spec
      · simp only [dif_neg h, Sum.elim_inr]

namespace Patch

variable {α B V τ : Type}

/-- Names of the corners of a patch that agree across inner faces and are the given ones at the
ports, two tetrahedra with a common pair of names having a common inner face around it. -/
structure Names (P : Patch α B) (pn : B → Fin 4 ↪ V) where
  /-- The name of a corner. -/
  name : α × Fin 4 → V
  /-- The corners of a tetrahedron have different names. -/
  injective : ∀ i a b, name (i, a) = name (i, b) → a = b
  /-- An inner face joins corners of one name. -/
  inner : ∀ i g, P.partner (.inl i) = .inl g →
    ∀ a, a ≠ i.2 → name (g.1, P.map (.inl i) a) = name (i.1, a)
  /-- The names at the ports. -/
  port : ∀ b a, a ≠ 3 → name ((P.portFace b).1, P.map (.inr b) a) = pn b a
  /-- Two tetrahedra with a pair of names in common share a face around it. -/
  joined : ∀ i j a b a' b', s(name (i, a), name (i, b)) = s(name (j, a'), name (j, b')) →
    i = j ∨ ∃ c, c ≠ a ∧ c ≠ b ∧ Sum.map Prod.fst id (P.partner (.inl (i, c))) = .inl j

/-- Pairs of outer corners and pairs of names. -/
abbrev Slot (τ V : Type) : Type :=
  τ × Sym2 (Fin 4) ⊕ Sym2 V

/-- The pair that a pair of labels of a face or port stands for. -/
def portSlot (pn : B → Fin 4 ↪ V) : τ × Fin 4 ⊕ B → Sym2 (Fin 4) → Slot τ V
  | .inl f, z => .inl (f.1, z)
  | .inr b, z => .inr (z.map (pn b))

/-- The identifications of pairs by the surroundings. -/
def SlotGlued (pn : B → Fin 4 ↪ V) (C : Context τ B) (s s' : Slot τ V) : Prop :=
  ∃ x z, portLabel x ∉ z ∧ portSlot pn x z = s ∧ portSlot pn (C.partner x) (z.map (C.map x)) = s'

/-- The classes of pairs of outer corners and of names. -/
abbrev SlotCell (pn : B → Fin 4 ↪ V) (C : Context τ B) : Type :=
  Quot (SlotGlued pn C)

/-- The two members of the pair coincide. -/
def IsDiagSlot : Slot τ V → Prop :=
  Sum.elim (fun x => x.2.IsDiag) Sym2.IsDiag

/-- A pair of labels and the pair it stands for are both diagonal or neither. -/
theorem isDiagSlot_portSlot (pn : B → Fin 4 ↪ V) (x : τ × Fin 4 ⊕ B) (z : Sym2 (Fin 4)) :
    IsDiagSlot (portSlot pn x z) ↔ z.IsDiag := by
  rcases x with f | b
  · exact Iff.rfl
  · exact Sym2.isDiag_map (pn b).injective

/-- The class is one of equal members: a vertex. -/
def IsVertexSlotCell {pn : B → Fin 4 ↪ V} {C : Context τ B} : SlotCell pn C → Prop :=
  Quot.lift IsDiagSlot fun s s' ⟨x, z, _, h, h'⟩ => by
    subst h h'
    rw [isDiagSlot_portSlot, isDiagSlot_portSlot, Sym2.isDiag_map (C.map x).injective]

/-- A class of a diagonal pair is a vertex. -/
@[simp]
theorem isVertexSlotCell_mk {pn : B → Fin 4 ↪ V} {C : Context τ B} (s : Slot τ V) :
    IsVertexSlotCell (pn := pn) (C := C) (Quot.mk _ s) ↔ IsDiagSlot s :=
  Iff.rfl

namespace Names

variable {P : Patch α B} {pn : B → Fin 4 ↪ V} (N : P.Names pn) (C : Context τ B)

/-- The pair of outer corners or of names of a pair of corners of the assembled gluing. -/
def slot : (τ ⊕ α) × Sym2 (Fin 4) → Slot τ V
  | (.inl t, z) => .inl (t, z)
  | (.inr i, z) => .inr (z.map fun a => N.name (i, a))

/-- The names are injective on pairs. -/
theorem isDiagSlot_slot (x : (τ ⊕ α) × Sym2 (Fin 4)) : IsDiagSlot (N.slot x) ↔ x.2.IsDiag := by
  obtain ⟨t | i, z⟩ := x
  · exact Iff.rfl
  · exact Sym2.isDiag_map fun a b => N.injective i a b

/-- An embedded pair of labels stands for what the pair of labels stands for. -/
theorem slot_embed (x : τ × Fin 4 ⊕ B) {z : Sym2 (Fin 4)} (hz : portLabel x ∉ z) :
    N.slot ((P.embed x).1.1, z.map (P.embed x).2) = portSlot pn x z := by
  rcases x with f | b
  · simp [embed, slot, portSlot]
  · simp only [embed, slot, portSlot, Sym2.map_map, Sum.inr.injEq]
    exact Sym2.map_congr fun a ha => N.port b a fun h => hz (by simpa [portLabel, ← h] using ha)

/-- Glued pairs of corners stand for one class. -/
theorem slotCell_eq_of_cellGlued {u v : (τ ⊕ α) × Sym2 (Fin 4)}
    (h : (P.assemble C).CellGlued u v) :
    (Quot.mk _ (N.slot u) : SlotCell pn C) = Quot.mk _ (N.slot v) := by
  obtain ⟨t, z⟩ := u
  obtain ⟨a, ha, rfl⟩ := h
  rcases hc : P.classify (t, a) with ⟨x, p⟩ | ⟨g, p⟩
  · have he := P.embed_of_classify hc
    obtain ⟨e1, e2⟩ := P.assemble_embed C x
    rw [congrArg Prod.fst he] at e1 e2
    rw [congrArg Prod.snd he, inv_inv] at e2
    have hlab : portLabel x ∉ z.map p := by
      rw [Sym2.mem_map]
      rintro ⟨b, hb, hbx⟩
      have hl := P.embed_label x
      rw [congrArg Prod.fst he, congrArg Prod.snd he, ← hbx] at hl
      simp only [Perm.coe_inv, Equiv.symm_apply_apply] at hl
      exact ha (hl ▸ hb)
    have hleft : N.slot (t, z) = portSlot pn x (z.map p) := by
      rw [← N.slot_embed x hlab, congrArg Prod.fst he, congrArg Prod.snd he, Sym2.map_map]
      simp
    have hlab' : portLabel (C.partner x) ∉ (z.map p).map (C.map x) := by
      rw [← C.map_self, Sym2.mem_map]
      rintro ⟨b, hb, hbx⟩
      exact hlab ((C.map x).injective hbx ▸ hb)
    rw [hleft, e1, e2]
    refine Quot.sound ⟨x, z.map p, hlab, rfl, ?_⟩
    rw [← N.slot_embed _ hlab', Sym2.map_map, Sym2.map_map]
    rfl
  · obtain t | i := t
    · simp [classify] at hc
    cases hp : P.partner (.inl (i, a)) with
    | inr b => simp [classify, hp] at hc
    | inl k =>
      obtain ⟨e1, e2⟩ := P.assemble_inner C hp
      simp only at e1 e2
      rw [e1, e2]
      refine congrArg (Quot.mk _) (congrArg Sum.inr ?_)
      rw [Sym2.map_map]
      exact Sym2.map_congr fun b hb =>
        (N.inner (i, a) k hp b fun h => ha (Eq.mp (congrArg (· ∈ z) h) hb)).symm

/-- Pairs identified by the surroundings come from glued pairs of corners. -/
theorem exists_of_slotGlued {s s' : Slot τ V} (h : SlotGlued pn C s s') :
    ∃ u v, N.slot u = s ∧ N.slot v = s' ∧ (P.assemble C).cell u = (P.assemble C).cell v := by
  obtain ⟨x, z, hz, rfl, rfl⟩ := h
  have hz' : portLabel (C.partner x) ∉ z.map (C.map x) := by
    rw [← C.map_self, Sym2.mem_map]
    rintro ⟨b, hb, hbx⟩
    exact hz ((C.map x).injective hbx ▸ hb)
  refine ⟨_, _, N.slot_embed x hz, N.slot_embed _ hz', Quot.sound
    ⟨(P.embed x).1.2, ?_, ?_⟩⟩
  · rw [Sym2.mem_map]
    rintro ⟨b, hb, hbx⟩
    rw [← P.embed_label x] at hbx
    exact hz ((P.embed x).2.injective hbx ▸ hb)
  · obtain ⟨e1, e2⟩ := P.assemble_embed C x
    simp [e1, e2, Sym2.map_map]

/-- Pairs of corners with the same names or outer corners are one class. -/
theorem cell_eq_of_slot_eq {u v : (τ ⊕ α) × Sym2 (Fin 4)} (h : N.slot u = N.slot v) :
    (P.assemble C).cell u = (P.assemble C).cell v := by
  obtain ⟨t | i, z⟩ := u <;> obtain ⟨t' | j, z'⟩ := v <;> simp only [slot, reduceCtorEq] at h
  · exact congrArg _ (Prod.ext (congrArg Sum.inl (Prod.ext_iff.1 (Sum.inl_injective h)).1)
      (Prod.ext_iff.1 (Sum.inl_injective h)).2)
  replace h := Sum.inr_injective h
  induction z with
  | h a b =>
    induction z' with
    | h a' b' =>
      simp only [Sym2.map_mk] at h
      have hinj : ∀ {k : α} {y y' : Sym2 (Fin 4)},
          y.map (fun a => N.name (k, a)) = y'.map (fun a => N.name (k, a)) → y = y' :=
        fun {k y y'} h => Sym2.map.injective (fun a b => N.injective k a b) h
      rcases N.joined i j a b a' b' h with rfl | ⟨c, hca, hcb, hc⟩
      · rw [hinj (show s(a, b).map _ = s(a', b').map _ from h)]
      cases hp : P.partner (.inl (i, c)) with
      | inr q => simp [hp] at hc
      | inl g =>
        simp only [hp, Sum.map_inl, Sum.inl.injEq] at hc
        subst hc
        obtain ⟨e1, e2⟩ := P.assemble_inner C hp
        refine Quot.sound ⟨c, by simp [Sym2.mem_iff, hca, hcb], ?_⟩
        simp only at e1 e2
        simp only [e1, e2, Sym2.map_mk, Prod.mk.injEq, true_and]
        apply hinj (k := g.1)
        simp only [Sym2.map_mk, N.inner _ _ hp a hca.symm, N.inner _ _ hp b hcb.symm, h]

/-- The pairs of names that do not occur in the patch. -/
abbrev Absent : Type :=
  {z : Sym2 V // ∀ (i : α) (y : Sym2 (Fin 4)), y.map (fun a => N.name (i, a)) ≠ z}

/-- The absent pairs are the pairs outside the image. -/
def absentEquiv : N.Absent ≃ {s : Slot τ V // s ∉ Set.range N.slot} where
  toFun z := ⟨.inr z.1, by
    rintro ⟨⟨t | i, y⟩, h⟩
    · simp [slot] at h
    · exact z.2 i y (Sum.inr_injective h)⟩
  invFun
    | ⟨.inl x, h⟩ => absurd ⟨(.inl x.1, x.2), rfl⟩ h
    | ⟨.inr z, h⟩ => ⟨z, fun i y e => h ⟨(.inr i, y), congrArg Sum.inr e⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x | z, h⟩
    · exact absurd ⟨(.inl x.1, x.2), rfl⟩ h
    · rfl

/-- **The cells of an assembled gluing**, with the absent pairs, are the classes of pairs of outer
corners and of names. -/
def cellEquiv : (P.assemble C).Cell ⊕ N.Absent ≃ SlotCell pn C :=
  (Equiv.sumCongr (Equiv.refl _) N.absentEquiv).trans <|
    quotSumCompl _ _ N.slot (fun _ _ => N.slotCell_eq_of_cellGlued C)
      (fun _ _ => N.exists_of_slotGlued C) fun _ _ => N.cell_eq_of_slot_eq C

/-- The class of a pair of corners. -/
@[simp]
theorem cellEquiv_inl (u : (τ ⊕ α) × Sym2 (Fin 4)) :
    N.cellEquiv C (.inl ((P.assemble C).cell u)) = Quot.mk _ (N.slot u) :=
  rfl

/-- The class of an absent pair. -/
@[simp]
theorem cellEquiv_inr (z : N.Absent) : N.cellEquiv C (.inr z) = Quot.mk _ (.inr z.1) :=
  rfl

/-- A cell is a vertex exactly when its class is one. -/
theorem isVertexSlotCell_cellEquiv (x : (P.assemble C).Cell ⊕ N.Absent) :
    IsVertexSlotCell (N.cellEquiv C x) ↔
      Sum.elim (P.assemble C).IsVertexCell (fun z => z.1.IsDiag) x := by
  rcases x with q | z
  · induction q using Quot.ind with
    | mk u => exact N.isDiagSlot_slot u
  · exact Iff.rfl

/-- The edges, with the absent pairs of two names, are the classes of pairs of two. -/
def edgeEquiv : (P.assemble C).EdgeCell ⊕ {z : N.Absent // ¬z.1.IsDiag} ≃
    {q : SlotCell pn C // ¬IsVertexSlotCell q} :=
  (Equiv.subtypeSum (p := fun x => ¬Sum.elim (P.assemble C).IsVertexCell
      (fun z : N.Absent => z.1.IsDiag) x)).symm.trans <|
    (N.cellEquiv C).subtypeEquiv fun x => not_congr (N.isVertexSlotCell_cellEquiv C x).symm

end Names

/-- The vertices without a marked outer corner or name. -/
abbrev UnmarkedSlotVertex (pn : B → Fin 4 ↪ V) (C : Context τ B) (m : τ × Fin 4 → Prop)
    (μ : V → Prop) : Type :=
  {q : SlotCell pn C // IsVertexSlotCell q ∧
    (∀ c, m c → Quot.mk _ (.inl (c.1, s(c.2, c.2))) ≠ q) ∧
      ∀ u, μ u → Quot.mk _ (.inr s(u, u)) ≠ q}

namespace Names

variable {P : Patch α B} {pn : B → Fin 4 ↪ V} (N : P.Names pn) (C : Context τ B)

/-- **The count of unmarked vertices** of the classes exceeds that of the assembled gluing by the
number of absent names. -/
theorem natCard_unmarkedSlotVertex [Finite τ] [Finite α] [Finite V] (m : τ × Fin 4 → Prop)
    (μ : V → Prop) (hμ : ∀ u, (∀ i a, N.name (i, a) ≠ u) → ¬μ u) :
    Nat.card (UnmarkedSlotVertex pn C m μ) =
      Nat.card ((P.withMarks C m (μ ∘ N.name)).gluing.UnmarkedVertex
          (P.withMarks C m (μ ∘ N.name)).mark) +
        Nat.card {z : N.Absent // z.1.IsDiag} := by
  let p : (P.assemble C).Cell ⊕ N.Absent → Prop :=
    Sum.elim (fun v => (P.assemble C).IsVertexCell v ∧
      ∀ c, (P.withMarks C m (μ ∘ N.name)).mark c → (P.assemble C).cell (c.1, s(c.2, c.2)) ≠ v)
      fun z => z.1.IsDiag
  have hp : ∀ x, p x ↔ IsVertexSlotCell (N.cellEquiv C x) ∧
      (∀ c, m c → Quot.mk _ (.inl (c.1, s(c.2, c.2))) ≠ N.cellEquiv C x) ∧
        ∀ u, μ u → Quot.mk _ (.inr s(u, u)) ≠ N.cellEquiv C x := by
    have habs : ∀ u, μ u → ∃ i a, N.name (i, a) = u := fun u hu => by
      by_contra hn
      push Not at hn
      exact hμ u hn hu
    have hout : ∀ c : τ × Fin 4, (Quot.mk _ (.inl (c.1, s(c.2, c.2))) : SlotCell pn C) =
        N.cellEquiv C (.inl ((P.assemble C).cell (.inl c.1, s(c.2, c.2)))) := fun _ => rfl
    have hin : ∀ (i : α) (a : Fin 4),
        (Quot.mk _ (.inr s(N.name (i, a), N.name (i, a))) : SlotCell pn C) =
          N.cellEquiv C (.inl ((P.assemble C).cell (.inr i, s(a, a)))) := fun _ _ => rfl
    rintro (v | z)
    · rw [N.isVertexSlotCell_cellEquiv C]
      refine and_congr_right fun _ => ⟨fun h => ⟨fun c hc => ?_, fun u hu => ?_⟩, ?_⟩
      · rw [hout, ne_eq, (N.cellEquiv C).apply_eq_iff_eq, Sum.inl.injEq]
        exact h (.inl c.1, c.2) hc
      · obtain ⟨i, a, rfl⟩ := habs u hu
        rw [hin, ne_eq, (N.cellEquiv C).apply_eq_iff_eq, Sum.inl.injEq]
        exact h (.inr i, a) hu
      · rintro ⟨h, h'⟩ ⟨t | i, a⟩ hc e
        · exact h (t, a) hc ((hout (t, a)).trans (congrArg (fun y => N.cellEquiv C (.inl y)) e))
        · exact h' _ hc ((hin i a).trans (congrArg (fun y => N.cellEquiv C (.inl y)) e))
    · rw [N.isVertexSlotCell_cellEquiv C]
      refine ⟨fun h => ⟨h, fun c _ e => ?_, fun u hu e => ?_⟩, fun h => h.1⟩
      · rw [hout, (N.cellEquiv C).apply_eq_iff_eq] at e
        exact Sum.inl_ne_inr e
      · obtain ⟨i, a, rfl⟩ := habs u hu
        rw [hin, (N.cellEquiv C).apply_eq_iff_eq] at e
        exact Sum.inl_ne_inr e
  have : Finite (τ ⊕ α) := inferInstance
  rw [← Nat.card_congr ((N.cellEquiv C).subtypeEquiv (p := p) hp), Nat.card_congr Equiv.subtypeSum,
    Nat.card_sum]
  rfl

end Names

end Patch

end TetrahedralGluing

end
