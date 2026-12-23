/-
The lists of unions of discs.
-/
import Canon.ChainFactorization.OpenCategory
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscLists

/-!
# Disjoint unions of lists of discs

The disjoint union of two lists of discs is a list of discs.

## Main results

* `StatementNotions.OpenModuli.isDiscs_disjointUnion`: the next open boundaries of a union.
* `StatementNotions.OpenModuli.tensorHom_chainClass`: the chain of a union.
-/

open CategoryTheory ChainFactorization CellList CellItem

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L : Type u}

/-- An open boundary of a union belongs to one of the parts. -/
theorem exists_sumMap_eq {m m' n n' : ℕ} (e : Fin (m + m') ⊕ Fin (n + n')) :
    (∃ e', Sum.map (Fin.castAdd m') (Fin.castAdd n') e' = e) ∨
      ∃ e', Sum.map (Fin.natAdd m) (Fin.natAdd n) e' = e := by
  rcases e with k | k
  · induction k using Fin.addCases with
    | left k => exact .inl ⟨.inl k, rfl⟩
    | right k => exact .inr ⟨.inl k, rfl⟩
  · induction k using Fin.addCases with
    | left k => exact .inl ⟨.inr k, rfl⟩
    | right k => exact .inr ⟨.inr k, rfl⟩

section

variable {α α' β β' : OpenClosedBoundary L} {l : CellList α β} {r : CellList α' β'}
  {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} {s s' : Multiset L}
  {π' : Equiv.Perm (Fin α'.numOpen ⊕ Fin β'.numOpen)}
  {ρ : Equiv.Perm (Fin (α.union α').numOpen ⊕ Fin (β.union β').numOpen)}

/-- **A disjoint union of lists of discs** is one. -/
theorem isDiscs_disjointUnion (hl : l.IsDiscs π s) (hr : r.IsDiscs π' s')
    (h : ∀ e, ρ (Sum.map (Fin.castAdd _) (Fin.castAdd _) e) =
      Sum.map (Fin.castAdd _) (Fin.castAdd _) (π e))
    (h' : ∀ e, ρ (Sum.map (Fin.natAdd _) (Fin.natAdd _) e) =
      Sum.map (Fin.natAdd _) (Fin.natAdd _) (π' e)) :
    (l.disjointUnion r).IsDiscs ρ (s + s') := by
  have hmem {y} (hy : y ∈ l.disjointUnion r) : (∃ x ∈ l, leftItem α β α' β' x = y) ∨
      ∃ x ∈ r, rightItem α β α' β' x = y := by
    rwa [disjointUnion_eq, List.mem_append, List.mem_map, List.mem_map] at hy
  have hne {m m' : ℕ} {k : Fin m} {k' : Fin m'} (h : Fin.natAdd m k' = Fin.castAdd m' k) :
      False := by
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have h1 {e a} (ha : (l.disjointUnion r).HasEnd
      (Sum.map (Fin.castAdd _) (Fin.castAdd _) e) a) : ∃ b, l.HasEnd e b ∧ 2 * b = a := by
    rcases e with k | k
    · obtain ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩ := hmem ha <;> cases x <;>
        simp [leftItem, rightItem, CellItem.transport] at hxe <;> injection hxe with h3 h4
      · exact ⟨_, Fin.castAdd_injective _ _ h3 ▸ hx, h4⟩
      · exact (hne h3).elim
    · obtain ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩ := hmem ha <;> cases x <;>
        simp [leftItem, rightItem, CellItem.transport] at hxe <;> injection hxe with h3 h4
      · exact ⟨_, Fin.castAdd_injective _ _ h3 ▸ hx, h4⟩
      · exact (hne h3).elim
  have h2 {e a} (ha : (l.disjointUnion r).HasEnd
      (Sum.map (Fin.natAdd _) (Fin.natAdd _) e) a) : ∃ b, r.HasEnd e b ∧ 2 * b + 1 = a := by
    rcases e with k | k
    · obtain ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩ := hmem ha <;> cases x <;>
        simp [leftItem, rightItem, CellItem.transport] at hxe <;> injection hxe with h3 h4
      · exact (hne h3.symm).elim
      · exact ⟨_, Fin.natAdd_injective _ _ h3 ▸ hx, h4⟩
    · obtain ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩ := hmem ha <;> cases x <;>
        simp [leftItem, rightItem, CellItem.transport] at hxe <;> injection hxe with h3 h4
      · exact (hne h3.symm).elim
      · exact ⟨_, Fin.natAdd_injective _ _ h3 ▸ hx, h4⟩
  refine ⟨hl.isNodal.disjointUnion hr.isNodal, fun a b hab => ?_, fun e a b ha hb => ?_, ?_⟩
  · rw [disjointUnion_eq, List.mem_append, List.mem_map, List.mem_map] at hab
    obtain ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩ := hab <;> cases x <;>
      simp [leftItem, rightItem, CellItem.transport] at hxe
    · exact hl.edge_notMem _ _ hx
    · exact hr.edge_notMem _ _ hx
  · obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := exists_sumMap_eq e
    · obtain ⟨a, ha', rfl⟩ := h1 ha
      obtain ⟨b, hb', rfl⟩ := h1 ((congrArg (fun e => HasEnd _ e b) (h e)).mp hb)
      rw [← hl.next_eq e a b ha' hb']
      exact intertwines_next_left l r a
    · obtain ⟨a, ha', rfl⟩ := h2 ha
      obtain ⟨b, hb', rfl⟩ := h2 ((congrArg (fun e => HasEnd _ e b) (h' e)).mp hb)
      rw [← hr.next_eq e a b ha' hb']
      exact intertwines_next_right l r a
  · rw [← hl.free, ← hr.free, Multiset.coe_add, disjointUnion_eq, List.filterMap_append,
      List.filterMap_map, List.filterMap_map]
    congr 3
    · funext x
      cases x <;> rfl
    · funext x
      cases x <;> rfl

end

/-- **The chain of a disjoint union** is the tensor product of the chains. -/
theorem tensorHom_chainClass {K : Type u} [Field K] [CharZero K] {d : ℤ} {X X' Y Y' : Open K d L}
    (l : CellList X.obj.boundary Y.obj.boundary) (r : CellList X'.obj.boundary Y'.obj.boundary) :
    DGSymmetricMonoidalCategory.tensorHom
      (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y)
        (ObjectProperty.homMk (chainClass K d r) : X' ⟶ Y') =
      (ObjectProperty.homMk (chainClass K d (l.disjointUnion r)) :
        DGSymmetricMonoidalCategory.tensorObj X X' ⟶ DGSymmetricMonoidalCategory.tensorObj Y Y') :=
  InducedCategory.hom_ext (unionChains_chainClass l r)

end StatementNotions.OpenModuli
