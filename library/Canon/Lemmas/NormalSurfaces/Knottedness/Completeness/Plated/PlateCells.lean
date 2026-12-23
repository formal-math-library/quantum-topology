/-
The cells of plates and the stage fields of their parts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CornerValue
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Refinements
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PurgeDescent

/-!
# Plates as cells

In refinements of all plates of a collapsed list the cell of a part is one cell of the complex
with plates. The parts keep from the complex that every corner is on a lake or a cap and that
edges beside glued sides are open, since their chains are lakes.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.cellSetoid_iff`: a plate is one cell.
* `PatternedComplex.CollapseSetting.isVertexCapped_part`,
  `PatternedComplex.CollapseSetting.hasOpenSideEdges_part`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv StateCircles PlateData

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D}

/-- **The cell of a part is one cell of the complex with plates.** -/
theorem Refinements.cellSetoid_iff (R : S.Refinements) {k : Fin S.count}
    {a b : Fin (C.plated D).size} (ha : R.cell k a) :
    (C.plated D).cellSetoid a b ↔ R.cell k b := by
  have hclosed : ∀ (l : Fin S.count) (x y : Fin (C.plated D).size),
      (C.plated D).cellSetoid x y → (R.cell l x ↔ R.cell l y) := fun l x y hxy => by
    have h := circleSetoid_le (r := Setoid.ker fun e => R.cell l e)
      (fun e => propext (by
        dsimp only
        rw [← (C.plated D).next_flip, (R.isRefinement l).cell_next, (R.isRefinement l).cell_flip]))
      (fun e => propext ((R.isRefinement l).cell_flip e).symm) hxy
    exact Iff.of_eq h
  let root : Fin S.count → Fin (C.plated D).size := fun l =>
    D.dartNumber (.cover (S.index l 0) false)
  suffices key : ∀ c, R.cell k c → (C.plated D).cellSetoid (root k) c from
    ⟨fun h => (hclosed k a b h).1 ha, fun hb =>
      Setoid.trans' _ (Setoid.symm' _ (key a ha)) (key b hb)⟩
  have hroot : ∀ l c, c ∈ D.plateDarts (S.index l 0) → (C.plated D).cellSetoid (root l) c :=
    fun l c hc => mem_cellDarts.1 (by rw [D.cellDarts_plate]; exact hc)
  have hcycle : ∀ l m, m < S.len l → D.succ.SameCycle (S.index l 0) (S.index l m) := by
    intro l m hm
    induction m with
    | zero => exact Perm.SameCycle.refl _ _
    | succ m ih =>
      refine (ih (by omega)).trans ?_
      have e := S.succ_index l m (Nat.lt_of_succ_lt hm)
      rw [Nat.mod_eq_of_lt (show m + 1 < (S.out l).length + S.lakes l from hm)] at e
      rw [← e]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  intro c hc
  obtain ⟨v, rfl⟩ := D.dartNumber.surjective c
  have plate : ∀ i, ((∃ j, v = .side (i, j)) ∨ ∃ f, v = .cover i f) →
      (C.plated D).cellSetoid (root k) (D.dartNumber v) := by
    intro i hv
    obtain ⟨l, m, hm, rfl⟩ := S.exists_index i
    have hmem : D.dartNumber v ∈ D.plateDarts (S.index l 0) := by
      rw [mem_plateDarts_iff]
      rcases hv with ⟨j, rfl⟩ | ⟨f, rfl⟩
      · exact .inl ⟨_, j, hcycle l m hm, rfl⟩
      · exact .inr ⟨_, f, hcycle l m hm, rfl⟩
    have h0 : 0 < (S.out l).length := S.length_pos l
    have hquad : (S.out l)[0] ∈ (S.part l).quadDarts (S.out l) :=
      mem_quadDarts.2 ⟨_, List.getElem_mem h0, .inl rfl⟩
    have hside : R.cell l (D.dartNumber (.side (S.index l 0, 0))) := by
      have h := (R.path_across l _ hquad).1
      rwa [S.across_of_isCorner (S.isCorner_out l h0).2.2.1] at h
    have hl : R.cell l (D.dartNumber v) :=
      (hclosed l _ _ (Setoid.trans' _ (Setoid.symm' _ (hroot l _
        (mem_plateDarts_iff D |>.2 (.inl ⟨_, 0, Perm.SameCycle.refl _ _, rfl⟩))))
        (hroot l _ hmem))).1 hside
    obtain rfl := R.eq_of_cell k l _ hc hl
    exact hroot k _ hmem
  rcases v with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, f⟩
  · exact absurd (by rwa [S.old_of_mem hd]) (R.not_cell_old k d hd)
  · exact plate i (.inl ⟨j, rfl⟩)
  · exact plate i (.inr ⟨f, rfl⟩)

variable (S)

/-- A dart of a part in a lake or a cap of the complex is in one of the part. -/
theorem kind_part_ne_glued {k : Fin S.count} {x : Fin (S.part k).size}
    (h : C.kind (S.emb k x) ≠ .glued) : (S.part k).kind x ≠ .glued := by
  by_cases hx : x ∈ (S.part k).quadDarts (S.out k)
  · rw [(S.chain_dart k hx).2.2.2]
    decide
  · rwa [S.kind_emb k x hx]

/-- Every corner of a part is on a lake or a cap. -/
theorem isVertexCapped_part (hcap : C.IsVertexCapped) (k : Fin S.count) :
    (S.part k).IsVertexCapped := by
  have hrot : ∀ x, S.emb k ((S.part k).rot x) = C.rot (S.emb k x) := fun x => by
    rw [← (S.part k).next_flip, S.emb_next, S.emb_flip, C.next_flip]
  intro x
  rcases hcap (S.emb k x) with h | h | h
  · exact .inl (S.kind_part_ne_glued h)
  · exact .inr (.inl (S.kind_part_ne_glued (by rwa [hrot])))
  · exact .inr (.inr (S.kind_part_ne_glued (by rwa [hrot, hrot])))

/-- The edges beside glued sides of a part are open. -/
theorem hasOpenSideEdges_part (hopen : C.HasOpenSideEdges) (k : Fin S.count) :
    (S.part k).HasOpenSideEdges := by
  have hquad : ∀ x, (S.part k).kind x = .glued → x ∉ (S.part k).quadDarts (S.out k) :=
    fun x hx hq => by
      rw [(S.chain_dart k hq).2.2.2] at hx
      cases hx
  have key : ∀ x, (S.part k).kind x = .glued → C.IsOpenSideEdge (S.emb k x) →
      (S.part k).IsOpenSideEdge x := fun x hx ho =>
    ⟨S.kind_part_ne_glued (by rw [S.emb_flip]; exact ho.1),
      S.kind_part_ne_glued (by rw [S.emb_flip, S.emb_glue k x (hquad x hx)]; exact ho.2)⟩
  intro x hx
  have hn : (S.part k).kind ((S.part k).next x) = .glued :=
    ((S.part k).kind_next x).trans hx
  refine (hopen (S.emb k x) ?_).imp (key x hx) fun h => key _ hn (by rwa [S.emb_next])
  rw [← S.kind_emb k x (hquad x hx), hx]

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
