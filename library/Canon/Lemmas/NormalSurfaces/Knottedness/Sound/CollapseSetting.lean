/-
Plates in place of parts that have the shape of plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.NodeHeights
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.PlateShape

/-!
# Plates in place of parts with their shape

Some parts of a complex, each a complex of its own with its chain as lakes, have the shape of
plates, and a second complex has these plates in their places. The darts of the chains go across to
the sides of the plates, and what lies round an edge of the first complex goes to what lies round
an edge of the second.

## Main definitions

* `PatternedComplex.CollapseSetting`: the parts, their shapes and the blocks of their plates.
* `PatternedComplex.CollapseSetting.old`, `PatternedComplex.CollapseSetting.across`.
* `PatternedComplex.CollapseSetting.edgeClass`: the edge to which a dart goes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles PlateData

variable (C : PatternedComplex)

/-- Parts of `C` with the shapes of plates, and plates of `D` for them, the sides of each
numbered from the first region of its chain. -/
structure CollapseSetting (D : C.PlateData) where
  /-- The number of parts. -/
  count : ℕ
  /-- The parts. -/
  part : Fin count → PatternedComplex
  /-- The darts of a part in the complex. -/
  emb : ∀ k, Fin (part k).size → Fin C.size
  /-- The chains. -/
  out : ∀ k, List (Fin (part k).size)
  /-- The numbers of sides in lakes. -/
  lakes : Fin count → Fin 3
  /-- The faces of the parts. -/
  face : ∀ k, Fin (part k).size → Fin 4
  /-- The first segments of their lines. -/
  seg : ∀ k, Fin 4 → Fin 4 → Fin (part k).size
  /-- The sides of the plates. -/
  index : Fin count → ℕ → Fin D.sides
  /-- A part has each of its darts once. -/
  emb_injective : ∀ k, Function.Injective (emb k)
  /-- The parts are apart. -/
  eq_of_emb_eq : ∀ k l x y, emb k x = emb l y → k = l
  /-- The kept darts are those of no part. -/
  mem_kept : ∀ d, d ∈ D.kept ↔ ∀ k x, emb k x ≠ d
  /-- The rims are those of the complex. -/
  emb_next : ∀ k x, emb k ((part k).next x) = C.next (emb k x)
  /-- The edges of cells are those of the complex. -/
  emb_flip : ∀ k x, emb k ((part k).flip x) = C.flip (emb k x)
  /-- The gluing is that of the complex off the chain. -/
  emb_glue : ∀ k x, x ∉ (part k).quadDarts (out k) →
    emb k ((part k).glue x) = C.glue (emb k x)
  /-- The kinds are those of the complex off the chain. -/
  kind_emb : ∀ k x, x ∉ (part k).quadDarts (out k) → (part k).kind x = C.kind (emb k x)
  /-- The marks are those of the complex between lakes off the chain. -/
  mark_emb : ∀ k x, (part k).IsOffChain (out k) x →
    (part k).IsOffChain (out k) ((part k).boundaryMate x) → (part k).mark x = C.mark (emb k x)
  /-- The parts have the shapes of plates. -/
  shape : ∀ k, (part k).HasPlateShape (out k) (lakes k) (face k) (seg k)
  /-- The regions of a chain are glued to the sides of the plate in their order. -/
  side_index : ∀ k m (h : m < (out k).length),
    D.side (index k m) = some (C.glue (emb k ((out k)[m]'h)))
  /-- The other sides are lakes. -/
  side_index_none : ∀ k m, (out k).length ≤ m → m < (out k).length + lakes k →
    D.side (index k m) = none
  /-- The sides follow one another. -/
  succ_index : ∀ k m, m < (out k).length + lakes k →
    D.succ (index k m) = index k ((m + 1) % ((out k).length + lakes k))
  /-- The line of a plate with two sides in lakes is between these. -/
  line_index : ∀ k m, m < (out k).length + lakes k →
    D.line (index k m) = (decide (lakes k = 2) && decide (m = (out k).length))
  /-- Each side is in a block. -/
  exists_index : ∀ i, ∃ k m, m < (out k).length + lakes k ∧ index k m = i
  /-- A side is once in the blocks. -/
  index_inj : ∀ k l m m', m < (out k).length + lakes k → m' < (out l).length + lakes l →
    index k m = index l m' → k = l ∧ m = m'

namespace CollapseSetting

variable {C} {D : C.PlateData} (S : C.CollapseSetting D)

/-- The classes of the edges of the complex with plates. -/
abbrev PlatedEdge (D : C.PlateData) : Type :=
  Quotient (circleSetoid (C.plated D).flip (C.plated D).glue)

/-- The edge of a dart. -/
noncomputable def edgeOf (e : Fin (C.plated D).size) : Option (PlatedEdge D) :=
  some (Quotient.mk _ e)

/-- The two sides of an edge at a flip. -/
theorem edgeOf_flip (e : Fin (C.plated D).size) :
    edgeOf ((C.plated D).flip e) = edgeOf e :=
  congrArg some (Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ e)))

/-- The two sides of an edge at a gluing. -/
theorem edgeOf_glue (e : Fin (C.plated D).size) :
    edgeOf ((C.plated D).glue e) = edgeOf e :=
  congrArg some (Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ e)))

/-- The number of sides of the plate of a part. -/
def len (k : Fin S.count) : ℕ :=
  (S.out k).length + S.lakes k

/-- A dart of a part is not kept. -/
theorem emb_notMem (k : Fin S.count) (x : Fin (S.part k).size) : S.emb k x ∉ D.kept :=
  fun h => (S.mem_kept _).1 h k x rfl

/-- A dart that is not kept is of a part. -/
theorem exists_emb {d : Fin C.size} (h : d ∉ D.kept) : ∃ k x, S.emb k x = d := by
  simpa [S.mem_kept] using h

/-- A chain has a region. -/
theorem length_pos (k : Fin S.count) : 0 < (S.out k).length :=
  List.length_pos_iff.2 (S.shape k).chain.ne_nil

/-- The previous side in a block. -/
theorem succ_symm_index (k : Fin S.count) {m : ℕ} (hm : m < S.len k) :
    D.succ.symm (S.index k m) = S.index k ((m + S.len k - 1) % S.len k) := by
  have hlt : (m + S.len k - 1) % S.len k < S.len k := Nat.mod_lt _ (by omega)
  rw [Equiv.symm_apply_eq, S.succ_index k _ hlt]
  congr 1
  change m = ((m + S.len k - 1) % S.len k + 1) % S.len k
  rw [Nat.mod_add_mod, show m + S.len k - 1 + 1 = m + S.len k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hm]

include S in
/-- Some dart is kept. -/
theorem exists_kept (d : Fin C.size) : ∃ e, e ∈ D.kept := by
  by_cases h : d ∈ D.kept
  · exact ⟨d, h⟩
  obtain ⟨k, -, -⟩ := S.exists_emb h
  exact ⟨_, D.side_mem _ _ (S.side_index k 0 (S.length_pos k))⟩

open scoped Classical in
/-- A kept dart in the complex with plates. -/
noncomputable def old (d : Fin C.size) : Fin (C.plated D).size :=
  D.dartNumber (.old (if h : d ∈ D.kept then ⟨d, h⟩ else
    ⟨_, (S.exists_kept d).choose_spec⟩))

/-- A kept dart by its name. -/
theorem old_of_mem {d : Fin C.size} (h : d ∈ D.kept) :
    S.old d = D.dartNumber (.old ⟨d, h⟩) := by
  rw [old, dif_pos h]

/-- Kept darts stay apart. -/
theorem old_inj {d e : Fin C.size} (hd : d ∈ D.kept) (he : e ∈ D.kept) (h : S.old d = S.old e) :
    d = e := by
  rw [S.old_of_mem hd, S.old_of_mem he] at h
  simpa using D.dartNumber.injective h

/-- The rims of the kept regions. -/
theorem next_old {d : Fin C.size} (h : d ∈ D.kept) :
    (C.plated D).next (S.old d) = S.old (C.next d) := by
  rw [S.old_of_mem h, S.old_of_mem (D.next_mem h), plated_next_apply]
  rfl

/-- The edges of the kept cells. -/
theorem flip_old {d : Fin C.size} (h : d ∈ D.kept) :
    (C.plated D).flip (S.old d) = S.old (C.flip d) := by
  rw [S.old_of_mem h, S.old_of_mem (D.flip_mem _ h), plated_flip_apply]
  rfl

/-- Kept darts keep their kinds. -/
theorem kind_old {d : Fin C.size} (h : d ∈ D.kept) : (C.plated D).kind (S.old d) = C.kind d := by
  rw [S.old_of_mem h, plated_kind_apply]
  rfl

/-- Kept darts keep their marks. -/
theorem mark_old {d : Fin C.size} (h : d ∈ D.kept) : (C.plated D).mark (S.old d) = C.mark d := by
  rw [S.old_of_mem h, plated_mark_apply]
  rfl

/-- Inside the kept part the gluing stays. -/
theorem glue_old {d : Fin C.size} (h : d ∈ D.kept) (hg : C.glue d ∈ D.kept) :
    (C.plated D).glue (S.old d) = S.old (C.glue d) := by
  have hc : ¬ ∃ x, D.IsCorner x d := by
    rintro ⟨x, e, he, rfl⟩
    exact D.glue_side_not_mem x.1 e x.2 he hg
  rw [S.old_of_mem h, plated_glue_apply, D.plateGlue_old h hc, S.old_of_mem hg]

/-- The dart across the gluing from a dart of a chain, on a side of a plate. -/
noncomputable def across (d : Fin C.size) : Fin (C.plated D).size :=
  (C.plated D).glue (S.old (C.glue d))

/-- A corner is glued to its side. -/
theorem across_of_isCorner {x : Fin D.sides × Fin 4} {d : Fin C.size}
    (h : D.IsCorner x (C.glue d)) : S.across d = D.dartNumber (.side x) := by
  rw [across, S.old_of_mem h.mem, plated_glue_apply, D.plateGlue_corner h]

variable (k : Fin S.count)

/-- A region of a chain in the complex: glued, four-sided and glued to a side. -/
theorem isCorner_out {m : ℕ} (hm : m < (S.out k).length) :
    C.kind (S.emb k (S.out k)[m]) = .glued ∧
    C.next (C.next (C.next (C.next (S.emb k (S.out k)[m])))) = S.emb k (S.out k)[m] ∧
    D.IsCorner (S.index k m, 0) (C.glue (S.emb k (S.out k)[m])) ∧
    D.IsCorner (S.index k m, 3) (C.glue (C.next (S.emb k (S.out k)[m]))) ∧
    D.IsCorner (S.index k m, 2) (C.glue (C.next (C.next (S.emb k (S.out k)[m])))) ∧
    D.IsCorner (S.index k m, 1) (C.glue (C.next (C.next (C.next (S.emb k (S.out k)[m]))))) := by
  have h₀ : D.IsCorner (S.index k m, 0) (C.glue (S.emb k (S.out k)[m])) :=
    ⟨_, S.side_index k m hm, rfl⟩
  have hg : C.kind (S.emb k (S.out k)[m]) = .glued := by
    rw [← C.kind_glue]; exact h₀.kind_eq
  have hrim : C.next (C.next (C.next (C.next (S.emb k (S.out k)[m])))) =
      S.emb k (S.out k)[m] := by
    rw [← S.emb_next, ← S.emb_next, ← S.emb_next, ← S.emb_next,
      (S.shape k).chain.rim _ (List.getElem_mem hm)]
  obtain ⟨g₁, g₂, g₃, -⟩ := glue_quad hg hrim
  refine ⟨hg, hrim, h₀, ?_, ?_, ?_⟩
  · rw [g₁]; exact h₀.next.next.next
  · rw [g₂]; exact h₀.next.next
  · rw [g₃]; exact h₀.next

/-- The places of a chain dart: a region and one of its four darts, with the dart across. -/
theorem quad_cases {x : Fin (S.part k).size} (hx : x ∈ (S.part k).quadDarts (S.out k)) :
    ∃ m, ∃ hm : m < (S.out k).length,
      (x = (S.out k)[m] ∧ S.across (S.emb k x) = D.dartNumber (.side (S.index k m, 0))) ∨
      (x = (S.part k).next (S.out k)[m] ∧
        S.across (S.emb k x) = D.dartNumber (.side (S.index k m, 3))) ∨
      (x = (S.part k).next ((S.part k).next (S.out k)[m]) ∧
        S.across (S.emb k x) = D.dartNumber (.side (S.index k m, 2))) ∨
      (x = (S.part k).next ((S.part k).next ((S.part k).next (S.out k)[m])) ∧
        S.across (S.emb k x) = D.dartNumber (.side (S.index k m, 1))) := by
  obtain ⟨o, ho, hx⟩ := mem_quadDarts.1 hx
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ho
  obtain ⟨-, -, h₀, h₃, h₂, h₁⟩ := S.isCorner_out k hm
  refine ⟨m, hm, ?_⟩
  rcases hx with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, S.across_of_isCorner h₀⟩
  · exact .inr (.inl ⟨rfl, by rw [S.emb_next]; exact S.across_of_isCorner h₃⟩)
  · exact .inr (.inr (.inl ⟨rfl, by
      rw [S.emb_next, S.emb_next]; exact S.across_of_isCorner h₂⟩))
  · exact .inr (.inr (.inr ⟨rfl, by
      rw [S.emb_next, S.emb_next, S.emb_next]; exact S.across_of_isCorner h₁⟩))

/-- A chain dart is glued to a corner and is unmarked in the complex. -/
theorem chain_dart {x : Fin (S.part k).size} (hx : x ∈ (S.part k).quadDarts (S.out k)) :
    C.kind (S.emb k x) = .glued ∧ C.glue (S.emb k x) ∈ D.kept ∧ C.mark (S.emb k x) = false ∧
      (S.part k).kind x = .lake := by
  obtain ⟨o, ho, hx'⟩ := mem_quadDarts.1 hx
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ho
  obtain ⟨hg, -, h₀, h₃, h₂, h₁⟩ := S.isCorner_out k hm
  have key : ∀ {j : Fin 4} {y}, D.IsCorner (S.index k m, j) (C.glue (S.emb k y)) →
      C.kind (S.emb k y) = .glued ∧ C.glue (S.emb k y) ∈ D.kept ∧
        C.mark (S.emb k y) = false := fun {j y} h =>
    ⟨by rw [← C.kind_glue]; exact h.kind_eq, h.mem, by rw [← C.mark_glue]; exact h.mark_eq⟩
  obtain ⟨a, b, c⟩ : C.kind (S.emb k x) = .glued ∧ C.glue (S.emb k x) ∈ D.kept ∧
      C.mark (S.emb k x) = false := by
    rcases hx' with rfl | rfl | rfl | rfl
    · exact key h₀
    · exact key (j := 3) (by rw [S.emb_next]; exact h₃)
    · exact key (j := 2) (by rw [S.emb_next, S.emb_next]; exact h₂)
    · exact key (j := 1) (by rw [S.emb_next, S.emb_next, S.emb_next]; exact h₁)
  have hk := (S.shape k).chain.kind _ (List.getElem_mem hm)
  refine ⟨a, b, c, ?_⟩
  rcases hx' with rfl | rfl | rfl | rfl <;> simp [PatternedComplex.kind_next, hk]

/-- A part is closed under the gluing off its chain. -/
theorem glue_emb_notMem {x : Fin (S.part k).size}
    (hx : x ∉ (S.part k).quadDarts (S.out k)) : C.glue (S.emb k x) ∉ D.kept := by
  rw [← S.emb_glue k x hx]
  exact S.emb_notMem k _

/-- The partner of a kept dart that is not kept is of a chain. -/
theorem exists_quad_of_glue {d : Fin C.size} (h : d ∈ D.kept) (hg : C.glue d ∉ D.kept) :
    ∃ k, ∃ x ∈ (S.part k).quadDarts (S.out k), S.emb k x = C.glue d := by
  obtain ⟨k, x, hx⟩ := S.exists_emb hg
  refine ⟨k, x, by_contra fun hq => S.glue_emb_notMem k hq ?_, hx⟩
  rw [hx, C.glue_glue]
  exact h

/-- **The other dart at a vertical of a chain** lies flipped across: the sides of neighbouring
regions share their edge. -/
theorem across_boundaryMate {x : Fin (S.part k).size} (hx : x ∈ (S.part k).quadDarts (S.out k))
    (hm : (S.part k).boundaryMate x ∈ (S.part k).quadDarts (S.out k)) :
    S.across (S.emb k ((S.part k).boundaryMate x)) =
      (C.plated D).flip (S.across (S.emb k x)) := by
  set X := S.part k
  have h := S.shape k
  have hn := S.length_pos k
  have hoff : ∀ {y}, X.IsOffChain (S.out k) y → y ∉ X.quadDarts (S.out k) := fun h => h.2
  have hlast : (S.out k).getLast? = some ((S.out k)[(S.out k).length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have hhead : (S.out k).head? = some ((S.out k)[0]'hn) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hpair : ∀ m (hm : m + 1 < (S.out k).length),
      X.boundaryMate (X.next (X.next (X.next ((S.out k)[m]'(by omega))))) =
        X.next (S.out k)[m + 1] := fun m hm =>
    (h.chain.follows ((S.out k)[m]'(by omega), (S.out k)[m + 1]) (List.mem_iff_getElem.2
      ⟨m, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩)).2
  have hclose : S.lakes k = 0 →
      X.boundaryMate (X.next (X.next (X.next ((S.out k)[(S.out k).length - 1]'(by omega))))) =
        X.next ((S.out k)[0]'hn) := fun hl => by
    have := h.chain.ends _ hhead _ hlast
    simp only [hl, decide_true, if_true] at this
    exact this.2
  have hfwd : ∀ m (hm : m < (S.out k).length),
      X.boundaryMate (X.next (X.next (X.next (S.out k)[m]))) ∈ X.quadDarts (S.out k) →
      ∃ hl : (m + 1) % S.len k < (S.out k).length,
        X.boundaryMate (X.next (X.next (X.next (S.out k)[m]))) =
          X.next ((S.out k)[(m + 1) % S.len k]'hl) := by
    intro m hm hq
    by_cases hlt : m + 1 < (S.out k).length
    · have e : (m + 1) % S.len k = m + 1 := Nat.mod_eq_of_lt (by unfold len; omega)
      refine ⟨by omega, ?_⟩
      simp only [e]
      exact hpair m hlt
    · obtain rfl : (S.out k).length - 1 = m := by omega
      by_cases hl : S.lakes k = 0
      · have e : ((S.out k).length - 1 + 1) % S.len k = 0 := by
          rw [len, hl, Nat.sub_add_cancel hn]
          simp
        refine ⟨by omega, ?_⟩
        simp only [e]
        exact hclose hl
      · exact absurd hq (hoff (h.face_seams hl _ hhead _ hlast).2.1)
  have main : ∀ m (hm : m < (S.out k).length),
      X.boundaryMate (X.next (X.next (X.next (S.out k)[m]))) ∈ X.quadDarts (S.out k) →
      S.across (S.emb k (X.boundaryMate (X.next (X.next (X.next (S.out k)[m]))))) =
        (C.plated D).flip
          (S.across (S.emb k (X.next (X.next (X.next (S.out k)[m]))))) := by
    intro m hm hq
    obtain ⟨hl, e⟩ := hfwd m hm hq
    rw [e, S.emb_next, S.across_of_isCorner (S.isCorner_out k hl).2.2.2.1, S.emb_next,
      S.emb_next, S.emb_next, S.across_of_isCorner (S.isCorner_out k hm).2.2.2.2.2,
      plated_flip_apply]
    refine congrArg D.dartNumber ?_
    simp only [plateFlip, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact congrArg (fun i => PlateData.PlateDart.side (i, 3))
      (S.succ_index k m (by omega)).symm
  obtain ⟨m, hm', hcase⟩ := S.quad_cases k hx
  rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact absurd hm (hoff (h.face_ends _ (List.getElem_mem hm')).1.1)
  · obtain ⟨m', hm'', hback⟩ : ∃ m', ∃ hm'' : m' < (S.out k).length,
        X.boundaryMate (X.next (X.next (X.next (S.out k)[m']))) = X.next (S.out k)[m] := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · by_cases hl : S.lakes k = 0
        · exact ⟨_, by omega, hclose hl⟩
        · exact absurd hm (hoff (h.face_seams hl _ hhead _ hlast).1.1)
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        exact ⟨j, by omega, hpair j hm'⟩
    have := main m' hm'' (by rw [hback]; exact hx)
    rw [← hback, boundaryMate_boundaryMate, this, (C.plated D).flip_flip]
  · exact absurd hm (hoff (h.face_ends _ (List.getElem_mem hm')).2.1)
  · exact main m hm' hm

open scoped Classical in
/-- The edge to which the edge of a dart of a part goes: that across from the chain, if it
reaches the chain. -/
noncomputable def partEdge (x : Fin (S.part k).size) : Option (PlatedEdge D) :=
  if h : ∃ w ∈ (S.part k).quadDarts (S.out k),
      circleSetoid (S.part k).flip (S.part k).glue x w then
    edgeOf (S.across (S.emb k h.choose))
  else none

/-- The edge of a part that reaches the chain goes across from there. -/
theorem partEdge_eq {x w : Fin (S.part k).size} (hw : w ∈ (S.part k).quadDarts (S.out k))
    (hxw : circleSetoid (S.part k).flip (S.part k).glue x w) :
    S.partEdge k x = edgeOf (S.across (S.emb k w)) := by
  have h : ∃ w ∈ (S.part k).quadDarts (S.out k),
      circleSetoid (S.part k).flip (S.part k).glue x w := ⟨w, hw, hxw⟩
  obtain ⟨hc, hxc⟩ := h.choose_spec
  rw [partEdge, dif_pos h]
  have hk : ∀ {y}, y ∈ (S.part k).quadDarts (S.out k) → (S.part k).kind y ≠ .glued :=
    fun hy => by rw [(S.chain_dart k hy).2.2.2]; exact nofun
  rcases eq_or_eq_boundaryMate (hk hc) (hk hw)
    (Setoid.trans' _ (Setoid.symm' _ hxc) hxw) with e | e
  · exact congrArg (fun y => edgeOf (S.across (S.emb k y))) e.symm
  · have e' : S.across (S.emb k w) = (C.plated D).flip (S.across (S.emb k h.choose)) :=
      (congrArg (fun y => S.across (S.emb k y)) e).trans
        (S.across_boundaryMate k hc (e ▸ hw))
    rw [e', edgeOf_flip]

/-- The edge of a part is one along it. -/
theorem partEdge_congr {x y : Fin (S.part k).size}
    (hxy : circleSetoid (S.part k).flip (S.part k).glue x y) :
    S.partEdge k x = S.partEdge k y := by
  by_cases h : ∃ w ∈ (S.part k).quadDarts (S.out k),
      circleSetoid (S.part k).flip (S.part k).glue x w
  · obtain ⟨w, hw, hxw⟩ := h
    rw [S.partEdge_eq k hw hxw, S.partEdge_eq k hw (Setoid.trans' _ (Setoid.symm' _ hxy) hxw)]
  · rw [partEdge, dif_neg h, partEdge, dif_neg]
    rintro ⟨w, hw, hyw⟩
    exact h ⟨w, hw, Setoid.trans' _ hxy hyw⟩

variable {k}

open scoped Classical in
/-- A function on the darts from one on the kept darts and one on each part. -/
noncomputable def byPart {α : Type*} (f : Fin C.size → α)
    (g : ∀ k, Fin (S.part k).size → α) (d : Fin C.size) : α :=
  if h : d ∈ D.kept then f d
  else g (S.exists_emb h).choose (S.exists_emb h).choose_spec.choose

/-- A function by parts at a kept dart. -/
theorem byPart_of_mem {α : Type*} (f : Fin C.size → α) (g : ∀ k, Fin (S.part k).size → α)
    {d : Fin C.size} (h : d ∈ D.kept) : S.byPart f g d = f d :=
  dif_pos h

/-- A function by parts at a dart of a part. -/
theorem byPart_emb {α : Type*} (f : Fin C.size → α) (g : ∀ k, Fin (S.part k).size → α)
    (k : Fin S.count) (x : Fin (S.part k).size) : S.byPart f g (S.emb k x) = g k x := by
  have h := S.emb_notMem k x
  rw [byPart, dif_neg h]
  have hs := (S.exists_emb h).choose_spec.choose_spec
  have key : ∀ l y, S.emb l y = S.emb k x → g l y = g k x := by
    intro l y e
    obtain rfl := S.eq_of_emb_eq l k y x e
    rw [S.emb_injective l e]
  exact key _ _ hs

/-- **The edge to which the edge of a dart goes.** -/
noncomputable def edgeClass : Fin C.size → Option (PlatedEdge D) :=
  S.byPart (fun d => edgeOf (S.old d)) S.partEdge

/-- The edge stays at a flip. -/
theorem edgeClass_flip (d : Fin C.size) : S.edgeClass (C.flip d) = S.edgeClass d := by
  by_cases h : d ∈ D.kept
  · rw [edgeClass, S.byPart_of_mem _ _ h, S.byPart_of_mem _ _ (D.flip_mem _ h),
      ← S.flip_old h, edgeOf_flip]
  · obtain ⟨k, x, rfl⟩ := S.exists_emb h
    rw [edgeClass, ← S.emb_flip, byPart_emb, byPart_emb]
    exact (S.partEdge_congr k (circleSetoid_left _ _ x)).symm

/-- The edge stays at a gluing. -/
theorem edgeClass_glue (d : Fin C.size) : S.edgeClass (C.glue d) = S.edgeClass d := by
  have key : ∀ k x, x ∈ (S.part k).quadDarts (S.out k) →
      S.edgeClass (C.glue (S.emb k x)) = S.edgeClass (S.emb k x) := fun k x hx => by
    rw [edgeClass, S.byPart_of_mem _ _ (S.chain_dart k hx).2.1, byPart_emb,
      S.partEdge_eq k hx (Setoid.refl' _ _), across, edgeOf_glue]
  by_cases h : d ∈ D.kept
  · by_cases hg : C.glue d ∈ D.kept
    · rw [edgeClass, S.byPart_of_mem _ _ hg, S.byPart_of_mem _ _ h, ← S.glue_old h hg,
        edgeOf_glue]
    · obtain ⟨k, x, hx, e⟩ := S.exists_quad_of_glue h hg
      have := key k x hx
      rw [e, C.glue_glue] at this
      exact this.symm
  · obtain ⟨k, x, rfl⟩ := S.exists_emb h
    by_cases hx : x ∈ (S.part k).quadDarts (S.out k)
    · exact key k x hx
    · rw [edgeClass, ← S.emb_glue k x hx, byPart_emb, byPart_emb]
      exact (S.partEdge_congr k (circleSetoid_right _ _ x)).symm

/-- **The edge of a dart goes to one edge.** -/
theorem edgeClass_congr {d e : Fin C.size} (h : circleSetoid C.flip C.glue d e) :
    S.edgeClass d = S.edgeClass e :=
  (circleSetoid_le (r := Setoid.ker S.edgeClass) (fun x => (S.edgeClass_flip x).symm)
    fun x => (S.edgeClass_glue x).symm) h

end CollapseSetting

end NormalSurfaces.Knottedness.PatternedComplex
