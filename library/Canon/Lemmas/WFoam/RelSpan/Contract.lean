import Canon.Lemmas.WFoam.ArrowSplit
import Canon.Lemmas.WFoam.ArrowCoproductRel
import Canon.Lemmas.WFoam.ReverseAll

/-!
# Gluing two tangle ends and the relations of arrow diagrams

Gluing two tangle ends of an arrow diagram (`WFoamB.Diagram.contract`) commutes with every
change of the diagram that is made strand by strand and respects the joining of two strands
(`WFoamB.Diagram.contract_edit`): putting a mark next to a vertex or a cap, removing one
there, and changing the words by a map that respects the concatenation of the two words that
are joined.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-! ### Changing a diagram strand by strand -/

/-- The diagram `d` with every strand changed by `E` and the word of every closed component
changed by `φ`. -/
def edit (E : Strand → Strand) (φ : List Mark → List Mark) (d : Diagram σ) : Diagram σ :=
  mk d.ends d.vertices d.caps (d.strands.map E) (d.loops.map φ) d.chords

section Edit

variable (E : Strand → Strand) (φ : List Mark → List Mark)

/-- Changing the strands keeps the number of tangle ends. -/
theorem ends_edit (d : Diagram σ) : (d.edit E φ).ends = d.ends := rfl

/-- The strands of a diagram with its strands changed. -/
theorem strands_edit (d : Diagram σ) : (d.edit E φ).strands = d.strands.map E := rfl

variable {E}

/-- The strand that stops at an end, after a change that keeps the ends of the strands. -/
theorem strandInto_edit (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) (d : Diagram σ) (ε : End) :
    (d.edit E φ).strandInto ε = (d.strandInto ε).map E := by
  unfold strandInto
  rw [strands_edit, List.find?_map]
  congr 2
  funext s
  simp only [Function.comp_apply, (hE s).2]

/-- The strand that starts at an end, after a change that keeps the ends of the strands. -/
theorem strandFrom_edit (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) (d : Diagram σ) (ε : End) :
    (d.edit E φ).strandFrom ε = (d.strandFrom ε).map E := by
  unfold strandFrom
  rw [strands_edit, List.find?_map]
  congr 2
  funext s
  simp only [Function.comp_apply, (hE s).1]

/-- A change that keeps the ends of the strands keeps the directions of the ends. -/
theorem isOut_edit (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) (d : Diagram σ) (ε : End) :
    (d.edit E φ).isOut ε = d.isOut ε := by
  unfold isOut
  rw [strandInto_edit φ hE, Option.isSome_map]

/-- A change that keeps the ends of the strands keeps the ends at which the strands start. -/
theorem starts_edit (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) (d : Diagram σ) :
    (d.edit E φ).starts = d.starts := by
  unfold starts
  rw [strands_edit, List.map_map]
  exact List.map_congr_left fun s _ => (hE s).1

/-- A change that keeps the ends of the strands keeps the ends at which the strands stop. -/
theorem stops_edit (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) (d : Diagram σ) :
    (d.edit E φ).stops = d.stops := by
  unfold stops
  rw [strands_edit, List.map_map]
  exact List.map_congr_left fun s _ => (hE s).2

/-- A change that keeps the ends of the strands keeps the ends at which the strands start and stop.
-/
theorem strandEnds_edit (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) (d : Diagram σ) :
    (d.edit E φ).strandEnds = d.strandEnds := by
  unfold strandEnds
  rw [strands_edit, List.flatMap_map]
  exact List.flatMap_congr fun s _ => by rw [(hE s).1, (hE s).2]

/-- A change that keeps the ends of the strands keeps the skeleton. -/
theorem HasSkeleton.edit {d : Diagram σ} (hd : d.HasSkeleton)
    (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) : (d.edit E φ).HasSkeleton := by
  unfold HasSkeleton
  rw [strandEnds_edit φ hE]
  exact hd

/-- Changing no strand and no closed word changes nothing. -/
theorem edit_id (d : Diagram σ) : d.edit id id = d := by
  unfold edit
  rw [List.map_id, List.map_id]
  rfl

/-- Gluing two tangle ends and changes of the strands that keep their ends: changing the
strands by `E` (the closed words by `φ`), gluing, and then changing the strands by `G` (the
closed words by `γ`) gives the same diagram as gluing and then changing the strands by `G'`
(the closed words by `γ'`), as soon as this holds for each strand with its ends renamed, for
the strand made of the two strands that are glued, and for the words that are or become closed
components. -/
theorem edit_contract_edit {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ)
    {G G' : Strand → Strand} {γ γ' : List Mark → List Mark}
    (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2)
    (hglue : ∀ s ∈ d.strands, G (glueEnd i j s.1, (E s).2.1, glueEnd i j s.2.2) =
      G' (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2))
    (hjoin : ∀ x ∈ d.strands, ∀ y ∈ d.strands, x ≠ y → ∀ a b, x.2.2 = End.tangle a →
      y.1 = End.tangle b → G (glueEnd i j x.1, (E x).2.1 ++ (E y).2.1, glueEnd i j y.2.2) =
        G' (glueEnd i j x.1, x.2.1 ++ y.2.1, glueEnd i j y.2.2))
    (hloop : ∀ x ∈ d.strands, ∀ a b, x.2.2 = End.tangle a → x.1 = End.tangle b →
      γ (E x).2.1 = γ' x.2.1)
    (hloops : ∀ w ∈ d.loops, γ (φ w) = γ' w)
    (hnot : ∀ s ∈ d.strands, G (E s) = G' s) :
    (contract i j (d.edit E φ)).edit G γ = (contract i j d).edit G' γ' := by
  by_cases h : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
  · obtain ⟨hi, hj, hij, hout⟩ := h
    obtain ⟨a, b, x, y, hab, hx, hy, ha, hb⟩ := hd.exists_strands_of_isOut_ne hi hj hout
    have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
    have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
    have hxe : x.2.2 = End.tangle a := by simpa using List.find?_some hx
    have hye : y.1 = End.tangle b := by simpa using List.find?_some hy
    have hinj : ∀ s ∈ d.strands, ∀ s' ∈ d.strands, E s = E s' → s = s' := fun s hs s' hs' e =>
      hd.eq_of_start hs hs' (by rw [← (hE s).1, ← (hE s').1, e])
    have hg : ∀ L : List Strand, (∀ s ∈ L, s ∈ d.strands) →
        ((L.map E).map (fun s : Strand => (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2))).map G =
          (L.map fun s : Strand => (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2)).map G' := by
      intro L hL
      rw [List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun s hs => ?_
      simp only [Function.comp_apply]
      rw [(hE s).1, (hE s).2, hglue s (hL s hs)]
    have hl : (d.loops.map φ).map γ = d.loops.map γ' := by
      rw [List.map_map]
      exact List.map_congr_left fun w hw => hloops w hw
    have ex : (d.strands.map E).erase (E x) = (d.strands.erase x).map E :=
      (map_erase_of_forall fun s hs e => hinj s hs x hxm e).symm
    rw [contract_eq_ite hd hi hj hij hout hab hx hy ha hb,
      contract_eq_ite (hd.edit φ hE) (d := d.edit E φ) (x := E x) (y := E y) hi hj hij
        (by rwa [isOut_edit φ hE, isOut_edit φ hE]) hab
        (by rw [strandInto_edit φ hE, hx]; rfl) (by rw [strandFrom_edit φ hE, hy]; rfl)
        (by rwa [starts_edit φ hE]) (by rwa [stops_edit φ hE])]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl]
      unfold edit
      simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_cons]
      rw [ex, hg _ fun s hs => List.mem_of_mem_erase hs, hloop x hxm a b hxe hye, hl]
    · rw [if_neg hxy, if_neg fun e => hxy (hinj x hxm y hym e)]
      have ey : ((d.strands.erase x).map E).erase (E y) = ((d.strands.erase x).erase y).map E :=
        (map_erase_of_forall fun s hs e => hinj s (List.mem_of_mem_erase hs) y hym e).symm
      unfold edit
      simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_cons]
      rw [ex, ey, hg _ fun s hs => List.mem_of_mem_erase (List.mem_of_mem_erase hs),
        (hE x).1, (hE y).2, hjoin x hxm y hym hxy a b hxe hye, hl]
  · rw [contract_of_not h, contract_of_not (d := d.edit E φ)
      (by rwa [ends_edit, isOut_edit φ hE, isOut_edit φ hE])]
    unfold edit
    simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_map]
    rw [List.map_congr_left (f := G ∘ E) (g := G') fun s hs => hnot s hs,
      List.map_congr_left (f := γ ∘ φ) (g := γ') fun w hw => hloops w hw]

/-- Gluing two tangle ends commutes with a change of the strands that keeps their ends, is
compatible with the renaming of the ends and with the joining of the two strands that are
glued, and changes the word of a strand that becomes a closed component as `φ` does. -/
theorem contract_edit {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ)
    (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2)
    (hglue : ∀ s ∈ d.strands, E (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2) =
      (glueEnd i j s.1, (E s).2.1, glueEnd i j s.2.2))
    (hjoin : ∀ x ∈ d.strands, ∀ y ∈ d.strands, x ≠ y → ∀ a b, x.2.2 = End.tangle a →
      y.1 = End.tangle b → E (glueEnd i j x.1, x.2.1 ++ y.2.1, glueEnd i j y.2.2) =
        (glueEnd i j x.1, (E x).2.1 ++ (E y).2.1, glueEnd i j y.2.2))
    (hloop : ∀ x ∈ d.strands, ∀ a b, x.2.2 = End.tangle a → x.1 = End.tangle b →
      (E x).2.1 = φ x.2.1) :
    contract i j (d.edit E φ) = (contract i j d).edit E φ := by
  have h := edit_contract_edit (E := E) φ (G := id) (G' := E) (γ := id) (γ' := φ) hd i j hE
    (fun s hs => (hglue s hs).symm)
    (fun x hx y hy hxy a b ha hb => (hjoin x hx y hy hxy a b ha hb).symm)
    hloop (fun _ _ => rfl) (fun _ _ => rfl)
  rwa [edit_id] at h

end Edit

/-! ### Ends that are not tangle ends -/

/-- Gluing two tangle ends renames an end to a given end that is no tangle end only if it is
that end. -/
theorem glueEnd_eq_iff (i j : ℕ) {ε : End} (hε : ∀ k, ε ≠ End.tangle k) (e : End) :
    glueEnd i j e = ε ↔ e = ε := by
  rcases e with k | ⟨v, l⟩ | c
  · exact ⟨fun h => absurd
        (h.symm : ε = End.tangle (shiftDown [i, j] (if k = j then i else k))) (hε _),
      fun h => absurd (h.symm : ε = End.tangle k) (hε _)⟩
  · exact Iff.rfl
  · exact Iff.rfl

/-! ### Putting a mark next to an end -/

/-- The strand `s` with the mark `x` put next to its end `ε`, if it has this end. -/
def insertStrand (ε : End) (x : Mark) (s : Strand) : Strand :=
  if s.1 = ε then (s.1, x :: s.2.1, s.2.2)
  else if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s

/-- Putting a mark on a strand keeps its ends. -/
theorem insertStrand_ends (ε : End) (x : Mark) (s : Strand) :
    (insertStrand ε x s).1 = s.1 ∧ (insertStrand ε x s).2.2 = s.2.2 := by
  unfold insertStrand
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Putting a mark next to an end is a change of the strands. -/
theorem insertAt_eq_edit (ε : End) (x : Mark) (d : Diagram σ) :
    insertAt ε x d = d.edit (insertStrand ε x) id := by
  unfold insertAt edit setStrands
  rw [List.map_id]
  rfl

/-- Gluing two tangle ends commutes with putting a mark next to an end that is no tangle
end. -/
theorem contract_insertAt {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ) {ε : End}
    (hε : ∀ k, ε ≠ End.tangle k) (x : Mark) :
    contract i j (insertAt ε x d) = insertAt ε x (contract i j d) := by
  rw [insertAt_eq_edit, insertAt_eq_edit]
  refine contract_edit id hd i j (insertStrand_ends ε x) ?_ ?_ ?_
  · intro s _
    unfold insertStrand
    simp only [glueEnd_eq_iff i j hε]
    split_ifs <;> rfl
  · intro u hu w hw _ a b hua hwb
    have h1 : u.2.2 ≠ ε := fun h => hε a (h ▸ hua)
    have h2 : w.1 ≠ ε := fun h => hε b (h ▸ hwb)
    have h3 : ¬(u.1 = ε ∧ w.2.2 = ε) := fun h =>
      hd.not_mem_stops (List.mem_map.2 ⟨u, hu, h.1⟩) (List.mem_map.2 ⟨w, hw, h.2⟩)
    unfold insertStrand
    simp only [glueEnd_eq_iff i j hε, if_neg h1, if_neg h2]
    by_cases e1 : u.1 = ε <;> by_cases e2 : w.2.2 = ε
    · exact absurd ⟨e1, e2⟩ h3
    · simp [e1, e2]
    · simp [e1, e2]
    · simp [e1, e2]
  · intro u _ a b hua hub
    unfold insertStrand
    rw [if_neg (show ¬ u.1 = ε from fun h => hε b (h ▸ hub)),
      if_neg (show ¬ u.2.2 = ε from fun h => hε a (h ▸ hua))]
    rfl

/-! ### Removing the mark next to an end -/

/-- The strand `s` without the mark next to its end `ε`, if it has this end. -/
def dropStrand (ε : End) (s : Strand) : Strand :=
  if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
  else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s

/-- Removing a mark from a strand keeps its ends. -/
theorem dropStrand_ends (ε : End) (s : Strand) :
    (dropStrand ε s).1 = s.1 ∧ (dropStrand ε s).2.2 = s.2.2 := by
  unfold dropStrand
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Removing the mark next to an end is a change of the strands. -/
theorem dropAt_eq_edit (ε : End) (d : Diagram σ) : dropAt ε d = d.edit (dropStrand ε) id := by
  unfold dropAt edit setStrands
  rw [List.map_id]
  rfl

/-- Removing the mark next to an end keeps the skeleton. -/
theorem HasSkeleton.dropAt {d : Diagram σ} (hd : d.HasSkeleton) (ε : End) :
    (Diagram.dropAt ε d).HasSkeleton := by
  rw [dropAt_eq_edit]
  exact hd.edit id (dropStrand_ends ε)

/-- Gluing two tangle ends commutes with removing the mark next to an end that is no tangle
end, when the edge at this end carries a mark. -/
theorem contract_dropAt {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ) {ε : End}
    (hε : ∀ k, ε ≠ End.tangle k)
    (hne : ∀ s ∈ d.strands, s.1 = ε ∨ s.2.2 = ε → s.2.1 ≠ []) :
    contract i j (dropAt ε d) = dropAt ε (contract i j d) := by
  rw [dropAt_eq_edit, dropAt_eq_edit]
  refine contract_edit id hd i j (dropStrand_ends ε) ?_ ?_ ?_
  · intro s _
    unfold dropStrand
    simp only [glueEnd_eq_iff i j hε]
    split_ifs <;> rfl
  · intro u hu w hw _ a b hua hwb
    have h1 : u.2.2 ≠ ε := fun h => hε a (h ▸ hua)
    have h2 : w.1 ≠ ε := fun h => hε b (h ▸ hwb)
    have h3 : ¬(u.1 = ε ∧ w.2.2 = ε) := fun h =>
      hd.not_mem_stops (List.mem_map.2 ⟨u, hu, h.1⟩) (List.mem_map.2 ⟨w, hw, h.2⟩)
    unfold dropStrand
    simp only [glueEnd_eq_iff i j hε, if_neg h1, if_neg h2]
    by_cases e1 : u.1 = ε <;> by_cases e2 : w.2.2 = ε
    · exact absurd ⟨e1, e2⟩ h3
    · simp only [e1, e2, if_true, if_false]
      rw [List.tail_append_of_ne_nil (hne u hu (Or.inl e1))]
    · simp only [e1, e2, if_true, if_false]
      rw [List.dropLast_append_of_ne_nil (hne w hw (Or.inr e2))]
    · simp [e1, e2]
  · intro u _ a b hua hub
    unfold dropStrand
    rw [if_neg (show ¬ u.1 = ε from fun h => hε b (h ▸ hub)),
      if_neg (show ¬ u.2.2 = ε from fun h => hε a (h ▸ hua))]
    rfl

/-! ### Changing the words -/

/-- Changing the words is a change of the strands and of the closed words. -/
theorem mapWords_eq_edit (φ : List Mark → List Mark) (d : Diagram σ) :
    d.mapWords φ = d.edit (fun s => (s.1, φ s.2.1, s.2.2)) φ := rfl

/-- Gluing two tangle ends commutes with a change of the words that respects the
concatenation of the words of any two different strands. -/
theorem contract_mapWords {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ)
    (φ : List Mark → List Mark)
    (hφ : ∀ x ∈ d.strands, ∀ y ∈ d.strands, x ≠ y → φ (x.2.1 ++ y.2.1) = φ x.2.1 ++ φ y.2.1) :
    contract i j (d.mapWords φ) = (contract i j d).mapWords φ := by
  rw [mapWords_eq_edit, mapWords_eq_edit]
  exact contract_edit φ hd i j (fun s => ⟨rfl, rfl⟩) (fun s _ => rfl)
    (fun x hx y hy hxy a b _ _ => by rw [hφ x hx y hy hxy]) (fun x _ a b _ _ => rfl)

/-- Gluing two tangle ends commutes with replacing every mark by a word. -/
theorem contract_bindMarks (g : Mark → List Mark) (i j : ℕ) (d : Diagram σ) :
    contract i j (d.bindMarks g) = (contract i j d).bindMarks g := by
  rw [bindMarks_eq_reword, bindMarks_eq_reword,
    contract_reword _ _ (fun u v => List.flatMap_append) i j d, chords_contract]

/-- Gluing two tangle ends commutes with changing every mark. -/
theorem contract_mapMarks (g : Mark → Mark) (i j : ℕ) (d : Diagram σ) :
    contract i j (d.mapMarks g) = (contract i j d).mapMarks g := by
  rw [mapMarks_eq_reword, mapMarks_eq_reword,
    contract_reword _ _ (fun u v => List.map_append) i j d, chords_contract]

/-! ### What gluing two tangle ends keeps -/

/-- Gluing two tangle ends keeps the vertices. -/
theorem vertices_contract (i j : ℕ) (d : Diagram σ) : (contract i j d).vertices = d.vertices := by
  unfold contract
  split_ifs
  · exact vertices_fuse _ _
  · rfl

/-- Gluing two tangle ends keeps the caps. -/
theorem caps_contract (i j : ℕ) (d : Diagram σ) : (contract i j d).caps = d.caps := by
  unfold contract
  split_ifs
  · exact caps_fuse _ _
  · rfl

/-- A property of a strand of a diagram with its skeleton that passes to the strand with its
ends renamed and to the strand made of two strands, and that no strand from a tangle end to a
tangle end has, holds for a strand of the diagram with two tangle ends glued. -/
theorem exists_strand_contract {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ)
    (P : Strand → Prop)
    (hglue : ∀ s ∈ d.strands, P s → P (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2))
    (hjoin : ∀ x ∈ d.strands, ∀ y ∈ d.strands, x ≠ y → ∀ a b, x.2.2 = End.tangle a →
      y.1 = End.tangle b → P x ∨ P y → P (glueEnd i j x.1, x.2.1 ++ y.2.1, glueEnd i j y.2.2))
    (hloop : ∀ x ∈ d.strands, ∀ a b, x.2.2 = End.tangle a → x.1 = End.tangle b → ¬ P x)
    (h : ∃ s ∈ d.strands, P s) : ∃ s ∈ (contract i j d).strands, P s := by
  by_cases hc : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
  · obtain ⟨hi, hj, hij, hout⟩ := hc
    obtain ⟨a, b, x, y, hab, hx, hy, ha, hb⟩ := hd.exists_strands_of_isOut_ne hi hj hout
    have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
    have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
    have hxe : x.2.2 = End.tangle a := by simpa using List.find?_some hx
    have hye : y.1 = End.tangle b := by simpa using List.find?_some hy
    obtain ⟨s, hs, hP⟩ := h
    rw [contract_eq_ite hd hi hj hij hout hab hx hy ha hb]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have hsx : s ≠ x := fun e => hloop x hxm a b hxe hye (e ▸ hP)
      exact ⟨_, List.mem_map.2 ⟨s, (List.mem_erase_of_ne hsx).2 hs, rfl⟩, hglue s hs hP⟩
    · rw [if_neg hxy]
      by_cases hsx : s = x
      · exact ⟨_, List.mem_cons_self,
          hjoin x hxm y hym hxy a b hxe hye (Or.inl (hsx ▸ hP))⟩
      · by_cases hsy : s = y
        · exact ⟨_, List.mem_cons_self,
            hjoin x hxm y hym hxy a b hxe hye (Or.inr (hsy ▸ hP))⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.2
            ⟨s, (List.mem_erase_of_ne hsy).2 ((List.mem_erase_of_ne hsx).2 hs), rfl⟩),
            hglue s hs hP⟩
  · rw [contract_of_not hc]
    exact h

/-- Gluing two tangle ends keeps the direction of an end of the skeleton that is no tangle
end. -/
theorem isOut_contract {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ) {ε : End}
    (hε : ∀ k, ε ≠ End.tangle k) (hmem : ε ∈ d.skeletonEnds) :
    (contract i j d).isOut ε = d.isOut ε := by
  cases ho : d.isOut ε with
  | true =>
    obtain ⟨s, hs, hse⟩ := List.mem_map.1 (isOut_iff.1 ho)
    obtain ⟨s', hs', hse'⟩ := exists_strand_contract hd i j (fun s => s.2.2 = ε)
      (fun s _ h => (glueEnd_eq_iff i j hε _).2 h)
      (fun x _ y _ _ a b hxa _ h => (glueEnd_eq_iff i j hε _).2
        (h.resolve_left fun h' => hε a (h' ▸ hxa)))
      (fun x _ a b hxa _ h => hε a (h ▸ hxa)) ⟨s, hs, hse⟩
    exact isOut_iff.2 (List.mem_map.2 ⟨s', hs', hse'⟩)
  | false =>
    have h1 : ε ∉ d.stops := fun h => by rw [isOut_iff.2 h] at ho; cases ho
    have h2 : ε ∈ d.starts := by
      have hc := count_starts_add_stops hd ε
      rw [List.count_eq_zero_of_not_mem h1, Nat.add_zero] at hc
      exact List.count_pos_iff.1 (hc ▸ List.count_pos_iff.2 hmem)
    obtain ⟨s, hs, hse⟩ := List.mem_map.1 h2
    obtain ⟨s', hs', hse'⟩ := exists_strand_contract hd i j (fun s => s.1 = ε)
      (fun s _ h => (glueEnd_eq_iff i j hε _).2 h)
      (fun x _ y _ _ a b _ hyb h => (glueEnd_eq_iff i j hε _).2
        (h.resolve_right fun h' => hε b (h' ▸ hyb)))
      (fun x _ a b _ hxb h => hε b (h ▸ hxb)) ⟨s, hs, hse⟩
    have h3 : ε ∉ (contract i j d).stops :=
      (hd.contract i j).not_mem_stops (List.mem_map.2 ⟨s', hs', hse'⟩)
    cases ho' : (contract i j d).isOut ε with
    | true => exact absurd (isOut_iff.1 ho') h3
    | false => rfl

/-- A mark that is the nearest one to an end that is no tangle end stays so when two tangle
ends are glued. -/
theorem NextTo.contract {d : Diagram σ} {x : Mark} {ε : End} (h : NextTo x ε d)
    (hd : d.HasSkeleton) (i j : ℕ) (hε : ∀ k, ε ≠ End.tangle k) :
    NextTo x ε (Diagram.contract i j d) := by
  refine exists_strand_contract hd i j
    (fun s => (s.1 = ε ∧ s.2.1.head? = some x) ∨ (s.2.2 = ε ∧ s.2.1.getLast? = some x))
    ?_ ?_ ?_ h
  · rintro s _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨(glueEnd_eq_iff i j hε _).2 h1, h2⟩
    · exact Or.inr ⟨(glueEnd_eq_iff i j hε _).2 h1, h2⟩
  · rintro u _ w _ _ a b hua hwb ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
    · refine Or.inl ⟨(glueEnd_eq_iff i j hε _).2 h1, ?_⟩
      obtain ⟨t, ht⟩ : ∃ t, u.2.1 = x :: t := by
        cases hw : u.2.1 with
        | nil => rw [hw] at h2; cases h2
        | cons c t =>
          rw [hw] at h2
          exact ⟨t, by rw [Option.some.inj h2]⟩
      rw [ht]
      rfl
    · exact absurd (h1 ▸ hua : ε = End.tangle a) (hε a)
    · exact absurd (h1 ▸ hwb : ε = End.tangle b) (hε b)
    · refine Or.inr ⟨(glueEnd_eq_iff i j hε _).2 h1, ?_⟩
      rw [List.getLast?_append, h2]
      rfl
  · rintro u _ a b hua hub (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hε b (h1 ▸ hub)
    · exact hε a (h1 ▸ hua)

/-- Every word of a diagram with its skeleton is a part of a word of the diagram with two
tangle ends glued. -/
theorem exists_infix_words_contract {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ)
    {w : List Mark} (hw : w ∈ d.words) : ∃ w' ∈ (contract i j d).words, w <:+: w' := by
  by_cases hc : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
  · obtain ⟨hi, hj, hij, hout⟩ := hc
    obtain ⟨a, b, x, y, hab, hx, hy, ha, hb⟩ := hd.exists_strands_of_isOut_ne hi hj hout
    rw [contract_eq_ite hd hi hj hij hout hab hx hy ha hb]
    unfold words at hw ⊢
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl]
        by_cases hsx : s = x
        · subst hsx
          exact ⟨s.2.1, List.mem_append_right _ List.mem_cons_self, List.infix_rfl⟩
        · exact ⟨s.2.1, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map.2
            ⟨s, (List.mem_erase_of_ne hsx).2 hs, rfl⟩, rfl⟩), List.infix_rfl⟩
      · rw [if_neg hxy]
        by_cases hsx : s = x
        · subst hsx
          exact ⟨s.2.1 ++ y.2.1, List.mem_append_left _ (List.mem_map.2
            ⟨_, List.mem_cons_self, rfl⟩), (List.prefix_append _ _).isInfix⟩
        · by_cases hsy : s = y
          · subst hsy
            exact ⟨x.2.1 ++ s.2.1, List.mem_append_left _ (List.mem_map.2
              ⟨_, List.mem_cons_self, rfl⟩), (List.suffix_append _ _).isInfix⟩
          · exact ⟨s.2.1, List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_cons_of_mem _
              (List.mem_map.2 ⟨s, (List.mem_erase_of_ne hsy).2
                ((List.mem_erase_of_ne hsx).2 hs), rfl⟩), rfl⟩), List.infix_rfl⟩
    · by_cases hxy : x = y
      · rw [if_pos hxy]
        exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), List.infix_rfl⟩
      · rw [if_neg hxy]
        exact ⟨w, List.mem_append_right _ hw, List.infix_rfl⟩
  · rw [contract_of_not hc]
    exact ⟨w, hw, List.infix_rfl⟩

/-- Two marks that are consecutive on an edge or a closed component stay so when two tangle
ends are glued. -/
theorem Before.contract {d : Diagram σ} {x y : Mark} (h : Before x y d) (hd : d.HasSkeleton)
    (i j : ℕ) : Before x y (Diagram.contract i j d) := by
  obtain ⟨w, hw, hxy⟩ := h
  obtain ⟨w', hw', hww'⟩ := exists_infix_words_contract hd i j hw
  exact ⟨w', hw', hxy.trans hww'⟩

/-- Gluing two tangle ends of two diagrams that are equal as diagrams on a skeleton gives
diagrams that are equal as diagrams on a skeleton. -/
theorem Same.contract {d d' : Diagram σ} (h : Same d d') (hd : d.HasSkeleton) (i j : ℕ) :
    Same (Diagram.contract i j d) (Diagram.contract i j d') := by
  have hsp : StrandPerm d (d'.setLoops d.loops) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, rfl, h.2.2.2.2.1⟩
  have he : d'.HasSkeleton := hsp.hasSkeleton hd
  have hinto : ∀ ε, d'.strandInto ε = d.strandInto ε := fun ε => hsp.strandInto hd ε
  have hfrom : ∀ ε, d'.strandFrom ε = d.strandFrom ε := fun ε => hsp.strandFrom hd ε
  have hout : ∀ ε, d'.isOut ε = d.isOut ε := fun ε => by
    unfold isOut
    rw [hinto]
  by_cases hc : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
  · obtain ⟨hi, hj, hij, ho⟩ := hc
    obtain ⟨a, b, x, y, hab, hx, hy, ha, hb⟩ := hd.exists_strands_of_isOut_ne hi hj ho
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hst : d'.starts.Perm d.starts := h5.map _
    have hsp' : d'.stops.Perm d.stops := h5.map _
    rw [contract_eq_ite hd hi hj hij ho hab hx hy ha hb,
      contract_eq_ite he (by rw [h1]; exact hi) (by rw [h1]; exact hj) hij
        (by rw [hout, hout]; exact ho) hab (by rw [hinto]; exact hx)
        (by rw [hfrom]; exact hy) (fun h' => ha (hst.mem_iff.1 h'))
        (fun h' => hb (hsp'.mem_iff.1 h'))]
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy]
      exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        by simpa using (h5.erase x).map _, by simpa using h6⟩
    · rw [if_neg hxy, if_neg hxy]
      exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        by simpa using ((h5.erase x).erase y).map _, by simpa using h6⟩
  · have hc' : ¬(i < d'.ends ∧ j < d'.ends ∧ i ≠ j ∧
        d'.isOut (End.tangle i) ≠ d'.isOut (End.tangle j)) := by
      rw [h.1, hout, hout]
      exact hc
    rw [contract_of_not hc, contract_of_not hc']
    exact h

end Diagram

end WFoamB
