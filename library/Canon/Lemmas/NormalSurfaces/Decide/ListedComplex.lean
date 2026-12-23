/-
The list of numbers of the gluing of listed tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Decoder
import Canon.Lemmas.NormalSurfaces.Decide.SimplicialPairing

/-!
# The gluing of listed tetrahedra, computed

An input of the recognition problem is a bound on the labels with a list of tetrahedra.  Each
tetrahedron is sorted, repeated ones are dropped, and for each face the other tetrahedron with
these labels is looked up.  When every triangle is in exactly one other tetrahedron, the list so
computed is that of the gluing which pairs faces with the same labels.

## Main definitions and results

* `NormalSurfaces.tetraList`: the sorted tetrahedra without repetition.
* `NormalSurfaces.listedGluing`: the list of numbers, with `NormalSurfaces.computable_listedGluing`
  and `NormalSurfaces.IsPairingOf.numberList_eq_listedGluing`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface

namespace NormalSurfaces

/-- The labels up to `n` that occur in a list, increasingly. -/
def sortLabels (n : ℕ) (l : List ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun v => decide (l.idxOf v < l.length)

/-- A new member in front, an old one dropped. -/
def insertNew (l : List ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  bif decide (acc.idxOf l < acc.length) then acc else l :: acc

/-- The listed tetrahedra, each sorted, without repetition. -/
def tetraList (c : ℕ × List (List ℕ)) : List (List ℕ) :=
  (c.2.map (sortLabels c.1)).foldr insertNew []

/-- The label of a corner. -/
def cornerLabel (ts : List (List ℕ)) (i b : ℕ) : ℕ := (ts.getD i []).getD b 0

/-- Whether the tetrahedron `j` is another one with the labels of the face `a` of the
tetrahedron `i`. -/
def sharesFace (ts : List (List ℕ)) (i a j : ℕ) : Bool :=
  !(j == i) && allBelow 4 fun b =>
    (b == a) || decide ((ts.getD j []).idxOf (cornerLabel ts i b) < (ts.getD j []).length)

/-- The first other tetrahedron at a face. -/
def otherTetra (ts : List (List ℕ)) (i a : ℕ) : ℕ :=
  (List.range ts.length).findIdx (sharesFace ts i a)

/-- The corner of the other tetrahedron opposite the face. -/
def oppositeCorner (ts : List (List ℕ)) (i a : ℕ) : ℕ :=
  (List.range 4).findIdx fun d =>
    allBelow 4 fun b => (b == a) || !(cornerLabel ts i b == cornerLabel ts (otherTetra ts i a) d)

/-- The corner that receives the corner `b` across the face `a`. -/
def imageCorner (ts : List (List ℕ)) (i a b : ℕ) : ℕ :=
  bif b == a then oppositeCorner ts i a
  else (ts.getD (otherTetra ts i a) []).idxOf (cornerLabel ts i b)

/-- The seven numbers of a face. -/
def faceNumbers (ts : List (List ℕ)) (i a : ℕ) : List ℕ :=
  [1, otherTetra ts i a, oppositeCorner ts i a, imageCorner ts i a 0, imageCorner ts i a 1,
    imageCorner ts i a 2, imageCorner ts i a 3]

/-- The list of numbers of the gluing of the listed tetrahedra. -/
def listedGluing (c : ℕ × List (List ℕ)) : List ℕ :=
  (tetraList c).length :: (List.range (tetraList c).length).flatMap fun i =>
    (List.range 4).flatMap fun a => faceNumbers (tetraList c) i a

/-! ### Computability -/

/-- Sorting the labels is primitive recursive. -/
theorem primrec_sortLabels : Primrec₂ sortLabels := by
  have h : Primrec fun q : (ℕ × List ℕ) × ℕ =>
      bif decide (q.1.2.idxOf q.2 < q.1.2.length) then some q.2 else none :=
    Primrec.cond
      (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))).decide
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  suffices Primrec fun q : ℕ × List ℕ => sortLabels q.1 q.2 from this
  refine (Primrec.listFilterMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
    h.to₂).of_eq fun q => ?_
  rw [sortLabels, ← List.filterMap_eq_filter]
  exact List.filterMap_congr fun v _ => by simp [Option.guard, Bool.cond_eq_ite]

/-- Adding a list that is new is primitive recursive. -/
theorem primrec_insertNew : Primrec₂ insertNew := by
  suffices Primrec fun q : List ℕ × List (List ℕ) => insertNew q.1 q.2 from this
  refine (Primrec.cond (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
      (Primrec.list_length.comp Primrec.snd)).decide
    Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)).of_eq fun q => ?_
  simp only [insertNew, List.idxOf_lt_length_iff]

/-- The list of the tetrahedra is primitive recursive. -/
theorem primrec_tetraList : Primrec tetraList :=
  Primrec.list_foldr
    (Primrec.list_map Primrec.snd
      (primrec_sortLabels.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
    (Primrec.const [])
    (primrec_insertNew.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

section Primrec

variable {α : Type*} [Primcodable α] {ts : α → List (List ℕ)} {i a b : α → ℕ}

/-- Reading the label of a corner is primitive recursive. -/
theorem primrec_cornerLabel (hts : Primrec ts) (hi : Primrec i) (hb : Primrec b) :
    Primrec fun x => cornerLabel (ts x) (i x) (b x) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hts hi) hb

/-- Finding the tetrahedron across a face is primitive recursive. -/
theorem primrec_otherTetra (hts : Primrec ts) (hi : Primrec i) (ha : Primrec a) :
    Primrec fun x => otherTetra (ts x) (i x) (a x) := by
  have h1 : Primrec fun q : α × ℕ => (ts q.1, i q.1, a q.1, q.2) :=
    (hts.comp Primrec.fst).pair
      ((hi.comp Primrec.fst).pair ((ha.comp Primrec.fst).pair Primrec.snd))
  have h2 : Primrec fun p : List (List ℕ) × ℕ × ℕ × ℕ => sharesFace p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have hl : Primrec fun q : (List (List ℕ) × ℕ × ℕ × ℕ) × ℕ => q.1.1.getD q.1.2.2.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    exact Primrec.and.comp
      (Primrec.not.comp (Primrec.beq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)))
      (primrec_allBelow (Primrec.const 4) (Primrec.or.comp
        (Primrec.beq.comp Primrec.snd
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.nat_lt.comp
          (Primrec.list_idxOf.comp (primrec_cornerLabel (Primrec.fst.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd) hl)
          (Primrec.list_length.comp hl)).decide).to₂)
  exact Primrec.list_findIdx (Primrec.list_range.comp (Primrec.list_length.comp hts))
    (h2.comp h1).to₂

/-- Finding the corner across a face is primitive recursive. -/
theorem primrec_oppositeCorner (hts : Primrec ts) (hi : Primrec i) (ha : Primrec a) :
    Primrec fun x => oppositeCorner (ts x) (i x) (a x) := by
  have hfst : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  exact Primrec.list_findIdx (Primrec.const (List.range 4))
    (primrec_allBelow (Primrec.const 4) (Primrec.or.comp
      (Primrec.beq.comp Primrec.snd (ha.comp hfst))
      (Primrec.not.comp (Primrec.beq.comp
        (primrec_cornerLabel (hts.comp hfst) (hi.comp hfst) Primrec.snd)
        (primrec_cornerLabel (hts.comp hfst)
          ((primrec_otherTetra hts hi ha).comp hfst) (Primrec.snd.comp Primrec.fst))))).to₂).to₂

/-- Finding the image of a corner is primitive recursive. -/
theorem primrec_imageCorner (hts : Primrec ts) (hi : Primrec i) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => imageCorner (ts x) (i x) (a x) (b x) :=
  Primrec.cond (Primrec.beq.comp hb ha) (primrec_oppositeCorner hts hi ha)
    (Primrec.list_idxOf.comp (primrec_cornerLabel hts hi hb)
      ((Primrec.list_getD []).comp hts (primrec_otherTetra hts hi ha)))

end Primrec

/-- The list of the gluing is computed from the input. -/
theorem computable_listedGluing : Computable listedGluing := by
  have hp : Primrec fun q : ((ℕ × List (List ℕ)) × ℕ) × ℕ =>
      faceNumbers (tetraList q.1.1) q.1.2 q.2 := by
    have hts := primrec_tetraList.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × List (List ℕ)) × ℕ)
      (β := ℕ)))
    have hi : Primrec fun q : ((ℕ × List (List ℕ)) × ℕ) × ℕ => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hI : ∀ b : ℕ, Primrec fun q : ((ℕ × List (List ℕ)) × ℕ) × ℕ =>
        imageCorner (tetraList q.1.1) q.1.2 q.2 b := fun b =>
      primrec_imageCorner hts hi Primrec.snd (Primrec.const b)
    exact Primrec.list_cons.comp (Primrec.const 1) (Primrec.list_cons.comp
      (primrec_otherTetra hts hi Primrec.snd) (Primrec.list_cons.comp
        (primrec_oppositeCorner hts hi Primrec.snd) (Primrec.list_cons.comp (hI 0)
          (Primrec.list_cons.comp (hI 1) (Primrec.list_cons.comp (hI 2)
            (Primrec.list_cons.comp (hI 3) (Primrec.const [])))))))
  exact (Primrec.list_cons.comp (Primrec.list_length.comp primrec_tetraList)
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp primrec_tetraList))
      (Primrec.list_flatMap (Primrec.const (List.range 4)) hp.to₂).to₂)).to_comp

/-! ### The tetrahedra -/

/-- The sorted list has the labels up to the bound. -/
theorem mem_sortLabels {n : ℕ} {l : List ℕ} {v : ℕ} : v ∈ sortLabels n l ↔ v ≤ n ∧ v ∈ l := by
  simp [sortLabels, List.idxOf_lt_length_iff]

/-- The sorted list has no repetition. -/
theorem nodup_sortLabels (n : ℕ) (l : List ℕ) : (sortLabels n l).Nodup :=
  List.nodup_range.filter _

/-- Adding a list keeps the others and adds it. -/
theorem mem_insertNew {l l' : List ℕ} {acc : List (List ℕ)} :
    l' ∈ insertNew l acc ↔ l' = l ∨ l' ∈ acc := by
  unfold insertNew
  by_cases h : l ∈ acc
  · rw [decide_eq_true (List.idxOf_lt_length_iff.2 h), cond_true]
    exact ⟨Or.inr, fun e => e.elim (fun e => e ▸ h) id⟩
  · rw [decide_eq_false fun e => h (List.idxOf_lt_length_iff.1 e), cond_false, List.mem_cons]

/-- Adding a list makes no repetition. -/
theorem nodup_insertNew {l : List ℕ} {acc : List (List ℕ)} (h : acc.Nodup) :
    (insertNew l acc).Nodup := by
  unfold insertNew
  by_cases hl : l ∈ acc
  · rwa [decide_eq_true (List.idxOf_lt_length_iff.2 hl), cond_true]
  · rw [decide_eq_false fun e => hl (List.idxOf_lt_length_iff.1 e), cond_false]
    exact List.nodup_cons.2 ⟨hl, h⟩

/-- The tetrahedra listed are the sorted entries. -/
theorem mem_tetraList {c : ℕ × List (List ℕ)} {l : List ℕ} :
    l ∈ tetraList c ↔ ∃ k ∈ c.2, sortLabels c.1 k = l := by
  have h : ∀ L : List (List ℕ), l ∈ L.foldr insertNew [] ↔ l ∈ L := fun L => by
    induction L with
    | nil => rfl
    | cons k L ih => simp [mem_insertNew, ih]
  simp [tetraList, h]

/-- No tetrahedron is listed twice. -/
theorem nodup_tetraList (c : ℕ × List (List ℕ)) : (tetraList c).Nodup := by
  unfold tetraList
  induction c.2.map (sortLabels c.1) with
  | nil => simp
  | cons k L ih => exact nodup_insertNew ih

/-! ### The list is that of the gluing -/

variable {c : ℕ × List (List ℕ)} {N : ℕ} {V : Fin (tetraList c).length → Fin 4 → Fin N}

/-- `V` gives the labels of the corners. -/
def IsCornerMap (c : ℕ × List (List ℕ)) (V : Fin (tetraList c).length → Fin 4 → Fin N) : Prop :=
  ∀ i : Fin (tetraList c).length, ((tetraList c).getD i []).length = 4 ∧
    ∀ b : Fin 4, cornerLabel (tetraList c) i b = V i b

/-- The position of the label of a corner is the corner. -/
theorem IsCornerMap.idxOf_eq (hV : IsCornerMap c V) (hVi : ∀ i, Function.Injective (V i))
    (i : Fin (tetraList c).length) (b : Fin 4) :
    ((tetraList c).getD i []).idxOf (V i b : ℕ) = b := by
  obtain ⟨hlen, hval⟩ := hV i
  have hb : (b : ℕ) < ((tetraList c).getD i []).length := by omega
  set L := (tetraList c).getD i [] with hL
  have hget : ∀ d : Fin 4, L[(d : ℕ)]'(by omega) = (V i d : ℕ) := fun d => by
    rw [← hval d, cornerLabel, ← hL, List.getD_eq_getElem]
  have hnd : L.Nodup := List.nodup_iff_injective_getElem.2 fun p q e => by
    have h := (hget ⟨p.1, by omega⟩).symm.trans (e.trans (hget ⟨q.1, by omega⟩))
    have e' := hVi i (Fin.ext h)
    exact Fin.ext (Fin.mk.inj_iff.1 e')
  rw [← hget b]
  exact hnd.idxOf_getElem _ hb

/-- The test for a shared face finds the other tetrahedra at the face. -/
theorem IsCornerMap.sharesFace_iff (hV : IsCornerMap c V) (hVi : ∀ i, Function.Injective (V i))
    (i j : Fin (tetraList c).length) (a : Fin 4) :
    sharesFace (tetraList c) i a j = true ↔
      j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j := by
  simp only [sharesFace, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    allBelow_iff_forall_fin, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Fin.val_inj,
    List.idxOf_lt_length_iff, (hV i).2, ne_eq]
  refine and_congr Iff.rfl ⟨fun h v hv => ?_, fun h b => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (mem_triangleSet V).1 hv
    obtain ⟨d, hd, hde⟩ := List.mem_iff_getElem.1 ((h b).resolve_left hb)
    refine (mem_tetraSet V).2 ⟨⟨d, by rw [← (hV j).1]; exact hd⟩, Fin.ext ?_⟩
    rw [← (hV j).2, cornerLabel, List.getD_eq_getElem _ _ hd, hde]
  · rcases eq_or_ne b a with rfl | hb
    · exact Or.inl rfl
    · obtain ⟨d, hd⟩ := (mem_tetraSet V).1 (h ((mem_triangleSet V).2 ⟨b, hb, rfl⟩))
      refine Or.inr ?_
      rw [← hd, ← List.idxOf_lt_length_iff, hV.idxOf_eq hVi j d, (hV j).1]
      exact d.isLt

/-- The first index with a property that holds at `k` alone is `k`. -/
theorem findIdx_range_eq {n k : ℕ} {p : ℕ → Bool} (hk : k < n) (h : p k = true)
    (hu : ∀ j < n, p j = true → j = k) : (List.range n).findIdx p = k := by
  rw [List.findIdx_eq (by simpa using hk)]
  refine ⟨by simpa using h, fun j hj => ?_⟩
  simp only [List.getElem_range, Bool.eq_false_iff]
  exact fun e => absurd (hu j (by omega) e) (by omega)

/-- When every triangle is in exactly one other tetrahedron, the list of the gluing of the listed
tetrahedra is the computed one. -/
theorem IsPairingOf.numberList_eq_listedGluing {g : TetrahedralGluing (Fin (tetraList c).length)}
    (hg : IsPairingOf V g) (hV : IsCornerMap c V) (hVi : ∀ i, Function.Injective (V i))
    (htwo : ∀ i a, ∃! j, j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j) :
    g.numberList = listedGluing c := by
  refine list_eq_of_entries (length_numberList g) ?_ g.headI_numberList rfl fun t ht a ha k hk => ?_
  · simp [listedGluing, faceNumbers, List.length_flatMap]
    omega
  lift t to Fin (tetraList c).length using ht
  lift a to Fin 4 using ha
  have hother : otherTetra (tetraList c) t a = (g.partner (t, a)).1 := by
    refine findIdx_range_eq (g.partner (t, a)).1.isLt ((hV.sharesFace_iff hVi t _ a).2
      ⟨(hg t a).1, hg.triangleSet_subset_partner t a⟩) fun j hj h => ?_
    exact congrArg Fin.val ((htwo t a).unique (y₁ := ⟨j, hj⟩)
      ((hV.sharesFace_iff hVi t ⟨j, hj⟩ a).1 h) ⟨(hg t a).1, hg.triangleSet_subset_partner t a⟩)
  have hopp : oppositeCorner (tetraList c) t a = g.vertexMap (t, a) a := by
    unfold oppositeCorner
    rw [hother]
    refine findIdx_range_eq (g.vertexMap (t, a) a).isLt ?_ fun d hd h => ?_
    · simp only [allBelow_iff_forall_fin, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne, Fin.val_inj, (hV _).2]
      intro b
      rcases eq_or_ne b a with rfl | hb
      · exact Or.inl rfl
      · refine Or.inr fun e => hb ((g.vertexMap (t, a)).injective (hVi (g.partner (t, a)).1 ?_))
        rw [(hg t a).2 b hb]
        exact Fin.ext e
    · simp only [allBelow_iff_forall_fin, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne, Fin.val_inj, (hV t).2] at h
      obtain ⟨b, hb⟩ := (g.vertexMap (t, a)).surjective ⟨d, hd⟩
      rcases eq_or_ne b a with rfl | hne
      · rw [hb]
      · refine absurd ?_ ((h b).resolve_left hne)
        rw [← (hg t a).2 b hne, hb, ← (hV (g.partner (t, a)).1).2]
  have himg : ∀ b : Fin 4, imageCorner (tetraList c) t a b = g.vertexMap (t, a) b := by
    intro b
    rcases eq_or_ne b a with rfl | hb
    · simp [imageCorner, hopp]
    · rw [imageCorner, beq_eq_false_iff_ne.2 (fun e => hb (Fin.ext e)), cond_false, hother,
        (hV t).2 b, ← (hg t a).2 b hb, hV.idxOf_eq hVi]
  have hlist : (listedGluing c).getD (1 + (7 * (4 * (t : ℕ) + a) + k)) 0 =
      (faceNumbers (tetraList c) t a).getD k 0 := by
    rw [listedGluing, add_comm 1, List.getD_cons_succ,
      show 7 * (4 * (t : ℕ) + a) + k = 28 * t + (7 * a + k) by ring,
      getD_flatMap_block _ 28 (fun i => by simp [faceNumbers, List.length_flatMap])
        _ t (by simp) _ (by omega),
      getD_flatMap_block _ 7 (fun a => by simp [faceNumbers]) _ a (by simp) _ hk]
    simp
  rw [g.getD_numberList t a k hk, hlist]
  have hs := congrArg Fin.val (g.vertexMap_self (t, a))
  simp only at hs
  simp only [PartialGluing.faceEntry, TetrahedralGluing.toPartialGluing, faceNumbers, hother, hopp,
    ← himg]
  interval_cases k <;> first | rfl | simp [himg, hs, List.ofFn_succ]

end NormalSurfaces
