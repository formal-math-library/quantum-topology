import Canon.Lemmas.WFoam.Eval.Wiring
import Canon.Lemmas.WFoam.Renumber

/-!
# The evaluation of foam diagrams

Given a series on two strands for each crossing and each vertex and on one strand for each cap,
a foam diagram is sent to the product of these series, inserted at the crossings and next to
the vertices and caps. At a vertex slot `0` is on the outer and slot `1` on the inner edge, the
stem carrying nothing; a crossing has slot `0` on the strand that passes over.

## Main definitions

* `WFoamB.ArrowSpace.BoxValues`, `WFoamB.Diagram.slotAt`, `WFoamB.ArrowSpace.value`.

## Main results

* `WFoamB.ArrowSpace.value_juxt`, `WFoamB.ArrowSpace.value_rewire`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- The slots at a site: those of the crossings at their passages, those of a vertex at its
outer and inner leg, that of a cap at the cap. -/
def slotAt (d : Diagram σ) : Site →
    List (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))
  | Sum.inl (Mark.over c) =>
    if h : c < d.chords.length then [Sum.inl (Sum.inl ⟨c, h⟩, 0)] else []
  | Sum.inl (Mark.under c) =>
    if h : c < d.chords.length then [Sum.inl (Sum.inl ⟨c, h⟩, 1)] else []
  | Sum.inl Mark.wen => []
  | Sum.inr (End.tangle _) => []
  | Sum.inr (End.leg v l) =>
    if h : v < d.vertices.length then
      if l = 2 then [Sum.inl (Sum.inr ⟨v, h⟩, 0)]
      else if l = 1 then [Sum.inl (Sum.inr ⟨v, h⟩, 1)] else []
    else []
  | Sum.inr (End.cap k) => if h : k < d.caps then [Sum.inr ⟨k, h⟩] else []

/-- The site at which a slot stands. -/
def siteOf (d : Diagram σ) :
    BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) → Site
  | Sum.inl (Sum.inl c, j) => Sum.inl (if j = 0 then Mark.over c.1 else Mark.under c.1)
  | Sum.inl (Sum.inr v, j) => Sum.inr (End.leg v.1 (if j = 0 then 2 else 1))
  | Sum.inr k => Sum.inr (End.cap k.1)

/-- Every site has at most one slot, and a slot stands at one site only. -/
theorem nodup_slotAt (d : Diagram σ) (a : Site) :
    (d.slotAt a).Nodup ∧ ∀ x ∈ d.slotAt a, d.siteOf x = a := by
  rcases a with m | (i | ⟨u, l⟩ | k)
  · rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · unfold slotAt; simp only; split_ifs <;> simp [siteOf]
    · unfold slotAt; simp only; split_ifs <;> simp [siteOf]
    · simp [slotAt]
  · simp [slotAt]
  · unfold slotAt; simp only
    split_ifs with h h2 h1
    · subst h2; simp [siteOf]; rfl
    · subst h1; simp [siteOf]; rfl
    · simp
    · simp
  · unfold slotAt; simp only; split_ifs
    · simp [siteOf]; rfl
    · simp

/-- The numbers in an end of the skeleton are below those of the diagram. -/
theorem lt_of_mem_skeletonEnds {d : Diagram σ} :
    (∀ {i}, End.tangle i ∈ d.skeletonEnds → i < d.ends) ∧
      (∀ {v l}, End.leg v l ∈ d.skeletonEnds → v < d.vertices.length) ∧
        ∀ {c}, End.cap c ∈ d.skeletonEnds → c < d.caps := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rcases List.mem_append.1 h with h | h <;>
    (try rcases List.mem_append.1 h with h | h) <;>
    first
      | (obtain ⟨a, ha, e⟩ := List.mem_map.1 h; cases e; exact List.mem_range.1 ha)
      | (obtain ⟨a, ha, e⟩ := List.mem_map.1 h; cases e)
      | (obtain ⟨a, ha, e⟩ := List.mem_flatMap.1 h
         simp only [List.mem_cons, List.not_mem_nil, or_false] at e
         rcases e with e | e | e <;> cases e <;> exact List.mem_range.1 ha)

/-- The sites of a valid diagram: the passages of its chords and the ends of its skeleton. -/
theorem Valid.sites_perm {d : Diagram σ} (hd : d.Valid) :
    d.sites.Perm (d.skeletonEnds.map Sum.inr ++
      ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]).map Sum.inl) := by
  have h1 : ((d.strands.flatMap strandSites) ++ d.loops.flatten.map Sum.inl).Perm
      (d.strandEnds.map Sum.inr ++ d.marks.map Sum.inl) := by
    unfold strandEnds marks words
    rw [List.flatten_append, List.map_append, ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    induction d.strands with
    | nil => rfl
    | cons s l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_append, List.flatten_cons, strandSites,
        List.cons_append, List.nil_append, List.append_assoc]
      refine List.Perm.cons _ ?_
      refine (List.Perm.append_left _ (List.Perm.cons _ ih)).trans ?_
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  refine (h1.filter _).trans ?_
  rw [List.filter_append, List.filter_map, List.filter_map]
  refine List.Perm.append ?_ ?_
  · rw [List.filter_eq_self.2 fun e _ => by simp]
    exact hd.1.map _
  · refine (List.Perm.of_eq ?_).trans (hd.2.map _)
    exact congrArg _ (List.filter_congr fun x _ => by simp)

/-- The slots of a valid diagram label it. -/
theorem Valid.isLabelling_slotAt {d : Diagram σ} (hd : d.Valid) : d.IsLabelling d.slotAt := by
  refine ⟨hd.1, ?_⟩
  rw [Multiset.coe_eq_coe.2 (hd.sites_perm.flatMap_right _)]
  symm
  rw [← Multiset.coe_toList (Finset.univ.val), Multiset.coe_eq_coe]
  have hnd : ((d.skeletonEnds.map Sum.inr ++ ((List.range d.chords.length).flatMap
      fun c => [Mark.over c, Mark.under c]).map Sum.inl).flatMap d.slotAt).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (d.nodup_slotAt a).1, ?_⟩
    have hs : (d.skeletonEnds.map Sum.inr ++ ((List.range d.chords.length).flatMap
        fun c => [Mark.over c, Mark.under c]).map (Sum.inl : Mark → Site)).Nodup := by
      refine List.Nodup.append ((nodup_skeletonEnds d).map Sum.inr_injective)
        ((nodup_flatMap_passages List.nodup_range).map Sum.inl_injective) ?_
      intro x h1 h2
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨_, -, h⟩ := List.mem_map.1 h2
      cases h
    exact hs.imp fun hab x hx hy =>
      hab (((d.nodup_slotAt _).2 x hx).symm.trans ((d.nodup_slotAt _).2 x hy))
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).2 fun x => ⟨fun _ => ?_, ?_⟩
  · rw [List.mem_flatMap]
    rcases x with ⟨(c | v), j⟩ | k
    · fin_cases j
      · exact ⟨Sum.inl (Mark.over c.1), List.mem_append_right _ (List.mem_map_of_mem
          (List.mem_flatMap.2 ⟨c.1, List.mem_range.2 c.2, by simp⟩)), by simp [slotAt]⟩
      · exact ⟨Sum.inl (Mark.under c.1), List.mem_append_right _ (List.mem_map_of_mem
          (List.mem_flatMap.2 ⟨c.1, List.mem_range.2 c.2, by simp⟩)), by simp [slotAt]⟩
    · fin_cases j
      · exact ⟨Sum.inr (End.leg v.1 2), List.mem_append_left _ (List.mem_map_of_mem
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
            ⟨v.1, List.mem_range.2 v.2, by simp⟩)))), by simp [slotAt]⟩
      · exact ⟨Sum.inr (End.leg v.1 1), List.mem_append_left _ (List.mem_map_of_mem
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
            ⟨v.1, List.mem_range.2 v.2, by simp⟩)))), by simp [slotAt]⟩
    · exact ⟨Sum.inr (End.cap k.1), List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 k.2)))),
        by simp [slotAt]⟩
  · exact fun _ => Finset.mem_toList.2 (Finset.mem_univ x)

theorem caps_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (d : Diagram σ) : (rewire D d).caps = d.caps := by
  have hc : ∀ (n m : ℕ) (e : Diagram σ), (contractLast n m e).caps = e.caps := by
    intro n m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro e
      unfold contractLast
      rw [ih]
      unfold contract
      split_ifs
      · exact caps_fuse _ _
      · rfl
  unfold rewire
  split_ifs
  · rw [hc]
    exact Nat.zero_add _
  · rfl

/-- An end that is no tangle end keeps its direction under the action of a wiring diagram. -/
theorem isOut_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (d : Diagram σ) {ε : End} (hε : ∀ i, ε ≠ End.tangle i) :
    (rewire D d).isOut ε = d.isOut ε := by
  have hm : ∀ (f : ℕ → ℕ) (e : Diagram σ),
      ε ∈ (e.mapEnds (End.map f id id)).stops ↔ ε ∈ e.stops := by
    intro f e
    rw [stops_mapEnds, List.mem_map]
    constructor
    · rintro ⟨(i | ⟨v, l⟩ | c), h, rfl⟩
      · exact absurd rfl (hε (f i))
      · exact h
      · exact h
    · intro h
      rcases ε with i | ⟨v, l⟩ | c
      · exact absurd rfl (hε i)
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, rfl⟩
  have hf : ∀ (i : ℕ) (e : Diagram σ), ε ∈ (fuse (End.tangle i) e).stops ↔ ε ∈ e.stops := by
    intro i e
    by_cases h1 : End.tangle i ∈ e.stops
    · by_cases h2 : End.tangle i ∈ e.starts
      · have h := (count_fuse h1 h2 ε).2
        rw [if_neg (hε i), Nat.add_zero] at h
        rw [← List.count_pos_iff, h, List.count_pos_iff]
      · have h3 : e.strandFrom (End.tangle i) = none := by
          rw [← Option.not_isSome_iff_eq_none, strandFrom_isSome_iff]
          exact h2
        rw [fuse_of_strandFrom_eq_none h3]
    · have h3 : e.strandInto (End.tangle i) = none := by
        rw [← Option.not_isSome_iff_eq_none, strandInto_isSome_iff]
        exact h1
      rw [fuse_of_strandInto_eq_none h3]
  have hc : ∀ (n m : ℕ) (e : Diagram σ),
      ε ∈ (contractLast n m e).stops ↔ ε ∈ e.stops := by
    intro n m
    induction m with
    | zero => exact fun _ => Iff.rfl
    | succ m ih =>
      intro e
      unfold contractLast
      rw [ih]
      unfold contract
      split_ifs
      · exact (hm _ _).trans ((hf _ _).trans (hm _ _))
      · exact Iff.rfl
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
  unfold rewire
  split_ifs
  · rw [hc]
    unfold stops juxt ofWiring
    simp only [strands_mk, ends_mk, vertices_mk, caps_mk, List.map_append, List.map_map,
      List.mem_append, List.mem_map, Function.comp_apply, List.length_nil]
    constructor
    · rintro (⟨p, -, rfl⟩ | ⟨⟨a, w, b⟩, hs, rfl⟩)
      · exact absurd rfl (hε _)
      · refine ⟨_, hs, ?_⟩
        rcases b with i | ⟨v, l⟩ | c
        · exact absurd rfl (hε _)
        · rfl
        · rfl
    · rintro ⟨⟨a, w, b⟩, hs, rfl⟩
      refine Or.inr ⟨_, hs, ?_⟩
      rcases b with i | ⟨v, l⟩ | c
      · exact absurd rfl (hε i)
      · rfl
      · rfl
  · exact Iff.rfl

end Diagram

namespace ArrowSpace

open ArrowAlgebra

/-- The series of the boxes: of a crossing of sign `s`; of the vertex number `v` of type `t`
whose inner and outer edge leave along a wire pointing away from it exactly when `b` and `c`
hold; of a cap whose edge runs towards it exactly when `u` holds. -/
structure BoxValues (K : Type*) [Field K] where
  /-- The series of a crossing. -/
  crossing : Bool → Series K 2
  /-- The series of a vertex. -/
  vertex : ℕ → Bool → Bool → Bool → Series K 2
  /-- The series of a cap. -/
  cap : Bool → Series K 1

variable {K : Type*} [Field K]

/-- The series for the vertices numbered from `n` on. -/
def BoxValues.shift (X : BoxValues K) (n : ℕ) : BoxValues K :=
  { X with vertex := fun v => X.vertex (v + n) }

/-- The series of the crossings and vertices of a diagram. -/
noncomputable def BoxValues.two (X : BoxValues K) (d : Diagram Bool) :
    Fin d.chords.length ⊕ Fin d.vertices.length → Series K 2
  | Sum.inl c => X.crossing d.chords[c.1]
  | Sum.inr v => X.vertex v.1 d.vertices[v.1] (!d.isOut (End.leg v.1 1)) (!d.isOut (End.leg v.1 2))

/-- The series of the caps of a diagram. -/
noncomputable def BoxValues.one (X : BoxValues K) (d : Diagram Bool) : Fin d.caps → Series K 1 :=
  fun k => X.cap (d.isOut (End.cap k.1))

variable (K) (o : Bool)

/-- The value of a foam diagram: the product of the series of its boxes, inserted at their
sites. -/
noncomputable def value (X : BoxValues K) (d : Diagram Bool) : ℕ → Raw K o :=
  boxEval K o (X.two d) (X.one d) d.slotAt d

/-- A diagram with the same boxes, numbered differently, and the same sites has the same value. -/
theorem value_eq_boxEval (X : BoxValues K) {d : Diagram Bool} {κ₂ κ₁ : Type} [Fintype κ₂]
    [Fintype κ₁] {e : Diagram Bool}
    (r₂ : κ₂ ≃ Fin d.chords.length ⊕ Fin d.vertices.length) (r₁ : κ₁ ≃ Fin d.caps)
    {ψ : Site → List (BoxSlot κ₂ κ₁)} (h : e.IsLabelling ψ) {Y₂ : κ₂ → Series K 2}
    {Y₁ : κ₁ → Series K 1} (h₂ : ∀ i, X.two d (r₂ i) = Y₂ i) (h₁ : ∀ i, X.one d (r₁ i) = Y₁ i)
    (hψ : ∀ {n : ℕ} (f : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) →
      Fin n), (e.frameWith fun x =>
        ((ψ x).map (Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁)).map f) =
          d.frameWith fun x => (d.slotAt x).map f) :
    value K o X d = boxEval K o Y₂ Y₁ ψ e := by
  have e₂ : Y₂ = X.two d ∘ r₂ := funext fun i => (h₂ i).symm
  have e₁ : Y₁ = X.one d ∘ r₁ := funext fun i => (h₁ i).symm
  rw [e₂, e₁, ← boxEval_reindex K o (X.two d) (X.one d) r₂ r₁ h]
  exact (boxEval_congr K o _ _ fun f => hψ f).symm

/-- The action of a wiring diagram commutes with the value. -/
theorem value_rewire (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid)
    {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) :
    value K o X (Diagram.rewire D d) = fun m => rewire K o D (value K o X d m) := by
  have hc : (Diagram.rewire D d).chords = d.chords := chords_rewire D d
  have hv : (Diagram.rewire D d).vertices = d.vertices := vertices_rewire D d
  have hk : (Diagram.rewire D d).caps = d.caps := caps_rewire D d
  change _ = fun m => rewire K o D (boxEval K o (X.two d) (X.one d) d.slotAt d m)
  rw [← boxEval_rewire K o _ _ (fun i => rfl) hd.isLabelling_slotAt D]
  refine value_eq_boxEval K o X
    (Equiv.sumCongr (finCongr (congrArg List.length hc).symm)
      (finCongr (congrArg List.length hv).symm)) (finCongr hk.symm) ?_ ?_ ?_ ?_
  · refine ⟨(hd.rewire D).1, ?_⟩
    have h := (hd.rewire D).isLabelling_slotAt.map
      (Equiv.sumCongr ((Equiv.sumCongr (finCongr (congrArg List.length hc))
        (finCongr (congrArg List.length hv))).prodCongr (Equiv.refl _)) (finCongr hk))
    refine (congrArg Multiset.ofList (List.flatMap_congr fun x _ => ?_)).trans h.2
    rcases x with ((c | c) | ⟨⟩) | (i | ⟨u, m⟩ | k) <;> unfold slotAt <;> simp only [hc, hv, hk] <;>
      (try split_ifs) <;> simp
  · rintro (c | v)
    · simp [BoxValues.two, hc]
    · simp [BoxValues.two, hv, isOut_rewire D d (ε := End.leg v.1 1) (fun i h => by cases h),
        isOut_rewire D d (ε := End.leg v.1 2) (fun i h => by cases h)]
  · intro k
    simp [BoxValues.one, isOut_rewire D d (ε := End.cap k.1) (fun i h => by cases h)]
  · intro n f
    congr 1
    funext x
    rcases x with ((c | c) | ⟨⟩) | (i | ⟨u, m⟩ | k) <;> unfold slotAt <;> simp only [hc, hv, hk] <;>
      (try split_ifs) <;> simp

/-- The disjoint union of two diagrams has the disjoint union of the values. -/
theorem value_juxt (X : BoxValues K) {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) :
    value K o X (Diagram.juxt a b) =
      juxtSeries K o (value K o X a) (value K o (X.shift a.vertices.length) b) := by
  have hv := (valid_juxt_iff_right ha b).2 hb
  let r₂ : (Fin a.chords.length ⊕ Fin a.vertices.length) ⊕
      (Fin b.chords.length ⊕ Fin b.vertices.length) ≃
      Fin (Diagram.juxt a b).chords.length ⊕ Fin (Diagram.juxt a b).vertices.length :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr
      (finSumFinEquiv.trans (finCongr (List.length_append (as := a.chords) (bs := b.chords)).symm))
      (finSumFinEquiv.trans (finCongr
        (List.length_append (as := a.vertices) (bs := b.vertices)).symm)))
  let r₁ : Fin a.caps ⊕ Fin b.caps ≃ Fin (Diagram.juxt a b).caps := finSumFinEquiv
  let r := Equiv.sumCongr (r₂.prodCongr (Equiv.refl (Fin 2))) r₁
  have key : (Diagram.juxt a b).IsLabelling fun x => ((Diagram.juxt a b).slotAt x).map r.symm :=
    hv.isLabelling_slotAt.map r.symm
  -- directions of the ends of the two parts
  let em := End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)
  have hem : Function.Injective em := by
    intro x y h
    have hinv : ∀ e, End.map (fun n => n - a.ends) (fun n => n - a.vertices.length)
        (fun n => n - a.caps) (em e) = e := by
      rintro (i | ⟨v, l⟩ | c) <;> simp [em, End.map, End.tangle, End.leg, End.cap] <;> rfl
    rw [← hinv x, h, hinv y]
  have hlta : ∀ ε ∈ a.skeletonEnds, ∀ e : End, em e ≠ ε := by
    intro ε hε e he
    subst he
    rcases e with i | ⟨v, l⟩ | c
    · exact absurd (lt_of_mem_skeletonEnds.1 hε) (by dsimp only; omega)
    · exact absurd (lt_of_mem_skeletonEnds.2.1 hε) (by dsimp only; omega)
    · exact absurd (lt_of_mem_skeletonEnds.2.2 hε) (by dsimp only; omega)
  have hstops : ∀ ε, ε ∈ (Diagram.juxt a b).stops ↔ ε ∈ a.stops ∨ ∃ e ∈ b.stops, em e = ε := by
    intro ε
    simp only [stops, Diagram.juxt, em, strands_mk, List.map_append, List.map_map,
      List.mem_append, List.mem_map, Function.comp_apply]
    exact or_congr Iff.rfl ⟨fun ⟨s, hs, h⟩ => ⟨_, ⟨s, hs, rfl⟩, h⟩,
      fun ⟨_, ⟨s, hs, e⟩, h⟩ => ⟨s, hs, e ▸ h⟩⟩
  have hoa : ∀ ε ∈ a.skeletonEnds, (Diagram.juxt a b).isOut ε = a.isOut ε := by
    intro ε hε
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, hstops]
    exact or_iff_left fun ⟨e, _, he⟩ => hlta ε hε e he
  have hob : ∀ ε, (Diagram.juxt a b).isOut (em ε) = b.isOut ε := by
    intro ε
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, hstops]
    constructor
    · rintro (h | ⟨e, h, he⟩)
      · obtain ⟨s, hs, hse⟩ := List.mem_map.1 h
        exact absurd rfl (hlta _ (ha.1.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, by simp [hse]⟩)) ε)
      · exact hem he ▸ h
    · exact fun h => Or.inr ⟨ε, h, rfl⟩
  have hsa : ∀ s ∈ a.strands, ∀ x ∈ strandSites s, x ∈ a.skeletonEnds.map Sum.inr ∨
      ∃ m ∈ a.marks, x = Sum.inl m := by
    intro s hs x hx
    simp only [strandSites, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | ⟨m, hm, rfl⟩ | rfl
    · exact Or.inl (List.mem_map_of_mem (ha.1.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, by simp⟩)))
    · exact Or.inr ⟨m, mem_marks_of_mem_words (List.mem_append_left _
        (List.mem_map.2 ⟨s, hs, rfl⟩)) hm, rfl⟩
    · exact Or.inl (List.mem_map_of_mem (ha.1.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, by simp⟩)))
  have hn : (Diagram.juxt a b).chords.length = a.chords.length + b.chords.length :=
    List.length_append
  have hV : (Diagram.juxt a b).vertices.length = a.vertices.length + b.vertices.length :=
    List.length_append
  have hC : (Diagram.juxt a b).caps = a.caps + b.caps := rfl
  have hr : ∀ {X Y}, r Y = X → [X].map r.symm = [Y] := fun h => by subst h; simp
  have hla : ∀ x : Site, (x ∈ a.skeletonEnds.map Sum.inr ∨ ∃ m ∈ a.marks, x = Sum.inl m) →
      ((Diagram.juxt a b).slotAt x).map r.symm =
        (a.slotAt x).map (Sum.map (Prod.map Sum.inl id) Sum.inl) := by
    rintro x (hx | ⟨m, hm, rfl⟩)
    · obtain ⟨ε, hε, rfl⟩ := List.mem_map.1 hx
      rcases ε with i | ⟨v, l⟩ | c
      · rfl
      · have hv' : v < a.vertices.length := lt_of_mem_skeletonEnds.2.1 hε
        unfold Diagram.slotAt
        simp only
        rw [dif_pos hv', dif_pos (by omega)]
        split_ifs <;> first | rfl | exact hr (by simp [r, r₂, Fin.ext_iff]; rfl)
      · have hc' : c < a.caps := lt_of_mem_skeletonEnds.2.2 hε
        unfold Diagram.slotAt
        simp only
        rw [dif_pos hc', dif_pos (by omega)]
        exact hr (by simp [r, r₁]; rfl)
    · rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · have hc' := ha.chord_lt hm (c := c) rfl
        unfold Diagram.slotAt
        simp only
        rw [dif_pos hc', dif_pos (by omega)]
        exact hr (by simp [r, r₂, Fin.ext_iff]; rfl)
      · have hc' := ha.chord_lt hm (c := c) rfl
        unfold Diagram.slotAt
        simp only
        rw [dif_pos hc', dif_pos (by omega)]
        exact hr (by simp [r, r₂, Fin.ext_iff]; rfl)
      · rfl
  have hlb : ∀ x : Site,
      ((Diagram.juxt a b).slotAt (Sum.map (Mark.map (· + a.chords.length)) em x)).map r.symm =
        (b.slotAt x).map (Sum.map (Prod.map Sum.inr id) Sum.inr) := by
    rintro (m | ε)
    · rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · change List.map r.symm ((Diagram.juxt a b).slotAt
          (Sum.inl (Mark.over (c + a.chords.length)))) = _
        unfold Diagram.slotAt
        simp only
        by_cases hc' : c < b.chords.length
        · rw [dif_pos hc', dif_pos (by omega)]
          exact hr (by simp [r, r₂, Fin.ext_iff, Nat.add_comm]; rfl)
        · rw [dif_neg hc', dif_neg (by omega)]
          rfl
      · change List.map r.symm ((Diagram.juxt a b).slotAt
          (Sum.inl (Mark.under (c + a.chords.length)))) = _
        unfold Diagram.slotAt
        simp only
        by_cases hc' : c < b.chords.length
        · rw [dif_pos hc', dif_pos (by omega)]
          exact hr (by simp [r, r₂, Fin.ext_iff, Nat.add_comm]; rfl)
        · rw [dif_neg hc', dif_neg (by omega)]
          rfl
      · rfl
    · rcases ε with i | ⟨v, l⟩ | c
      · rfl
      · change List.map r.symm ((Diagram.juxt a b).slotAt
          (Sum.inr (End.leg (v + a.vertices.length) l))) = _
        unfold Diagram.slotAt
        simp only
        by_cases hv' : v < b.vertices.length
        · rw [dif_pos hv', dif_pos (by omega)]
          split_ifs <;> first | rfl | exact hr (by simp [r, r₂, Fin.ext_iff, Nat.add_comm]; rfl)
        · rw [dif_neg hv', dif_neg (by omega)]
          rfl
      · change List.map r.symm ((Diagram.juxt a b).slotAt
          (Sum.inr (End.cap (c + a.caps)))) = _
        unfold Diagram.slotAt
        simp only
        by_cases hc' : c < b.caps
        · rw [dif_pos hc', dif_pos (by omega)]
          exact hr (congrArg Sum.inr (Fin.ext (Nat.add_comm _ _)))
        · rw [dif_neg hc', dif_neg (by omega)]
          rfl
  rw [value_eq_boxEval K o X r₂ r₁ key
    (Y₂ := Sum.elim (X.two a) ((X.shift a.vertices.length).two b))
    (Y₁ := Sum.elim (X.one a) ((X.shift a.vertices.length).one b))]
  · refine boxEval_juxt K o _ _ _ _ ha.isLabelling_slotAt hb.isLabelling_slotAt key ?_ ?_ ?_ ?_
    · exact fun s hs x hx => hla x (hsa s hs x hx)
    · exact fun w hw x hx => hla _ (Or.inr ⟨x, mem_marks_of_mem_words
        (List.mem_append_right _ hw) hx, rfl⟩)
    · exact fun s _ x _ => hlb x
    · exact fun w _ x _ => hlb (Sum.inl x)
  · rintro ((c | v) | (c | v))
    · exact congrArg X.crossing (List.getElem_append_left c.2)
    · have h : ∀ l, (Diagram.juxt a b).isOut (End.leg v.1 l) = a.isOut (End.leg v.1 l) := fun l =>
        hoa _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
          ⟨v.1, List.mem_range.2 v.2, by fin_cases l <;> simp⟩)))
      change X.vertex v.1 ((a.vertices ++ b.vertices)[v.1]'(by simp; omega))
        (!(Diagram.juxt a b).isOut (End.leg v.1 1)) (!(Diagram.juxt a b).isOut (End.leg v.1 2)) = _
      simp [BoxValues.two, h, List.getElem_append_left]
    · exact congrArg X.crossing (List.getElem_append_right (Nat.le_add_right _ c.1) |>.trans
        (by simp))
    · have h : ∀ l, (Diagram.juxt a b).isOut (End.leg (a.vertices.length + v.1) l) =
          b.isOut (End.leg v.1 l) := fun l => by
        rw [← hob, Nat.add_comm]
        rfl
      change X.vertex (a.vertices.length + v.1)
        ((a.vertices ++ b.vertices)[a.vertices.length + v.1]'(by simp))
        (!(Diagram.juxt a b).isOut (End.leg (a.vertices.length + v.1) 1))
        (!(Diagram.juxt a b).isOut (End.leg (a.vertices.length + v.1) 2)) = _
      rw [h 1, h 2]
      simp [BoxValues.two, BoxValues.shift, List.getElem_append_right, Nat.add_comm]
  · rintro (k | k)
    · exact congrArg X.cap (hoa _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_range.2 k.2))))
    · refine congrArg X.cap ?_
      change (Diagram.juxt a b).isOut (End.cap (a.caps + k.1)) = b.isOut (End.cap k.1)
      rw [← hob, Nat.add_comm]
      rfl
  · intro n f
    congr 1
    funext x
    simp [r, List.map_map, Function.comp_def]

end ArrowSpace

end WFoamB
