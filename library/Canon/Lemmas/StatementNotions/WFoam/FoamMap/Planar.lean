import Canon.WFoam.SignedKTG
import Canon.Lemmas.Complexity.OrbitTable
import Canon.Lemmas.WFoam.Diagram
import Canon.Lemmas.StatementNotions.WFoam.FoamMap.SphereRelation
import Mathlib.Data.List.Iterate

/-!
# The places of a planar diagram as a map of genus zero

The count `WFoamB.SKTG.Planar` of a diagram says that its places, with the turn around every
point and the step across every piece of an edge, form a map of genus zero. So values in a group
on the places that invert along the pieces and multiply to one around every crossing and every
vertex multiply to one at the tangle ends.

## Main results

* `WFoamB.SKTG.IsDiagram.prod_ends_eq_one`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Equiv CombinatorialMapB

/-! ### Tables of permutations of the members of a list -/

section Table

variable {α : Type*} {l : List α}

/-- A map of the members of a list to themselves, one to one, is a permutation of them. -/
theorem exists_perm_of_forall_mem {h : α → α} (hm : ∀ a ∈ l, h a ∈ l)
    (hi : ∀ a ∈ l, ∀ b ∈ l, h a = h b → a = b) :
    ∃ σ : Perm {a // a ∈ l}, ∀ a, (σ a).1 = h a.1 := by
  classical
  exact ⟨Equiv.ofBijective (fun a => ⟨h a.1, hm a.1 a.2⟩)
    (Finite.injective_iff_bijective.1 fun a b e =>
      Subtype.ext (hi a.1 a.2 b.1 b.2 (congrArg Subtype.val e))), fun _ => rfl⟩

/-- The table of a map of the members of a list is the table of its permutation. -/
theorem map_idxOf_eq_permTable [BEq α] [LawfulBEq α] (hl : l.Nodup)
    (e : {a // a ∈ l} ≃ Fin l.length) (he : ∀ k, (e.symm k).1 = l[k]) {h : α → α}
    (σ : Perm {a // a ∈ l}) (hσ : ∀ a, (σ a).1 = h a.1) :
    (l.map fun a => l.idxOf (h a)) = Complexity.permTable e σ := by
  refine List.ext_getElem (by simp [Complexity.permTable]) fun k hk _ => ?_
  rw [List.length_map] at hk
  have h1 : l[(e (σ (e.symm ⟨k, hk⟩)) : ℕ)] = h l[k] := by
    have h2 := he (e (σ (e.symm ⟨k, hk⟩)))
    rw [Equiv.symm_apply_apply, hσ, he] at h2
    exact h2.symm
  simp only [List.getElem_map, Complexity.permTable, List.getElem_ofFn]
  rw [← h1, hl.idxOf_getElem]

end Table

/-- One step of the spreading of labels is the orbit step of the two tables. -/
theorem spread_eq_orbitStep {f g lab : List ℕ} (hf : f.length = lab.length)
    (hg : g.length = lab.length) (hfv : ∀ x ∈ f, x < lab.length) (hgv : ∀ x ∈ g, x < lab.length) :
    spread f g lab = Complexity.orbitStep [f, g] lab := by
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have h1 : f.getD i i = f.getD i 0 := by
    rw [List.getD_eq_getElem _ _ (hf ▸ hi), List.getD_eq_getElem _ _ (hf ▸ hi)]
  have h2 : g.getD i i = g.getD i 0 := by
    rw [List.getD_eq_getElem _ _ (hg ▸ hi), List.getD_eq_getElem _ _ (hg ▸ hi)]
  have h3 : f.getD i 0 < lab.length := by
    rw [List.getD_eq_getElem _ _ (hf ▸ hi)]
    exact hfv _ (List.getElem_mem _)
  have h4 : g.getD i 0 < lab.length := by
    rw [List.getD_eq_getElem _ _ (hg ▸ hi)]
    exact hgv _ (List.getElem_mem _)
  simp only [List.foldl_cons, List.foldl_nil, h1, h2, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ h3, List.getD_eq_getElem _ _ h4, min_assoc]

section Count

variable {α : Type*} [Fintype α] {n : ℕ}

omit [Fintype α] in
theorem length_permTable (e : α ≃ Fin n) (σ : Perm α) : (Complexity.permTable e σ).length = n :=
  List.length_ofFn

omit [Fintype α] in
theorem lt_of_mem_permTable (e : α ≃ Fin n) (σ : Perm α) {x : ℕ}
    (hx : x ∈ Complexity.permTable e σ) : x < n := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  exact Fin.isLt _

/-- The spreading of labels counts the orbits of two permutations. -/
theorem orbitCount_eq_natCard (e : α ≃ Fin n) (σ τ : Perm α) :
    orbitCount (Complexity.permTable e σ) (Complexity.permTable e τ) =
      Nat.card (Quotient (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid τ)) := by
  classical
  rw [← Complexity.cycleCount_eq_natCard_quotient e [σ, τ]
    (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid τ) fun a b => ?_]
  · unfold orbitCount Complexity.cycleCount Complexity.orbitLabels
    rw [length_permTable]
    have hlen : ∀ k, ((Complexity.orbitStep
        [Complexity.permTable e σ, Complexity.permTable e τ])^[k] (List.range n)).length = n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', Complexity.length_orbitStep, ih]
    have hit : ∀ k, (spread (Complexity.permTable e σ) (Complexity.permTable e τ))^[k]
        (List.range n) = (Complexity.orbitStep
          [Complexity.permTable e σ, Complexity.permTable e τ])^[k] (List.range n) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        refine spread_eq_orbitStep ?_ ?_ ?_ ?_
        all_goals rw [hlen k]
        exacts [length_permTable e σ, length_permTable e τ, fun x => lt_of_mem_permTable e σ,
          fun x => lt_of_mem_permTable e τ]
    rw [hit, List.map_cons, List.map_singleton]
    refine congrArg List.length (List.filter_congr fun i hi => ?_)
    rw [List.mem_range] at hi
    rw [List.getD_eq_getElem _ _ (by rwa [hlen]), List.getD_eq_getElem _ _ (by rwa [hlen])]
    simp [beq_eq_decide]
  · rw [Setoid.sup_eq_eqvGen]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← Complexity.eqvGen_perm_iff]
      induction h with
      | rel x y hxy =>
        rcases hxy with hxy | hxy
        all_goals
          refine (Complexity.eqvGen_perm_iff [σ, τ] x y).2 ?_
          have h1 := (Complexity.reflTransGen_singleton_iff _ x y).2 hxy
          clear hxy
          induction h1 with
          | refl => exact .refl
          | tail _ hw ih =>
            obtain ⟨w, hw, he⟩ := hw
            exact ih.tail ⟨w, by simp_all, he⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    · induction h with
      | refl => exact .refl _
      | tail _ hst ih =>
        obtain ⟨w, hw, rfl⟩ := hst
        refine .trans _ _ _ ih (.rel _ _ ?_)
        rcases List.mem_pair.1 hw with rfl | rfl
        exacts [Or.inl ⟨1, by simp⟩, Or.inr ⟨1, by simp⟩]

/-- The count of the first points of the cycles counts the cycles of a permutation. -/
theorem cycleCount_eq_natCard (e : α ≃ Fin n) (σ : Perm α) :
    cycleCount (Complexity.permTable e σ) = Nat.card (Quotient (Perm.SameCycle.setoid σ)) := by
  classical
  set f := Complexity.permTable e σ with hf
  have hlen : f.length = n := length_permTable e σ
  have hit : ∀ a : α, List.iterate (fun k => f.getD k k) (e a) n =
      (List.range n).map fun k => (e ((σ ^ k) a) : ℕ) := by
    intro a
    have hstep : ∀ b : α, f.getD (e b) (e b) = (e (σ b) : ℕ) := fun b => by
      rw [List.getD_eq_getElem _ _ (hlen.symm ▸ (e b).2)]
      simp [hf, Complexity.permTable]
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    simp only [List.getElem_iterate, List.getElem_map, List.getElem_range]
    rename_i h2
    clear hk h2
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hstep, pow_succ', Perm.mul_apply]
  have hmem : ∀ a b : α, (e b : ℕ) ∈ List.iterate (fun k => f.getD k k) (e a) n ↔
      σ.SameCycle a b := by
    intro a b
    rw [hit, List.mem_map]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨k, -, hk⟩
      exact ⟨k, by rw [zpow_natCast, e.injective (Fin.ext hk)]⟩
    · have hex : ∃ k : ℕ, (σ ^ k) a = b := h.exists_nat_pow_eq
      refine ⟨Nat.find hex, List.mem_range.2 ?_, by rw [Nat.find_spec hex]⟩
      have hinj : Function.Injective fun i : Fin (Nat.find hex + 1) => e ((σ ^ i.1) a) := by
        intro i j hij
        wlog hle : i.1 ≤ j.1 generalizing i j
        · exact (this hij.symm (le_of_not_ge hle)).symm
        refine Fin.ext (hle.antisymm (Nat.not_lt.1 fun hlt => ?_))
        refine Nat.find_min hex (m := i.1 + (Nat.find hex - j.1)) (by omega) ?_
        rw [show i.1 + (Nat.find hex - j.1) = (Nat.find hex - j.1) + i.1 from Nat.add_comm _ _,
          pow_add, Perm.mul_apply, e.injective hij, ← Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel (by omega), Nat.find_spec hex]
      simpa using Fintype.card_le_of_injective _ hinj
  -- one first point in every cycle
  have hmin : ∀ a, (∀ j ∈ List.range (e a : ℕ), j ∉ List.iterate (fun k => f.getD k k) (e a) n) ↔
      ∀ b, σ.SameCycle a b → (e a : ℕ) ≤ e b := fun a =>
    ⟨fun h b hab => Nat.not_lt.1 fun hlt => h _ (List.mem_range.2 hlt) ((hmem a b).2 hab),
      fun h j hj hm => by
        obtain ⟨b, rfl⟩ : ∃ b, (e b : ℕ) = j :=
          ⟨e.symm ⟨j, (List.mem_range.1 hj).trans (e a).2⟩, by simp⟩
        exact Nat.not_lt.2 (h b ((hmem a b).1 hm)) (List.mem_range.1 hj)⟩
  let S := {a : α // ∀ b, σ.SameCycle a b → (e a : ℕ) ≤ e b}
  have h1 : cycleCount f = Nat.card S := by
    unfold cycleCount
    rw [hlen, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    symm
    refine Finset.card_bij (fun a _ => (e a : ℕ)) (fun a ha => ?_)
      (fun a _ b _ h => e.injective (Fin.ext h)) fun i hi => ?_
    · simpa [(e a).2] using (hmin a).2 (Finset.mem_filter.1 ha).2
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.all_eq_true,
        decide_eq_true_eq] at hi
      refine ⟨e.symm ⟨i, hi.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmin _).1 ?_⟩, by simp⟩
      simpa using hi.2
  rw [h1]
  refine Nat.card_eq_of_bijective (fun a : S => Quotient.mk _ a.1) ⟨fun a b h => ?_, fun q => ?_⟩
  · have hab : σ.SameCycle a.1 b.1 := Quotient.exact h
    exact Subtype.ext (e.injective (Fin.ext
      ((a.2 _ hab).antisymm (b.2 _ hab.symm))))
  · induction q using Quotient.inductionOn with | h a =>
    obtain ⟨b, hb, hle⟩ := Finset.exists_min_image (Finset.univ.filter fun b => σ.SameCycle a b)
      (fun b => (e b : ℕ)) ⟨a, by simp [Perm.SameCycle.refl]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hle
    exact ⟨⟨b, fun c hc => hle c (hb.trans hc)⟩, Quotient.sound hb.symm⟩

end Count

/-! ### The pieces and the turn on the places of a diagram -/

/-- The pieces of an edge between two places join these places and the two sides of every mark
on it, each once. -/
theorem wordLinks_places_perm (a b : Port) (w : List Mark) :
    ((wordLinks a w b).flatMap fun l => [l.1, l.2]).Perm
      (a :: b :: w.flatMap fun x => [Sum.inl (x, false), Sum.inl (x, true)]) := by
  induction w generalizing a with
  | nil => exact List.Perm.refl _
  | cons x t ih =>
    exact (((ih (Sum.inl (x, true))).cons (Sum.inl (x, false))).trans
      (List.perm_middle (l₁ := [Sum.inl (x, false), Sum.inl (x, true)]))).cons a

/-- In a valid diagram without wens the pieces join all the places, each once. -/
theorem links_places_perm_ports {d : Diagram Bool} (hd : d.Valid) (hwen : Mark.wen ∉ d.marks) :
    ((links d).flatMap fun l => [l.1, l.2]).Perm (ports d) := by
  let g : Mark → List Port := fun x => [Sum.inl (x, false), Sum.inl (x, true)]
  have h₁ : ((d.strands.flatMap fun s => wordLinks (Sum.inr s.1) s.2.1 (Sum.inr s.2.2)).flatMap
      fun l => [l.1, l.2]).Perm
      (d.strandEnds.map Sum.inr ++ d.strands.flatMap fun s => s.2.1.flatMap g) := by
    rw [List.flatMap_assoc, strandEnds, List.map_flatMap]
    refine (List.Perm.flatMap_left _ fun s _ => wordLinks_places_perm _ _ _).trans ?_
    exact (List.flatMap_append_perm d.strands (fun s => [Sum.inr s.1, Sum.inr s.2.2])
      (fun s => s.2.1.flatMap g)).symm
  have h₂ : ((d.loops.flatMap fun w => match w with
      | [] => []
      | x :: t => wordLinks (Sum.inl (x, true)) t (Sum.inl (x, false))).flatMap
      fun l => [l.1, l.2]).Perm (d.loops.flatMap fun w => w.flatMap g) := by
    rw [List.flatMap_assoc]
    refine List.Perm.flatMap_left _ fun w _ => ?_
    cases w with
    | nil => exact List.Perm.refl _
    | cons x t => exact (wordLinks_places_perm _ _ t).trans (List.Perm.swap ..)
  have hmarks : d.marks.Perm
      ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]) := by
    have h := hd.2
    rwa [List.filter_eq_self.2 fun x hx => by simpa using fun e : x = Mark.wen => hwen (e ▸ hx)]
      at h
  have h₃ : (d.strands.flatMap fun s => s.2.1.flatMap g) ++ d.loops.flatMap (fun w => w.flatMap g) =
      d.marks.flatMap g := by
    simp [marks, words, ← List.flatMap_id, List.flatMap_assoc, List.flatMap_map]
  unfold links ports
  rw [List.flatMap_append]
  refine ((h₁.append h₂).trans ?_).trans List.perm_append_comm
  rw [List.append_assoc, h₃]
  refine (hd.1.map _).append ((hmarks.flatMap_right g).trans ?_)
  rw [List.flatMap_assoc]
  exact List.Perm.refl _

/-- The places of a diagram are pairwise different. -/
theorem nodup_ports {σ : Type} (d : Diagram σ) : (ports d).Nodup := by
  refine List.nodup_append.2 ⟨?_, (nodup_skeletonEnds d).map fun _ _ => Sum.inr.inj, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, List.nodup_range.imp fun {a b} hab => ?_⟩
    · have h : Mark.over c ≠ Mark.under c := fun h => by cases h
      simp [List.nodup_cons, h]
    · refine List.disjoint_left.2 fun p hp hp' => hab ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hp'
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hp' with h | h | h | h <;> cases h <;> rfl
  · intro p hp q hq h
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hp
    obtain ⟨ε, -, rfl⟩ := List.mem_map.1 hq
    simp [h] at hc

/-- The step across a piece exchanges the two places that the piece joins, which are different. -/
theorem across_of_mem_links {d : Diagram Bool} (hd : d.Valid) (hwen : Mark.wen ∉ d.marks)
    {l : Port × Port} (hl : l ∈ links d) :
    across d l.1 = l.2 ∧ across d l.2 = l.1 ∧ l.1 ≠ l.2 := by
  have hperm : ∀ L : List (Port × Port),
      (L.flatMap fun l => [l.1, l.2]).Perm (L.map Prod.fst ++ L.map Prod.snd) := by
    intro L
    induction L with
    | nil => exact List.Perm.refl _
    | cons a L ih => exact ((ih.cons a.2).trans List.perm_middle.symm).cons a.1
  obtain ⟨hf, hs, hfs⟩ := List.nodup_append.1 ((hperm _).nodup_iff.1
    ((links_places_perm_ports hd hwen).nodup_iff.2 (nodup_ports d)))
  have hsame : (links d).find? (fun m => m.1 = l.1) = some l ∧
      (links d).find? (fun m => m.2 = l.2) = some l := by
    constructor
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1
        ((List.find?_isSome (p := fun m => decide (m.1 = l.1))).2 ⟨l, hl, decide_eq_true rfl⟩)
      rw [hm, List.inj_on_of_nodup_map hf (List.mem_of_find?_eq_some hm) hl
        (of_decide_eq_true (List.find?_some hm :))]
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1
        ((List.find?_isSome (p := fun m => decide (m.2 = l.2))).2 ⟨l, hl, decide_eq_true rfl⟩)
      rw [hm, List.inj_on_of_nodup_map hs (List.mem_of_find?_eq_some hm) hl
        (of_decide_eq_true (List.find?_some hm :))]
  have hnone : (links d).find? (fun m => m.1 = l.2) = none :=
    List.find?_eq_none.2 fun m hm he => hfs _ (List.mem_map_of_mem hm) _ (List.mem_map_of_mem hl)
      (of_decide_eq_true he)
  refine ⟨?_, ?_, fun e => hfs _ (List.mem_map_of_mem hl) _ (List.mem_map_of_mem hl) e⟩
  · rw [across, hsame.1]
  · rw [across, hnone, hsame.2]
    rfl

/-- The places of a diagram without caps are those that the turn reaches from the side on which
the over strand of a crossing leaves or from the leg `0` of a vertex, and the tangle ends. -/
theorem mem_ports_iff {d : Diagram Bool} (hcap : d.caps = 0) {p : Port} :
    p ∈ ports d ↔
      (∃ c < d.chords.length, ∃ j < 4, p = (turn d)^[j] (Sum.inl (Mark.over c, true))) ∨
      (∃ v < d.vertices.length, ∃ j < 3, p = (turn d)^[j] (Sum.inr (End.leg v 0))) ∨
      ∃ i < d.ends, p = Sum.inr (End.tangle i) := by
  simp only [ports, skeletonEnds, hcap, List.range_zero, List.map_nil, List.append_nil,
    List.map_append, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, List.map_map, Function.comp_apply]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨i, hi, rfl⟩ | ⟨e, ⟨v, hv, h⟩, rfl⟩)
    · refine Or.inl ⟨c, hc, ?_⟩
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨2, by omega, by cases hs : sgn d c <;> simp [turn, hs]⟩
      · exact ⟨0, by omega, rfl⟩
      · cases hs : sgn d c
        · exact ⟨1, by omega, by simp [turn, hs]⟩
        · exact ⟨3, by omega, by simp [turn, hs]⟩
      · cases hs : sgn d c
        · exact ⟨3, by omega, by simp [turn, hs]⟩
        · exact ⟨1, by omega, by simp [turn, hs]⟩
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
    · refine Or.inr (Or.inl ⟨v, hv, ?_⟩)
      rcases h with rfl | rfl | rfl
      exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩]
  · rintro (⟨c, hc, j, hj, rfl⟩ | ⟨v, hv, j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine Or.inl ⟨c, hc, ?_⟩
      interval_cases j <;> cases hs : sgn d c <;> simp [turn, hs]
    · interval_cases j
      exacts [Or.inr (Or.inr ⟨_, ⟨v, hv, Or.inl rfl⟩, rfl⟩),
        Or.inr (Or.inr ⟨_, ⟨v, hv, Or.inr (Or.inl rfl)⟩, rfl⟩),
        Or.inr (Or.inr ⟨_, ⟨v, hv, Or.inr (Or.inr rfl)⟩, rfl⟩)]
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)

/-- The turn comes back to the side on which the over strand leaves after the four sides of the
crossing, to the leg `0` after the three legs of the vertex, and to a tangle end after the
tangle ends. -/
theorem iterate_turn_cycle (d : Diagram Bool) (c v : ℕ) :
    ((turn d)^[4] (Sum.inl (Mark.over c, true)) = Sum.inl (Mark.over c, true) ∧
      (List.iterate (turn d) (Sum.inl (Mark.over c, true)) 4).Nodup) ∧
    ((turn d)^[3] (Sum.inr (End.leg v 0)) = Sum.inr (End.leg v 0) ∧
      (List.iterate (turn d) (Sum.inr (End.leg v 0)) 3).Nodup) := by
  refine ⟨⟨?_, ?_⟩, rfl, ?_⟩
  · cases hs : sgn d c <;> simp [turn, hs]
  · have h : Mark.over c ≠ Mark.under c := fun h => by cases h
    cases hs : sgn d c <;> simp [List.iterate, turn, hs, h, h.symm]
  · exact List.Nodup.map (f := fun l : Leg => (Sum.inr (End.leg v l) : Port))
      (fun a b h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).2)
      (show ([0, 1, 2] : List Leg).Nodup by decide)

/-- When the product over a cycle of a map, read from one of its points, is one, so is the
product over every return of every point of this cycle. -/
theorem prod_iterate_eq_one {α G : Type*} [Group G] {f : α → α} {e : α → G} {q : α} {m : ℕ}
    (hm : f^[m] q = q) (hd : (List.iterate f q m).Nodup) (hm0 : 0 < m)
    (h : ((List.iterate f q m).map e).prod = 1) {j n : ℕ} (hn : f^[n] (f^[j] q) = f^[j] q) :
    ((List.range n).map fun k => e (f^[k] (f^[j] q))).prod = 1 := by
  set P : α → ℕ → G := fun a k => ((List.range k).map fun i => e (f^[i] a)).prod with hP
  have hq : P q m = 1 := by
    rw [hP, ← h, ← List.range_map_iterate, List.map_map]
    rfl
  -- the same product read from the next point
  have hshift : ∀ i, f^[m] (f^[i] q) = f^[i] q ∧ P (f^[i] q) m = 1 := by
    intro i
    induction i with
    | zero => exact ⟨hm, hq⟩
    | succ i ih =>
      set a := f^[i] q
      rw [Function.iterate_succ_apply']
      refine ⟨by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ih.1], ?_⟩
      have h1 : P a (m + 1) = e a * P (f a) m := by
        simp only [hP]
        rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
        rfl
      have h2 : P a (m + 1) = e a := by
        simp only [hP] at ih ⊢
        rw [List.range_succ, List.map_append, List.prod_append, ih.2, one_mul, List.map_singleton,
          List.prod_singleton, ih.1]
      exact mul_left_cancel (a := e a) (by rw [← h1, h2, mul_one])
  have hper : ∀ k, f^[m * k] q = q := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hm, ih]
  have hnq : f^[n] q = q := by
    have hj : j ≤ m * j := Nat.le_mul_of_pos_left j hm0
    conv_lhs => rw [← hper j, ← Function.iterate_add_apply]
    rw [show n + m * j = (m * j - j) + (n + j) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply f n j, hn, ← Function.iterate_add_apply, Nat.sub_add_cancel hj,
      hper]
  have hr : n % m = 0 := by
    have h0 : f^[n % m] q = q := by
      conv_rhs => rw [← hnq, ← Nat.mod_add_div n m, Function.iterate_add_apply, hper]
    refine hd.getElem_inj_iff (hi := by simpa using Nat.mod_lt n hm0)
      (hj := by simpa using hm0) |>.1 ?_
    simpa using h0
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
  change P (f^[j] q) (m * k) = 1
  obtain ⟨hb, hb1⟩ := hshift j
  generalize f^[j] q = b at hb hb1
  clear hn hnq hr
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [hP] at ih hb1 ⊢
    rw [Nat.mul_succ, Nat.add_comm, List.range_add, List.map_append, List.prod_append, hb1,
      one_mul, List.map_map]
    refine (congrArg List.prod (List.map_congr_left fun i _ => ?_)).trans ih
    rw [Function.comp_apply, Nat.add_comm, Function.iterate_add_apply, hb]

/-! ### The relation at the tangle ends -/

/-- **The relation at the tangle ends follows from the others.** Values in a group on the places
of a planar diagram that invert along the pieces and multiply to one around every crossing and
every vertex multiply to one around the tangle ends. -/
theorem IsDiagram.prod_ends_eq_one {d : Diagram Bool} (hd : IsDiagram d) {G : Type*} [Group G]
    (e : Port → G) (hl : ∀ l ∈ links d, e l.2 = (e l.1)⁻¹)
    (hc : ∀ c < d.chords.length, ((List.iterate (turn d)
      (Sum.inl (Mark.over c, true)) 4).map e).prod = 1)
    (hv : ∀ v < d.vertices.length, ((List.iterate (turn d)
      (Sum.inr (End.leg v 0)) 3).map e).prod = 1) :
    ((List.range d.ends).map fun i => e (Sum.inr (End.tangle i))).prod = 1 := by
  obtain ⟨hval, hcap, hwen, hends, hplanar⟩ := hd
  have hperm := links_places_perm_ports hval hwen
  have hnd := nodup_ports d
  have hlink : ∀ p ∈ ports d, ∃ l ∈ links d, p = l.1 ∨ p = l.2 := fun p hp => by
    obtain ⟨l, hl, hp⟩ := List.mem_flatMap.1 (hperm.mem_iff.2 hp)
    exact ⟨l, hl, by simpa using hp⟩
  have hinv : ∀ p ∈ ports d, across d p ∈ ports d ∧ across d (across d p) = p ∧
      across d p ≠ p ∧ e (across d p) = (e p)⁻¹ := by
    intro p hp
    obtain ⟨l, hm, rfl | rfl⟩ := hlink p hp <;>
      obtain ⟨h1, h2, h3⟩ := across_of_mem_links hval hwen hm
    · rw [h1]
      exact ⟨hperm.mem_iff.1 (List.mem_flatMap.2 ⟨l, hm, by simp⟩), h2, h3.symm, hl l hm⟩
    · rw [h2]
      exact ⟨hperm.mem_iff.1 (List.mem_flatMap.2 ⟨l, hm, by simp⟩), h1, h3,
        by rw [hl l hm, inv_inv]⟩
  have hper : ∀ p ∈ ports d, (turn d)^[12] p = p := by
    intro p hp
    have hfix : ∀ {q : Port} {m k : ℕ}, (turn d)^[m] q = q → (turn d)^[m * k] q = q :=
      fun h => by
        induction ‹ℕ› with
        | zero => rfl
        | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
    rcases (mem_ports_iff hcap).1 hp with ⟨c, -, j, -, rfl⟩ | ⟨v, -, j, -, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      exact congrArg _ (hfix (k := 3) (iterate_turn_cycle d c 0).1.1)
    · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      exact congrArg _ (hfix (k := 4) (iterate_turn_cycle d 0 v).2.1)
    · refine hfix (m := 2) (k := 6) ?_
      rcases hends with h | h <;> rw [h] at hi <;> interval_cases i <;> simp [turn, h]
  have hturn : ∀ p ∈ ports d, turn d p ∈ ports d := by
    intro p hp
    rcases (mem_ports_iff hcap).1 hp with ⟨c, hc', j, hj, rfl⟩ | ⟨v, hv', j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [← Function.iterate_succ_apply' (turn d)]
      refine (mem_ports_iff hcap).2 (Or.inl ⟨c, hc', ?_⟩)
      rcases Nat.lt_or_ge (j + 1) 4 with h | h
      · exact ⟨j + 1, h, rfl⟩
      · exact ⟨0, by omega, by rw [show j.succ = 4 by omega]; exact (iterate_turn_cycle d c 0).1.1⟩
    · rw [← Function.iterate_succ_apply' (turn d)]
      refine (mem_ports_iff hcap).2 (Or.inr (Or.inl ⟨v, hv', ?_⟩))
      rcases Nat.lt_or_ge (j + 1) 3 with h | h
      · exact ⟨j + 1, h, rfl⟩
      · exact ⟨0, by omega, by rw [show j.succ = 3 by omega]; rfl⟩
    · refine (mem_ports_iff hcap).2 (Or.inr (Or.inr ?_))
      exact ⟨if d.ends = 2 then 1 - i else i, by split_ifs <;> omega, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_forall_mem hturn fun a ha b hb hab => by
    rw [← hper a ha, ← hper b hb]
    exact congrArg ((turn d)^[11]) hab
  obtain ⟨α, hα⟩ := exists_perm_of_forall_mem (fun p hp => (hinv p hp).1) fun a ha b hb hab => by
    rw [← (hinv a ha).2.1, hab, (hinv b hb).2.1]
  have hα2 : ∀ a, α (α a) = a := fun a => Subtype.ext (by rw [hα, hα]; exact (hinv _ a.2).2.1)
  have hα' : ∀ a, α a ≠ a := fun a h => (hinv _ a.2).2.2.1 ((hα a).symm.trans (congrArg _ h))
  have hgen : IsGenusZero σ α := by
    let _ : Fintype {p // p ∈ ports d} := Fintype.ofFinite _
    have h1 := hplanar
    unfold Planar portMap at h1
    have : LawfulBEq Port :=
      { eq_of_beq := by
          rintro (a | a) (b | b) h <;> first | cases h | exact congrArg _ (eq_of_beq h)
        rfl := by rintro (a | a) <;> exact beq_self_eq_true (α := _) a }
    have he : ∀ k, ((hnd.getEquiv _).symm.symm k).1 = (ports d)[k] := fun k => rfl
    rw [map_idxOf_eq_permTable hnd _ he σ hσ, map_idxOf_eq_permTable hnd _ he α hα,
      map_idxOf_eq_permTable hnd _ he (σ * α) (h := fun p => turn d (across d p))
        fun a => by rw [Perm.mul_apply, hσ, hα],
      cycleCount_eq_natCard, cycleCount_eq_natCard, orbitCount_eq_natCard] at h1
    have h2 := card_eq_two_mul_numOrbits hα2 hα'
    rw [numOrbits_singleton] at h2
    have h3 : Fintype.card {p // p ∈ ports d} = (ports d).length := by
      rw [← Fintype.card_congr (hnd.getEquiv _), Fintype.card_fin]
    rw [isGenusZero_iff, Nat.card_eq_fintype_card (α := {p // p ∈ ports d}), sup_comm]
    omega
  have hpow : ∀ (a : {p // p ∈ ports d}) (k : ℕ), ((σ ^ k) a).1 = (turn d)^[k] a.1 := by
    intro a k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, hσ, ih, Function.iterate_succ_apply']
  have hx : Sum.inr (End.tangle 0) ∈ ports d :=
    (mem_ports_iff hcap).2 (Or.inr (Or.inr ⟨0, by omega, rfl⟩))
  have hround : ∀ i < d.ends, (turn d)^[i] (Sum.inr (End.tangle 0)) = Sum.inr (End.tangle i) := by
    intro i hi
    rcases hends with h | h <;> rw [h] at hi <;> interval_cases i <;> simp [turn, h]
  have h := hgen.prod_eq_one_of_away hα2 hα' (c := fun a => e a.1)
    (fun a => by rw [hα]; exact (hinv _ a.2).2.2.2) ⟨_, hx⟩ (fun a ha n hn => ?_) d.ends
    (Subtype.ext (by rw [hpow]; rcases hends with h | h <;> simp [turn, h]))
  · refine (congrArg List.prod (List.map_congr_left fun i hi => ?_)).trans h
    rw [hpow, hround i (List.mem_range.1 hi)]
  · have hn' := congrArg Subtype.val hn
    rw [hpow] at hn'
    simp only [hpow]
    rcases (mem_ports_iff hcap).1 a.2 with ⟨c, hc', j, -, he⟩ | ⟨v, hv', j, -, he⟩ | ⟨i, hi, he⟩
    · rw [he] at hn' ⊢
      exact prod_iterate_eq_one (iterate_turn_cycle d c 0).1.1 (iterate_turn_cycle d c 0).1.2
        (by omega) (hc c hc') hn'
    · rw [he] at hn' ⊢
      exact prod_iterate_eq_one (iterate_turn_cycle d 0 v).2.1 (iterate_turn_cycle d 0 v).2.2
        (by omega) (hv v hv') hn'
    · exact absurd ⟨(i : ℤ), by rw [zpow_natCast]; exact Subtype.ext (by
        rw [hpow, he, hround i hi])⟩ ha

end WFoamB.SKTG
