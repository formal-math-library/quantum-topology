/-
The folded image of all boundary cycles of a fat map.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.CycleItems
import Canon.Lemmas.Surface.FatGraph.Efficient.FoldRuns

/-!
# Foldings

A folding gives every dart the run of strands which is left over it when the images of all
boundary cycles have cancelled.  It is an auxiliary definition; it is no notion of a source.

* `Surface.FatGraph.FatMap.IsFolding`: one run over every dart, following the boundary cycles.
* `Surface.FatGraph.FatMap.exists_isFolding`: a tight legal representative of a mapping class
  whose turns meet every dart has a folding.
-/

noncomputable section

open Classical
open scoped Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The item of a dart on its boundary cycle determines the dart. -/
theorem boundaryItem_injective (G : FatGraph) : Function.Injective G.boundaryItem :=
  fun _ _ h => (congrArg Prod.fst h :)

namespace FatMap

/-- Over every dart there is a run; the runs follow the boundary cycles and share out the
strands. -/
structure IsFolding (g : FatMap G G) (run : G.Dart → g.FoldRun) : Prop where
  over_head : ∀ h, (run h).head.over = h
  head_next : ∀ h, (run (G.next h)).head = g.subdivision.next (run h).last
  isChain : ∀ h, (run h).strands.IsChain fun s t => t = g.subdivision.next s
  nodup : ∀ h, (run h).strands.Nodup
  existsUnique : ∀ s, ∃! h, s ∈ (run h).strands
  cornerTurn_head : ∀ h, (run h).tail = [] → g.cornerTurn (run h).head = (G.τ h, 1)
  exists_fold : ∀ h, (run h).tail ≠ [] → ∃ s ∈ (run h).strands, (g.cornerTurn s).2 = 0
  isBlock : ∀ h, (run h).HasOneFold → (run h).IsBlock

variable {g : FatMap G G} {d e : G.Dart} {l : List g.FoldRun}

/-- A run along a boundary cycle is followed by the run over the next dart of the cycle. -/
theorem IsRunList.exists_next (h : g.IsRunList d e l)
    (hitems : l.map FoldRun.item = (G.cycleWord e).map G.boundaryItem) {a : g.FoldRun}
    (ha : a ∈ l) :
    ∃ b ∈ l, b.head.over = G.next a.head.over ∧ b.head = g.subdivision.next a.last := by
  have hover : l.map (fun a : g.FoldRun => a.head.over) = G.cycleWord e := by
    simpa [Function.comp_def, FoldRun.item, boundaryItem] using congrArg (List.map Prod.fst) hitems
  obtain ⟨a₀, t, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  have hc := h.follows
  rw [Cycle.chain_coe_cons] at hc
  have hn : (a₀ :: (t ++ [a₀])).IsChain fun a b => b.head.over = G.next a.head.over := by
    have h2 := isChain_cycleWord_append (H := G) e
    rw [← hover, ← List.map_append] at h2
    exact List.IsChain.prefix ((List.isChain_map _).1 h2) ⟨t, by simp⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hlt : i + 1 < (a₀ :: (t ++ [a₀])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil] at hi ⊢
    omega
  have hget : (a₀ :: (t ++ [a₀]))[i] = (a₀ :: t)[i] :=
    List.getElem_append_left (as := a₀ :: t) (bs := [a₀]) hi
  refine ⟨(a₀ :: (t ++ [a₀]))[i + 1], ?_, ?_, ?_⟩
  · have hm : (a₀ :: (t ++ [a₀]))[i + 1] ∈ (a₀ :: t) ++ [a₀] := List.getElem_mem hlt
    rcases List.mem_append.1 hm with hm | hm
    · exact hm
    · rw [List.mem_singleton.1 hm]
      exact List.mem_cons_self
  · exact hget ▸ List.isChain_iff_getElem.1 hn i hlt
  · exact hget ▸ (List.isChain_iff_getElem.1 hc i hlt).2.1

/-- A run of one strand over a boundary cycle turns by the corner at its head. -/
theorem IsRunList.cornerTurn_eq (ht : g.IsTight) (hg : g.IsLegal) (h : g.IsRunList d e l)
    (hitems : l.map FoldRun.item = (G.cycleWord e).map G.boundaryItem) {a : g.FoldRun}
    (ha : a ∈ l) (hat : a.tail = []) : g.cornerTurn a.head = (G.τ a.head.over, 1) := by
  obtain ⟨b, -, hb, hbh⟩ := h.exists_next hitems ha
  rw [hbh, show a.last = a.head by simp [FoldRun.last, FoldRun.strands, hat]] at hb
  change _ = G.σ (G.τ a.head.over) at hb
  have hoff : G.keyOffset (g.cornerTurn a.head) = if G.τ a.head.over ∈ G.marked then 1 else 0 := by
    obtain ⟨c, -, hc⟩ := List.mem_map.1 (hitems ▸ List.mem_map_of_mem ha)
    rw [← h.offset_eq a ha hat, show a.head.over = c from congrArg Prod.fst hc.symm]
    exact congrArg Prod.snd hc.symm
  have h1 : (g.cornerTurn a.head).1 = G.τ a.head.over :=
    (cornerTurn_fst a.head).trans (g.over_strandRev a.head)
  by_cases h0 : (g.cornerTurn a.head).2 = 0
  · have hfix : G.σ (G.τ a.head.over) = G.τ a.head.over := by
      rw [← hb, ← g.over_strandRev a.head]
      exact (g.lt_over _ _ (isLtSucc_of_cornerTurn ht hg h0).1).symm
    by_cases hm : G.τ a.head.over ∈ G.marked
    · rw [keyOffset, h0, if_pos (h1.symm ▸ hm), if_pos hm, if_pos (Nat.zero_le _)] at hoff
      exact absurd hoff zero_ne_one
    · exact absurd hfix (ht.σ_ne hm)
  · obtain ⟨hc, -, hmate⟩ := mate_cornerTurn ht h0
    refine eq_of_keyOffset_eq hc (ht.isChordEnd_corner _ ⟨_, Or.inl rfl⟩) h1 ?_ ?_
    · rw [mateDart_one]
      exact hmate.trans hb
    · rw [hoff, keyOffset]
      by_cases hm : G.τ a.head.over ∈ G.marked
      · rw [if_pos hm, if_pos hm]
        simp only
        rw [if_pos (show 1 ≤ G.valence (G.τ a.head.over) from valence_pos _), Nat.cast_one]
      · rw [if_neg hm, if_neg hm]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- **Foldings exist.**  In a tight legal representative of a mapping class whose turns meet
every dart, the images of the boundary cycles cancel down to runs, one over each dart. -/
theorem exists_isFolding [PreconnectedSpace S] (h : Represents g f) (ht : g.IsTight)
    (hg : g.IsLegal) (hall : ∀ a, ∃ r, (a, r) ∈ g.takenEnds) : ∃ run, g.IsFolding run := by
  obtain ⟨ρ, hρ, hsurj, hconj⟩ := h.exists_cycleItems ht
  choose L hL hitems using fun d =>
    exists_runList_eq_boundary (d := d) (e := ρ d) ht hg hall (fun a ha => ht.σ_ne ha) (hconj d)
  -- one chosen dart of every cycle
  let cyc : Setoid G.Dart := ⟨G.OnCycle, ⟨onCycle_refl, OnCycle.symm, OnCycle.trans⟩⟩
  let r : G.Dart → G.Dart := fun d => (Quotient.mk cyc d).out
  have hr : ∀ d, G.OnCycle (r d) d := fun d => Quotient.exact (Quotient.out_eq (Quotient.mk cyc d))
  have hreq : ∀ {a b}, G.OnCycle a b → r a = r b := fun h =>
    congrArg Quotient.out (Quotient.sound (s := cyc) h)
  have hitem : ∀ {d} {a : g.FoldRun}, a ∈ L d →
      G.OnCycle (ρ d) a.head.over ∧ a.item = G.boundaryItem a.head.over := by
    intro d a ha
    obtain ⟨c, hc, he⟩ := List.mem_map.1 (hitems d ▸ List.mem_map_of_mem ha)
    obtain rfl : c = a.head.over := congrArg Prod.fst he
    exact ⟨mem_cycleWord_iff.1 hc, he.symm⟩
  have hex : ∀ c, ∃ d, r d = d ∧ ∃ a ∈ L d, a.head.over = c := by
    intro c
    obtain ⟨d, hd⟩ := hsurj c
    refine ⟨r d, hreq (hr d), ?_⟩
    obtain ⟨a, ha, he⟩ := List.mem_map.1 (hitems (r d) ▸
      List.mem_map_of_mem (mem_cycleWord_iff.2 (((hρ _ _).1 (hr d)).trans hd)))
    exact ⟨a, ha, congrArg Prod.fst he⟩
  choose D hD run hrun hover using hex
  have huniq : ∀ {d}, r d = d → ∀ {a}, a ∈ L d → run a.head.over = a := by
    intro d hd a ha
    obtain rfl : D a.head.over = d := by
      rw [← hD a.head.over, ← hd]
      refine hreq ((hρ _ _).2 ?_)
      have hcyc := (hitem (hrun a.head.over)).1
      rw [hover] at hcyc
      exact hcyc.trans (hitem ha).1.symm
    refine List.inj_on_of_nodup_map (f := FoldRun.item) ?_ (hrun _) ha ?_
    · rw [hitems]
      exact (nodup_cycleWord _).map G.boundaryItem_injective
    · rw [(hitem (hrun _)).2, (hitem ha).2, hover]
  refine ⟨run, ⟨hover, fun c => ?_, fun c => (hL _).isChain _ (hrun c), fun c => ?_, fun s => ?_,
    fun c hc => ?_, fun c hc => (hL _).exists_fold _ (hrun c) hc,
    fun c hc => (hL _).isBlock _ (hrun c) hc⟩⟩
  · obtain ⟨b, hb, hbo, hbh⟩ := (hL _).exists_next (hitems _) (hrun c)
    rw [hover] at hbo
    rw [← hbo, huniq (hD c) hb]
    exact hbh
  · exact (List.nodup_flatMap.1 (hL _).nodup).1 _ (hrun c)
  · obtain ⟨a, ha, hs⟩ := List.mem_flatMap.1
      ((hL (r s.1)).perm.mem_iff.2 (g.mem_cycleStrands_iff.2 (hr s.1)))
    have hd : r (r s.1) = r s.1 := hreq (hr s.1)
    refine ⟨a.head.over, show s ∈ (run a.head.over).strands by rw [huniq hd ha]; exact hs,
      fun c hsc => ?_⟩
    have hcyc : G.OnCycle (D c) s.1 :=
      g.mem_cycleStrands_iff.1 ((hL _).perm.mem_iff.1 (List.mem_flatMap.2 ⟨_, hrun c, hsc⟩))
    have hc : run c ∈ L (r s.1) := by
      rw [← hreq hcyc, hD c]
      exact hrun c
    by_contra hne
    have : Std.Symm (Function.onFun List.Disjoint (FoldRun.strands (g := g))) :=
      ⟨fun _ _ h => List.Disjoint.symm h⟩
    refine List.Pairwise.forall
      (List.nodup_flatMap.1 (hL (r s.1)).nodup).2 hc ha (fun e => hne ?_) hsc hs
    rw [← hover c, e]
  · have := (hL _).cornerTurn_eq ht hg (hitems _) (hrun c) hc
    rwa [hover] at this

end FatMap

end FatGraph

end Surface

end
