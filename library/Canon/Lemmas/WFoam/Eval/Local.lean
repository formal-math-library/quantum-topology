import Canon.Lemmas.WFoam.Eval.Value

/-!
# Frames of sites changed locally

Tools for the moves: a frame of sites depends only on the slots at the sites of the diagram;
replacing marks by words is replacing their slots; two consecutive sites may share their slots;
boxes with the series `1` may be left out, and some boxes may be exchanged for others with the
same image on merged slots.

## Main results

* `WFoamB.Diagram.frameWith_congr`, `frameWith_bindMarks`, `frameWith_merge`.
* `WFoamB.ArrowSpace.boxEval_congr_local`, `WFoamB.ArrowSpace.boxEval_erase`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type} {n : ℕ} {α β : Type*}

/-- The lists of sites along the strands and along the closed components. -/
def siteLists (d : Diagram σ) : List (List Site) :=
  d.strands.map strandSites ++ d.loops.map fun w => w.map Sum.inl

theorem flatten_siteLists (d : Diagram σ) :
    d.siteLists.flatten = d.strands.flatMap strandSites ++ d.loops.flatten.map Sum.inl := by
  rw [siteLists, List.flatten_append, ← List.flatMap_def, List.map_flatten]

theorem sites_eq_filter (d : Diagram σ) :
    d.sites = d.siteLists.flatten.filter fun x => x ≠ Sum.inl Mark.wen := by
  rw [flatten_siteLists]
  rfl

/-- The sites of a valid diagram are met once. -/
theorem Valid.nodup_sites {d : Diagram σ} (hd : d.Valid) : d.sites.Nodup := by
  refine hd.sites_perm.nodup_iff.2 ?_
  refine List.Nodup.append ((nodup_skeletonEnds d).map Sum.inr_injective)
    ((nodup_flatMap_passages List.nodup_range).map Sum.inl_injective) ?_
  intro x h1 h2
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
  obtain ⟨_, -, h⟩ := List.mem_map.1 h2
  cases h

/-- Frames with the same slots at every site are equal. -/
theorem frameWith_congr {ψ ψ' : Site → List (Fin n)} {d : Diagram σ}
    (h : ∀ x ∈ d.sites, ψ x = ψ' x) : d.frameWith ψ = d.frameWith ψ' := by
  have key : ∀ L ∈ d.siteLists, L.flatMap (siteWord ψ) = L.flatMap (siteWord ψ') := by
    intro L hL
    refine List.flatMap_congr fun x hx => ?_
    have hm : x ∈ d.siteLists.flatten := List.mem_flatten.2 ⟨L, hL, hx⟩
    rcases x with m | ε
    · simp only [siteWord]
      split_ifs with hw
      · rfl
      · rw [h _ (by rw [sites_eq_filter]; simpa [hw] using hm)]
    · simp only [siteWord]
      rw [h _ (by rw [sites_eq_filter]; simpa using hm)]
  unfold frameWith
  refine congrArg₂ (fun a b => Diagram.mk _ _ _ a b _) ?_ ?_
  · exact List.map_congr_left fun s hs => by
      rw [key _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
  · exact List.map_congr_left fun w hw => key _ (List.mem_append_right _ (List.mem_map_of_mem hw))

/-- Replacing marks by words of marks is replacing their slots. -/
theorem frameWith_bindMarks {φ : Mark → List Mark} (hw : φ Mark.wen = [Mark.wen])
    (hne : ∀ x, x ≠ Mark.wen → Mark.wen ∉ φ x) (ψ : Site → List (Fin n)) (d : Diagram σ) :
    (d.bindMarks φ).frameWith ψ = d.frameWith fun x =>
      match x with
      | Sum.inl m => (φ m).flatMap fun m' => ψ (Sum.inl m')
      | Sum.inr ε => ψ (Sum.inr ε) := by
  set ψ' : Site → List (Fin n) := fun x =>
    match x with
    | Sum.inl m => (φ m).flatMap fun m' => ψ (Sum.inl m')
    | Sum.inr ε => ψ (Sum.inr ε)
  have key : ∀ w : List Mark, ((w.flatMap φ).map Sum.inl).flatMap (siteWord ψ) =
      (w.map Sum.inl).flatMap (siteWord ψ') := by
    intro w
    rw [List.flatMap_map, List.flatMap_map, List.flatMap_assoc]
    refine List.flatMap_congr fun m _ => ?_
    by_cases hm : m = Mark.wen
    · subst hm
      simp [hw, siteWord]
    · simp only [siteWord, if_neg hm, ψ', List.map_flatMap]
      exact List.flatMap_congr fun m' hm' => by
        rw [if_neg fun (h : m' = Mark.wen) => hne m hm (h ▸ hm')]
  have hend : ∀ ε, siteWord ψ (Sum.inr ε) = siteWord ψ' (Sum.inr ε) := fun _ => rfl
  unfold frameWith bindMarks
  simp only [ends, vertices, caps, strands, loops, setStrands, setLoops, mk, List.map_map]
  refine congrArg₂ (fun a b => (_, _, _, a, b, _)) ?_ ?_
  · refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, strandSites, List.cons_append, List.flatMap_cons,
      List.flatMap_append, List.flatMap_nil, key, hend]
  · exact List.map_congr_left fun w _ => key w

section Merge

/-- Two consecutive sites share their slots at the first. -/
def mergeSlots (a b : Site) (ψ : Site → List α) (x : Site) : List α :=
  if x = b then [] else if x = a then ψ a ++ ψ b else ψ x

/-- Two consecutive sites share their slots at the second. -/
def mergeSlots' (a b : Site) (ψ : Site → List α) (x : Site) : List α :=
  if x = a then [] else if x = b then ψ a ++ ψ b else ψ x

variable {a b : Site}

theorem flatMap_merge_of_nodup {L : List Site} (hab : [a, b] <:+: L)
    (hn : (L.filter fun x => x ≠ Sum.inl Mark.wen).Nodup) (ha : a ≠ Sum.inl Mark.wen)
    (hb : b ≠ Sum.inl Mark.wen) {f f' : Site → List β}
    (h : ∀ x, x ≠ a → x ≠ b → f' x = f x) (hpair : f' a ++ f' b = f a ++ f b) :
    L.flatMap f' = L.flatMap f := by
  obtain ⟨u, v, rfl⟩ := hab
  simp only [List.filter_append, List.filter_cons, List.filter_nil, decide_not,
    Bool.not_eq_true', decide_eq_false_iff_not, ha, hb, if_true, not_false_eq_true] at hn
  have hu : ∀ x ∈ u, f' x = f x := by
    intro x hx
    by_cases hw : x = Sum.inl Mark.wen
    · exact h x (hw ▸ ha.symm) (hw ▸ hb.symm)
    have hx' : x ∈ u.filter fun x => !decide (x = Sum.inl Mark.wen) := by simp [hx, hw]
    have := (List.nodup_append.1 (List.append_assoc _ _ _ ▸ hn)).2.2 x hx'
    exact h x (this a (by simp)) (this b (by simp))
  have hv : ∀ x ∈ v, f' x = f x := by
    intro x hx
    by_cases hw : x = Sum.inl Mark.wen
    · exact h x (hw ▸ ha.symm) (hw ▸ hb.symm)
    have hx' : x ∈ v.filter fun x => !decide (x = Sum.inl Mark.wen) := by simp [hx, hw]
    have := (List.nodup_append.1 hn).2.2
    exact h x (fun e => this a (by simp) x hx' e.symm) fun e => this b (by simp) x hx' e.symm
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_congr hu, List.flatMap_congr hv, hpair]

/-- Changing the slots of two consecutive sites without changing their concatenation changes
nothing along the components of a diagram. -/
theorem Valid.flatMap_merge {d : Diagram σ} (hd : d.Valid) {L₀ : List Site}
    (hL₀ : L₀ ∈ d.siteLists) (hab : [a, b] <:+: L₀) (ha : a ≠ Sum.inl Mark.wen)
    (hb : b ≠ Sum.inl Mark.wen) {f f' : Site → List β}
    (h : ∀ x, x ≠ a → x ≠ b → f' x = f x) (hpair : f' a ++ f' b = f a ++ f b) :
    ∀ L ∈ d.siteLists, L.flatMap f' = L.flatMap f := by
  intro L hL
  have hn := hd.nodup_sites
  rw [sites_eq_filter, List.filter_flatten, List.nodup_flatten] at hn
  by_cases he : L = L₀
  · subst he
    exact flatMap_merge_of_nodup hab (hn.1 _ (List.mem_map_of_mem hL)) ha hb h hpair
  · obtain ⟨u, v, huv⟩ := hab
    have hmem : a ∈ L₀ ∧ b ∈ L₀ := by rw [← huv]; simp
    refine List.flatMap_congr fun x hx => ?_
    have hp := List.pairwise_map.1 hn.2
    have hd' : List.Disjoint (L.filter fun x => x ≠ Sum.inl Mark.wen)
        (L₀.filter fun x => x ≠ Sum.inl Mark.wen) :=
      have : Std.Symm (fun l l' : List Site =>
          List.Disjoint (l.filter fun x => x ≠ Sum.inl Mark.wen)
            (l'.filter fun x => x ≠ Sum.inl Mark.wen)) := ⟨fun _ _ h => h.symm⟩
      hp.forall hL hL₀ he
    by_cases hw : x = Sum.inl Mark.wen
    · exact h x (hw ▸ ha.symm) (hw ▸ hb.symm)
    have hx' : x ∈ L.filter fun x => x ≠ Sum.inl Mark.wen := by simp [hx, hw]
    refine h x (fun e => ?_) fun e => ?_ <;> subst e <;>
      exact hd' hx' (by simp [hmem.1, hmem.2, hw])

/-- Two consecutive sites may hand their slots to each other, keeping the concatenation. -/
theorem Valid.frameWith_eq_of_pair {d : Diagram σ} (hd : d.Valid) {L₀ : List Site}
    (hL₀ : L₀ ∈ d.siteLists) (hab : [a, b] <:+: L₀) (ha : a ≠ Sum.inl Mark.wen)
    (hb : b ≠ Sum.inl Mark.wen) {ψ ψ' : Site → List (Fin n)}
    (h : ∀ x, x ≠ a → x ≠ b → ψ' x = ψ x) (hpair : ψ' a ++ ψ' b = ψ a ++ ψ b) :
    d.frameWith ψ' = d.frameWith ψ := by
  have hsw : ∀ (φ : Site → List (Fin n)) x, x ≠ Sum.inl Mark.wen →
      siteWord φ x = (φ x).map fun i => Mark.over i.1 := by
    rintro φ (m | ε) hx
    · simp only [siteWord, if_neg fun e => hx (congrArg Sum.inl e)]
    · rfl
  have key := hd.flatMap_merge hL₀ hab ha hb (f := siteWord ψ) (f' := siteWord ψ')
    (fun x h1 h2 => by
      by_cases hx : x = Sum.inl Mark.wen
      · subst hx; simp [siteWord]
      · rw [hsw _ _ hx, hsw _ _ hx, h x h1 h2])
    (by rw [hsw _ _ ha, hsw _ _ hb, hsw _ _ ha, hsw _ _ hb, ← List.map_append, hpair,
      List.map_append])
  unfold frameWith
  refine congrArg₂ (fun u v => Diagram.mk _ _ _ u v _) ?_ ?_
  · exact List.map_congr_left fun s hs => by
      rw [key _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
  · exact List.map_congr_left fun w hw => key _ (List.mem_append_right _ (List.mem_map_of_mem hw))

theorem Valid.frameWith_merge {d : Diagram σ} (hd : d.Valid) {L₀ : List Site}
    (hL₀ : L₀ ∈ d.siteLists) (hab : [a, b] <:+: L₀) (ha : a ≠ Sum.inl Mark.wen)
    (hb : b ≠ Sum.inl Mark.wen) (hne : a ≠ b) (ψ : Site → List (Fin n)) :
    d.frameWith (mergeSlots a b ψ) = d.frameWith ψ :=
  hd.frameWith_eq_of_pair hL₀ hab ha hb (fun x h1 h2 => by simp [mergeSlots, h1, h2])
    (by simp [mergeSlots, hne])

theorem Valid.frameWith_merge' {d : Diagram σ} (hd : d.Valid) {L₀ : List Site}
    (hL₀ : L₀ ∈ d.siteLists) (hab : [a, b] <:+: L₀) (ha : a ≠ Sum.inl Mark.wen)
    (hb : b ≠ Sum.inl Mark.wen) (hne : a ≠ b) (ψ : Site → List (Fin n)) :
    d.frameWith (mergeSlots' a b ψ) = d.frameWith ψ :=
  hd.frameWith_eq_of_pair hL₀ hab ha hb (fun x h1 h2 => by simp [mergeSlots', h1, h2])
    (by simp [mergeSlots', Ne.symm hne])

/-- Consecutive marks of a word are consecutive sites. -/
theorem exists_siteList_of_before {d : Diagram σ} {x y : Mark} (h : Before x y d) :
    ∃ L ∈ d.siteLists, [Sum.inl x, Sum.inl y] <:+: L := by
  obtain ⟨w, hw, hxy⟩ := h
  have hi : [Sum.inl x, Sum.inl y] <:+: (w.map Sum.inl : List Site) := hxy.map Sum.inl
  rcases List.mem_append.1 hw with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hs), hi.trans ?_⟩
    exact ⟨[Sum.inr s.1], [Sum.inr s.2.2], rfl⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem h), hi⟩

/-- The mark next to an end is a neighbour of the site of the end. -/
theorem exists_siteList_of_nextTo {d : Diagram σ} {x : Mark} {ε : End} (h : NextTo x ε d) :
    ∃ L ∈ d.siteLists, ((∃ s ∈ d.strands, s.1 = ε) ∧ [Sum.inr ε, Sum.inl x] <:+: L) ∨
      ((∃ s ∈ d.strands, s.2.2 = ε) ∧ [Sum.inl x, Sum.inr ε] <:+: L) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hs), ?_⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 h
    refine Or.inl ⟨⟨s, hs, rfl⟩, ⟨[], t.map Sum.inl ++ [Sum.inr s.2.2], ?_⟩⟩
    simp [strandSites, ht]
  · obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 h
    refine Or.inr ⟨⟨s, hs, rfl⟩, ⟨Sum.inr s.1 :: t.map Sum.inl, [], ?_⟩⟩
    simp [strandSites, ht]

end Merge

/-- A labelling by lists of a partition of the slots comes from a labelling by the parts. -/
theorem IsLabelling.of_flatMap [Fintype α] [Fintype β] {ψ₀ : Site → List β} {h : β → List α}
    (hh : ((Finset.univ : Finset β).toList.flatMap h).Perm (Finset.univ : Finset α).toList)
    (hne : ∀ q, h q ≠ []) {d : Diagram σ} (hd : d.IsLabelling fun x => (ψ₀ x).flatMap h) :
    d.IsLabelling ψ₀ := by
  classical
  refine ⟨hd.1, ?_⟩
  have hU : ((d.sites.flatMap ψ₀).flatMap h).Perm (Finset.univ : Finset α).toList := by
    rw [List.flatMap_assoc, ← Multiset.coe_eq_coe, hd.2, Finset.coe_toList]
  have hnd : ((d.sites.flatMap ψ₀).flatMap h).Nodup :=
    hU.nodup_iff.2 (Finset.nodup_toList _)
  have hnd' : ((Finset.univ : Finset β).toList.flatMap h).Nodup :=
    hh.nodup_iff.2 (Finset.nodup_toList _)
  have h1 : (d.sites.flatMap ψ₀).Nodup := by
    refine List.nodup_iff_count_le_one.2 fun q => ?_
    by_contra hc
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hne q)
    have : 2 ≤ ((d.sites.flatMap ψ₀).flatMap h).count z := by
      have hs : List.Sublist [q, q] (d.sites.flatMap ψ₀) :=
        List.replicate_sublist_iff.2 (by omega : 2 ≤ _)
      refine le_trans ?_ ((hs.flatMap h).count_le z)
      have := List.count_pos_iff.2 hz
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
      omega
    have := List.nodup_iff_count_le_one.1 hnd z
    omega
  rw [← Finset.coe_toList (Finset.univ : Finset β), Multiset.coe_eq_coe,
    List.perm_ext_iff_of_nodup h1 (Finset.nodup_toList _)]
  refine fun q => ⟨fun _ => Finset.mem_toList.2 (Finset.mem_univ q), fun hq => ?_⟩
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hne q)
  obtain ⟨q', hq', hz'⟩ := List.mem_flatMap.1
    (hU.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ z)))
  by_cases he : q' = q
  · exact he ▸ hq'
  · have hp := (List.nodup_flatMap.1 hnd').2
    have : Std.Symm (Function.onFun List.Disjoint h) := ⟨fun _ _ h => List.disjoint_symm h⟩
    exact absurd hz (hp.forall (Finset.mem_toList.2 (Finset.mem_univ q'))
      (Finset.mem_toList.2 (Finset.mem_univ q)) he hz')

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {σ : Type}

/-- Some boxes may be exchanged for others with the same image on merged slots. -/
theorem boxEval_congr_local {ι₂ ι₁ L₂ L₁ R₂ R₁ : Type} [Fintype ι₂] [Fintype ι₁] [Fintype L₂]
    [Fintype L₁] [Fintype R₂] [Fintype R₁] (r₂ : L₂ ⊕ R₂ ≃ ι₂) (r₁ : L₁ ⊕ R₁ ≃ ι₁)
    {X₂ X₂' : ι₂ → Series K 2} {X₁ X₁' : ι₁ → Series K 1}
    (hR₂ : ∀ i, X₂' (r₂ (Sum.inr i)) = X₂ (r₂ (Sum.inr i)))
    (hR₁ : ∀ i, X₁' (r₁ (Sum.inr i)) = X₁ (r₁ (Sum.inr i))) {p l : ℕ}
    (e : BoxSlot L₂ L₁ ≃ Fin l)
    {g g' : Fin p → List (BoxSlot L₂ L₁)} (hg : IsRewiring fun q => (g q).map e)
    (hg' : IsRewiring fun q => (g' q).map e) (hne : ∀ q, g q ≠ [])
    (h : rewordSeries K _ hg (boxProd e.toEmbedding (fun i => X₂ (r₂ (Sum.inl i)))
        fun i => X₁ (r₁ (Sum.inl i))) =
      rewordSeries K _ hg' (boxProd e.toEmbedding (fun i => X₂' (r₂ (Sum.inl i)))
        fun i => X₁' (r₁ (Sum.inl i))))
    {ψ₀ : Site → List (Fin p ⊕ BoxSlot R₂ R₁)} {d : Diagram σ} {ψ ψ' : Site → List (BoxSlot ι₂ ι₁)}
    (hψ : d.IsLabelling ψ)
    (hψ₀ : ∀ x, ψ x = ((ψ₀ x).flatMap (Sum.elim
      (fun q => (g q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
      fun s => [Sum.map (Prod.map Sum.inr id) Sum.inr s])).map
        (Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁))
    (hψ₀' : ∀ x, ψ' x = ((ψ₀ x).flatMap (Sum.elim
      (fun q => (g' q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
      fun s => [Sum.map (Prod.map Sum.inr id) Sum.inr s])).map
        (Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁)) :
    boxEval K o X₂ X₁ ψ d = boxEval K o X₂' X₁' ψ' d := by
  classical
  let r := Equiv.sumCongr (r₂.prodCongr (Equiv.refl (Fin 2))) r₁
  have lab : ∀ (u : Fin p → List (BoxSlot L₂ L₁)) (_ : IsRewiring fun q => (u q).map e),
      ((Finset.univ : Finset (Fin p ⊕ BoxSlot R₂ R₁)).toList.flatMap (Sum.elim
        (fun q => (u q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
        fun s => [Sum.map (Prod.map Sum.inr id) (Sum.inr : R₁ → L₁ ⊕ R₁) s])).Perm
          (Finset.univ : Finset (BoxSlot (L₂ ⊕ R₂) (L₁ ⊕ R₁))).toList := by
    intro u hu
    have key : ((List.finRange p).flatMap u).Perm ((List.finRange l).map e.symm) := by
      have := hu.map e.symm
      simpa [List.map_flatMap, List.map_map, Function.comp_def] using this
    have hk : ((List.finRange l).map e.symm).Nodup :=
      (List.nodup_finRange l).map e.symm.injective
    have e1 : ((Finset.univ : Finset (Fin p ⊕ BoxSlot R₂ R₁)).toList).Perm
        ((List.finRange p).map Sum.inl ++ (Finset.univ : Finset (BoxSlot R₂ R₁)).toList.map
          Sum.inr) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 fun q => ?_
      · exact List.Nodup.append ((List.nodup_finRange p).map Sum.inl_injective)
          ((Finset.nodup_toList _).map Sum.inr_injective) fun x h1 h2 => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
            simp at h2
      · rcases q with q | q <;> simp
    refine (List.Perm.flatMap_right _ e1).trans ?_
    rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
    simp only [Sum.elim_inl, Sum.elim_inr, ← List.map_flatMap, ← List.map_eq_flatMap]
    refine (((key.map _).append_right _)).trans
      ((List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 fun x => ?_)
    · refine List.Nodup.append (hk.map ?_) ((Finset.nodup_toList _).map ?_) ?_
      · exact Sum.map_injective.2 ⟨Sum.inl_injective.prodMap Function.injective_id,
          Sum.inl_injective⟩
      · exact Sum.map_injective.2 ⟨Sum.inr_injective.prodMap Function.injective_id,
          Sum.inr_injective⟩
      · intro x h1 h2
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 h1
        obtain ⟨b, -, hb⟩ := List.mem_map.1 h2
        rcases a with ⟨a, j⟩ | a <;> rcases b with ⟨b, k⟩ | b <;> simp at hb
    · simp only [Finset.mem_toList, Finset.mem_univ, iff_true, List.mem_append, List.mem_map,
        List.mem_finRange, true_and]
      rcases x with ⟨a | a, j⟩ | a | a
      · exact Or.inl ⟨Sum.inl (a, j), ⟨e (Sum.inl (a, j)), by simp⟩, rfl⟩
      · exact Or.inr ⟨Sum.inl (a, j), rfl⟩
      · exact Or.inl ⟨Sum.inr a, ⟨e (Sum.inr a), by simp⟩, rfl⟩
      · exact Or.inr ⟨Sum.inr a, rfl⟩
  have hu : d.IsLabelling fun x => (ψ₀ x).flatMap (Sum.elim
      (fun q => (g q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
      fun s => [Sum.map (Prod.map Sum.inr id) Sum.inr s]) := by
    have := hψ.map r.symm
    convert this using 2 with x
    rw [hψ₀ x, List.map_map, show ⇑r.symm ∘ ⇑(Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁) =
      id from funext r.symm_apply_apply, List.map_id]
  have h0 : d.IsLabelling ψ₀ := IsLabelling.of_flatMap (lab g hg)
    (fun q => by rcases q with q | q <;> simp [hne]) hu
  have hu' : d.IsLabelling fun x => (ψ₀ x).flatMap (Sum.elim
      (fun q => (g' q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
      fun s => [Sum.map (Prod.map Sum.inr id) Sum.inr s]) := by
    refine ⟨h0.1, ?_⟩
    rw [← List.flatMap_assoc, ← Finset.coe_toList (Finset.univ :
      Finset (BoxSlot (L₂ ⊕ R₂) (L₁ ⊕ R₁))), Multiset.coe_eq_coe]
    refine (List.Perm.flatMap_right _ ?_).trans (lab g' hg')
    rw [← Multiset.coe_eq_coe, h0.2, Finset.coe_toList]
  rw [show ψ = _ from funext hψ₀, show ψ' = _ from funext hψ₀',
    boxEval_reindex K o X₂ X₁ r₂ r₁ hu, boxEval_reindex K o X₂' X₁' r₂ r₁ hu']
  have e2 : X₂ ∘ r₂ = Sum.elim (fun i => X₂ (r₂ (Sum.inl i))) fun i => X₂ (r₂ (Sum.inr i)) := by
    funext i; rcases i with i | i <;> rfl
  have e1 : X₁ ∘ r₁ = Sum.elim (fun i => X₁ (r₁ (Sum.inl i))) fun i => X₁ (r₁ (Sum.inr i)) := by
    funext i; rcases i with i | i <;> rfl
  have e2' : X₂' ∘ r₂ =
      Sum.elim (fun i => X₂' (r₂ (Sum.inl i))) fun i => X₂ (r₂ (Sum.inr i)) := by
    funext i; rcases i with i | i <;> simp [hR₂]
  have e1' : X₁' ∘ r₁ =
      Sum.elim (fun i => X₁' (r₁ (Sum.inl i))) fun i => X₁ (r₁ (Sum.inr i)) := by
    funext i; rcases i with i | i <;> simp [hR₁]
  rw [e2, e1, e2', e1']
  exact boxEval_local K o _ _ e e hg hg' h h0

open Classical in
/-- Boxes with the series `1` may be left out. -/
theorem boxEval_erase {ι₂ ι₁ L₂ L₁ R₂ R₁ : Type} [Fintype ι₂] [Fintype ι₁] [Fintype L₂]
    [Fintype L₁] [Fintype R₂] [Fintype R₁] (r₂ : L₂ ⊕ R₂ ≃ ι₂) (r₁ : L₁ ⊕ R₁ ≃ ι₁)
    {X₂ : ι₂ → Series K 2} {X₁ : ι₁ → Series K 1} (h₂ : ∀ i, X₂ (r₂ (Sum.inl i)) = 1)
    (h₁ : ∀ i, X₁ (r₁ (Sum.inl i)) = 1) {d : Diagram σ} {ψ : Site → List (BoxSlot ι₂ ι₁)}
    (hψ : d.IsLabelling ψ) {χ : Site → List (BoxSlot R₂ R₁)}
    (hχ : ∀ x, χ x = (ψ x).filterMap fun s => match
      (Equiv.sumCongr (r₂.prodCongr (Equiv.refl (Fin 2))) r₁).symm s with
      | Sum.inl (Sum.inr i, j) => some (Sum.inl (i, j))
      | Sum.inr (Sum.inr i) => some (Sum.inr i)
      | _ => none) :
    boxEval K o X₂ X₁ ψ d =
      boxEval K o (fun i => X₂ (r₂ (Sum.inr i))) (fun i => X₁ (r₁ (Sum.inr i))) χ d := by
  set r := Equiv.sumCongr (r₂.prodCongr (Equiv.refl (Fin 2))) r₁ with hr
  set e := Fintype.equivFin (BoxSlot L₂ L₁)
  let e' : BoxSlot Empty Empty ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  let T : BoxSlot (L₂ ⊕ R₂) (L₁ ⊕ R₁) ≃ Fin (Fintype.card (BoxSlot L₂ L₁)) ⊕ BoxSlot R₂ R₁ :=
    ((Equiv.sumCongr (Equiv.sumProdDistrib L₂ R₂ (Fin 2)) (Equiv.refl _)).trans
      (Equiv.sumSumSumComm _ _ _ _)).trans (Equiv.sumCongr e (Equiv.refl _))
  have h0 : d.IsLabelling fun x => (ψ x).map (r.symm.trans T) := hψ.map _
  have hg : IsRewiring fun q => [e.symm q].map e := by
    simpa using IsRewiring.refl (Fintype.card (BoxSlot L₂ L₁))
  have hg' : IsRewiring fun _ : Fin (Fintype.card (BoxSlot L₂ L₁)) =>
      ([] : List (BoxSlot Empty Empty)).map e' := by
    unfold IsRewiring
    simp
  have hone : ∀ {N₂ N₁ : Type} [Fintype N₂] [Fintype N₁] {k : ℕ} (u : BoxSlot N₂ N₁ ↪ Fin k),
      boxProd (K := K) u (fun _ => 1) (fun _ => 1) = 1 := by
    intro N₂ N₁ _ _ k u
    refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun a _ => ?_).trans (one_pow _)
    rcases a with a | a <;> exact map_one _
  have hrw : ∀ {n m : ℕ} (g : Fin m → List (Fin n)) (hg : IsRewiring g),
      rewordSeries K g hg (1 : Series K n) = 1 := by
    intro n m g hg
    refine GradedCompletion.ext fun k => ?_
    rw [component_rewordSeries, GradedCompletion.component_one, GradedCompletion.component_one]
    split_ifs
    · exact reword_one hg
    · exact map_zero _
  have key := boxEval_local K o (σ := σ) (X₂ := fun _ : L₂ => (1 : Series K 2))
    (X₁ := fun _ : L₁ => (1 : Series K 1)) (X₂' := fun _ : Empty => 1) (X₁' := fun _ : Empty => 1)
    (fun i => X₂ (r₂ (Sum.inr i))) (fun i => X₁ (r₁ (Sum.inr i))) e e' (g := fun q => [e.symm q])
    hg (g' := fun _ => []) hg' (by rw [hone, hone, hrw, hrw]) h0
  have hu : d.IsLabelling fun x => (ψ x).map r.symm := hψ.map _
  calc boxEval K o X₂ X₁ ψ d = boxEval K o (X₂ ∘ r₂) (X₁ ∘ r₁) (fun x => (ψ x).map r.symm) d := by
        rw [← boxEval_reindex K o X₂ X₁ r₂ r₁ hu]
        congr 1
        funext x
        rw [List.map_map, show ⇑(Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁) ∘ ⇑r.symm = id
          from funext r.apply_symm_apply, List.map_id]
    _ = boxEval K o (Sum.elim (fun _ => 1) fun i => X₂ (r₂ (Sum.inr i)))
        (Sum.elim (fun _ => 1) fun i => X₁ (r₁ (Sum.inr i))) (fun x => (ψ x).map r.symm) d := by
        rw [show X₂ ∘ r₂ = Sum.elim (fun _ => 1) fun i => X₂ (r₂ (Sum.inr i)) from
            funext fun i => by rcases i with i | i <;> simp [h₂],
          show X₁ ∘ r₁ = Sum.elim (fun _ => 1) fun i => X₁ (r₁ (Sum.inr i)) from
            funext fun i => by rcases i with i | i <;> simp [h₁]]
    _ = _ := by
        refine (congrArg (fun u => boxEval K o _ _ u d) (funext fun x => ?_)).trans (key.trans ?_)
        · rw [List.flatMap_map, List.map_eq_flatMap]
          refine List.flatMap_congr fun s _ => ?_
          obtain ⟨t, rfl⟩ := r.surjective s
          rcases t with ⟨a | a, j⟩ | a | a <;> simp [T]
        · let E₂ : R₂ ≃ Empty ⊕ R₂ := (Equiv.emptySum Empty R₂).symm
          let E₁ : R₁ ≃ Empty ⊕ R₁ := (Equiv.emptySum Empty R₁).symm
          have hχ' : d.IsLabelling χ := by
            refine ⟨hψ.1, ?_⟩
            rw [show d.sites.flatMap χ = (d.sites.flatMap ψ).filterMap (fun s => match r.symm s with
              | Sum.inl (Sum.inr i, j) => some (Sum.inl (i, j))
              | Sum.inr (Sum.inr i) => some (Sum.inr i)
              | _ => none) by
                rw [List.filterMap_flatMap]; exact List.flatMap_congr fun x _ => hχ x,
              ← Multiset.filterMap_coe, hψ.2]
            refine (Multiset.Nodup.ext (Multiset.Nodup.filterMap _ ?_ Finset.univ.nodup)
              Finset.univ.nodup).2 fun z => ?_
            · intro a a' b hb hb'
              apply r.symm.injective
              revert hb hb'
              rcases r.symm a with ⟨a | a, j⟩ | a | a <;>
                rcases r.symm a' with ⟨a' | a', j'⟩ | a' | a' <;>
                intro hb hb' <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hb' <;>
                subst hb <;> cases hb' <;> rfl
            · simp only [Finset.mem_val, Finset.mem_univ, iff_true, Multiset.mem_filterMap,
                true_and]
              rcases z with ⟨i, j⟩ | i
              · exact ⟨r (Sum.inl (Sum.inr i, j)), by simp⟩
              · exact ⟨r (Sum.inr (Sum.inr i)), by simp⟩
          refine Eq.trans ?_ (boxEval_reindex K o (Sum.elim (fun _ : Empty => (1 : Series K 2))
            fun i => X₂ (r₂ (Sum.inr i))) (Sum.elim (fun _ : Empty => (1 : Series K 1))
            fun i => X₁ (r₁ (Sum.inr i))) E₂ E₁ hχ')
          congr 1
          funext x
          rw [hχ, List.map_filterMap, List.flatMap_map]
          induction ψ x with
          | nil => rfl
          | cons s l ih =>
            rw [List.flatMap_cons, ih, List.filterMap_cons]
            obtain ⟨t, rfl⟩ := r.surjective s
            rcases t with ⟨a | a, j⟩ | a | a <;> simp [T, E₂, E₁]

end ArrowSpace

end WFoamB
