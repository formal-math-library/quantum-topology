/-
A group with plates in place of groups inside it.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PartCap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.UnglueVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseCap
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseNodes
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.PlatePullback

/-!
# Groups with inner plates

A group of cells may hold groups that can be collapsed, each glued into the rest of it.  Alone, with
its chain unglued, it is then a complex with parts of the shapes of plates, and the rest with the
inner plates is this complex with the plates in their places.

## Main results

* `PatternedComplex.mark_emb_unglue`: inside such a part ungluing elsewhere adds no mark.
* `PatternedComplex.exists_plateData_node`: the group alone.
* `PatternedComplex.exists_nodeSetting`: the group as a complex with parts that are caps.
* `PatternedComplex.isCap_node_iff`: the group is a cap with inner plates exactly when it is one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A set closed along rims holds with the dart across from one dart of a glued region that across
from the next. -/
theorem glue_next_mem_iff {S : Finset (Fin C.size)} (hS : ∀ d ∈ S, C.next d ∈ S) {c : Fin C.size}
    (hc : C.kind c = .glued) : C.glue (C.next c) ∈ S ↔ C.glue c ∈ S := by
  have e : C.next (C.glue (C.next c)) = C.glue c := C.next_glue_next c hc
  exact ⟨fun h => e ▸ hS _ h, fun h => mem_of_next_mem hS (e.symm ▸ h)⟩

/-- The same along any number of steps. -/
theorem glue_next_iterate_mem_iff {S : Finset (Fin C.size)} (hS : ∀ d ∈ S, C.next d ∈ S)
    {c : Fin C.size} (hc : C.kind c = .glued) (n : ℕ) :
    C.glue (C.next^[n] c) ∈ S ↔ C.glue c ∈ S := by
  have hk : ∀ n, C.kind (C.next^[n] c) = .glued := fun n => by
    induction n with
    | zero => exact hc
    | succ n ih => rw [Function.iterate_succ_apply', next_apply, C.kind_next, ih]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', glue_next_mem_iff hS (hk n)]
    exact ih

/-- A closed set holds with a dart those some steps further along its rim, and conversely. -/
theorem next_iterate_mem_iff {S : Finset (Fin C.size)} (hS : ∀ d ∈ S, C.next d ∈ S)
    (c : Fin C.size) (n : ℕ) : C.next^[n] c ∈ S ↔ c ∈ S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact ⟨mem_of_next_mem hS, hS _⟩

/-- The darts of a chain and across from it. -/
theorem exists_of_mem_chainDarts {out : List (Fin C.size)} {d : Fin C.size}
    (h : d ∈ C.chainDarts out) :
    ∃ o ∈ out, ∃ n, d = C.next^[n] o ∨ d = C.glue (C.next^[n] o) := by
  simp only [chainDarts, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨o, ho, e | e | e | e⟩ | ⟨x, ⟨o, ho, e | e | e | e⟩, rfl⟩
  exacts [⟨o, ho, 0, .inl e⟩, ⟨o, ho, 1, .inl e⟩, ⟨o, ho, 2, .inl e⟩, ⟨o, ho, 3, .inl e⟩,
    ⟨o, ho, 0, .inr (congrArg _ e)⟩, ⟨o, ho, 1, .inr (congrArg _ e)⟩,
    ⟨o, ho, 2, .inr (congrArg _ e)⟩, ⟨o, ho, 3, .inr (congrArg _ e)⟩]

/-- **Inside a part off a set ungluing the set adds no mark** between lakes off its chain. -/
theorem mark_emb_unglue {W : Finset (Fin C.size)} (hW : C.IsUngluable W) {X : PatternedComplex}
    {emb : Fin X.size → Fin C.size} {out : List (Fin X.size)}
    (hflip : ∀ x, emb (X.flip x) = C.flip (emb x))
    (hglue : ∀ x, x ∉ X.quadDarts out → emb (X.glue x) = C.glue (emb x))
    (hkind : ∀ o ∈ out, X.kind o = .lake) (hoff : ∀ x, emb x ∉ W) {x : Fin X.size}
    (hx : X.IsOffChain out x) (hm : X.IsOffChain out (X.boundaryMate x)) :
    (C.unglue hW).mark (emb x) = C.mark (emb x) := by
  cases hc : C.mark (emb x) with
  | true => exact mark_unglue_of_mark hW hc
  | false =>
    refine Bool.eq_false_iff.2 fun e => ?_
    rcases (mark_unglue hW _).1 e with e | ⟨w, -, hw, -, hwW, -⟩
    · exact absurd (hc.symm.trans e) Bool.false_ne_true
    have hquad : ∀ v, circleSetoid X.flip X.glue x v → v ∉ X.quadDarts out := fun v hv hq => by
      obtain ⟨o, ho, hq'⟩ := mem_quadDarts.1 hq
      have hk : X.kind v = .lake := by
        rcases hq' with e | e | e | e <;> simp [e, X.kind_next, hkind o ho]
      rcases eq_or_eq_boundaryMate (by rw [hx.1]; exact nofun) (by rw [hk]; exact nofun) hv with
        rfl | rfl
      exacts [hx.2 hq, hm.2 hq]
    let S : Fin C.size → Prop := fun z => ∃ v, emb v = z ∧ circleSetoid X.flip X.glue x v
    have hf : ∀ z, S z → S (C.flip z) := by
      rintro _ ⟨v, rfl, hv⟩
      exact ⟨_, hflip v, Setoid.trans' _ hv (circleSetoid_left _ _ v)⟩
    have hg : ∀ z, S z → S (hW.keptGlue z) := by
      rintro _ ⟨v, rfl, hv⟩
      refine ⟨_, ?_, Setoid.trans' _ hv (circleSetoid_right _ _ v)⟩
      rw [hW.keptGlue_apply, if_neg (hoff v)]
      exact hglue v (hquad v hv)
    obtain ⟨v, rfl, -⟩ := Eq.mp (show S (emb x) = S w from
      circleSetoid_le (r := Setoid.ker S)
        (fun z => propext ⟨hf z, fun hz => C.flip_flip z ▸ hf _ hz⟩)
        (fun z => propext ⟨hg z, fun hz => hW.keptGlue_keptGlue z ▸ hg _ hz⟩) hw)
      ⟨x, rfl, Setoid.refl' _ x⟩
    exact hoff v hwW

variable {V : Finset (Fin C.size)} {r : C.CapRecord} {inner : List C.CapRecord}

/-- A dart of an inner group is off the chain of the outer one. -/
theorem notMem_chainDarts_of_inner (hnext : ∀ d ∈ r.node, C.next d ∈ r.node)
    {s : C.CapRecord} (hsub : s.node ⊆ r.node) (hs : ∀ d ∈ s.node, C.next d ∈ s.node)
    (hout : ∀ o ∈ r.out, C.glue o ∉ r.node ∧ o ∉ s.node) (hkind : ∀ o ∈ r.out, C.kind o = .glued)
    {d : Fin C.size} (hd : d ∈ s.node) : d ∉ C.chainDarts r.out := fun h => by
  obtain ⟨o, ho, n, rfl | rfl⟩ := exists_of_mem_chainDarts h
  · exact (hout o ho).2 ((next_iterate_mem_iff hs o n).1 hd)
  · exact (hout o ho).1 ((glue_next_iterate_mem_iff hnext (hkind o ho) n).1 (hsub hd))

variable {hQ : C.IsUngluable (C.chainDarts r.out)} {D : (C.unglue hQ).PlateData}

section node

variable (hcol : ∀ s ∈ inner, C.IsCollapsible V s) (hsub : ∀ s ∈ inner, s.node ⊆ r.node)
  (hinner : ∀ s ∈ inner, ∀ o ∈ s.out, o ∈ s.node ∧ C.glue o ∈ r.node ∧
    ∀ t ∈ inner, C.glue o ∉ t.node)
  (hout : ∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∉ r.node ∧ ∀ t ∈ inner, o ∉ t.node)
  (hD : D.IsPlateOf
    (r.node.filter (fun d => ∀ s ∈ inner, d ∉ s.node) : Finset (Fin C.size))
    (C.receivedPlates inner))
include hcol hsub hD

/-- The cells of the group are whole. -/
theorem node_closed_of_inner :
    (∀ d ∈ r.node, C.rot d ∈ r.node) ∧ (∀ d ∈ r.node, C.flip d ∈ r.node) ∧
      ∀ d ∈ r.node, C.next d ∈ r.node := by
  have key : ∀ g : Fin C.size → Fin C.size, (∀ d ∈ D.kept, g d ∈ D.kept) →
      (∀ s ∈ inner, ∀ d ∈ s.node, g d ∈ s.node) → ∀ d ∈ r.node, g d ∈ r.node := by
    intro g hk hi d hd
    by_cases h : ∃ s ∈ inner, d ∈ s.node
    · obtain ⟨s, hs, hd⟩ := h
      exact hsub s hs (hi s hs d hd)
    · have : d ∈ D.kept := hD.kept_eq.symm ▸
        Finset.mem_filter.2 ⟨hd, fun s hs hds => h ⟨s, hs, hds⟩⟩
      exact (Finset.mem_filter.1 (hD.kept_eq ▸ hk d this)).1
  have hrot := key C.rot D.rot_mem fun s hs => (hcol s hs).closed.1
  have hflip := key C.flip D.flip_mem fun s hs => (hcol s hs).closed.2
  exact ⟨hrot, hflip, fun d hd => hrot _ (hflip d hd)⟩

include hinner in
/-- **The group alone is a complex.** -/
theorem exists_plateData_node (hsc : C.HasSeparateCaps) (hV : C.IsProductSet V)
    (hM : C.HasClosedMarks) (hseam : ∀ d, C.mark d = true → C.kind d = .lake) :
    ∃ D₀ : (C.unglue hQ).PlateData, D₀.IsPlateOf r.node [] := by
  obtain ⟨hrot, hflip, hnext⟩ := node_closed_of_inner hcol hsub hD
  refine exists_plateData_nil hrot hflip fun (d : Fin C.size) hd => ?_
  by_cases hW : d ∈ C.chainDarts r.out
  · rw [glue_unglue, if_pos hW]
    exact hd
  rw [glue_unglue, if_neg hW]
  by_cases h : ∃ s ∈ inner, d ∈ s.node
  · obtain ⟨s, hs, hds⟩ := h
    obtain ⟨X, emb, out, -, hnode, hne, -, hg, -, hmap, -, -⟩ :=
      (hcol s hs).exists_capPart hsc hV hM hseam fun o ho =>
        ⟨(hinner s hs o ho).1, fun e => (hinner s hs o ho).2.2 s hs e⟩
    obtain ⟨x, rfl⟩ := (hnode d).1 hds
    by_cases hx : x ∈ X.quadDarts out
    · obtain ⟨u, hu, hx⟩ := mem_quadDarts.1 hx
      have ho : emb u ∈ s.out := hmap ▸ List.mem_map_of_mem hu
      obtain ⟨-, hr', hnot⟩ := hinner s hs _ ho
      have hk : C.kind (emb u) = .glued := by
        by_contra hne'
        exact hnot s hs ((C.glue_eq_self hne').symm ▸ (hinner s hs _ ho).1)
      have := fun n => (glue_next_iterate_mem_iff hnext hk n).2 hr'
      rcases hx with rfl | rfl | rfl | rfl
      · exact this 0
      · exact (hne _).symm ▸ this 1
      · exact (show emb (X.next (X.next u)) = _ by rw [hne, hne]) ▸ this 2
      · exact (show emb (X.next (X.next (X.next u))) = _ by rw [hne, hne, hne]) ▸ this 3
    · exact hsub s hs ((hnode _).2 ⟨_, (hg x hx).1⟩)
  have hK : d ∈ D.kept := hD.kept_eq.symm ▸
    Finset.mem_filter.2 ⟨hd, fun s hs hds => h ⟨s, hs, hds⟩⟩
  by_cases hc : ∃ x, D.IsCorner x d
  · obtain ⟨⟨i, j⟩, e, he, hje⟩ := hc
    obtain ⟨p, hp, hpe⟩ := hD.exists_plate i
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hpe i e (Perm.SameCycle.refl _ _) he)
    change C.next^[j] (C.glue o) = d at hje
    have hcs := (hcol s hs).closed
    have hk : C.kind (C.glue o) = .glued := by
      have hg : (C.unglue hQ).kind (C.glue o) = .glued := D.side_glued i _ he
      by_cases hoW : C.glue o ∈ C.chainDarts r.out
      · rw [kind_unglue_of_mem hQ hoW] at hg
        exact RegionKind.noConfusion hg
      · rwa [kind_unglue_of_not_mem hQ hoW] at hg
    rw [← hje]
    exact hsub s hs ((glue_next_iterate_mem_iff
      (fun x hx => (hcol s hs).next_mem hx) hk j).2 (by
        rw [C.glue_glue]; exact (hinner s hs o ho).1))
  · have := D.glue_mem d hK fun i e j he hje => hc ⟨(i, j), e, he, hje⟩
    rw [glue_unglue, if_neg hW] at this
    have h' : C.glue d ∈ r.node.filter fun d => ∀ s ∈ inner, d ∉ s.node := hD.kept_eq ▸ this
    exact (Finset.mem_filter.1 h').1

include hinner hout in
/-- **The group alone has the inner groups as parts that are caps**, and the rest with the inner
plates is it with their plates. -/
theorem exists_nodeSetting (hsc : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) (hM : C.HasClosedMarks)
    (hV : C.IsProductSet V) (hdisj : inner.Pairwise fun s t => Disjoint s.node t.node)
    {D₀ : (C.unglue hQ).PlateData} (hD₀ : D₀.IsPlateOf r.node [])
    {out₀ : List (Fin ((C.unglue hQ).plated D₀).size)}
    {out : List (Fin ((C.unglue hQ).plated D).size)}
    (hfor₀ : List.Forall₂ (fun o u => ∃ h, u = D₀.dartNumber (.old ⟨o, h⟩)) r.out out₀)
    (hfor : List.Forall₂ (fun o u => ∃ h, u = D.dartNumber (.old ⟨o, h⟩)) r.out out) :
    ∃ (D' : ((C.unglue hQ).plated D₀).PlateData)
      (e : Fin (((C.unglue hQ).plated D₀).plated D').size ≃ Fin ((C.unglue hQ).plated D).size)
      (S : ((C.unglue hQ).plated D₀).CollapseSetting D'), IsRelabelling e ∧
        (∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) ∧ (∀ o ∈ out₀, o ∈ D'.kept) ∧
        (out₀.map S.old).map e = out := by
  have hK : ∀ d : Fin C.size, d ∈ D.kept ↔ d ∈ r.node ∧ ∀ s ∈ inner, d ∉ s.node := fun d => by
    rw [hD.kept_eq]
    exact Finset.mem_filter
  classical
  obtain ⟨g, hg, hgS, -, hgold⟩ := D₀.exists_isPartMap_nil hD₀
  have hrange : ∀ d ∈ r.node, ∃ u, g u = d := fun d hd =>
    ⟨D₀.dartNumber (.old ⟨d, hD₀.kept_eq.symm ▸ hd⟩), hgold _⟩
  obtain ⟨D', e, he, hmem, heold, hrows⟩ := hg.exists_pullback D fun d hd =>
    hrange d ((hK d).1 hd).1
  obtain ⟨-, -, hnext⟩ := node_closed_of_inner hcol hsub hD
  have hkindW : ∀ o ∈ r.out, C.kind o = .glued := fun o ho => hQ.kind o <| by
    simp only [chainDarts, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
    exact .inl ⟨o, ho, List.mem_cons_self⟩
  have hoffW : ∀ s ∈ inner, ∀ d ∈ s.node, d ∉ C.chainDarts r.out := fun s hs d hd =>
    notMem_chainDarts_of_inner hnext (hsub s hs) (fun x hx => (hcol s hs).next_mem hx)
      (fun o ho => ⟨(hout o ho).2.1, (hout o ho).2.2 s hs⟩) hkindW hd
  have hlists : ∀ l : List (Fin C.size), (∀ d ∈ l, d ∈ r.node) →
      ∃ l' : List (Fin ((C.unglue hQ).plated D₀).size), l'.map g = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons d l ih =>
      intro hl
      obtain ⟨u, hu⟩ := hrange d (hl d List.mem_cons_self)
      obtain ⟨l', hl'⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      exact ⟨u :: l', List.map_cons.trans (congrArg₂ List.cons hu hl')⟩
  have houts : ∀ s : {s // s ∈ inner}, ∃ l' : List (Fin ((C.unglue hQ).plated D₀).size),
      l'.map g = s.1.out := fun s =>
    hlists _ fun o ho => hsub _ s.2 (hinner _ s.2 o ho).1
  choose out' hout' using houts
  let rec' : {s // s ∈ inner} → ((C.unglue hQ).plated D₀).CapRecord := fun s =>
    ⟨Finset.univ.filter fun x => g x ∈ s.1.node, out' s, s.1.lakes⟩
  let rs := inner.attach.map rec'
  have hkept : ((C.unglue hQ).plated D₀).keptDarts rs = D'.kept := by
    ext x
    rw [hmem, mem_keptDarts]
    refine Iff.trans ?_ (hK (g x)).symm
    simp only [rs, rec', List.forall_mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hgS x, fun s hs => h ⟨s, hs⟩ (List.mem_attach _ _)⟩,
      fun h s _ => h.2 s.1 s.2⟩
  have hplates : (((C.unglue hQ).plated D₀).receivedPlates rs).map
      (fun p => (p.1.map g, p.2)) = C.receivedPlates inner := by
    have hpt : ∀ s : {s // s ∈ inner},
        ((rec' s).out.map ((C.unglue hQ).plated D₀).glue).map g = s.1.out.map C.glue := fun s => by
      refine List.map_map.trans ((List.map_congr_left fun x hx => ?_).trans
        (List.map_map.symm.trans (congrArg (List.map C.glue) (hout' s))))
      have hxs : g x ∈ s.1.out := hout' s ▸ List.mem_map_of_mem hx
      refine (hg.glue x).symm.trans ?_
      exact (glue_unglue hQ _).trans (if_neg (hoffW _ s.2 _ (hinner _ s.2 _ hxs).1))
    simp only [receivedPlates, rs, List.map_map]
    refine Eq.trans ?_ List.attach_map_val
    exact List.map_congr_left fun s _ => Prod.ext (hpt s) rfl
  have hD' : D'.IsPlateOf (((C.unglue hQ).plated D₀).keptDarts rs)
      (((C.unglue hQ).plated D₀).receivedPlates rs) := by
    have hinj : Function.Injective fun row : Option _ × ℕ × Bool => (row.1.map g, row.2) :=
      fun a b hab => by
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext (Option.map_injective hg.injective hab.1) hab.2
    refine ⟨hkept.symm, List.map_injective_iff.2 hinj ?_⟩
    rw [hrows, hD.rows_eq]
    exact (congrArg (plateRows 0) hplates).symm.trans (plateRows_map g _ 0)
  obtain ⟨S, hcap⟩ := exists_collapseSetting_of_parts (rs := rs)
    (by
      refine List.pairwise_map.2 ?_
      have := List.pairwise_map.1 (inner.attach_map_subtype_val.symm ▸ hdisj)
      refine this.imp fun {s t} hst => Finset.disjoint_left.2 fun x hx hx' => ?_
      exact Finset.disjoint_left.1 hst (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2)
    (fun q hq => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
      obtain ⟨X, emb, out, -, -, -, -, -, -, hmap, -, hc⟩ :=
        (hcol _ s.2).exists_capPart hsc hV hM hseam fun o ho =>
          ⟨(hinner _ s.2 o ho).1, fun e => (hinner _ s.2 o ho).2.2 _ s.2 e⟩
      intro e
      have e' : out' s = [] := e
      have := hout' s
      rw [e', List.map_nil, ← hmap] at this
      exact hc.chain.ne_nil (List.map_eq_nil_iff.1 this.symm))
    (fun q hq => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
      obtain ⟨X, emb, outX, hinj, hnode, hn, hf, hgl, hmk, hmap, hMX, hc⟩ :=
        (hcol _ s.2).exists_capPart hsc hV hM hseam fun o ho =>
          ⟨(hinner _ s.2 o ho).1, fun e => (hinner _ s.2 o ho).2.2 _ s.2 e⟩
      have hin : ∀ x, emb x ∈ s.1.node := fun x => (hnode _).2 ⟨x, rfl⟩
      have hoff : ∀ x, emb x ∉ C.chainDarts r.out := fun x => hoffW _ s.2 _ (hin x)
      choose j hj using fun x => hrange (emb x) (hsub _ s.2 (hin x))
      refine ⟨X, j, outX, fun a b hab => hinj (by rw [← hj a, hab, hj b]), fun d => ?_,
        fun x => hg.injective ?_, fun x => hg.injective ?_, fun x hx => ⟨hg.injective ?_, ?_⟩,
        fun x hx hm => ?_, ?_, hMX, hc⟩
      · simp only [rec', Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hd => ?_, ?_⟩
        · obtain ⟨x, hx⟩ := (hnode _).1 hd
          exact ⟨x, hg.injective ((hj x).trans hx)⟩
        · rintro ⟨x, rfl⟩
          exact (hj x).symm ▸ hin x
      · rw [← hg.next, hj, hj]
        exact hn x
      · rw [← hg.flip, hj, hj]
        exact hf x
      · rw [← hg.glue, hj, hj, glue_unglue, if_neg (hoff x)]
        exact (hgl x hx).1
      · rw [← hg.kind, hj, kind_unglue_of_not_mem hQ (hoff x)]
        exact (hgl x hx).2
      · rw [← hg.mark, hj, mark_emb_unglue hQ hf (fun y hy => (hgl y hy).1) hc.chain.kind hoff
          hx hm]
        exact hmk x hx hm
      · exact List.map_injective_iff.2 hg.injective (List.map_map.trans
          ((congrArg (List.map · outX) (funext hj)).trans (hmap.trans (hout' s).symm))))
    hD'
  have hpair : List.Forall₂ (fun u v => u ∈ D'.kept ∧ e (S.old u) = v) out₀ out := by
    refine (List.forall₂_iff_get).2 ⟨hfor₀.length_eq.symm.trans hfor.length_eq, fun i h₁ h₂ => ?_⟩
    have h₀ : i < r.out.length := lt_of_lt_of_eq h₁ hfor₀.length_eq.symm
    obtain ⟨ho, eu⟩ := (List.forall₂_iff_get.1 hfor₀).2 i h₀ h₁
    obtain ⟨ho', ev⟩ := (List.forall₂_iff_get.1 hfor).2 i h₀ h₂
    have hgu : g (out₀.get ⟨i, h₁⟩) = r.out.get ⟨i, h₀⟩ :=
      (congrArg g eu).trans (hgold _)
    have hgk : g (out₀.get ⟨i, h₁⟩) ∈ D.kept := hgu.symm ▸ ho'
    refine ⟨(hmem _).2 hgk, ?_⟩
    rw [S.old_of_mem ((hmem _).2 hgk), heold _ _ hgk, ev]
    exact congrArg D.dartNumber (congrArg _ (Subtype.ext hgu))
  refine ⟨D', e, S, he, hcap, fun o ho => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ho
    exact ((List.forall₂_iff_get.1 hpair).2 i i.2 (lt_of_lt_of_eq i.2 hpair.length_eq)).1
  · rw [List.map_map]
    exact List.forall₂_eq_eq_eq.subst (motive := fun R => R (out₀.map (e ∘ S.old)) out)
      (List.forall₂_map_left_iff.2 (hpair.imp fun u v h => h.2))

end node

/-- Vertices with plates are regular where the plates end at open edges and the other glued regions
have open sides. -/
theorem PlateData.hasRegularVertices_plated (D : C.PlateData) (hc : C.IsVertexCapped)
    (hopen : ∀ d, C.kind d = .glued → ∃ x, (x = d ∨ x = C.next (C.glue d)) ∧
      C.kind (C.flip x) ≠ .glued ∧ C.kind (C.flip (C.glue x)) ≠ .glued)
    (hend : ∀ i d, D.side i = some d →
      C.kind (C.flip d) ≠ .glued ∧ C.kind (C.flip (C.next (C.next d))) ≠ .glued) :
    (C.plated D).HasRegularVertices := by
  have hsucc : ∀ j : Fin 4, ¬(j = 0 ∨ j = 2) →
      (j - 1 = 0 ∨ j - 1 = 2) ∧ (j + 1 = 0 ∨ j + 1 = 2) := by decide
  have hside : ∀ {i : Fin D.sides} {j : Fin 4} {c : Fin C.size}, D.IsCorner (i, j) c →
      (j = 0 ∨ j = 2) → D.plateKind (D.plateFlip (.side (i, j))) ≠ .glued ∧
        C.kind (C.flip c) ≠ .glued := fun {i j c} h hj => by
    obtain ⟨d, hd, rfl⟩ := h
    rcases hj with rfl | rfl
    · exact ⟨nofun, (hend i d hd).1⟩
    · exact ⟨nofun, (hend i d hd).2⟩
  refine (PlateData.isVertexCapped_plated hc).hasRegularVertices fun z hz => ?_
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  simp only [PlateData.plated_kind_apply] at hz
  suffices ∃ x, (x = u ∨ x = D.plateNext (D.plateGlue u)) ∧
      D.plateKind (D.plateFlip x) ≠ .glued ∧
      D.plateKind (D.plateFlip (D.plateGlue x)) ≠ .glued by
    obtain ⟨x, hx, h₁, h₂⟩ := this
    refine ⟨D.dartNumber x, hx.imp (congrArg _) fun e => ?_, ?_, ?_⟩
    · rw [PlateData.plated_glue_apply, PlateData.plated_next_apply, e]
    · rwa [PlateData.plated_flip_apply, PlateData.plated_kind_apply]
    · rwa [PlateData.plated_glue_apply, PlateData.plated_flip_apply, PlateData.plated_kind_apply]
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
  · by_cases h : ∃ p, D.IsCorner p d
    · obtain ⟨⟨i, j⟩, hp⟩ := h
      rw [D.plateGlue_corner hp]
      by_cases hj : j = 0 ∨ j = 2
      · refine ⟨_, .inl rfl, (hside hp hj).2, ?_⟩
        rw [D.plateGlue_corner hp]
        exact (hside hp hj).1
      · obtain ⟨e, he, -⟩ := id hp
        have hp' : D.IsCorner (i, j - 1) (C.next^[(j - 1 : Fin 4)] e) := ⟨e, he, rfl⟩
        have hj' := (hsucc j hj).1
        refine ⟨.side (i, j - 1), .inr rfl, (hside hp' hj').1, ?_⟩
        rw [D.plateGlue_side hp']
        exact (hside hp' hj').2
    · obtain ⟨x, hx, h₁, h₂⟩ := hopen d hz
      rw [D.plateGlue_old hd h]
      rcases hx with rfl | rfl
      · exact ⟨_, .inl rfl, h₁, by rw [D.plateGlue_old hd h]; exact h₂⟩
      · have hg := D.glue_mem _ hd fun i e j he hc => h ⟨(i, j), e, he, hc⟩
        have h' : ¬ ∃ p, D.IsCorner p (C.next (C.glue d)) := fun e =>
          D.not_exists_isCorner_glue hd (PlateData.exists_isCorner_of_next e)
        exact ⟨.old ⟨_, D.next_mem hg⟩, .inr rfl, h₁, by rw [D.plateGlue_old _ h']; exact h₂⟩
  · rcases D.exists_isCorner_or_none (i, j) with ⟨c, hp⟩ | hn
    · rw [D.plateGlue_side hp]
      by_cases hj : j = 0 ∨ j = 2
      · refine ⟨_, .inl rfl, (hside hp hj).1, ?_⟩
        rw [D.plateGlue_side hp]
        exact (hside hp hj).2
      · have hj' := (hsucc j hj).2
        have hp' := hp.next
        refine ⟨.old ⟨C.next c, hp'.mem⟩, .inr rfl, (hside hp' hj').2, ?_⟩
        rw [D.plateGlue_corner hp']
        exact (hside hp' hj').1
    · simp [PlateData.plateKind, hn] at hz
  · cases hz

/-- **A group is a cap with plates in place of the groups inside it exactly when it is one.** -/
theorem isCap_node_iff (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) (hsc : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) (hM : C.HasClosedMarks)
    (hV : C.IsProductSet V) {r : C.CapRecord} {inner : List C.CapRecord}
    (hdisj : inner.Pairwise fun s t => Disjoint s.node t.node)
    (hsub : ∀ s ∈ inner, s.node ⊆ r.node) (hcol : ∀ s ∈ inner, C.IsCollapsible V s)
    (hinner : ∀ s ∈ inner, ∀ o ∈ s.out, o ∈ s.node ∧ C.glue o ∈ r.node ∧
      ∀ t ∈ inner, C.glue o ∉ t.node)
    (hout : ∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∉ r.node ∧ ∀ t ∈ inner, o ∉ t.node)
    {hQ : C.IsUngluable (C.chainDarts r.out)} {D : (C.unglue hQ).PlateData}
    {out : List (Fin ((C.unglue hQ).plated D).size)}
    (hD : D.IsPlateOf
      (r.node.filter (fun d => ∀ s ∈ inner, d ∉ s.node) : Finset (Fin C.size))
      (C.receivedPlates inner))
    (hfor : List.Forall₂ (fun o u => ∃ h, u = D.dartNumber (.old ⟨o, h⟩)) r.out out) :
    ((C.unglue hQ).plated D).IsCap out r.lakes ↔
      ∃ (D₀ : (C.unglue hQ).PlateData) (out₀ : List (Fin ((C.unglue hQ).plated D₀).size)),
        D₀.IsPlateOf r.node [] ∧
        List.Forall₂ (fun o u => ∃ h, u = D₀.dartNumber (.old ⟨o, h⟩)) r.out out₀ ∧
        ((C.unglue hQ).plated D₀).IsCap out₀ r.lakes := by
  have hregD : ((C.unglue hQ).plated D).HasRegularVertices := by
    refine D.hasRegularVertices_plated (hc.unglue hQ)
      (fun d hd => hQ.exists_open_side_unglue hs hc hd) fun i d hd => ?_
    obtain ⟨p, hp, hpd⟩ := hD.exists_plate i
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hpd i d (Perm.SameCycle.refl _ _) hd)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ho
    obtain ⟨hg, hrim, he₀, he₂, -⟩ := (hcol s hs').kinds_beyond hs
      (fun x hx => ⟨hseam x hx, hseam _ ((C.mark_flip x).trans hx)⟩) hV hm
    obtain ⟨-, g₂, -, -⟩ := glue_quad hg hrim
    have hg₂ : C.kind (C.next (C.next s.out[m])) = .glued := by
      simp only [next_apply, C.kind_next, hg]
    refine ⟨kind_unglue_ne ?_, kind_unglue_ne ?_⟩
    · change C.kind (C.flip (C.glue s.out[m])) ≠ .glued
      rw [hs _ hg, he₀]
      exact nofun
    · change C.kind (C.flip (C.next (C.next (C.glue s.out[m])))) ≠ .glued
      rw [← g₂, hs _ hg₂, he₂]
      exact nofun
  have main : ∀ {D₀ : (C.unglue hQ).PlateData}
      {out₀ : List (Fin ((C.unglue hQ).plated D₀).size)}, D₀.IsPlateOf r.node [] →
      List.Forall₂ (fun o u => ∃ h, u = D₀.dartNumber (.old ⟨o, h⟩)) r.out out₀ →
      (((C.unglue hQ).plated D).IsCap out r.lakes ↔
        ((C.unglue hQ).plated D₀).IsCap out₀ r.lakes) := by
    intro D₀ out₀ hD₀ hfor₀
    obtain ⟨D', e, S, he, hcap, hkept, hmap⟩ :=
      exists_nodeSetting hcol hsub hinner hout hD hsc hseam hM hV hdisj hD₀ hfor₀ hfor
    have hreg₀ := D₀.hasRegularVertices_plated (hc.unglue hQ)
      (fun d hd => hQ.exists_open_side_unglue hs hc hd) fun i =>
        absurd i.2 (by simp [hD₀.sides_eq_zero])
    have hmapE : IsPartMap e := ⟨e.injective, he.rot, he.flip, he.glue, he.kind, he.mark⟩
    rw [← S.isCap_old_iff hcap hkept hreg₀ (hmapE.hasRegularVertices hregD), ← hmap]
    refine ⟨fun h => ?_, he.isCap⟩
    have := he.symm.isCap h
    rwa [List.map_map, Equiv.symm_comp_self, List.map_id] at this
  refine ⟨fun h => ?_, fun ⟨D₀, out₀, hD₀, hfor₀, h⟩ => (main hD₀ hfor₀).2 h⟩
  obtain ⟨D₀, hD₀⟩ := exists_plateData_node hcol hsub hinner hD hsc hV hM hseam
  have hlist : ∀ l : List (Fin C.size), (∀ o ∈ l, o ∈ r.node) →
      ∃ l₀, List.Forall₂ (fun o u => ∃ h, u = D₀.dartNumber (.old ⟨o, h⟩)) l l₀ := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], .nil⟩
    | cons o l ih =>
      intro hl
      obtain ⟨l₀, hl₀⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      exact ⟨_ :: l₀, .cons ⟨hD₀.kept_eq.symm ▸ hl o List.mem_cons_self, rfl⟩ hl₀⟩
  obtain ⟨out₀, hfor₀⟩ := hlist r.out fun o ho => (hout o ho).1
  exact ⟨D₀, out₀, hD₀, hfor₀, (main hD₀ hfor₀).1 h⟩

end NormalSurfaces.Knottedness.PatternedComplex
