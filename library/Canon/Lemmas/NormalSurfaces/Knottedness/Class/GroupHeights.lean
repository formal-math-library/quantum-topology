/-
Heights on the groups of a collapse list.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CollapseGroups

/-!
# Heights on the groups of a collapse list

A glued dart of a group stays in the group, or it is on the chain and leads to a kept cell at the
side of the plate of the group. So the values of a height of a plated complex at the two ends of
each plate extend over the groups without jumps inside them.

## Main results

* `PatternedComplex.IsCollapseList.mem_quadDarts_of_glue_not_mem`.
* `PatternedComplex.IsCollapseList.exists_groupHeights`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

namespace IsCollapseList

variable {V : Finset (Fin C.size)} {rs : List C.CapRecord} {D : C.PlateData}
  (h : C.IsCollapseList V rs) (hs : C.HasSteadyBridges) (hcap : C.IsVertexCapped)
  (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
  (hV : C.IsProductSet V) (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs))

include h hs hm hV in
/-- An unglued dart of a group is on its chain, and is glued out of it. -/
theorem mem_quadDarts_of_mem_chainDarts {k : ℕ} (hk : k < rs.length) {d : Fin C.size}
    (hd : d ∈ rs[k].node) (hdW : d ∈ C.chainDarts rs[k].out) :
    d ∈ C.quadDarts rs[k].out ∧ C.glue d ∉ rs[k].node := by
  have key : ∀ x ∈ C.quadDarts rs[k].out, x ∈ rs[k].node ∧ C.glue x ∉ rs[k].node := fun x hx => by
    obtain ⟨o, ho, hx⟩ := mem_quadDarts.1 hx
    exact (h.chain_region hs hm hV hk ho).2.2.2 x (mem_quadDarts.2 ⟨o, by simp, hx⟩)
  rcases Finset.mem_union.1 hdW with hd' | hd'
  · exact ⟨List.mem_toFinset.1 hd', (key d (List.mem_toFinset.1 hd')).2⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hd'
    exact absurd hd (key y (List.mem_toFinset.1 hy)).2

include h hs hm hV in
/-- A dart of a group that is glued out of it is on its chain. -/
theorem mem_quadDarts_of_glue_not_mem {k : ℕ} (hk : k < rs.length) {d : Fin C.size}
    (hd : d ∈ rs[k].node) (hgd : C.glue d ∉ rs[k].node) : d ∈ C.quadDarts rs[k].out := by
  obtain ⟨hQ, E, -, hE, -, -⟩ := h.collapsible _ (List.getElem_mem hk)
  by_cases hdW : d ∈ C.chainDarts rs[k].out
  · exact (h.mem_quadDarts_of_mem_chainDarts hs hm hV hk hd hdW).1
  refine absurd ?_ hgd
  rw [← (glue_unglue hQ d).trans (if_neg hdW), ← hE.kept_eq]
  refine E.glue_mem d (hE.kept_eq.symm ▸ hd) fun m c j _ _ => ?_
  obtain ⟨p, hp, -⟩ := hE.exists_plate m
  simp at hp

include h hs hm hV hD in
/-- A glued dart outside the kept cells stays in its group or leads to a kept cell. -/
theorem glue_mem_node_or_kept {k : ℕ} (hk : k < rs.length) {d : Fin C.size}
    (hd : d ∈ rs[k].node) : C.glue d ∈ rs[k].node ∨ C.glue d ∈ D.kept := by
  refine or_iff_not_imp_left.2 fun hgd => ?_
  obtain ⟨o, ho, hx⟩ :=
    mem_quadDarts.1 (h.mem_quadDarts_of_glue_not_mem hs hm hV hk hd hgd)
  have hgo : C.glue o ∈ D.kept := hD.kept_eq.symm ▸ glue_out_mem hD (List.getElem_mem hk) ho
  obtain ⟨hg, hrim, -⟩ := h.chain_region hs hm hV hk ho
  obtain ⟨q₁, q₂, q₃, -⟩ := glue_quad hg hrim
  rcases hx with rfl | rfl | rfl | rfl
  · exact hgo
  · exact q₁ ▸ D.next_mem (D.next_mem (D.next_mem hgo))
  · exact q₂ ▸ D.next_mem (D.next_mem hgo)
  · exact q₃ ▸ D.next_mem hgo

include h hs hcap hm hV in
/-- **A group takes any values at the ends of its chain**, as a height on its darts. -/
theorem exists_groupHeight {A : Type*} {k : ℕ} (hk : k < rs.length) {a b : A}
    (hab : (rs[k].lakes : ℕ) ≠ 0 → a = b) : ∃ g : Fin C.size → A,
      (∀ d ∈ rs[k].node, g (C.rot d) = g d ∧ (C.kind d ≠ .glued → g (C.next d) = g d) ∧
        (C.kind d = .glued → C.glue d ∈ rs[k].node → g (C.next (C.glue d)) = g d)) ∧
      ∀ o ∈ rs[k].out, g o = a ∧ g (C.next o) = a ∧ g (C.next (C.next o)) = b ∧
        g (C.next (C.next (C.next o))) = b := by
  classical
  obtain ⟨hQ, E, G, hE, hrot, hglue, hfree, hval⟩ :=
    (h.collapsible _ (List.getElem_mem hk)).exists_nodeHeight hs hcap hV hab
  let g : Fin C.size → A := fun d => if hd : d ∈ E.kept then G (.old ⟨d, hd⟩) else a
  have hg : ∀ d : Fin C.size, ∀ hd : d ∈ E.kept, g d = G (.old ⟨d, hd⟩) := fun d hd => dif_pos hd
  refine ⟨g, fun d hd => ⟨?_, fun hfd => ?_, fun hgl hgd => ?_⟩, fun o ho => ?_⟩
  all_goals try have hd' : d ∈ E.kept := hE.kept_eq.symm ▸ hd
  · refine ((hg (C.rot d) (E.rot_mem d hd')).trans ?_).trans (hg d hd').symm
    refine Eq.trans ?_ (hrot (.old ⟨d, hd'⟩))
    exact congrArg (fun u => G (.old u)) (Subtype.ext (C.next_flip d).symm)
  · refine ((hg (C.next d) (E.next_mem hd')).trans ?_).trans (hg d hd').symm
    exact hfree (.old ⟨d, hd'⟩) (kind_unglue_ne hfd) fun y hy => by
      cases PlateData.PlateDart.old.inj hy
      exact hfd
  · have hdW : d ∉ C.chainDarts rs[k].out := fun e =>
      (h.mem_quadDarts_of_mem_chainDarts hs hm hV hk hd e).2 hgd
    have hgd' : C.glue d ∈ E.kept := hE.kept_eq.symm ▸ hgd
    have hx : ¬ ∃ x, E.IsCorner x d := fun ⟨x, _⟩ => by
      obtain ⟨p, hp, -⟩ := hE.exists_plate x.1
      simp at hp
    have e := hglue (.old ⟨d, hd'⟩) ((kind_unglue_of_not_mem hQ hdW).trans hgl)
    rw [E.plateGlue_old hd' hx] at e
    refine ((hg (C.next (C.glue d)) (E.next_mem hgd')).trans ?_).trans (hg d hd').symm
    refine Eq.trans ?_ e
    exact congrArg (fun u => G (.old u))
      (Subtype.ext (congrArg C.next ((glue_unglue hQ d).trans (if_neg hdW)).symm))
  · have hq : ∀ x, x = o ∨ x = C.next o ∨ x = C.next (C.next o) ∨
        x = C.next (C.next (C.next o)) → x ∈ E.kept := fun x hx =>
      hE.kept_eq.symm ▸
        ((h.chain_region hs hm hV hk ho).2.2.2 x (mem_quadDarts.2 ⟨o, by simp, hx⟩)).1
    obtain ⟨g₀, g₁, g₂, g₃⟩ := hval o ho (hq _ (.inl rfl)) (hq _ (.inr (.inl rfl)))
      (hq _ (.inr (.inr (.inl rfl)))) (hq _ (.inr (.inr (.inr rfl))))
    exact ⟨(hg o _).trans g₀, (hg (C.next o) _).trans g₁, (hg (C.next (C.next o)) _).trans g₂,
      (hg (C.next (C.next (C.next o))) _).trans g₃⟩

include h hs hcap hm hV hD in
/-- **The heights of the plates extend over the groups**: a height of the darts that is given on
the kept cells and at the regions glued to plates, constant at corners and round regions without
gluing, and without jumps inside groups. Of the height of the plates only constancy at corners and
along lakes is used. -/
theorem exists_groupHeights {A : Type*} {H : Fin (C.plated D).size → A}
    (hrot : ∀ z, H ((C.plated D).rot z) = H z)
    (hlake : ∀ z, (C.plated D).kind z = .lake → H ((C.plated D).next z) = H z) :
    ∃ f : Fin C.size → A,
      (∀ d (hd : d ∈ D.kept), f d = H (D.dartNumber (.old ⟨d, hd⟩))) ∧
      (∀ x c, D.IsCorner x c → f (C.glue c) = H (D.dartNumber (.side x))) ∧
      ∀ d, d ∉ D.kept → f (C.rot d) = f d ∧ (C.kind d ≠ .glued → f (C.next d) = f d) ∧
        (C.kind d = .glued → C.glue d ∉ D.kept → f (C.next (C.glue d)) = f d) := by
  classical
  -- the ends of the plate of each group
  have hends : ∀ k : Fin rs.length, ∃ i₀ : Fin D.sides,
      ((rs[k.1].lakes : ℕ) ≠ 0 →
        H (D.dartNumber (.cover i₀ false)) = H (D.dartNumber (.cover i₀ true))) ∧
      ∀ o ∈ rs[k.1].out, ∃ m, D.IsCorner (m, 0) (C.glue o) ∧
        D.IsCorner (m, 3) (C.glue (C.next o)) ∧ D.IsCorner (m, 2) (C.glue (C.next (C.next o))) ∧
        D.IsCorner (m, 1) (C.glue (C.next (C.next (C.next o)))) ∧
        H (D.dartNumber (.side (m, 0))) = H (D.dartNumber (.cover i₀ false)) ∧
        H (D.dartNumber (.side (m, 3))) = H (D.dartNumber (.cover i₀ false)) ∧
        H (D.dartNumber (.side (m, 2))) = H (D.dartNumber (.cover i₀ true)) ∧
        H (D.dartNumber (.side (m, 1))) = H (D.dartNumber (.cover i₀ true)) := fun k => by
    obtain ⟨i₀, hall, hnone⟩ := hD.exists_cycle
      (p := (rs[k.1].out.map C.glue, (rs[k.1].lakes : ℕ)))
      (List.mem_map_of_mem (List.getElem_mem k.2))
      (List.map_eq_nil_iff.not.2 (h.out_ne_nil k.2))
    obtain ⟨hsides, hcyc, hlk⟩ := PlateData.side_heights (D := D)
      (G := fun u => H (D.dartNumber u))
      (fun u => by rw [← PlateData.plated_rot_apply, hrot]) fun u hu hku => by
        rw [← PlateData.plated_next_apply]
        refine hlake _ ((PlateData.plated_kind_apply u).trans ?_)
        rcases u with d | x | ⟨i, b⟩
        · exact absurd rfl (hu d)
        · revert hku
          simp only [PlateData.plateKind]
          split_ifs <;> simp
        · rfl
    refine ⟨i₀, fun hl => ?_, fun o ho => ?_⟩
    · obtain ⟨m, hcm, hsm⟩ := hnone hl
      exact ((hcyc i₀ m hcm).1.trans (hlk m hsm)).trans (hcyc i₀ m hcm).2.symm
    · obtain ⟨m, hcm, hsm⟩ := hall _ (List.mem_map_of_mem ho)
      obtain ⟨hg, hrim, -⟩ := h.chain_region hs hm hV k.2 ho
      obtain ⟨q₁, q₂, q₃, -⟩ := glue_quad hg hrim
      obtain ⟨s₀, s₃, s₁, s₂⟩ := hsides m
      obtain ⟨c₀, c₁⟩ := hcyc i₀ m hcm
      exact ⟨m, ⟨_, hsm, rfl⟩, ⟨_, hsm, q₁.symm⟩, ⟨_, hsm, q₂.symm⟩, ⟨_, hsm, q₃.symm⟩,
        s₀.trans c₀.symm, s₃.trans c₀.symm, s₂.trans c₁.symm, s₁.trans c₁.symm⟩
  choose i₀ hab hchain using hends
  choose g hg hgval using fun k : Fin rs.length =>
    h.exists_groupHeight hs hcap hm hV k.2 (a := H (D.dartNumber (.cover (i₀ k) false)))
      (b := H (D.dartNumber (.cover (i₀ k) true))) (hab k)
  have hnode : ∀ d, d ∉ D.kept → ∃ k : Fin rs.length, d ∈ rs[k.1].node := fun d hd => by
    rw [hD.kept_eq, mem_keptDarts] at hd
    push Not at hd
    obtain ⟨r, hr, hdr⟩ := hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
    exact ⟨⟨k, hk⟩, hdr⟩
  let f : Fin C.size → A := fun d => if hd : d ∈ D.kept then H (D.dartNumber (.old ⟨d, hd⟩))
    else g (hnode d hd).choose d
  have hfg : ∀ (k : Fin rs.length) d, d ∈ rs[k.1].node → f d = g k d := fun k d hd => by
    have hn : d ∉ D.kept := fun e =>
      mem_keptDarts.1 (hD.kept_eq ▸ e) _ (List.getElem_mem k.2) hd
    simp only [f, dif_neg hn, show (hnode d hn).choose = k from
      Fin.ext (h.eq_of_mem_node (hnode d hn).choose.2 k.2 (hnode d hn).choose_spec hd)]
  refine ⟨f, fun d hd => dif_pos hd, fun x c hx => ?_, fun d hd => ?_⟩
  · obtain ⟨e, he, hec⟩ := id hx
    have hn : C.glue c ∉ D.kept := hec ▸ D.glue_side_not_mem x.1 e x.2 he
    obtain ⟨k, hk⟩ := hnode _ hn
    have hgc : C.glue (C.glue c) ∉ rs[k.1].node := fun e => by
      rw [C.glue_glue] at e
      exact mem_keptDarts.1 (hD.kept_eq ▸ hx.mem) _ (List.getElem_mem k.2) e
    obtain ⟨o, ho, hq⟩ :=
      mem_quadDarts.1 (h.mem_quadDarts_of_glue_not_mem hs hm hV k.2 hk hgc)
    obtain ⟨m, c₀, c₃, c₂, c₁, s₀, s₃, s₂, s₁⟩ := hchain k o ho
    obtain ⟨v₀, v₁, v₂, v₃⟩ := hgval k o ho
    have key : ∀ y t, D.IsCorner (m, t) (C.glue y) → C.glue c = y → x = (m, t) :=
      fun y t hy e => hx.unique (by rwa [← e, C.glue_glue] at hy)
    rw [hfg k _ hk]
    rcases hq with e | e | e | e
    · rw [key _ _ c₀ e, e, v₀, s₀]
    · rw [key _ _ c₃ e, e, v₁, s₃]
    · rw [key _ _ c₂ e, e, v₂, s₂]
    · rw [key _ _ c₁ e, e, v₃, s₁]
  · obtain ⟨k, hk⟩ := hnode d hd
    obtain ⟨hgrot, hfree, hglue⟩ := hg k d hk
    have hn := h.node_closed k.2
    refine ⟨by rw [hfg k d hk, hfg k _ (hn.1 d hk), hgrot],
      fun hdg => by rw [hfg k d hk, hfg k _ ((hn.2.2 d).2 hk), hfree hdg], fun hdg hgk => ?_⟩
    have hgn := (h.glue_mem_node_or_kept hs hm hV hD k.2 hk).resolve_right hgk
    rw [hfg k d hk, hfg k _ ((hn.2.2 _).2 hgn), hglue hdg hgn]

end IsCollapseList

end NormalSurfaces.Knottedness.PatternedComplex
