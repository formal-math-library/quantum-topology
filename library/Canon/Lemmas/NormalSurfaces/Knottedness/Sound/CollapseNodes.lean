/-
The groups of a collapse list as parts with the shapes of plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CollapseGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafGroup
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.UnglueVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.EmbeddedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapShape
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseSetting
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Contraction
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ProductCap

/-!
# The groups of a collapse list

A group that may be collapsed, with its chain unglued, is a complex of its own whose darts are
those of the group; it is a cap. So the groups of a collapse list and the listed plates are parts
with the shapes of plates and plates for them.

## Main results

* `PatternedComplex.IsCollapsible.exists_part`: the complex of one group, by
  `PatternedComplex.IsCollapsible.exists_capPart` a cap.
* `PatternedComplex.exists_collapseSetting_of_parts`: parts that are caps as a setting.
* `Knottedness.exists_blocks_plateRows`: the blocks of listed plates.
* `PatternedComplex.PlateData.IsPlateOf.exists_index`: the sides of listed plates, block by block.
* `PatternedComplex.IsPartMap.hasClosedMarks`: in a part no line of marks ends.
* `PatternedComplex.IsCollapseList.exists_collapseSetting`: the groups as parts that are caps.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- **The blocks of listed plates**: one after the other, each row in one of them. -/
theorem exists_blocks_plateRows {α : Type*} :
    ∀ (ps : List (List α × ℕ)) (start : ℕ), ∃ off : Fin ps.length → ℕ,
      (∀ k m, m < (ps.get k).1.length + (ps.get k).2 → (plateRows start ps)[off k + m]? =
        some ((ps.get k).1[m]?, start + off k + (m + 1) % ((ps.get k).1.length + (ps.get k).2),
          decide ((ps.get k).2 = 2) && decide (m = (ps.get k).1.length))) ∧
      (∀ i < (plateRows start ps).length, ∃ k m,
        m < (ps.get k).1.length + (ps.get k).2 ∧ i = off k + m) ∧
      ∀ k l m m', m < (ps.get k).1.length + (ps.get k).2 →
        m' < (ps.get l).1.length + (ps.get l).2 → off k + m = off l + m' → k = l ∧ m = m'
  | [], _ => ⟨fun k => k.elim0, fun k => k.elim0, fun i hi => by simp [plateRows] at hi,
      fun k => k.elim0⟩
  | r :: rs, start => by
    obtain ⟨off, hrow, hcov, hinj⟩ := exists_blocks_plateRows rs (start + (r.1.length + r.2))
    have hlen : (capRows start r.1 r.2).length = r.1.length + r.2 := by simp [capRows]
    refine ⟨Fin.cases 0 fun k => r.1.length + r.2 + off k, ?_, ?_, ?_⟩
    · refine Fin.cases (fun m hm => ?_) fun k m hm => ?_
      · simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero] at hm ⊢
        simp only [Fin.cases_zero, Nat.zero_add]
        rw [plateRows, List.getElem?_append_left (by omega)]
        simp [capRows, hm]
        rfl
      · have h := hrow k m (by simpa using hm)
        simp only [List.get_eq_getElem] at h
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, Fin.cases_succ]
        rw [plateRows, List.getElem?_append_right (by omega), hlen,
          show r.1.length + r.2 + off k + m - (r.1.length + r.2) = off k + m by omega, h]
        simp [Nat.add_assoc]
    · intro i hi
      by_cases hlt : i < r.1.length + r.2
      · exact ⟨0, i, by simpa using hlt, by simp⟩
      · rw [plateRows, List.length_append, hlen] at hi
        obtain ⟨k, m, hm, he⟩ := hcov (i - (r.1.length + r.2)) (by omega)
        exact ⟨k.succ, m, by simpa using hm, by simp only [Fin.cases_succ]; omega⟩
    · refine Fin.cases (Fin.cases ?_ ?_) fun k => Fin.cases ?_ fun l => ?_
      · intro m m' _ _ e
        exact ⟨rfl, by simpa using e⟩
      · intro l m m' hm _ e
        simp only [Fin.cases_zero, Fin.cases_succ, List.get_eq_getElem, Fin.val_zero,
          List.getElem_cons_zero] at e hm
        omega
      · intro m m' _ hm' e
        simp only [Fin.cases_zero, Fin.cases_succ, List.get_eq_getElem, Fin.val_zero,
          List.getElem_cons_zero] at e hm'
        omega
      · intro m m' hm hm' e
        simp only [Fin.cases_succ] at e
        obtain ⟨rfl, rfl⟩ := hinj k l m m' (by simpa using hm) (by simpa using hm') (by omega)
        exact ⟨rfl, rfl⟩

namespace PatternedComplex

variable {C : PatternedComplex}

/-- **Beside a chain there are lakes only.** -/
theorem IsOuterChain.kind_boundaryMate {out : List (Fin C.size)} {closed : Bool}
    (h : C.IsOuterChain out closed) {d : Fin C.size} (hd : d ∈ C.quadDarts out) :
    C.kind (C.boundaryMate d) = .lake := by
  have hk : ∀ o ∈ out, C.kind o = .lake ∧ C.kind (C.next o) = .lake ∧
      C.kind (C.next (C.next o)) = .lake ∧ C.kind (C.next (C.next (C.next o))) = .lake :=
    fun o ho => by
      have := h.kind o ho
      simp only [next_apply, C.kind_next, this, and_self]
  obtain ⟨o, ho, rfl | rfl | rfl | rfl⟩ := mem_quadDarts.1 hd
  · exact kind_boundaryMate_of_mark (h.mark_ends _ ho).1 (hk _ ho).1
  · rcases exists_predecessor_or_head ho with ⟨p, hp⟩ | ho'
    · rw [← (h.follows _ hp).2, boundaryMate_boundaryMate]
      exact (hk _ (List.of_mem_zip hp).1).2.2.2
    · obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? :=
        ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem ho)⟩
      have := h.ends o ho' z hz
      split_ifs at this
      · rw [← this.2, boundaryMate_boundaryMate]
        exact (hk _ (List.mem_of_mem_getLast? hz)).2.2.2
      · exact kind_boundaryMate_of_mark this.1 (hk _ ho).2.1
  · exact kind_boundaryMate_of_mark (h.mark_ends _ ho).2 (hk _ ho).2.2.1
  · rcases exists_follower_or_getLast ho with ⟨q, hq⟩ | ho'
    · rw [(h.follows _ hq).2]
      exact (hk _ (List.mem_of_mem_tail (List.of_mem_zip hq).2)).2.1
    · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ho)
      have := h.ends a (by simp [hl]) o ho'
      split_ifs at this
      · rw [this.2]
        exact (hk _ (by simp [hl])).2.1
      · exact kind_boundaryMate_of_mark this.2 (hk _ ho).2.2.2

/-- In a part no line of marks ends. -/
theorem IsPartMap.hasClosedMarks {X U : PatternedComplex} {f : Fin X.size → Fin U.size}
    (hE : IsPartMap f) (hU : U.HasClosedMarks) : X.HasClosedMarks := fun x hx => by
  have hline : ∀ y, U.IsLineDart (f y) ↔ X.IsLineDart y := fun y => by
    simp only [IsLineDart, hE.mark, hE.kind]
  have hturn : ∀ y, f (X.turn y) = U.turn (f y) := fun y =>
    (congrArg f (turn_apply y)).trans ((hE.next _).symm.trans
      ((congrArg U.next (hE.boundaryMate y).symm).trans (turn_apply (C := U) (f y)).symm))
  obtain ⟨e, hne, hel, hde⟩ := hU (f x) ((hline x).2 hx)
  obtain ⟨n, hn⟩ := hde.exists_nat_pow_eq
  have hn' : f ((X.turn ^ n) x) = e := by
    rw [Perm.coe_pow] at hn ⊢
    rw [← hn]
    exact Function.Semiconj.iterate_right hturn n x
  refine ⟨_, fun h => hne ?_, (hline _).1 (hn'.symm ▸ hel), (n : ℤ), by rw [zpow_natCast]⟩
  rw [← hn', h]

/-- In a group closed along rims whose chain is glued out of it, the darts of the chain are those
of its regions. -/
theorem mem_chainDarts_iff_mem_quadDarts {N : Finset (Fin C.size)} {out : List (Fin C.size)}
    (hnext : ∀ d ∈ N, C.next d ∈ N) (hkind : ∀ o ∈ out, C.kind o = .glued)
    (hrim : ∀ o ∈ out, C.next (C.next (C.next (C.next o))) = o)
    (hout : ∀ o ∈ out, C.glue o ∉ N) {d : Fin C.size} (hd : d ∈ N) :
    d ∈ C.chainDarts out ↔ d ∈ C.quadDarts out := by
  simp only [chainDarts, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
  refine ⟨fun e => e.elim id ?_, Or.inl⟩
  rintro ⟨c, hc, rfl⟩
  exfalso
  obtain ⟨o, ho, hc⟩ := mem_quadDarts.1 hc
  obtain ⟨g₁, g₂, g₃, -⟩ := glue_quad (hkind o ho) (hrim o ho)
  have hback := fun {e} => mem_of_next_mem (C := C) hnext (d := e)
  rcases hc with rfl | rfl | rfl | rfl
  · exact hout _ ho hd
  · exact hout _ ho (hback (hback (hback (g₁ ▸ hd))))
  · exact hout _ ho (hback (hback (g₂ ▸ hd)))
  · exact hout _ ho (hback (g₃ ▸ hd))

/-- A part of an unglued complex that keeps the kinds off a chain has separate caps. -/
theorem IsPartMap.hasSeparateCaps_of_chain {W : Finset (Fin C.size)} {hW : C.IsUngluable W}
    {X : PatternedComplex} {f : Fin X.size → Fin (C.unglue hW).size}
    {out : List (Fin X.size)} {closed : Bool} (hE : IsPartMap (U := C.unglue hW) f)
    (hchain : X.IsOuterChain out closed)
    (hkind : ∀ x, x ∉ X.quadDarts out → X.kind x = C.kind (f x)) (hsc : C.HasSeparateCaps) :
    X.HasSeparateCaps := fun x hx => by
  by_cases hxq : x ∈ X.quadDarts out
  · exact hchain.kind_boundaryMate hxq
  by_cases hyq : X.boundaryMate x ∈ X.quadDarts out
  · obtain ⟨o, ho, e⟩ := mem_quadDarts.1 hyq
    have := hchain.kind o ho
    rcases e with e | e | e | e <;> simp only [e, next_apply, X.kind_next, this]
  · have hx₁ : X.kind x ≠ .glued := by simp [hx]
    have hk := hkind x hxq
    have hk' := hkind _ hyq
    have hedge : circleSetoid C.flip C.glue (f x) (f (X.boundaryMate x)) := by
      rw [← hE.boundaryMate]
      exact (circleSetoid_le (r := circleSetoid C.flip C.glue)
        (fun z => circleSetoid_left _ _ z)
        (fun z => by
          rw [glue_unglue]
          split_ifs
          exacts [Setoid.refl' _ _, circleSetoid_right _ _ _]))
        (circleSetoid_boundaryMate (C := C.unglue hW) (f x))
    rw [hk', (eq_or_eq_boundaryMate (hk ▸ hx₁) (hk' ▸ kind_boundaryMate_ne hx₁) hedge
      ).resolve_left fun e => boundaryMate_ne hx₁ (hE.injective e)]
    exact hsc _ (hk.symm.trans hx)

/-- **A group that may be collapsed is a complex of its own**, with separate caps and no loose end,
which is a cap
or, with its chain off the verticals, a product over a disc of that shape. -/
theorem IsCollapsible.exists_part {V : Finset (Fin C.size)} {r : C.CapRecord}
    (h : C.IsCollapsible V r) (hsc : C.HasSeparateCaps) (hV : C.IsProductSet V)
    (hM : C.HasClosedMarks) (hseam : ∀ d, C.mark d = true → C.kind d = .lake)
    (hout : ∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∉ r.node) :
    ∃ (X : PatternedComplex) (emb : Fin X.size → Fin C.size) (out : List (Fin X.size)),
      Function.Injective emb ∧ (∀ d, d ∈ r.node ↔ ∃ x, emb x = d) ∧
      (∀ x, emb (X.next x) = C.next (emb x)) ∧ (∀ x, emb (X.flip x) = C.flip (emb x)) ∧
      (∀ x, x ∉ X.quadDarts out → emb (X.glue x) = C.glue (emb x) ∧ X.kind x = C.kind (emb x)) ∧
      (∀ x, X.IsOffChain out x → X.IsOffChain out (X.boundaryMate x) →
        X.mark x = C.mark (emb x)) ∧
      out.map emb = r.out ∧ X.HasSeparateCaps ∧ X.HasClosedMarks ∧
      (X.IsCap out r.lakes ∨ ∃ (W : Finset (Fin X.size)) (h : X.IsProductSet W),
        (∀ u, u ∈ X.productDarts W) ∧ X.IsOuterChain out (decide (r.lakes = 0)) ∧
        X.IsBaseConnected W ∧ X.HasFullEnds W ∧ baseEuler h = 1 ∧
        X.verticalMarks W = (![0, 4, 6] : Fin 3 → ℕ) r.lakes ∧
        ∀ u ∈ out, ∃ v ∈ W, u = X.next v) := by
  classical
  have hnext : ∀ d ∈ r.node, C.next d ∈ r.node := fun d hd => h.next_mem hd
  obtain ⟨hQ, D, out, hD, hf, htest⟩ := h
  obtain ⟨emb, hE, hmem, hold⟩ : ∃ emb : Fin ((C.unglue hQ).plated D).size → Fin C.size,
      IsPartMap (U := C.unglue hQ) emb ∧ (∀ u, emb u ∈ r.node) ∧
      ∀ d : D.kept, emb (D.dartNumber (.old d)) = d.1 :=
    let ⟨f, h₁, h₂, _, h₄⟩ := D.exists_isPartMap_nil hD
    ⟨f, h₁, h₂, h₄⟩
  have hmap : out.map emb = r.out := by
    refine List.forall₂_eq_eq_eq.subst (motive := fun R => R (out.map emb) r.out)
      (List.forall₂_map_left_iff.2 (hf.flip.imp ?_))
    rintro u o ⟨hd, rfl⟩
    exact hold ⟨o, hd⟩
  have hchain : ((C.unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)) :=
    htest.elim (fun h => h.chain) fun ⟨_, h⟩ => h.2.1
  have en : ∀ x, emb (((C.unglue hQ).plated D).next x) = C.next (emb x) := fun x =>
    (hE.next x).symm
  have hinj : Function.Injective emb := hE.injective
  have hquad : ∀ x, emb x ∈ C.quadDarts r.out ↔ x ∈ ((C.unglue hQ).plated D).quadDarts out :=
      fun x => by
    rw [show C.quadDarts r.out = C.quadDarts (out.map emb) from congrArg _ hmap.symm,
      mem_quadDarts, mem_quadDarts]
    simp only [List.mem_map, exists_exists_and_eq_and, ← en, hinj.eq_iff]
  have hq : ∀ o ∈ r.out, o ∈ C.chainDarts r.out := fun o ho => by
    simp only [chainDarts, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
    exact .inl ⟨o, ho, List.mem_cons_self⟩
  have hW : ∀ d ∈ r.node, (d ∈ C.chainDarts r.out ↔ d ∈ C.quadDarts r.out) := fun d hd =>
    mem_chainDarts_iff_mem_quadDarts hnext (fun o ho => hQ.kind _ (hq o ho))
      (fun o ho => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hmap.symm ▸ ho : o ∈ out.map emb)
        rw [← en, ← en, ← en, ← en, hchain.rim u hu])
      (fun o ho => (hout o ho).2) hd
  have hoff : ∀ x, x ∉ ((C.unglue hQ).plated D).quadDarts out → emb x ∉ C.chainDarts r.out :=
    fun x hx e => hx ((hquad x).1 ((hW _ (hmem x)).1 e))
  have hkind : ∀ x, x ∉ ((C.unglue hQ).plated D).quadDarts out →
      ((C.unglue hQ).plated D).kind x = C.kind (emb x) := fun x hx => by
    rw [← hE.kind, kind_unglue_of_not_mem hQ (hoff x hx)]
  refine ⟨(C.unglue hQ).plated D, emb, out, hinj,
    fun d => ⟨fun hd => ⟨_, hold ⟨d, hD.kept_eq.symm ▸ hd⟩⟩, fun ⟨x, e⟩ => e ▸ hmem x⟩, en,
    fun x => (hE.flip x).symm, fun x hx => ⟨?_, hkind x hx⟩, fun x hx hy => ?_, hmap,
    hE.hasSeparateCaps_of_chain hchain hkind hsc,
    hE.hasClosedMarks (hM.unglue hsc hseam hQ), ?_⟩
  · rw [← hE.glue, glue_unglue, if_neg (hoff x hx)]
  · rw [← hE.mark]
    cases hm : C.mark (emb x) with
    | true => exact mark_unglue_of_mark hQ hm
    | false =>
      refine Bool.eq_false_iff.2 fun e => ?_
      rcases (mark_unglue hQ _).1 e with e | ⟨w, -, hw, -, hwW, -⟩
      · simp [hm] at e
      · rcases eq_or_eq_boundaryMate (C := C.unglue hQ) (by rw [hE.kind, hx.1]; exact nofun)
          (by rw [kind_unglue_of_mem hQ hwW]; exact nofun) hw with rfl | rfl
        · exact hoff x hx.2 hwW
        · exact hoff _ hy.2 ((hE.boundaryMate x) ▸ hwW)
  refine htest.imp id ?_
  rintro ⟨hP, hall, hch, hconn, hfull, hχ, hmarks, hnV⟩
  refine ⟨_, hP, hall, hch, hconn, hfull, hχ, hmarks, fun u hu => ?_⟩
  have hin : ∀ v ∈ (D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding,
      emb v ∈ V := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨d, rfl⟩ := hD.exists_old w
    rw [Equiv.coe_toEmbedding, hold]
    simp only [PlateData.verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw
  have huo : emb u ∈ r.out := hmap ▸ List.mem_map_of_mem hu
  have hu' := hall u
  simp only [productDarts, Finset.mem_union, Finset.mem_image] at hu'
  rcases hu' with (hu' | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact absurd (hin _ hu') (hnV _ huo)
  · exact ⟨_, hP.flip_mem v hv, (((C.unglue hQ).plated D).next_flip v).symm⟩
  · exfalso
    have e : ((C.unglue hQ).plated D).rot (((C.unglue hQ).plated D).rot v) =
        ((C.unglue hQ).plated D).flip (((C.unglue hQ).plated D).next
          (((C.unglue hQ).plated D).next (((C.unglue hQ).plated D).next v))) := by
      apply ((C.unglue hQ).plated D).flip.injective
      rw [((C.unglue hQ).plated D).flip_flip]
      apply ((C.unglue hQ).plated D).next.injective
      rw [hP.rim v hv, next_flip_rot_rot]
    have hend := hV.kind_end _ (hV.next_next_mem _ (hin v hv))
    rw [← en, ← en, ← en, ← show _ = C.flip _ from (hE.flip _).symm, ← e,
      hQ.kind _ (hq _ huo)] at hend
    exact absurd hend nofun

/-- **A group that may be collapsed is a cap of its own**, without loose end. -/
theorem IsCollapsible.exists_capPart {V : Finset (Fin C.size)} {r : C.CapRecord}
    (h : C.IsCollapsible V r) (hsc : C.HasSeparateCaps) (hV : C.IsProductSet V)
    (hM : C.HasClosedMarks) (hseam : ∀ d, C.mark d = true → C.kind d = .lake)
    (hout : ∀ o ∈ r.out, o ∈ r.node ∧ C.glue o ∉ r.node) :
    ∃ (X : PatternedComplex) (emb : Fin X.size → Fin C.size) (out : List (Fin X.size)),
      Function.Injective emb ∧ (∀ d, d ∈ r.node ↔ ∃ x, emb x = d) ∧
      (∀ x, emb (X.next x) = C.next (emb x)) ∧ (∀ x, emb (X.flip x) = C.flip (emb x)) ∧
      (∀ x, x ∉ X.quadDarts out → emb (X.glue x) = C.glue (emb x) ∧ X.kind x = C.kind (emb x)) ∧
      (∀ x, X.IsOffChain out x → X.IsOffChain out (X.boundaryMate x) →
        X.mark x = C.mark (emb x)) ∧
      out.map emb = r.out ∧ X.HasClosedMarks ∧ X.IsCap out r.lakes := by
  obtain ⟨X, emb, out, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hsep, hm, htest⟩ :=
    h.exists_part hsc hV hM hseam hout
  exact ⟨X, emb, out, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hm, htest.elim id
    fun ⟨W, h, hall, hch, hconn, hfull, hχ, hmarks, hout⟩ =>
      h.isCap hsep hall hconn hfull hχ hch hout hmarks⟩

/-- **The sides of listed plates, block by block**: the side at a place of a plate, the next one,
whether the line is there, and each side once. -/
theorem PlateData.IsPlateOf.exists_index {D : C.PlateData} {K : Finset (Fin C.size)}
    {ps : List (List (Fin C.size) × ℕ)} (hD : D.IsPlateOf K ps)
    (hpos : ∀ k, 0 < (ps.get k).1.length + (ps.get k).2) :
    ∃ index : Fin ps.length → ℕ → Fin D.sides,
      (∀ k m, m < (ps.get k).1.length + (ps.get k).2 →
        D.side (index k m) = (ps.get k).1[m]? ∧
        D.succ (index k m) = index k ((m + 1) % ((ps.get k).1.length + (ps.get k).2)) ∧
        D.line (index k m) =
          (decide ((ps.get k).2 = 2) && decide (m = (ps.get k).1.length))) ∧
      (∀ i, ∃ k m, m < (ps.get k).1.length + (ps.get k).2 ∧ index k m = i) ∧
      ∀ k l m m', m < (ps.get k).1.length + (ps.get k).2 →
        m' < (ps.get l).1.length + (ps.get l).2 → index k m = index l m' → k = l ∧ m = m' := by
  obtain ⟨off, hrow, hcov, hoff⟩ := exists_blocks_plateRows ps 0
  let n : Fin ps.length → ℕ := fun k => (ps.get k).1.length + (ps.get k).2
  have hside : ∀ k m, ∃ i : Fin D.sides, (i : ℕ) = off k + m % n k ∧
      D.side i = (ps.get k).1[m % n k]? ∧
      (D.succ i : ℕ) = off k + (m % n k + 1) % n k ∧
      D.line i = (decide ((ps.get k).2 = 2) && decide (m % n k = (ps.get k).1.length)) := by
    intro k m
    have e := hrow k (m % n k) (Nat.mod_lt _ (hpos k))
    rw [← hD.rows_eq, List.getElem?_ofFn, Nat.zero_add] at e
    split_ifs at e with hj
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨⟨_, hj⟩, rfl, e.1, e.2.1, e.2.2⟩
  choose index hindex using hside
  refine ⟨index, fun k m hm => ?_, fun i => ?_, fun k l m m' hm hm' e => ?_⟩
  · obtain ⟨-, h₁, h₂, h₃⟩ := hindex k m
    rw [Nat.mod_eq_of_lt (show m < n k from hm)] at h₁ h₂ h₃
    refine ⟨h₁, Fin.ext ?_, h₃⟩
    rw [h₂, (hindex k _).1, Nat.mod_mod]
  · obtain ⟨k, m, hm, e⟩ := hcov i (by simp [← hD.rows_eq])
    exact ⟨k, m, hm, Fin.ext (by rw [(hindex k m).1, Nat.mod_eq_of_lt (show m < n k from hm), e])⟩
  · have e' := congrArg Fin.val e
    rw [(hindex k m).1, (hindex l m').1, Nat.mod_eq_of_lt (show m < n k from hm),
      Nat.mod_eq_of_lt (show m' < n l from hm')] at e'
    exact hoff _ _ m m' hm hm' e'

/-- **Parts that are caps and plates in their order** make a setting: parts apart that are caps,
each glued off its chain as in the complex, with the plates of their records. -/
theorem exists_collapseSetting_of_parts {rs : List C.CapRecord}
    (hdisj : rs.Pairwise fun r s => Disjoint r.node s.node) (hne : ∀ r ∈ rs, r.out ≠ [])
    (hparts : ∀ r ∈ rs, ∃ (X : PatternedComplex) (emb : Fin X.size → Fin C.size)
      (out : List (Fin X.size)),
      Function.Injective emb ∧ (∀ d, d ∈ r.node ↔ ∃ x, emb x = d) ∧
      (∀ x, emb (X.next x) = C.next (emb x)) ∧ (∀ x, emb (X.flip x) = C.flip (emb x)) ∧
      (∀ x, x ∉ X.quadDarts out → emb (X.glue x) = C.glue (emb x) ∧ X.kind x = C.kind (emb x)) ∧
      (∀ x, X.IsOffChain out x → X.IsOffChain out (X.boundaryMate x) →
        X.mark x = C.mark (emb x)) ∧
      out.map emb = r.out ∧ X.HasClosedMarks ∧ X.IsCap out r.lakes)
    {D : C.PlateData} (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs)) :
    ∃ S : C.CollapseSetting D, ∀ k, (S.part k).IsCap (S.out k) (S.lakes k) := by
  classical
  have hpart : ∀ k : Fin rs.length, ∃ (X : PatternedComplex) (emb : Fin X.size → Fin C.size)
      (out : List (Fin X.size)) (face : Fin X.size → Fin 4) (seg : Fin 4 → Fin 4 → Fin X.size),
      Function.Injective emb ∧ (∀ d, d ∈ rs[k].node ↔ ∃ x, emb x = d) ∧
      (∀ x, emb (X.next x) = C.next (emb x)) ∧ (∀ x, emb (X.flip x) = C.flip (emb x)) ∧
      (∀ x, x ∉ X.quadDarts out → emb (X.glue x) = C.glue (emb x) ∧ X.kind x = C.kind (emb x)) ∧
      (∀ x, X.IsOffChain out x → X.IsOffChain out (X.boundaryMate x) →
        X.mark x = C.mark (emb x)) ∧
      out.map emb = rs[k].out ∧ X.IsCap out rs[k].lakes ∧
      X.HasPlateShape out rs[k].lakes face seg := fun k => by
    obtain ⟨X, emb, out, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hm, hcap⟩ :=
      hparts _ (List.getElem_mem k.2)
    obtain ⟨face, seg, h⟩ := IsCap.exists_hasPlateShape hcap hm
    exact ⟨X, emb, out, face, seg, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hcap, h⟩
  choose X emb out face seg hinj hnode hnext hflip hglue hmark hmap hcaps hshp using hpart
  have hlen : ∀ k, (out k).length = rs[k].out.length := fun k => by
    rw [← hmap k, List.length_map]
  have hps : (C.receivedPlates rs).length = rs.length := List.length_map _
  let num : Fin rs.length → Fin (C.receivedPlates rs).length := Fin.cast hps.symm
  have hget : ∀ k, (C.receivedPlates rs).get (num k) =
      (rs[k].out.map C.glue, (rs[k].lakes : ℕ)) := fun k => by
    simp [num, receivedPlates]; exact ⟨rfl, rfl⟩
  have hpos : ∀ k : Fin rs.length, 0 < rs[k].out.length := fun k =>
    List.length_pos_iff.2 (hne _ (List.getElem_mem k.2))
  have hn : ∀ k, ((C.receivedPlates rs).get (num k)).1.length +
      ((C.receivedPlates rs).get (num k)).2 = (out k).length + rs[k].lakes := fun k => by
    rw [hget, List.length_map, hlen]
  obtain ⟨index', hindex, hcov, hinj'⟩ := hD.exists_index fun k => by
    obtain ⟨k, rfl⟩ : ∃ k', num k' = k := ⟨Fin.cast hps k, Fin.ext rfl⟩
    rw [hn, hlen]
    exact Nat.add_pos_left (hpos k) _
  let index : Fin rs.length → ℕ → Fin D.sides := fun k => index' (num k)
  have hindex' : ∀ k m, m < (out k).length + rs[k].lakes →
      D.side (index k m) = ((out k).map fun x => C.glue (emb k x))[m]? ∧
      D.succ (index k m) = index k ((m + 1) % ((out k).length + rs[k].lakes)) ∧
      D.line (index k m) = (decide (rs[k].lakes = 2) && decide (m = (out k).length)) := by
    intro k m hm
    obtain ⟨h₁, h₂, h₃⟩ := hindex (num k) m (by rw [hn]; exact hm)
    rw [hn] at h₂
    refine ⟨h₁.trans ?_, h₂, h₃.trans ?_⟩
    · rw [hget, ← hmap k, List.map_map]
      rfl
    · rw [hget, List.length_map, hlen]
      simp [Fin.ext_iff]
  exact ⟨{
    count := rs.length
    part := X
    emb := emb
    out := out
    lakes := fun k => rs[k].lakes
    face := face
    seg := seg
    index := index
    emb_injective := hinj
    eq_of_emb_eq := fun k l x y e =>
      eq_of_mem_node hdisj ((hnode k _).2 ⟨x, rfl⟩) ((hnode l _).2 ⟨y, e.symm⟩)
    mem_kept := fun d => by
      rw [hD.kept_eq, mem_keptDarts]
      refine ⟨fun h k x e => h _ (List.getElem_mem k.2) ((hnode k d).2 ⟨x, e⟩),
        fun h r hr hd => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
      obtain ⟨x, e⟩ := (hnode ⟨k, hk⟩ d).1 hd
      exact h _ x e
    emb_next := hnext
    emb_flip := hflip
    emb_glue := fun k x hx => (hglue k x hx).1
    kind_emb := fun k x hx => (hglue k x hx).2
    mark_emb := hmark
    shape := hshp
    side_index := fun k m h => by
      rw [(hindex' k m (by omega)).1, List.getElem?_eq_getElem (by simpa using h)]
      simp
    side_index_none := fun k m h₁ h₂ => by
      rw [(hindex' k m h₂).1, List.getElem?_eq_none (by simpa using h₁)]
    succ_index := fun k m h => (hindex' k m h).2.1
    line_index := fun k m h => (hindex' k m h).2.2
    exists_index := fun i => by
      obtain ⟨k, m, hm, e⟩ := hcov i
      obtain ⟨k, rfl⟩ : ∃ k', num k' = k := ⟨Fin.cast hps k, Fin.ext rfl⟩
      rw [hn] at hm
      exact ⟨k, m, hm, e⟩
    index_inj := fun k l m m' hm hm' e => by
      obtain ⟨h₁, h₂⟩ := hinj' _ _ m m' (by rw [hn]; exact hm) (by rw [hn]; exact hm') e
      exact ⟨Fin.cast_injective _ h₁, h₂⟩ }, hcaps⟩

/-- **The groups of a collapse list and their plates** are parts that are caps, with the shapes of
plates, and plates for them. -/
theorem IsCollapseList.exists_collapseSetting {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (hsc : C.HasSeparateCaps) (hseam : ∀ d, C.mark d = true → C.kind d = .lake)
    (hM : C.HasClosedMarks) (hV : C.IsProductSet V) (hrs : C.IsCollapseList V rs)
    {D : C.PlateData} (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs)) :
    ∃ S : C.CollapseSetting D, ∀ k, (S.part k).IsCap (S.out k) (S.lakes k) :=
  exists_collapseSetting_of_parts hrs.disjoint
    (fun r hr e => by
      have := hrs.receiver r hr
      simp [CapRecord.isInto_iff, e] at this)
    (fun r hr => (hrs.collapsible r hr).exists_capPart hsc hV hM hseam (hrs.out_mem r hr)) hD

end PatternedComplex

end NormalSurfaces.Knottedness
