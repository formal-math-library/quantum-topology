/-
A cap has the shape of its plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapShape.Corners

/-!
# A cap has the shape of its plate

The four corners at the open ends of the chain of a cap are vertices of three marks; with two
lakes as sides the lines from there end at two more, and there are no others. Between them the
marks run in lines, one for each edge of the plate between two lakes.

## Main results

* `PatternedComplex.IsCap.exists_hasPlateShape`: a cap has the shape of its plate.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {out : List (Fin C.size)} {lakes : Fin 3} {a z : Fin C.size}

namespace IsCap

variable (h : C.IsCap out lakes) (hm : C.HasClosedMarks) (ha : a ∈ out.head?)
  (hz : z ∈ out.getLast?)
include h hm ha hz

omit hm hz in
/-- With two lakes as sides, the marks at the ends and the marks at two more vertices are all the
marks at vertices of three. -/
private theorem mem_of_two_branches (h2 : lakes = 2) {p p' p'' q q' q'' : Fin C.size}
    {L : List (Fin C.size)} (hnd : L.Nodup) (hlen : L.length = 12)
    (hB : ∀ x ∈ L, C.IsLineDart x ∧ C.markDegree x = 3)
    (hclosed : ∀ u ∈ L, ∀ v, C.Sector u v → v ∈ L)
    (dp : C.IsLineDart p ∧ C.markDegree p = 3) (dp' : C.IsLineDart p' ∧ C.markDegree p' = 3)
    (dp'' : C.IsLineDart p'' ∧ C.markDegree p'' = 3) (dq : C.IsLineDart q ∧ C.markDegree q = 3)
    (dq' : C.IsLineDart q' ∧ C.markDegree q' = 3) (dq'' : C.IsLineDart q'' ∧ C.markDegree q'' = 3)
    (hp : C.Sector p p' ∧ C.Sector p' p'' ∧ C.Sector p'' p)
    (hq : C.Sector q q' ∧ C.Sector q' q'' ∧ C.Sector q'' q)
    (np : p ≠ p' ∧ p' ≠ p'' ∧ p'' ≠ p) (nq : q ≠ q' ∧ q' ≠ q'' ∧ q'' ≠ q)
    (hpL : p ∉ L) (hqL : q ∉ L)
    (hsides : C.capSide out a z p = (0 : Fin 4).castSucc ∧
      C.capSide out a z q = (3 : Fin 4).castSucc ∧
      C.capSide out a z (C.boundaryMate q) = (1 : Fin 4).castSucc ∧
      C.capSide out a z q' = (1 : Fin 4).castSucc ∧
      C.capSide out a z (C.boundaryMate p'') = (0 : Fin 4).castSucc)
    {d : Fin C.size} (hd : C.IsLineDart d) (hd₃ : C.markDegree d = 3) :
    d ∈ L ++ [p, p', p'', q, q', q''] := by
  subst h2
  obtain ⟨lp, dp⟩ := dp
  obtain ⟨lp', dp'⟩ := dp'
  obtain ⟨lp'', dp''⟩ := dp''
  obtain ⟨lq, dq⟩ := dq
  obtain ⟨lq', dq'⟩ := dq'
  obtain ⟨lq'', dq''⟩ := dq''
  obtain ⟨hpp, hpp', hpback⟩ := hp
  obtain ⟨hqq, hqq', hqback⟩ := hq
  obtain ⟨np₁, np₂, np₃⟩ := np
  obtain ⟨nq₁, nq₂, nq₃⟩ := nq
  obtain ⟨p₁, q₁, q₂, hq', hp''⟩ := hsides
  have hp₂L : p'' ∉ L := fun e => hpL (hclosed _ e _ hpback)
  have hp₁L : p' ∉ L := fun e => hp₂L (hclosed _ e _ hpp')
  have hq₂L : q'' ∉ L := fun e => hqL (hclosed _ e _ hqback)
  have hq₁L : q' ∉ L := fun e => hq₂L (hclosed _ e _ hqq')
  have hqp : q ≠ p ∧ q ≠ p' ∧ q ≠ p'' := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [e, p₁] at q₁
      exact absurd q₁ (by decide)
    · subst e
      obtain rfl := hqq.unique hpp'
      exact h.not_far_near ha lq' hq' hp''
    · subst e
      rw [hp''] at q₂
      exact absurd q₂ (by decide)
  have hsix : List.Nodup [p, p', p'', q, q', q''] := by
    have hcl : ∀ u v, C.Sector u v → (u = p ∨ u = p' ∨ u = p'') → v = p ∨ v = p' ∨ v = p'' := by
      rintro u v huv (rfl | rfl | rfl)
      exacts [.inr (.inl (huv.unique hpp)), .inr (.inr (huv.unique hpp')),
        .inl (huv.unique hpback)]
    have hq2 : ¬(q'' = p ∨ q'' = p' ∨ q'' = p'') := fun e => by
      rcases hcl _ _ hqback e with e | e | e
      exacts [hqp.1 e, hqp.2.1 e, hqp.2.2 e]
    have hq1 : ¬(q' = p ∨ q' = p' ∨ q' = p'') := fun e => hq2 (hcl _ _ hqq' e)
    simp only [not_or] at hq1 hq2
    simp [np₁, np₂, np₃.symm, nq₁, nq₂, nq₃.symm, hqp.1.symm, hqp.2.1.symm, hqp.2.2.symm,
      Ne.symm hq1.1, Ne.symm hq1.2.1, Ne.symm hq1.2.2, Ne.symm hq2.1, Ne.symm hq2.2.1,
      Ne.symm hq2.2.2]
  exact h.mem_of_branches (List.nodup_append.2 ⟨hnd, hsix, fun x hx y hy e => by
      subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction⟩)
    (fun x hx => (List.mem_append.1 hx).elim (hB x) fun hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
    (by simp [hlen]) hd hd₃

/-- **The vertices of three marks of a cap with an open chain.** -/
theorem exists_segments (h0 : lakes ≠ 0) :
    ∃ seg : Fin 4 → Fin 4 → Fin C.size,
      (∀ A B, IsPlateLine lakes A B → C.IsLineDart (seg A B) ∧
        C.capSide out a z (seg A B) = A.castSucc ∧
        C.capSide out a z (C.boundaryMate (seg A B)) = B.castSucc) ∧
      (∀ d, C.IsLineDart d → C.markDegree d = 3 →
        (C.capSide out a z d = 4 → (C.capSide out a z (C.boundaryMate d) = 0 → d = z) ∧
          (C.capSide out a z (C.boundaryMate d) = 1 → d = C.next (C.next a))) ∧
        (C.capSide out a z d ≠ 4 → C.capSide out a z (C.boundaryMate d) ≠ 4 →
          ∃ A B, IsPlateLine lakes A B ∧ d = seg A B)) ∧
      (C.markDegree (C.next a) = 3 ∧ C.markDegree (C.next (C.next a)) = 3 ∧
        C.markDegree z = 3 ∧ C.markDegree (C.next (C.next (C.next z))) = 3) ∧
      (C.Sector (C.next a) (seg (firstSide lakes) 0) ∧
        C.Sector (seg (firstSide lakes) 0) (C.boundaryMate a) ∧
        C.Sector (C.next (C.next a)) (seg 1 (firstSide lakes)) ∧
        C.Sector (seg 1 (firstSide lakes)) (C.boundaryMate (C.next a))) ∧
      (C.Sector z (seg 0 2) ∧
        C.Sector (seg 0 2) (C.boundaryMate (C.next (C.next (C.next z)))) ∧
        C.Sector (C.next (C.next (C.next z))) (seg 2 1) ∧
        C.Sector (seg 2 1) (C.boundaryMate (C.next (C.next z)))) ∧
      (lakes = 2 → (C.Sector (seg 3 2) (seg 2 0) ∧ C.Sector (seg 2 0) (seg 0 3) ∧
          C.Sector (seg 0 3) (seg 3 2)) ∧
        C.Sector (seg 2 3) (seg 3 1) ∧ C.Sector (seg 3 1) (seg 1 2) ∧
          C.Sector (seg 1 2) (seg 2 3)) := by
  obtain ⟨t₀, t₁, t₂, t₃, L, ⟨hnd, hlen, hB⟩, hL, hclosed, hnotL, ⟨lt₀, lt₁, lt₂, lt₃⟩,
    ⟨e₀, f₀, e₁, f₁⟩, ⟨e₂, f₂, e₃, f₃⟩, ⟨dy₀, dy₁, dy₂, dy₃⟩, ⟨u₀, v₀, u₁, v₁⟩,
    u₂, v₂, u₃, v₃⟩ := h.exists_chain_vertices hm ha hz h0
  rcases (show lakes = 1 ∨ lakes = 2 by revert h0; fin_cases lakes <;> simp) with rfl | rfl
  · let seg : Fin 4 → Fin 4 → Fin C.size :=
      ![![a, a, t₂, a], ![a, a, t₁, a], ![t₀, t₃, a, a], ![a, a, a, a]]
    refine ⟨seg, fun A B hAB => ?_, fun d hd hd₃ => ?_, ⟨dy₀, dy₁, dy₂, dy₃⟩,
      ⟨u₀, v₀, u₁, v₁⟩, ⟨u₂, v₂, u₃, v₃⟩, fun e => absurd e (by decide)⟩
    · simp only [firstSide] at e₀ f₁
      fin_cases A <;> fin_cases B <;> simp [IsPlateLine] at hAB <;>
        simp [seg, lt₀, lt₁, lt₂, lt₃, e₀, e₁, e₂, e₃, f₀, f₁, f₂, f₃]
    · obtain ⟨h₁, h₂⟩ := hL d (h.mem_of_branches hnd hB hlen hd hd₃)
      refine ⟨h₁, fun k₁ k₂ => ?_⟩
      rcases h₂ k₁ k₂ with rfl | rfl | rfl | rfl
      exacts [⟨2, 0, by simp [IsPlateLine], rfl⟩, ⟨1, 2, by simp [IsPlateLine], rfl⟩,
        ⟨0, 2, by simp [IsPlateLine], rfl⟩, ⟨2, 1, by simp [IsPlateLine], rfl⟩]
  -- with two sides the lines end at two more vertices
  simp only [firstSide] at e₀ f₁
  replace hnotL := hnotL rfl
  have hin : ∀ {x : Fin C.size} {k : Fin 4}, C.capSide out a z x = k.castSucc →
      x ∉ C.quadDarts out := fun hx hq => absurd ((capSide_eq_four_iff.2 hq).symm.trans hx)
    fun e => absurd (congrArg Fin.val e) (by simp; omega)
  obtain ⟨p, p', p'', ⟨⟨lp, dp⟩, ⟨lp', dp'⟩, lp'', dp''⟩, ⟨hpp, hpp', hpback⟩,
    ⟨np₁, np₂, np₃⟩, p₁, p₂, hp', hp''⟩ := h.exists_branch_cycle hm ha hz lt₀ e₀ f₀
  obtain ⟨q, q', q'', ⟨⟨lq, dq⟩, ⟨lq', dq'⟩, lq'', dq''⟩, ⟨hqq, hqq', hqback⟩,
    ⟨nq₁, nq₂, nq₃⟩, q₁, q₂, hq', hq''⟩ := h.exists_branch_cycle hm ha hz lt₁ e₁ f₁
  obtain ⟨r, lr, dr, r₁, r₂⟩ := h.exists_branch_ahead hm ha hz lt₂ (hin e₂) (hin f₂)
  obtain ⟨w, lw, dw, w₁, w₂⟩ := h.exists_branch_ahead hm ha hz lt₃ (hin e₃) (hin f₃)
  simp only [f₂, e₂] at r₁ r₂
  simp only [f₃, e₃] at w₁ w₂
  have hpL : p ∉ L := hnotL p (by simp [p₁, p₂])
  have hqL : q ∉ L := hnotL q (by simp [q₁, q₂])
  have hM := fun d => h.mem_of_two_branches ha rfl hnd hlen hB hclosed ⟨lp, dp⟩ ⟨lp', dp'⟩
    ⟨lp'', dp''⟩ ⟨lq, dq⟩ ⟨lq', dq'⟩ ⟨lq'', dq''⟩ ⟨hpp, hpp', hpback⟩ ⟨hqq, hqq', hqback⟩
    ⟨np₁, np₂, np₃⟩ ⟨nq₁, nq₂, nq₃⟩ hpL hqL ⟨p₁, q₁, q₂, hq', hp''⟩ (d := d)
  have hr : r = p'' := by
    have := hM r lr dr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this.resolve_left (hnotL r (by simp [r₁, r₂])) with rfl | rfl | e | rfl | rfl | rfl
    on_goal 3 => exact e
    all_goals first | (simp [p₁, hp', q₁, hq'] at r₁; done) | simp [hq''] at r₂
  have hw : w = q' := by
    have := hM w lw dw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this.resolve_left (hnotL w (by simp [w₁, w₂])) with rfl | rfl | rfl | rfl | e | rfl
    on_goal 5 => exact e
    all_goals first | (simp [p₁, hp', q₁] at w₁; done) | simp [hp'', hq''] at w₂
  rw [hr] at r₁ r₂
  rw [hw] at w₁ w₂
  have hpm : C.capSide out a z (C.boundaryMate p') = 2 := by
    rw [h.capSide_sector lp'.2 hpp', r₁]; rfl
  have hqm : C.capSide out a z q'' = 2 := by
    rw [← h.capSide_sector lq'.2 hqq', w₂]; rfl
  let seg : Fin 4 → Fin 4 → Fin C.size :=
    ![![a, a, t₂, p], ![a, a, q', t₁], ![p'', t₃, a, q''], ![t₀, q, p', a]]
  refine ⟨seg, fun A B hAB => ?_, fun d hd hd₃ => ?_, ⟨dy₀, dy₁, dy₂, dy₃⟩,
    ⟨u₀, v₀, u₁, v₁⟩, ⟨u₂, v₂, u₃, v₃⟩, fun _ => ⟨⟨hpp', hpback, hpp⟩, hqback, hqq, hqq'⟩⟩
  · fin_cases A <;> fin_cases B <;> simp [IsPlateLine] at hAB <;>
      simp [seg, lt₀, lt₁, lt₂, lt₃, lp, lp', lp'', lq, lq', lq'', e₀, e₁, e₂, e₃, f₀, f₁, f₂, f₃,
        p₁, p₂, r₁, r₂, q₁, q₂, w₁, w₂, hp', hpm, hqm, hq'']
  · rcases List.mem_append.1 (hM d hd hd₃) with hd | hd
    · obtain ⟨h₁, h₂⟩ := hL d hd
      refine ⟨h₁, fun k₁ k₂ => ?_⟩
      rcases h₂ k₁ k₂ with rfl | rfl | rfl | rfl
      exacts [⟨3, 0, by simp [IsPlateLine], rfl⟩, ⟨1, 3, by simp [IsPlateLine], rfl⟩,
        ⟨0, 2, by simp [IsPlateLine], rfl⟩, ⟨2, 1, by simp [IsPlateLine], rfl⟩]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun e => by simp [p₁] at e, fun _ _ => ⟨0, 3, by simp [IsPlateLine], rfl⟩⟩
      · exact ⟨fun e => by simp [hp'] at e, fun _ _ => ⟨3, 2, by simp [IsPlateLine], rfl⟩⟩
      · exact ⟨fun e => by simp [r₁] at e, fun _ _ => ⟨2, 0, by simp [IsPlateLine], rfl⟩⟩
      · exact ⟨fun e => by simp [q₁] at e, fun _ _ => ⟨3, 1, by simp [IsPlateLine], rfl⟩⟩
      · exact ⟨fun e => by simp [hq'] at e, fun _ _ => ⟨1, 2, by simp [IsPlateLine], rfl⟩⟩
      · exact ⟨fun e => by simp [hqm] at e, fun _ _ => ⟨2, 3, by simp [IsPlateLine], rfl⟩⟩

/-- Where two regions of the chain follow one another the sectors between them go back. -/
theorem sector_back
    (hcls : ∀ d, C.IsLineDart d → C.markDegree d = 3 → lakes ≠ 0 ∧
      (C.capSide out a z d = 4 → (C.capSide out a z (C.boundaryMate d) = 0 → d = z) ∧
        (C.capSide out a z (C.boundaryMate d) = 1 → d = C.next (C.next a))))
    {o p : Fin C.size} (ho : o ∈ out) (hp : p ∈ out) (hu : C.mark (C.next p) = false)
    (hmate : C.boundaryMate (C.next (C.next (C.next o))) = C.next p) :
    C.Sector o (C.boundaryMate p) ∧
      C.Sector (C.next (C.next p)) (C.boundaryMate (C.next (C.next o))) := by
  have hends := h.chain.ends a ha z hz
  have hnear := fun o (ho : o ∈ out) => h.capFace_ends ha hz ho
  have hline : ∀ o ∈ out, C.IsLineDart o ∧ C.IsLineDart (C.next (C.next o)) := fun o ho =>
    ⟨⟨(h.chain.mark_ends o ho).1, h.chain.kind o ho⟩, (h.chain.mark_ends o ho).2,
      h.chain.kind_of_mem_quadDarts (mem_quadDarts.2 ⟨o, ho, .inr (.inr (.inl rfl))⟩)⟩
  obtain ⟨k₁, k₂⟩ := h.chain.sector_of_follows ho hp hu hmate
  have n₁ : C.markDegree o ≠ 3 := fun h₃ => by
    obtain ⟨h0, hc⟩ := hcls o (hline o ho).1 h₃
    have e := (hc (capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨o, ho, .inl rfl⟩))).1
      ((capSide_of_notMem (hnear o ho).1.1).trans (by rw [(hnear o ho).1.2]; rfl))
    simp only [decide_eq_true_eq, h0, if_false] at hends
    subst e
    have := hends.2
    rw [← mark_boundaryMate, hmate, hu] at this
    exact Bool.noConfusion this
  have n₂ : C.markDegree (C.next (C.next p)) ≠ 3 := fun h₃ => by
    obtain ⟨h0, hc⟩ := hcls _ (hline p hp).2 h₃
    have e := (hc (capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨p, hp, .inr (.inr (.inl rfl))⟩))).2
      ((capSide_of_notMem (hnear p hp).2.1).trans (by rw [(hnear p hp).2.2]; rfl))
    simp only [decide_eq_true_eq, h0, if_false] at hends
    rw [C.next.injective (C.next.injective e), hends.1] at hu
    exact Bool.noConfusion hu
  have hfar : C.IsLineDart (C.boundaryMate (C.next (C.next o))) := (hline o ho).2.boundaryMate
  have hp' : C.IsLineDart (C.boundaryMate p) := (hline p hp).1.boundaryMate
  exact ⟨(h.sector_two hm hp' (fun e => n₁
      ((h.markDegree_of_sameCycle hm hp' (hline o ho).1 k₁.sameCycle).trans e)) k₁).1,
    (h.sector_two hm hfar (fun e => n₂
      ((h.markDegree_of_sameCycle hm hfar (hline p hp).2 k₂.sameCycle).trans e)) k₂).1⟩

/-- A line off the chain runs to a vertex of three marks. -/
theorem exists_line_branch
    (hcls : ∀ d, C.IsLineDart d → C.markDegree d = 3 → lakes ≠ 0 ∧
      (C.capSide out a z d = 4 → (C.capSide out a z (C.boundaryMate d) = 0 → d = z) ∧
        (C.capSide out a z (C.boundaryMate d) = 1 → d = C.next (C.next a))))
    (hdeg : lakes ≠ 0 → C.markDegree (C.next a) = 3 ∧ C.markDegree (C.next (C.next a)) = 3 ∧
      C.markDegree z = 3 ∧ C.markDegree (C.next (C.next (C.next z))) = 3)
    {d : Fin C.size} (hdl : C.IsLineDart d) (hd : d ∉ C.quadDarts out)
    (hdm : C.boundaryMate d ∉ C.quadDarts out) :
    ∃ y, Relation.EqvGen (C.IsLineStep out) d y ∧ C.markDegree y = 3 := by
  have hao := List.mem_of_mem_head? ha
  have hends := h.chain.ends a ha z hz
  have hsucc : ∀ o ∈ out, (∃ q ∈ out, C.mark (C.next q) = false ∧
      C.boundaryMate (C.next (C.next (C.next o))) = C.next q) ∨ (lakes ≠ 0 ∧ o = z) := by
    intro o ho
    rcases exists_follower_or_getLast ho with ⟨q, hq⟩ | ho'
    · exact .inl ⟨q, List.mem_of_mem_tail (List.of_mem_zip hq).2, h.chain.follows _ hq⟩
    · obtain rfl := Option.mem_unique ho' hz
      by_cases h0 : lakes = 0
      · simp only [decide_eq_true_eq, h0, if_true] at hends
        exact .inl ⟨a, hao, hends⟩
      · exact .inr ⟨h0, rfl⟩
  have hpred : ∀ o ∈ out, (∃ p ∈ out, C.mark (C.next o) = false ∧
      C.boundaryMate (C.next (C.next (C.next p))) = C.next o) ∨ (lakes ≠ 0 ∧ o = a) := by
    intro o ho
    rcases exists_predecessor_or_head ho with ⟨p, hp⟩ | ho'
    · exact .inl ⟨p, (List.of_mem_zip hp).1, h.chain.follows _ hp⟩
    · obtain rfl := Option.mem_unique ho' ha
      by_cases h0 : lakes = 0
      · simp only [decide_eq_true_eq, h0, if_true] at hends
        exact .inl ⟨z, List.mem_of_mem_getLast? hz, hends⟩
      · exact .inr ⟨h0, rfl⟩
  have hjunc := fun o (ho : o ∈ out) p (hp : p ∈ out) => h.sector_back hm ha hz hcls ho hp
  by_contra! hno
  obtain ⟨n, hn, hnq, hdn, -⟩ := h.exists_name ha hz hdl.2 hd
  refine h.forall_of_succ (P := fun x => ¬ Relation.EqvGen (C.IsLineStep out) d x)
    (fun x y hx hxy hdx hdy => ?_) hn (fun hq => hd
      ((h.chain.mem_quadDarts_iff_of_faceSetoid hdn).2 hq)) hdl (Setoid.symm' _ hdn)
    (fun hdn' => hdm (capSide_eq_four_iff.1 ((h.capSide_eq_of_eqvGen (a := a) (z := z)
      hdn').2.1.trans (capSide_eq_four_iff.2 hnq)))) (.refl d)
  obtain ⟨s₁, s₂, hiff⟩ := h.capSide_eq_of_eqvGen (a := a) (z := z) hdy
  have hyl := hiff.1 hdl
  have hyq : y ∉ C.quadDarts out := fun e =>
    hd (capSide_eq_four_iff.1 (s₁.trans (capSide_eq_four_iff.2 e)))
  have hymq : C.boundaryMate y ∉ C.quadDarts out := fun e =>
    hdm (capSide_eq_four_iff.1 (s₂.trans (capSide_eq_four_iff.2 e)))
  have h₃ : C.markDegree (C.boundaryMate x) ≠ 3 := fun e => hno y hdy
    ((h.markDegree_of_sameCycle hm hx.boundaryMate hyl hxy.sameCycle).trans e)
  have hface := hxy.faceSetoid_mate h.mate_lake hx.boundaryMate.2
  rw [boundaryMate_boundaryMate] at hface
  have hxq : x ∉ C.quadDarts out := fun e =>
    hyq ((h.chain.mem_quadDarts_iff_of_faceSetoid hface).1 e)
  by_cases hxm : C.boundaryMate x ∈ C.quadDarts out
  swap
  · exact hdx (.trans _ _ _ hdy (.rel _ _ (h.isLineStep_of_sector hm hx hxq hxm h₃ hxy)))
  obtain ⟨o, ho, hcase⟩ := mem_quadDarts.1 hxm
  have hxu := hx.boundaryMate.1
  rcases hcase with e | e | e | e <;> rw [e] at hxy h₃ hxu
  · rcases hsucc o ho with ⟨q, hq, hu', hmate⟩ | ⟨h0, rfl⟩
    · obtain rfl := hxy.unique (hjunc o ho q hq hu' hmate).1
      exact hymq (by rw [boundaryMate_boundaryMate]; exact mem_quadDarts.2 ⟨q, hq, .inl rfl⟩)
    · exact h₃ (hdeg h0).2.2.1
  · rcases hpred o ho with ⟨q, hq, hu', -⟩ | ⟨h0, rfl⟩
    · exact Bool.noConfusion (hu'.symm.trans hxu)
    · exact h₃ (hdeg h0).1
  · rcases hpred o ho with ⟨q, hq, hu', hmate⟩ | ⟨h0, rfl⟩
    · obtain rfl := hxy.unique (hjunc q hq o ho hu' hmate).2
      exact hymq (by
        rw [boundaryMate_boundaryMate]; exact mem_quadDarts.2 ⟨q, hq, .inr (.inr (.inl rfl))⟩)
    · exact h₃ (hdeg h0).2.1
  · rcases hsucc o ho with ⟨q, hq, hu', hmate⟩ | ⟨h0, rfl⟩
    · rw [← mark_boundaryMate, hmate, hu'] at hxu
      exact Bool.noConfusion hxu
    · exact h₃ (hdeg h0).2.2.2

/-- The marks at vertices of three of a cap, by the sides of the lines that end at them. -/
private theorem exists_lineEnds :
    ∃ seg : Fin 4 → Fin 4 → Fin C.size,
      (∀ A B, IsPlateLine lakes A B → C.IsLineDart (seg A B) ∧
        C.capSide out a z (seg A B) = A.castSucc ∧
        C.capSide out a z (C.boundaryMate (seg A B)) = B.castSucc) ∧
      (∀ d, C.IsLineDart d → C.markDegree d = 3 → lakes ≠ 0 ∧
        (C.capSide out a z d = 4 → (C.capSide out a z (C.boundaryMate d) = 0 → d = z) ∧
          (C.capSide out a z (C.boundaryMate d) = 1 → d = C.next (C.next a))) ∧
        (C.capSide out a z d ≠ 4 → C.capSide out a z (C.boundaryMate d) ≠ 4 →
          ∃ A B, IsPlateLine lakes A B ∧ d = seg A B)) ∧
      (lakes ≠ 0 →
        (C.markDegree (C.next a) = 3 ∧ C.markDegree (C.next (C.next a)) = 3 ∧
          C.markDegree z = 3 ∧ C.markDegree (C.next (C.next (C.next z))) = 3) ∧
        (C.Sector (C.next a) (seg (firstSide lakes) 0) ∧
          C.Sector (seg (firstSide lakes) 0) (C.boundaryMate a) ∧
          C.Sector (C.next (C.next a)) (seg 1 (firstSide lakes)) ∧
          C.Sector (seg 1 (firstSide lakes)) (C.boundaryMate (C.next a))) ∧
        (C.Sector z (seg 0 2) ∧
          C.Sector (seg 0 2) (C.boundaryMate (C.next (C.next (C.next z)))) ∧
          C.Sector (C.next (C.next (C.next z))) (seg 2 1) ∧
          C.Sector (seg 2 1) (C.boundaryMate (C.next (C.next z)))) ∧
        (lakes = 2 → (C.Sector (seg 3 2) (seg 2 0) ∧ C.Sector (seg 2 0) (seg 0 3) ∧
            C.Sector (seg 0 3) (seg 3 2)) ∧
          C.Sector (seg 2 3) (seg 3 1) ∧ C.Sector (seg 3 1) (seg 1 2) ∧
            C.Sector (seg 1 2) (seg 2 3))) := by
  classical
  by_cases h0 : lakes = 0
  · subst h0
    refine ⟨fun _ _ => a, fun A B hAB => ?_, fun d hd hd₃ => ?_, fun e => absurd rfl e⟩
    · obtain ⟨-, k, kA, kB⟩ := hAB
      exact absurd ⟨kA, kB⟩ k
    · have hb := h.branches
      rw [show (![0, 12, 18] : Fin 3 → ℕ) 0 = 0 from rfl, Set.ncard_eq_zero] at hb
      exact absurd hb (Set.nonempty_iff_ne_empty.1 ⟨d, hd.2, hd.1, hd₃⟩)
  · obtain ⟨seg, hseg, hcls, hdeg, hrest⟩ := h.exists_segments hm ha hz h0
    exact ⟨seg, hseg, fun d hd hd₃ => ⟨h0, hcls d hd hd₃⟩, fun _ => ⟨hdeg, hrest⟩⟩

omit ha hz in
/-- **A cap has the shape of its plate.** -/
theorem exists_hasPlateShape : ∃ face seg, C.HasPlateShape out lakes face seg := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a ∈ out.head? := ⟨_, List.head?_eq_some_head h.chain.ne_nil⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∈ out.getLast? :=
    ⟨_, List.getLast?_eq_some_getLast h.chain.ne_nil⟩
  obtain ⟨-, -, fs⟩ := h.capFace_names ha hz
  have hao := List.mem_of_mem_head? ha
  have hends := h.chain.ends a ha z hz
  let V : Fin C.size → Fin 5 := C.capSide out a z
  obtain ⟨seg, hseg, hcls, hthree⟩ := h.exists_lineEnds hm ha hz
  have hquad : ∀ o ∈ out, ∀ x, (x = o ∨ x = C.next o ∨ x = C.next (C.next o) ∨
      x = C.next (C.next (C.next o))) → x ∈ C.quadDarts out ∧ V x = 4 := fun o ho x hx =>
    ⟨mem_quadDarts.2 ⟨o, ho, hx⟩, capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨o, ho, hx⟩)⟩
  have hline : ∀ o ∈ out, C.IsLineDart o ∧ C.IsLineDart (C.next (C.next o)) := fun o ho =>
    ⟨⟨(h.chain.mark_ends o ho).1, h.chain.kind o ho⟩, (h.chain.mark_ends o ho).2,
      h.chain.kind_of_mem_quadDarts (hquad o ho _ (.inr (.inr (.inl rfl)))).1⟩
  have hnear := fun o (ho : o ∈ out) => h.capFace_ends ha hz ho
  have hjunc := fun o (ho : o ∈ out) p (hp : p ∈ out) =>
    h.sector_back hm ha hz (fun d hd hd₃ => (hcls d hd hd₃).imp id And.left) ho hp
  have hoff : ∀ {x : Fin C.size} {k : Fin 4}, V x = k.castSucc →
      x ∉ C.quadDarts out ∧ C.capFace a z x = k := fun hx => by
    have hq : _ ∉ C.quadDarts out := fun hq =>
      absurd ((capSide_eq_four_iff.2 hq).symm.trans hx)
        fun e => absurd (congrArg Fin.val e) (by simp; omega)
    exact ⟨hq, Fin.castSucc_injective _ ((capSide_of_notMem hq).symm.trans hx)⟩
  refine ⟨C.capFace a z, seg,
    { chain := h.chain
      kind_mate := h.mate_lake
      face_next := fun d hd => (capFace_congr (faceSetoid_next hd.1)).symm
      face_lt := fun d hd => (h.exists_name ha hz hd.1 hd.2).choose_spec.2.2.2
      face_mate := fun d hd hu => ?_
      face_ends := fun o ho => ?_
      face_seams := fun h0 a' ha' z' hz' => ?_
      seg_spec := fun A B hAB => ?_
      mark_line := fun d hd hdm hu => ?_
      junction := fun o p hop => ?_
      first := fun h0 a' ha' => ?_
      last := fun h0 z' hz' => ?_
      between := fun h2 => (hthree (by rw [h2]; decide)).2.2.2 h2
      potential := fun G _ q hq => ?_ }⟩
  · have e := faceSetoid_boundaryMate hd.1 (h.mate_lake d hd.1) hu
    exact ⟨⟨h.mate_lake d hd.1, fun hq => hd.2 ((h.chain.mem_quadDarts_iff_of_faceSetoid e).2 hq)⟩,
      (capFace_congr e).symm⟩
  · obtain ⟨⟨k₁, k₂⟩, k₃, k₄⟩ := hnear o ho
    exact ⟨⟨⟨(hline o ho).1.boundaryMate.2, k₁⟩, k₂⟩,
      ⟨(hline o ho).2.boundaryMate.2, k₃⟩, k₄⟩
  · obtain rfl := Option.mem_unique ha' ha
    obtain rfl := Option.mem_unique hz' hz
    obtain ⟨⟨k₁, k₂⟩, k₃, k₄⟩ := fs h0
    exact ⟨⟨⟨h.mate_lake _ (h.chain.kind_of_mem_quadDarts
        (hquad a' hao _ (.inr (.inl rfl))).1), k₁⟩, k₂⟩,
      ⟨h.mate_lake _ (h.chain.kind_of_mem_quadDarts
        (hquad z' (List.mem_of_mem_getLast? hz) _ (.inr (.inr (.inr rfl)))).1), k₃⟩, k₄⟩
  · obtain ⟨hl, e, e'⟩ := hseg A B hAB
    exact ⟨hl.1, ⟨⟨hl.2, (hoff e).1⟩, (hoff e).2⟩,
      ⟨hl.boundaryMate.2, (hoff e').1⟩, (hoff e').2⟩
  · have hdl : C.IsLineDart d := ⟨hu, hd.1⟩
    obtain ⟨y, hdy, hy₃⟩ := h.exists_line_branch hm ha hz
      (fun d hd hd₃ => (hcls d hd hd₃).imp id And.left) (fun h0 => (hthree h0).1) hdl hd.2 hdm.2
    obtain ⟨s₁, s₂, hiff⟩ := h.capSide_eq_of_eqvGen (a := a) (z := z) hdy
    obtain ⟨-, -, hex⟩ := hcls y (hiff.1 hdl) hy₃
    obtain ⟨A, B, hAB, rfl⟩ := hex
      (fun e => hd.2 (capSide_eq_four_iff.1 (s₁.trans e)))
      fun e => hdm.2 (capSide_eq_four_iff.1 (s₂.trans e))
    obtain ⟨-, eA, eB⟩ := hseg A B hAB
    rw [(hoff (s₁.trans eA)).2, (hoff (s₂.trans eB)).2]
    exact ⟨hAB, hdy⟩
  · rcases hop with hop | ⟨h0, ho, hp⟩
    · exact hjunc o (List.of_mem_zip hop).1 p (List.mem_of_mem_tail (List.of_mem_zip hop).2)
        (h.chain.follows _ hop).1 (h.chain.follows _ hop).2
    · obtain rfl := Option.mem_unique hp ha
      obtain rfl := Option.mem_unique ho hz
      simp only [decide_eq_true_eq, h0, if_true] at hends
      exact hjunc o (List.mem_of_mem_getLast? hz) p hao hends.1 hends.2
  · obtain rfl := Option.mem_unique ha' ha
    exact (hthree h0).2.1
  · obtain rfl := Option.mem_unique hz' hz
    exact (hthree h0).2.2.1
  · obtain ⟨pot, k₁, k₂⟩ := h.exists_facePotential (c := q) fun d hd hdq hu => hq d ⟨hd, hdq⟩ hu
    exact ⟨pot, fun d hd => k₁ d hd.1 hd.2, fun d hd hu => k₂ d hd.1 hd.2 hu⟩

end IsCap

end NormalSurfaces.Knottedness.PatternedComplex
