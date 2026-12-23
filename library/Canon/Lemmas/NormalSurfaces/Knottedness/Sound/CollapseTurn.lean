/-
Turns round the vertices of plates and of the parts under them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapDiscs
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapsePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Shift

/-!
# Turning in the parts

One turn round a vertex in the complex with plates is over some turns in the complex, all of which
but the last go by inner edges without mark of one part. So sectors have sectors over them.

## Main definitions

* `PatternedComplex.CollapseSetting.IsInner`: a lake of a part at an edge that stays in it.

## Main results

* `PatternedComplex.CollapseSetting.turn_liftDart`.
* `PatternedComplex.CollapseSetting.sector_liftDart`: sectors lift.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) {k : Fin S.count}

/-- A lake of a part off the chain whose other dart is off it as well. -/
def IsInner (d : Fin C.size) : Prop :=
  ∃ k x, (S.part k).IsOffChain (S.out k) x ∧
    (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x) ∧ S.emb k x = d

/-- An inner dart is not seen from outside. -/
theorem not_isVisible_of_isInner {d : Fin C.size} (h : S.IsInner d) : ¬ S.IsVisible d := by
  obtain ⟨k, x, -, hm, rfl⟩ := h
  rintro ⟨-, hd | ⟨l, y, hy, e⟩⟩
  · exact S.emb_notMem k x hd
  · obtain rfl := S.eq_of_emb_eq l k y x e
    rw [S.emb_injective l e] at hy
    exact hm.2 hy.2

/-- A lake is seen from outside or is inner. -/
theorem isVisible_or_isInner {d : Fin C.size} (h : C.kind d = .lake) :
    S.IsVisible d ∨ S.IsInner d := by
  by_cases hd : d ∈ D.kept
  · exact .inl ⟨by rw [h]; exact nofun, .inl hd⟩
  obtain ⟨k, x, rfl⟩ := S.exists_emb hd
  have hx : (S.part k).IsOffChain (S.out k) x := by
    have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => by
      rw [(S.chain_dart k hq).1] at h
      exact RegionKind.noConfusion h
    exact ⟨(S.kind_emb k x hq).trans h, hq⟩
  by_cases hm : (S.part k).boundaryMate x ∈ (S.part k).quadDarts (S.out k)
  · exact .inl ⟨by rw [h]; exact nofun, .inr ⟨k, x, ⟨hx, hm⟩, rfl⟩⟩
  · exact .inr ⟨k, x, hx, ⟨(S.shape k).kind_mate x hx.1, hm⟩, rfl⟩

/-- Off a chain the rims stay off it. -/
theorem isOffChain_next {x : Fin (S.part k).size} (h : (S.part k).IsOffChain (S.out k) x) :
    (S.part k).IsOffChain (S.out k) ((S.part k).next x) :=
  ⟨by rw [PatternedComplex.next_apply, (S.part k).kind_next, h.1],
    (S.shape k).chain.next_mem_quadDarts_iff.not.2 h.2⟩

/-- The turn at a dart at an inner edge is that in its part. -/
theorem turn_emb {x : Fin (S.part k).size} (hx : (S.part k).IsOffChain (S.out k) x)
    (hm : (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x)) :
    C.turn (S.emb k x) = S.emb k ((S.part k).turn x) := by
  rw [turn_apply, turn_apply, S.emb_next,
    S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hm.2]

/-- **A sector of a part under its turns in the complex**, from a dart that turns as its first. -/
theorem turn_path {x z : Fin (S.part k).size} {d : Fin C.size}
    (hd : C.turn d = S.emb k ((S.part k).turn x))
    (hm : (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x))
    (h : (S.part k).Sector x z) :
    ∃ n, 0 < n ∧ (C.turn ^ n) d = S.emb k z ∧
      ∀ i, 0 < i → i < n → S.IsInner ((C.turn ^ i) d) ∧ C.mark ((C.turn ^ i) d) = false := by
  obtain ⟨-, -, n, hn, rfl, hfree⟩ := h
  have key : ∀ i, i < n →
      (S.part k).IsOffChain (S.out k) (((S.part k).turn ^ (i + 1)) x) ∧
        (C.turn ^ (i + 1)) d = S.emb k (((S.part k).turn ^ (i + 1)) x) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [zero_add, pow_one, pow_one]
      exact ⟨turn_apply x ▸ S.isOffChain_next hm, hd⟩
    | succ i ih =>
      intro hi
      obtain ⟨ho, he⟩ := ih (by omega)
      have ho' := ((S.shape k).face_mate _ ho (hfree _ (by omega) hi)).1
      refine ⟨?_, ?_⟩
      · rw [pow_succ', Perm.mul_apply, turn_apply]
        exact S.isOffChain_next ho'
      · rw [pow_succ' _ (i + 1), Perm.mul_apply, he, S.turn_emb ho ho', ← Perm.mul_apply,
          ← pow_succ']
  refine ⟨n, hn, ?_, fun i hi hin => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (key m (by omega)).2
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨ho, he⟩ := key i (by omega)
    have hu := hfree (i + 1) hi hin
    have ho' := ((S.shape k).face_mate _ ho hu).1
    rw [he]
    exact ⟨⟨k, _, ho, ho', rfl⟩, (S.mark_emb k _ ho ho').symm.trans hu⟩

/-- The dart over the dart beside a chain. -/
theorem liftDart_exitImage {x : Fin (S.part k).size} (hx : S.IsExit k x) :
    S.liftDart (S.exitImage k x) = S.emb k x := by
  have hlen : S.len k = (S.out k).length + S.lakes k := rfl
  rcases S.exit_cases k hx with ⟨m, hm, ⟨e, ei⟩ | ⟨e, ei⟩⟩ | ⟨hl, h⟩
  iterate 2
    rw [ei]
    refine (S.liftDart_coverDart k (m := m) (by omega) _).trans (congrArg (S.emb k) ?_)
    simp only [coverLift, dif_pos hm, cond_true, cond_false, ← e, boundaryMate_boundaryMate]
  have hpos : 0 < (S.lakes k : ℕ) := Nat.pos_of_ne_zero fun h0 => hl (Fin.ext h0)
  rcases h with ⟨e, ei⟩ | ⟨e, ei⟩ <;> rw [ei]
  · refine (S.liftDart_sideDart k (m := S.len k - 1) (by omega) 1).trans (congrArg (S.emb k) ?_)
    simp [-PatternedComplex.next_apply, sideLift, show S.len k - 1 + 1 = S.len k by omega, ← e,
      boundaryMate_boundaryMate]
  · refine (S.liftDart_sideDart k (m := (S.out k).length) (by omega) 3).trans
      (congrArg (S.emb k) ?_)
    simp [-PatternedComplex.next_apply, sideLift, ← e, boundaryMate_boundaryMate]

/-- The dart over the dart outside of a visible one. -/
theorem liftDart_outside {d : Fin C.size} (h : S.IsVisible d) :
    S.liftDart (S.outside d) = d := by
  rcases h with ⟨-, hd | ⟨k, x, hx, rfl⟩⟩
  · rw [S.outside_of_mem hd, S.liftDart_old hd]
  · rw [outside_emb, S.liftDart_exitImage hx]

/-- The dart over the dart of a line is the first of the line. -/
theorem liftDart_lineDart {A B : Fin 4} (h : IsPlateLine (S.lakes k) A B) :
    S.liftDart (S.lineDart k A B) = S.emb k (S.seg k A B) := by
  have hn := S.length_pos k
  have hlen : S.len k = (S.out k).length + S.lakes k := rfl
  rcases isPlateLine_cases h with ⟨e, h⟩ | ⟨e, h⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [lineDart, S.liftDart_coverDart, S.liftDart_sideDart, hlen, e, coverLift, sideLift,
        sideFace]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [lineDart, S.liftDart_coverDart, S.liftDart_sideDart, hlen, e, coverLift, sideLift,
        sideFace]

/-- **A dart of the boundary with plates is that outside of a visible one, or on a line.** -/
theorem liftDart_cases {e : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued) :
    (S.IsVisible (S.liftDart e) ∧ S.outside (S.liftDart e) = e) ∨
      ∃ k A B, IsPlateLine (S.lakes k) A B ∧ S.lineDart k A B = e ∧
        S.liftDart e = S.emb k (S.seg k A B) := by
  rcases S.liftDart_spec he with ⟨d, hd, rfl⟩ | ⟨-, k, y, z, hy, -, -, -, h⟩
  · rw [S.kind_old hd] at he
    rw [S.liftDart_old hd]
    exact .inl ⟨⟨he, .inl hd⟩, S.outside_of_mem hd⟩
  · rcases h with ⟨hx, ei, -⟩ | ⟨A, B, hline, -, el, -⟩
    · rw [hy]
      exact .inl ⟨⟨by rw [S.kind_emb_of_isOffChain hx.1]; exact nofun,
        .inr ⟨k, y, hx, rfl⟩⟩, by rw [outside_emb, ei]⟩
    · exact .inr ⟨k, A, B, hline, el, el ▸ S.liftDart_lineDart hline⟩

/-- The first segment of a line is inner and marked. -/
theorem seg_inner {A B : Fin 4} (h : IsPlateLine (S.lakes k) A B) :
    S.IsInner (S.emb k (S.seg k A B)) ∧ C.mark (S.emb k (S.seg k A B)) = true := by
  obtain ⟨hm, ⟨hs, -⟩, hs', -⟩ := (S.shape k).seg_spec _ _ h
  exact ⟨⟨k, _, hs, hs', rfl⟩, (S.mark_emb k _ hs hs').symm.trans hm⟩

/-- The kind of the dart over a dart of the boundary. -/
theorem kind_liftDart {e : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued) :
    C.kind (S.liftDart e) = (C.plated D).kind e := by
  rcases S.liftDart_cases he with ⟨hv, ho⟩ | ⟨k, A, B, h, el, e'⟩
  · rw [← S.kind_outside hv, ho]
  · rw [e', S.kind_emb_of_isOffChain ((S.shape k).seg_spec _ _ h).2.1.1, ← el,
      (S.lineDart_spec k h).1]

/-- The mark of the dart over a dart of the boundary. -/
theorem mark_liftDart {e : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued) :
    C.mark (S.liftDart e) = (C.plated D).mark e := by
  rcases S.liftDart_cases he with ⟨hv, ho⟩ | ⟨k, A, B, h, el, e'⟩
  · rw [← S.mark_outside hv, ho]
  · rw [e', (S.seg_inner h).2, ← el, (S.lineDart_spec k h).2.1]

/-- An edge without mark is seen from outside. -/
theorem isVisible_liftDart {e : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued)
    (hu : (C.plated D).mark e = false) :
    S.IsVisible (S.liftDart e) ∧ S.outside (S.liftDart e) = e := by
  rcases S.liftDart_cases he with h | ⟨k, A, B, h, el, -⟩
  · exact h
  · rw [← el, (S.lineDart_spec k h).2.1] at hu
    exact nomatch hu

/-- **One turn round a vertex with plates is over turns by inner edges without mark.** -/
theorem turn_liftDart {e : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued) :
    ∃ n, 0 < n ∧ (C.turn ^ n) (S.liftDart e) = S.liftDart ((C.plated D).turn e) ∧
      ∀ i, 0 < i → i < n → S.IsInner ((C.turn ^ i) (S.liftDart e)) ∧
        C.mark ((C.turn ^ i) (S.liftDart e)) = false := by
  obtain ⟨p, rfl⟩ := (C.plated D).boundaryMate.surjective e
  have hp : (C.plated D).kind p ≠ .glued := by
    have := kind_boundaryMate_ne he
    rwa [boundaryMate_boundaryMate] at this
  have hturn : (C.plated D).turn ((C.plated D).boundaryMate p) = (C.plated D).next p := by
    rw [turn_apply, boundaryMate_boundaryMate]
  rw [hturn]
  rcases S.liftDart_spec hp with ⟨d, hd, rfl⟩ | ⟨-, k, y, z, -, hz, hoff, -, h⟩
  · rw [S.kind_old hd] at hp
    obtain ⟨hv, ev⟩ := S.boundaryMate_outside (d := d) ⟨hp, .inl hd⟩
    rw [S.outside_of_mem hd] at ev
    refine ⟨1, one_pos, ?_, fun i hi hi' => by omega⟩
    rw [ev, S.liftDart_outside hv, pow_one, turn_apply, boundaryMate_boundaryMate, S.next_old hd,
      S.liftDart_old (D.next_mem hd)]
  · rw [hz]
    rcases h with ⟨hx, ei, hsec⟩ | ⟨A, B, hline, rfl, el, hsec⟩
    · have hvis : S.IsVisible (S.emb k y) :=
        ⟨by rw [S.kind_emb_of_isOffChain hoff]; exact nofun, .inr ⟨k, y, hx, rfl⟩⟩
      obtain ⟨hv, ev⟩ := S.boundaryMate_outside hvis
      rw [outside_emb, ei] at ev
      rw [ev, S.liftDart_outside hv]
      refine S.turn_path ?_ (by rwa [boundaryMate_boundaryMate]) hsec
      rw [turn_apply, turn_apply, boundaryMate_boundaryMate, boundaryMate_boundaryMate,
        S.emb_next]
    · have hline' : IsPlateLine (S.lakes k) B A :=
        ⟨hline.1.symm, fun e => hline.2.1 ⟨e.2, e.1⟩, hline.2.2.2, hline.2.2.1⟩
      obtain ⟨-, ⟨hs, -⟩, hs', -⟩ := (S.shape k).seg_spec _ _ hline'
      rw [← el, S.boundaryMate_lineDart k hline, S.liftDart_lineDart hline']
      exact S.turn_path (S.turn_emb hs hs') hs' hsec

/-- **Sectors lift.** -/
theorem sector_liftDart {e f : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued)
    (h : (C.plated D).Sector e f) : C.Sector (S.liftDart e) (S.liftDart f) := by
  obtain ⟨hme, hmf, n, hn, rfl, hfree⟩ := h
  have hkind : ∀ i, (C.plated D).kind (((C.plated D).turn ^ i) e) ≠ .glued := fun i =>
    (kind_turn_pow_ne_iff e i).2 he
  refine ⟨(S.mark_liftDart he).trans hme, (S.mark_liftDart (hkind n)).trans hmf, ?_⟩
  suffices ∀ m, 0 < m → m ≤ n → ∃ N, 0 < N ∧
      (C.turn ^ N) (S.liftDart e) = S.liftDart (((C.plated D).turn ^ m) e) ∧
      ∀ i, 0 < i → i < N → C.mark ((C.turn ^ i) (S.liftDart e)) = false from
    this n hn le_rfl
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ hm
    obtain ⟨a, ha, ea, hfa⟩ := S.turn_liftDart (hkind m)
    rw [← Perm.mul_apply (C.plated D).turn, ← pow_succ'] at ea
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [pow_zero, Perm.one_apply] at ea hfa
      exact ⟨a, ha, ea, fun i h₁ h₂ => (hfa i h₁ h₂).2⟩
    obtain ⟨N, hN, eN, hfN⟩ := ih hpos (by omega)
    refine ⟨a + N, by omega, by rw [pow_add, Perm.mul_apply, eN, ea], fun i h₁ h₂ => ?_⟩
    rcases lt_trichotomy i N with hlt | rfl | hlt
    · exact hfN i h₁ hlt
    · rw [eN, S.mark_liftDart (hkind m), hfree m hpos (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + N := ⟨i - N, by omega⟩
      rw [pow_add, Perm.mul_apply, eN]
      exact (hfa j (by omega) (by omega)).2

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
