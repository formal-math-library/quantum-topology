/-
Vertices and marks after ungluing regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CornerValue
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# Vertices and marks after ungluing

A complex with steady bridges keeps one point of the boundary at each vertex when regions are
unglued. Its marks get no loose ends: where a line of marks meets a new lake it goes on beside it.

## Main results

* `PatternedComplex.IsUngluable.hasRegularVertices_unglue`.
* `PatternedComplex.HasClosedMarks.unglue`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

namespace IsUngluable

variable {C : PatternedComplex} {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
include hW

/-- A glued region still has open edges on one of its sides. -/
theorem exists_open_side_unglue (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped)
    {d : Fin C.size} (hd : (C.unglue hW).kind d = .glued) :
    ∃ x, (x = d ∨ x = (C.unglue hW).next ((C.unglue hW).glue d)) ∧
      (C.unglue hW).kind ((C.unglue hW).flip x) ≠ .glued ∧
      (C.unglue hW).kind ((C.unglue hW).flip ((C.unglue hW).glue x)) ≠ .glued := by
  obtain ⟨hdW, hk⟩ := of_kind_unglue_eq hd
  obtain ⟨x, hx, hf, hb⟩ := hs.exists_open_side hc hk
  have hxW : x ∉ W := by
    rcases hx with rfl | rfl
    exacts [hdW, fun h => hdW ((hW.glue_mem_iff d).1 ((hW.next_mem_iff _).1 h))]
  refine ⟨x, hx.imp id fun e => ?_, kind_unglue_ne hf, ?_⟩
  · exact e.trans (congrArg C.next (if_neg hdW).symm)
  · show (C.unglue hW).kind (C.flip ((C.unglue hW).glue x)) ≠ .glued
    rw [glue_unglue, if_neg hxW]
    exact kind_unglue_ne hb

/-- **The vertices stay regular.** -/
theorem hasRegularVertices_unglue (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) :
    (C.unglue hW).HasRegularVertices :=
  (hc.unglue hW).hasRegularVertices fun _ hd => hW.exists_open_side_unglue hs hc hd

/-- The edge of a bridge opened on one side is opened on one side at its other end. -/
theorem mate_of_mem (hs : C.HasSteadyBridges) {a : Fin C.size} (ha : a ∈ W)
    (hf : C.flip a ∉ W) (hk : C.kind (C.flip a) = .glued) :
    (C.unglue hW).boundaryMate a ∈ W ∧ C.flip ((C.unglue hW).boundaryMate a) ∉ W ∧
      C.kind (C.flip ((C.unglue hW).boundaryMate a)) = .glued := by
  let X := C.unglue hW
  have hka : X.kind a ≠ .glued := by rw [kind_unglue_of_mem hW ha]; decide
  let S : Fin C.size → Prop := fun z => C.kind z = .glued ∧ C.kind (C.flip z) = .glued
  have hSf : ∀ z, S z → S (C.flip z) := fun z hz => ⟨hz.2, (C.flip_flip z).symm ▸ hz.1⟩
  have hSg : ∀ z, S z → S (hW.keptGlue z) := fun z hz => by
    rw [keptGlue_apply]
    split_ifs
    · exact hz
    · exact ⟨(C.kind_glue z).trans hz.1, (hs z hz.1).trans hz.2⟩
  have hle := circleSetoid_le (α := C.flip) (τ := hW.keptGlue) (r := Setoid.ker S)
    (fun z => propext ⟨hSf z, fun h => by simpa [C.flip_flip] using hSf _ h⟩)
    fun z => propext ⟨hSg z, fun h => by simpa [hW.keptGlue_keptGlue] using hSg _ h⟩
  have hz : S (X.boundaryMate a) :=
    Iff.mp (Iff.of_eq (hle (circleSetoid_boundaryMate (C := X) a))) ⟨hW.kind a ha, hk⟩
  have hzf := kind_boundaryMate_ne hka
  have hzW : X.boundaryMate a ∈ W := by
    by_contra h
    exact hzf ((kind_unglue_of_not_mem hW h).trans hz.1)
  refine ⟨hzW, fun h => ?_, hz.2⟩
  have hkf : X.kind (X.flip (X.boundaryMate a)) ≠ .glued := by
    show X.kind (C.flip (X.boundaryMate a)) ≠ .glued
    rw [kind_unglue_of_mem hW h]
    decide
  rcases eq_or_eq_boundaryMate hka hkf (Setoid.trans' _ (circleSetoid_boundaryMate (C := X) a)
    (circleSetoid_left _ _ _)) with e | e
  · exact hf ((congrArg C.flip e).symm.trans (C.flip_flip _) ▸ hzW)
  · exact X.flip_ne _ e

/-- Edges of the unglued complex lie in edges of the old one. -/
theorem circleSetoid_of_unglue {x y : Fin C.size}
    (h : circleSetoid (C.unglue hW).flip (C.unglue hW).glue x y) :
    circleSetoid C.flip C.glue x y :=
  (circleSetoid_le (r := circleSetoid C.flip C.glue) (fun z => circleSetoid_left _ _ z)
    (fun z => by
      rw [glue_unglue]
      split_ifs
      exacts [Setoid.refl' _ _, circleSetoid_right _ _ _])) h

/-- An old lake dart whose new mate is not unglued keeps its mate. -/
theorem boundaryMate_unglue_of_notMem {x : Fin C.size} (hxW : x ∉ W) (hx : C.kind x = .lake)
    (hy : (C.unglue hW).boundaryMate x ∉ W) :
    (C.unglue hW).boundaryMate x = C.boundaryMate x := by
  have hx' : (C.unglue hW).kind x ≠ .glued := by simp [kind_unglue_of_not_mem hW hxW, hx]
  have hne := kind_boundaryMate_ne hx'
  rw [kind_unglue_of_not_mem hW hy] at hne
  exact (eq_or_eq_boundaryMate (by simp [hx]) hne
    (hW.circleSetoid_of_unglue (circleSetoid_boundaryMate (C := C.unglue hW) x))).resolve_left
      (boundaryMate_ne hx')

/-- An old lake dart that is not marked after ungluing keeps its mate. -/
theorem boundaryMate_unglue_of_not_mark {x : Fin C.size} (hxW : x ∉ W) (hx : C.kind x = .lake)
    (hm : (C.unglue hW).mark x ≠ true) : (C.unglue hW).boundaryMate x = C.boundaryMate x :=
  hW.boundaryMate_unglue_of_notMem hxW hx fun e =>
    hm ((mark_unglue hW x).2 (.inr ⟨_, x, circleSetoid_boundaryMate (C := C.unglue hW) x,
      Setoid.refl' _ _, e, hxW, hx⟩))

/-- A line of marks that meets a new lake goes on beside it. -/
theorem exists_isLineDart_of_mem (hsc : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) {d : Fin C.size}
    (hd : (C.unglue hW).IsLineDart d) (hdW : d ∈ W) :
    ∃ x : Fin C.size, x ≠ d ∧ (C.unglue hW).IsLineDart x ∧
      (C.unglue hW).turn.SameCycle d x := by
  let Old : Fin C.size → Prop := fun x => x ∉ W ∧ C.kind x = .lake
  have hold : ∀ {x : Fin C.size}, C.kind x = .lake → Old x := fun {x} h =>
    ⟨fun e => by simp [hW.kind x e] at h, h⟩
  have hUk : ∀ {x : Fin C.size}, Old x → (C.unglue hW).kind x = .lake := fun {x} h =>
    (kind_unglue_of_not_mem hW h.1).trans h.2
  have hnext : ∀ {x : Fin C.size}, Old x → Old (C.next x) := fun {x} h =>
    hold ((C.kind_next x).trans h.2)
  have hbm : ∀ {x : Fin C.size}, Old x → Old (C.boundaryMate x) := fun {x} h => hold (hsc x h.2)
  have hsame : ∀ {x : Fin C.size}, Old x → (C.unglue hW).mark x ≠ true →
      (C.unglue hW).boundaryMate x = C.boundaryMate x := fun h =>
    hW.boundaryMate_unglue_of_not_mark h.1 h.2
  obtain ⟨y, hy, hyd⟩ : ∃ y, Old y ∧ y = (C.unglue hW).boundaryMate d := by
    rcases (mark_unglue hW d).1 hd.1 with e | ⟨x, y, -, hy, -, hyW, hyk⟩
    · exact absurd ((hW.kind d hdW).symm.trans (hseam d e)) nofun
    · refine ⟨y, ⟨hyW, hyk⟩, (eq_or_eq_boundaryMate (C := C.unglue hW) (by simp [hd.2]) ?_
        hy).resolve_left
        fun e : y = d => hyW (by rw [e]; exact hdW)⟩
      simp [hUk ⟨hyW, hyk⟩]
  have hUy : (C.unglue hW).mark y = true := by
    rw [hyd, mark_boundaryMate (C := C.unglue hW) d, hd.1]
  have hUy' : (C.unglue hW).mark (C.boundaryMate y) = true := by
    by_contra e
    have h := hsame (hbm hy) e
    rw [C.boundaryMate_boundaryMate] at h
    rw [← h, mark_boundaryMate (C := C.unglue hW) (C.boundaryMate y)] at hUy
    exact e hUy
  have hfwd : ∀ i : ℕ, (∃ x, Old x ∧ (C.unglue hW).mark x = true ∧
        (C.unglue hW).turn.SameCycle (C.next y) x) ∨
      Old ((C.turn ^ i) (C.next y)) ∧
        (C.unglue hW).turn.SameCycle (C.next y) ((C.turn ^ i) (C.next y)) := by
    intro i
    induction i with
    | zero => exact .inr ⟨hnext hy, .refl _ _⟩
    | succ i ih =>
      rcases ih with h | ⟨h₁, h₂⟩
      · exact .inl h
      by_cases hm : (C.unglue hW).mark ((C.turn ^ i) (C.next y)) = true
      · exact .inl ⟨_, h₁, hm, h₂⟩
      refine .inr ?_
      rw [pow_succ', Perm.mul_apply, turn_apply]
      refine ⟨hnext (hbm h₁), h₂.trans ?_⟩
      rw [← hsame h₁ hm]
      exact (Perm.SameCycle.refl (C.unglue hW).turn _).apply_right
  obtain ⟨n, hn⟩ := (Perm.SameCycle.symm (f := C.turn)
    (⟨1, by rw [zpow_one, turn_apply, C.boundaryMate_boundaryMate]⟩ :
      C.turn.SameCycle (C.boundaryMate y) (C.next y))).exists_nat_pow_eq
  have hdy : (C.unglue hW).turn.SameCycle d (C.next y) := ⟨1, by rw [zpow_one, hyd]; rfl⟩
  rcases hfwd n with ⟨x, hx, hm, h⟩ | ⟨h₁, h₂⟩
  · exact ⟨x, fun e => hx.1 (by subst e; exact hdW), ⟨hm, hUk hx⟩, hdy.trans h⟩
  · rw [hn] at h₁ h₂
    exact ⟨_, fun e : C.boundaryMate y = d => h₁.1 (e ▸ hdW), ⟨hUy', hUk h₁⟩, hdy.trans h₂⟩

end IsUngluable

/-- **Ungluing makes no loose end**: where a line of marks meets a new lake it goes on beside
it. -/
theorem HasClosedMarks.unglue {C : PatternedComplex} (hM : C.HasClosedMarks)
    (hsc : C.HasSeparateCaps) (hseam : ∀ d, C.mark d = true → C.kind d = .lake)
    {W : Finset (Fin C.size)} (hW : C.IsUngluable W) : (C.unglue hW).HasClosedMarks := by
  classical
  let Old : Fin C.size → Prop := fun x => x ∉ W ∧ C.kind x = .lake
  have hold : ∀ {x : Fin C.size}, C.kind x = .lake → Old x := fun {x} h =>
    ⟨fun e => by simp [hW.kind x e] at h, h⟩
  have hUk : ∀ {x : Fin C.size}, Old x → (C.unglue hW).kind x = .lake := fun {x} h =>
    (kind_unglue_of_not_mem hW h.1).trans h.2
  have hprev : ∀ {x : Fin C.size}, Old x → Old (C.next.symm x) := fun {x} h => by
    refine hold ?_
    rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, h.2]
  have hbm : ∀ {x : Fin C.size}, Old x → Old (C.boundaryMate x) := fun {x} h => hold (hsc x h.2)
  have hkeep : ∀ {x : Fin C.size}, Old x → (C.unglue hW).boundaryMate x ∉ W →
      (C.unglue hW).boundaryMate x = C.boundaryMate x := fun h =>
    hW.boundaryMate_unglue_of_notMem h.1 h.2
  intro (d : Fin C.size) hd
  by_cases hdW : d ∈ W
  · exact hW.exists_isLineDart_of_mem hsc hseam hd hdW
  · have hdk : Old d := ⟨hdW, (kind_unglue_of_not_mem hW hdW).symm.trans hd.2⟩
    let back : Fin C.size → Fin C.size := fun q => C.boundaryMate (C.next.symm q)
    have hback : ∀ q, C.turn (back q) = q := fun q => by
      simp only [back, turn_apply, C.boundaryMate_boundaryMate, Equiv.apply_symm_apply]
    have hcycle : ∀ (q : Fin C.size) (i : ℕ), (C.turn ^ i) (back^[i] q) = q := by
      intro q i
      induction i generalizing q with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply, pow_succ', Perm.mul_apply, ih, hback]
    have hbwd : ∀ i, (∃ x : Fin C.size, x ≠ d ∧ (C.unglue hW).IsLineDart x ∧
          (C.unglue hW).turn.SameCycle d x) ∨
        Old (back^[i] d) ∧ (C.unglue hW).turn.SameCycle d (back^[i] d) ∧
          (0 < i → (C.unglue hW).boundaryMate (back^[i] d) ∉ W) := by
      intro i
      induction i with
      | zero => exact .inr ⟨hdk, .refl _ _, fun h => absurd h (lt_irrefl 0)⟩
      | succ i ih =>
        rcases ih with h | ⟨h₁, h₂, -⟩
        · exact .inl h
        rw [Function.iterate_succ_apply']
        set q := back^[i] d
        set z := C.next.symm q with hzdef
        have hz : Old z := hprev h₁
        have hpre : (C.unglue hW).turn.SameCycle d ((C.unglue hW).boundaryMate z) := h₂.trans
          (Perm.SameCycle.symm (f := (C.unglue hW).turn) ⟨1, by
            rw [zpow_one]
            exact (congrArg C.next (boundaryMate_boundaryMate (C := C.unglue hW) z)).trans
              (C.next.apply_symm_apply q)⟩)
        by_cases hW' : (C.unglue hW).boundaryMate z ∈ W
        · have hm : (C.unglue hW).mark z = true := (mark_unglue hW z).2 (.inr ⟨_, z,
            circleSetoid_boundaryMate (C := C.unglue hW) z, Setoid.refl' _ _, hW', hz.1, hz.2⟩)
          exact .inl ⟨_, fun e => hdW (e ▸ hW'), ⟨(mark_boundaryMate (C := C.unglue hW) z).trans hm,
            kind_unglue_of_mem hW hW'⟩, hpre⟩
        · have e := hkeep hz hW'
          rw [e] at hpre
          refine .inr ⟨hbm hz, hpre, fun _ => ?_⟩
          change (C.unglue hW).boundaryMate (C.boundaryMate z) ∉ W
          rw [← e]
          exact fun h => hz.1 ((boundaryMate_boundaryMate (C := C.unglue hW) z) ▸ h)
    by_cases hmW : (C.unglue hW).boundaryMate d ∈ W
    · set n := orderOf C.turn
      have hn : back^[n] d = d := by
        have := hcycle d n
        rwa [pow_orderOf_eq_one] at this
      rcases hbwd n with h | ⟨-, -, h⟩
      · exact h
      · exact absurd hmW (hn ▸ h (orderOf_pos _))
    · have hC : C.mark d = true := by
        rcases (mark_unglue hW d).1 hd.1 with e | ⟨x, -, hx, -, hxW, -, -⟩
        · exact e
        · refine absurd hxW ?_
          rcases eq_or_eq_boundaryMate (C := C.unglue hW) (by simp [hd.2])
            (by rw [kind_unglue_of_mem hW hxW]; exact nofun) hx with rfl | rfl
          exacts [hdW, hmW]
      obtain ⟨e, hne, hel, hde⟩ := hM d ⟨hC, hdk.2⟩
      obtain ⟨n, hn⟩ := hde.symm.exists_nat_pow_eq
      have hn' : back^[n] d = e := (C.turn ^ n).injective ((hcycle d n).trans hn.symm)
      rcases hbwd n with h | ⟨h₁, h₂, -⟩
      · exact h
      · rw [hn'] at h₁ h₂
        exact ⟨e, hne, ⟨mark_unglue_of_mark hW hel.1, hUk h₁⟩, h₂⟩

end NormalSurfaces.Knottedness.PatternedComplex
