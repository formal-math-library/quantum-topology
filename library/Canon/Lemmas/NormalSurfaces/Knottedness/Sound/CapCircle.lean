/-
The marks round a face of a cap.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapDiscs
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Sectors
import Canon.Lemmas.NormalSurfaces.Knottedness.EndParts

/-!
# The marks round a face of a cap

A face of a cap off the chain has one circle in its boundary, so what passes from each marked dart
to the marked dart that follows it round the face holds for all of them or for none. When the
pattern has no loose end, at most three marks at a vertex form one cycle of sectors there.

## Main results

* `PatternedComplex.IsCap.forall_of_succ`: induction round a face.
* `PatternedComplex.IsCap.markDegree_eq_card`: the marks at a vertex form one cycle.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {out : List (Fin C.size)} {lakes : Fin 3}

/-- A sector of lakes lies in one face. -/
theorem Sector.faceSetoid_mate (hsep : C.HasSeparateCaps) {x y : Fin C.size} (h : C.Sector x y)
    (hk : C.kind x = .lake) : C.faceSetoid (C.boundaryMate x) y := by
  obtain ⟨-, -, n, hn, rfl, hfree⟩ := h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlake : ∀ i, C.kind ((C.turn ^ i) x) = .lake := fun i => by
    induction i with
    | zero => exact hk
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, turn_apply, next_apply, C.kind_next, hsep _ ih]
  clear hn
  induction n with
  | zero =>
    rw [zero_add, pow_one, turn_apply]
    exact faceSetoid_next (hsep _ hk)
  | succ n ih =>
    rw [pow_succ' C.turn (n + 1), Perm.mul_apply, turn_apply]
    exact Setoid.trans' _ (ih fun i hi hi' => hfree i hi (by omega)) (Setoid.trans' _
      (faceSetoid_boundaryMate (hlake _) (hsep _ (hlake _)) (hfree _ (by omega) (by omega)))
      (faceSetoid_next (hsep _ (hlake _))))

namespace IsCap

variable (h : C.IsCap out lakes)
include h

omit h in
/-- The mark that follows is a bijection, so what it keeps it also brings back. -/
private theorem exists_succ_iff {P : Fin C.size → Prop}
    (hP : ∀ x y, C.IsLineDart x → C.Sector (C.boundaryMate x) y → P x → P y) :
    ∃ s : {x // C.IsLineDart x} → {y // C.IsLineDart y},
      (∀ x, C.Sector (C.boundaryMate x.1) (s x).1) ∧ ∀ x, P x.1 ↔ P (s x).1 := by
  classical
  have hs : ∀ x : {x // C.IsLineDart x}, ∃ y : {y // C.IsLineDart y},
      C.Sector (C.boundaryMate x.1) y.1 := fun x => by
    obtain ⟨y, hy, hxy, -⟩ := exists_sector x.2.boundaryMate.1
    exact ⟨⟨y, x.2.boundaryMate.of_sameCycle hy.2.1 hxy⟩, hy⟩
  choose s hs using hs
  have hinj : Function.Injective s := fun x x' e => Subtype.ext (C.boundaryMate.injective
    ((hs x).left_unique (e ▸ hs x')))
  have hiff : ∀ x, P x.1 ↔ P (s x).1 := fun x => by
    refine ⟨hP _ _ x.2 (hs x), fun hx => ?_⟩
    let S := Finset.univ.filter fun x : {x // C.IsLineDart x} => P x.1
    have himage : S.image s = S := Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP _ _ x.2 (hs x) (Finset.mem_filter.1 hx).2⟩)
      (Finset.card_image_of_injective _ hinj).ge
    obtain ⟨x', hx', e⟩ := Finset.mem_image.1
      (himage.ge (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
    exact hinj e ▸ (Finset.mem_filter.1 hx').2
  exact ⟨s, hs, hiff⟩

/-- **Induction round a face.** What passes from the marked darts of a face to the ones following
them holds for all of its marked darts when for one. -/
theorem forall_of_succ {P : Fin C.size → Prop}
    (hP : ∀ x y, C.IsLineDart x → C.Sector (C.boundaryMate x) y → P x → P y) {d e : Fin C.size}
    (hd : C.IsLineDart d) (hq : d ∉ C.quadDarts out) (he : C.IsLineDart e)
    (hde : C.faceSetoid d e) (hPd : P d) : P e := by
  classical
  -- the successor is a permutation, so nothing new comes in
  obtain ⟨s, hs, hiff⟩ := exists_succ_iff hP
  -- the value at a flag is that at the first mark ahead round its vertex
  let first : Fin C.size → Fin C.size → Prop := fun x y =>
    C.mark y = true ∧ ∃ n, (C.turn ^ n) x = y ∧ ∀ i, i < n → C.mark ((C.turn ^ i) x) = false
  let v : C.LakeFlag → Prop := fun φ =>
    ∀ y, first (bif φ.2 then C.next φ.1.1 else φ.1.1) y → P y
  have hshift : ∀ x y, C.mark x = false → (first x y ↔ first (C.turn x) y) := by
    intro x y hx
    refine and_congr_right fun hy => ⟨?_, ?_⟩
    · rintro ⟨_ | n, rfl, hn⟩
      · exact absurd hy (by simp [hx])
      · refine ⟨n, by rw [pow_succ, Perm.mul_apply], fun i hi => ?_⟩
        simpa [pow_succ] using hn (i + 1) (by omega)
    · rintro ⟨n, rfl, hn⟩
      refine ⟨n + 1, by rw [pow_succ, Perm.mul_apply], fun i hi => ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · simpa using hx
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simpa [pow_succ] using hn j (by omega)
  have hcorner : ∀ φ, v (C.lakeCornerPerm φ) = v φ := by
    rintro ⟨x, _ | _⟩
    · simp [v, lakeCornerPerm_tail, -next_apply]
    · simp [v, lakeCornerPerm_head, -next_apply]
  have hmate : ∀ φ, v (C.slitMatePerm φ) = v φ := fun φ => by
    cases hu : C.mark φ.1.1
    swap
    · rw [slitMatePerm_of_mark hu]
    rw [slitMatePerm_of_not_mark hu (h.mate_lake _ φ.1.2)]
    obtain ⟨⟨x, hx⟩, _ | _⟩ := φ <;>
      refine propext (forall_congr' fun y => imp_congr_left ?_)
    · exact (hshift x y hu).symm
    · simpa [turn_apply, boundaryMate_boundaryMate, -next_apply] using
        hshift (C.boundaryMate x) y ((mark_boundaryMate x).trans hu)
  have hfix : ∀ φ : C.LakeFlag, C.slitMatePerm φ = φ → C.IsLineDart φ.1.1 ∧ (v φ ↔ P φ.1.1) := by
    intro φ hφ
    have hu : C.mark φ.1.1 = true := by
      by_contra hu
      rw [slitMatePerm_of_not_mark (by simpa using hu) (h.mate_lake _ φ.1.2)] at hφ
      simpa using congrArg Prod.snd hφ
    obtain ⟨⟨x, hx⟩, _ | _⟩ := φ
    · refine ⟨⟨hu, hx⟩, fun hv => hv x ⟨hu, 0, rfl, fun i hi => absurd hi (by omega)⟩, ?_⟩
      rintro hp y ⟨hy, _ | n, rfl, hn⟩
      · exact hp
      · have := hn 0 (by omega)
        rw [pow_zero, Perm.one_apply] at this
        exact Bool.noConfusion (hu.symm.trans this)
    · have hiff' : ∀ y, first (C.next x) y ↔ C.Sector (C.boundaryMate x) y := by
        have hturn : C.turn (C.boundaryMate x) = C.next x := by
          rw [turn_apply, boundaryMate_boundaryMate]
        intro y
        constructor
        · rintro ⟨hy, n, rfl, hn⟩
          refine ⟨(mark_boundaryMate x).trans hu, hy, n + 1, n.succ_pos,
            by rw [pow_succ, Perm.mul_apply, hturn], fun i hi hi' => ?_⟩
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simpa [pow_succ, hturn, -next_apply] using hn j (by omega)
        · rintro ⟨-, hy, n, hn, rfl, hfree⟩
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          refine ⟨hy, m, by rw [pow_succ, Perm.mul_apply, hturn], fun i hi => ?_⟩
          simpa [pow_succ, hturn, -next_apply] using hfree (i + 1) i.succ_pos (by omega)
      refine ⟨⟨hu, hx⟩, fun hv =>
        (hiff ⟨x, hu, hx⟩).2 (hv _ ((hiff' _).2 (hs ⟨x, hu, hx⟩))), ?_⟩
      exact fun hp y hy => hP x y ⟨hu, hx⟩ ((hiff' y).1 hy) hp
  have key : ∀ φ ψ, Knottedness.boundarySetoid C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm φ ψ →
      (P φ.1.1 ↔ P ψ.1.1) := by
    intro φ ψ r
    induction r with
    | rel φ ψ r =>
      rcases r.2.2 with rfl | r'
      · rw [lakeEndPerm_apply]
      · rw [← (hfix φ r.1).2, ← (hfix ψ r.2.1).2]
        exact iff_of_eq (circleSetoid_le (α := C.lakeCornerPerm) (τ := C.slitMatePerm)
          (r := Setoid.ker v) (fun p => (hcorner p).symm) (fun p => (hmate p).symm) r')
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ (h.boundarySetoid_of_faceSetoid hd.2 he.2 hq hd.1 he.1 hde)).1 hPd

variable (hm : C.HasClosedMarks)
include hm

/-- **The marks at a vertex form one cycle.** -/
theorem markDegree_eq_card {d : Fin C.size} (hd : C.IsLineDart d) :
    C.markDegree d = Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle d e} := by
  have hle : C.markDegree d ≤ 3 := by
    have := h.degree d hd.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  have hset : ∀ x, C.IsLineDart x → {e | C.IsLineDart e ∧ C.turn.SameCycle x e}.ncard =
      Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle x e} := fun x _ => rfl
  rw [← hset d hd]
  refine congrArg Set.ncard (Set.Subset.antisymm (fun e he => ?_) fun e he =>
    ⟨he.1.2, he.1.1, (vertexSetoid_of_sameCycle_turn hd.kind_ne he.2).1⟩)
  refine ⟨⟨he.2.1, he.1⟩, by_contra fun hne => ?_⟩
  have hel : C.IsLineDart e := ⟨he.2.1, he.1⟩
  have hsub : {x | C.IsLineDart x ∧ C.turn.SameCycle d x} ∪
      {x | C.IsLineDart x ∧ C.turn.SameCycle e x} ⊆
        {x | C.kind x = .lake ∧ C.mark x = true ∧ C.vertexSetoid d x} := by
    rintro x (hx | hx)
    · exact ⟨hx.1.2, hx.1.1, (vertexSetoid_of_sameCycle_turn hd.kind_ne hx.2).1⟩
    · exact ⟨hx.1.2, hx.1.1, Setoid.trans' _ he.2.2
        (vertexSetoid_of_sameCycle_turn hel.kind_ne hx.2).1⟩
  have hdisj : Disjoint {x | C.IsLineDart x ∧ C.turn.SameCycle d x}
      {x | C.IsLineDart x ∧ C.turn.SameCycle e x} :=
    Set.disjoint_left.2 fun x hx hx' => hne (hx.2.trans hx'.2.symm)
  have := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hdisj, hset d hd, hset e hel] at this
  have := hm.two_le_card hd
  have := hm.two_le_card hel
  unfold markDegree at hle
  omega

/-- Marks at one vertex branch alike. -/
theorem markDegree_of_sameCycle {d e : Fin C.size} (hd : C.IsLineDart d) (he : C.IsLineDart e)
    (hde : C.turn.SameCycle d e) : C.markDegree e = C.markDegree d := by
  rw [h.markDegree_eq_card hm he, h.markDegree_eq_card hm hd]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr_right fun _ =>
    ⟨hde.trans, hde.symm.trans⟩)

/-- Where the marks do not branch each of two follows the other. -/
theorem sector_two {d y : Fin C.size} (hd : C.IsLineDart d) (h₃ : C.markDegree d ≠ 3)
    (hy : C.Sector d y) : C.Sector y d ∧ d ≠ y := by
  have hdeg := h.degree d hd.2
  have hcard := h.markDegree_eq_card hm hd
  have := hm.two_le_card hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  obtain ⟨u, hu, hdu, hud, -⟩ := exists_two_sectors hd (by omega)
  rw [hy.unique hdu]
  exact ⟨hud, hu.symm⟩

/-- Where they branch the three follow one another. -/
theorem sector_three {d y w : Fin C.size} (hd : C.IsLineDart d) (h₃ : C.markDegree d = 3)
    (hy : C.Sector d y) (hw : C.Sector y w) :
    C.Sector w d ∧ d ≠ y ∧ y ≠ w ∧ w ≠ d ∧ C.markDegree y = 3 ∧ C.markDegree w = 3 := by
  obtain ⟨B, hB, hBs, hall⟩ :=
    exists_three_sectors hd ((h.markDegree_eq_card hm hd).symm.trans h₃)
  obtain ⟨i, rfl⟩ := hall d hd (Perm.SameCycle.refl _ _)
  obtain rfl := hy.unique (hBs i).1
  obtain rfl := hw.unique (hBs (i + 1)).1
  have hne : ∀ j k : Fin 3, j ≠ k → B j ≠ B k := fun _ _ e e' => e (hB e')
  refine ⟨?_, hne _ _ ((by decide : ∀ j : Fin 3, j ≠ j + 1) i),
    hne _ _ ((by decide : ∀ j : Fin 3, j ≠ j + 1) _),
    hne _ _ ((by decide : ∀ j : Fin 3, j + 1 + 1 ≠ j) i),
    (h.markDegree_of_sameCycle hm hd (hBs _).2.1 hy.sameCycle).trans h₃,
    (h.markDegree_of_sameCycle hm hd (hBs _).2.1 (hy.sameCycle.trans hw.sameCycle)).trans h₃⟩
  have e : i + 1 + 1 + 1 = i := (by decide : ∀ j : Fin 3, j + 1 + 1 + 1 = j) i
  simpa [e] using (hBs (i + 1 + 1)).1

/-- Three marks at a vertex branch there. -/
theorem markDegree_eq_three {d y w : Fin C.size} (hd : C.IsLineDart d) (hy : C.IsLineDart y)
    (hw : C.IsLineDart w) (hdy : C.turn.SameCycle d y) (hdw : C.turn.SameCycle d w) (h₁ : d ≠ y)
    (h₂ : y ≠ w) (h₃ : w ≠ d) : C.markDegree d = 3 := by
  have hdeg := h.degree d hd.2
  have hcard := h.markDegree_eq_card hm hd
  have hthree : 3 ≤ Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle d e} := by
    refine le_of_eq_of_le (Nat.card_fin 3).symm (Nat.card_le_card_of_injective
      ![⟨d, hd, Perm.SameCycle.refl _ _⟩, ⟨y, hy, hdy⟩, ⟨w, hw, hdw⟩] fun i j e => ?_)
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  omega

end IsCap

end NormalSurfaces.Knottedness.PatternedComplex
