/-
The pattern of a part under a pattern of the plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CornerValue
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.RefinedGap
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeHeight

/-!
# The pattern pushed into a part

A pattern on a cell and a refinement of the boundary of the cell give a pattern of the part: in
lakes its arcs are those of the depth seen in the refinement, and inside the part those of the
height of the sides of its circles, carried along the edges from the lakes and falling to zero in
the middle of the other edges.

## Main definitions

* `PatternedComplex.IsRefinement.IsPushed`: the pattern of the part and its height of sides.

## Main results

* `PatternedComplex.IsRefinement.exists_isPushed`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

namespace IsHeight

variable {C : PatternedComplex} {count : Fin C.size → ℕ} {h h' : Place count → ℤ}

/-- Heights that agree on a region have the same arcs there. -/
theorem arcFun_congr (hh : IsHeight h) (hh' : IsHeight h') {p : Point count}
    (heq : ∀ x : Place count, C.SameRegion p.1 x.1 → h' x = h x) :
    hh'.arcFun p = hh.arcFun p := by
  obtain ⟨a, b, hp, hu, hf, ha, hb⟩ := hh.exists_arc p
  have hreg : C.SameRegion p.1 a.1 := by
    rcases hp with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact (IsFall.sameRegion hf).symm
  have hu' : IsUp h' a := by
    rw [IsUp, heq a.before hreg, heq a.place hreg]
    exact hu
  obtain ⟨n, hn, habove, hle⟩ := hf
  have hf' : IsFall h' a.place (h' a.before) b := by
    refine ⟨n, hn, fun j hj => ?_, ?_⟩
    · rw [heq _ (hreg.trans (sameRegion_iterate_succPlace a.place j)), heq a.before hreg]
      exact habove j hj
    · rw [heq a.before hreg, heq b.place (hreg.trans
        (IsFall.sameRegion ⟨n, hn, habove, hle⟩))]
      exact hle
  rcases hp with rfl | rfl
  · rw [ha, hh'.arcFun_of_isUp hu' hf']
  · rw [hb, hh'.arcFun_fall hf']

/-- A height kept along the arcs of a pattern is one on a face. -/
theorem apply_eq_of_arc {P : C.Pattern} {g : Place P.count → ℤ} (hg : IsHeight g)
    (harc : ∀ p, g (P.arc p).place = g p.before) {x y : Place P.count}
    (hxy : P.faceSetoid x y) : g x = g y := by
  refine Setoid.eqvGen_le (s := Setoid.ker g) ?_ hxy
  intro a b hab
  show g a = g b
  rw [hab, Pattern.nextGap]
  split
  · next hlt => exact (harc ⟨a.1, ⟨a.2.1, hlt⟩⟩).symm
  · next hlt =>
    rw [hg.corner]
    exact congrArg g (Place.ext_val rfl (by have := a.2.2; simp only [Fin.val_last]; omega))

end IsHeight

namespace IsRefinement

variable {X Y : PatternedComplex} {cell : Fin X.size → Prop}
  {path : Fin X.size → List (Fin Y.size)} {face : Fin Y.size → Fin X.size}
  {P : X.Pattern} {hP g : Place P.count → ℤ}

/-- A pattern of the part pushed in from the cell: the heights `H` of its arcs are the depth seen
in the lakes and elsewhere the heights `G` of the sides of its circles. -/
structure IsPushed (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (P : X.Pattern) (hP g : Place P.count → ℤ) (Q : Y.Pattern)
    (H G : Place Q.count → ℤ) : Prop where
  /-- The numbers of points in lakes. -/
  count_lake : ∀ e, Y.kind e = .lake → Q.count e = refCount P hP cell path face e
  /-- The arcs are those of a height. -/
  height : IsHeight H
  /-- The arcs. -/
  arc : ∀ p, Q.arc p = height.arcFun p
  /-- In lakes the height is the depth. -/
  apply_lake : ∀ x : Place Q.count, Y.kind x.1 = .lake →
    H x = hP (refGap P hP cell path face x.1 x.2.1)
  /-- Elsewhere it is that of the sides. -/
  apply_ne_lake : ∀ x : Place Q.count, Y.kind x.1 ≠ .lake → H x = G x
  /-- The sides in lakes are those of the cell. -/
  side_lake : ∀ x : Place Q.count, Y.kind x.1 = .lake →
    G x = g (refGap P hP cell path face x.1 x.2.1)
  /-- The sides are a height. -/
  side_height : IsHeight G
  /-- The sides are never negative. -/
  side_nonneg : ∀ x, 0 ≤ G x
  /-- The sides agree at an edge. -/
  side_flip : ∀ x, G (Q.reverseGap Y.flip Q.count_flip x) = G x
  /-- The sides agree across gluing. -/
  side_glue : ∀ x, Y.kind x.1 = .glued → G (Q.reverseGap Y.glue Q.count_glue x) = G x
  /-- Caps are off the sides. -/
  side_cap : ∀ x, Y.kind x.1 = .cap → G x = 0
  /-- On an edge without boundary the sides fall to zero and rise again. -/
  bridge : ∀ d, (∀ e, circleSetoid Y.flip Y.glue d e → Y.kind e = .glued) →
    ∃ i : ℕ, i ≤ Q.count d ∧ ∀ j : Fin (Q.count d + 1), G ⟨d, j⟩ = |(j : ℤ) - i|

/-- In glued regions the arcs are those of the sides. -/
theorem IsPushed.glued_arc {Q : Y.Pattern} {H G : Place Q.count → ℤ}
    (hQ : IsPushed cell path face P hP g Q H G) {p : Point Q.count}
    (hp : Y.kind p.1 = .glued) : Q.arc p = hQ.side_height.arcFun p := by
  rw [hQ.arc]
  refine (IsHeight.arcFun_congr hQ.height hQ.side_height fun x hx => ?_).symm
  refine (hQ.apply_ne_lake x ?_).symm
  rw [Y.kind_eq_of_sameRegion hx, hp]
  decide

variable (h : IsRefinement cell path face) (hd : P.IsDepth hP)
include h

/-- A dart of the boundary and its mate are lakes together. -/
theorem kind_boundaryMate_iff (e : Fin Y.size) :
    Y.kind (Y.boundaryMate e) = .lake ↔ Y.kind e = .lake :=
  ⟨fun he => by simpa [boundaryMate_boundaryMate] using h.kind_mate _ he, h.kind_mate e⟩

include hd

/-- The values of a height of sides agree at an edge of the lakes. -/
theorem apply_refGap_boundaryMate
    (hgflip : ∀ x, g (P.reverseGap X.flip P.count_flip x) = g x)
    {e : Fin Y.size} (he : Y.kind e = .lake) {i : ℕ}
    (hi : i ≤ refCount P hP cell path face e) :
    g (refGap P hP cell path face (Y.boundaryMate e) (refCount P hP cell path face e - i)) =
      g (refGap P hP cell path face e i) := by
  by_cases hr : Y.IsRim cell path e
  · rw [h.refGap_boundaryMate_of_isRim hr hi, hgflip]
  · rw [h.refGap_boundaryMate_of_not_isRim hd he hr hi]

/-- The sides at the corners of a part: those at the tails in lakes, none at caps. -/
theorem exists_tailValue (hcap : Y.IsVertexCapped) (hopen : Y.HasOpenSideEdges)
    (hg : IsHeight g) (hg0 : ∀ x, 0 ≤ g x)
    (hgflip : ∀ x, g (P.reverseGap X.flip P.count_flip x) = g x)
    (hgarc : ∀ p, g (P.arc p).place = g p.before) :
    ∃ gc : Fin Y.size → ℤ, (∀ d, 0 ≤ gc d) ∧ (∀ d, gc (Y.rot d) = gc d) ∧
      (∀ d, Y.kind d = .glued → gc (Y.next (Y.glue d)) = gc d) ∧
      (∀ d, Y.kind d = .cap → gc d = 0) ∧
      ∀ d, Y.kind d = .lake → gc d = g (tailGap P hP cell path face d) := by
  classical
  let v : Fin Y.size → ℤ := fun e =>
    if Y.kind e = .lake then g (tailGap P hP cell path face e) else 0
  have hv : ∀ e, Y.kind e ≠ .glued → v (Y.next (Y.boundaryMate e)) = v e := by
    intro e _
    by_cases hl : Y.kind e = .lake
    · have hm := h.kind_mate e hl
      have hn : Y.kind (Y.next (Y.boundaryMate e)) = .lake := by rwa [next_apply, Y.kind_next]
      simp only [v, if_pos hl, if_pos hn]
      rw [← hg.apply_eq_of_arc hgarc (h.faceSetoid_refGap_zero hd e),
        ← hg.apply_eq_of_arc hgarc (h.faceSetoid_refGap_last hd hm), h.refCount_boundaryMate e,
        ← h.apply_refGap_boundaryMate hd hgflip hl (Nat.zero_le _), Nat.sub_zero]
    · have hn : ¬ Y.kind (Y.next (Y.boundaryMate e)) = .lake := by
        rw [next_apply, Y.kind_next]
        exact mt (h.kind_boundaryMate_iff e).1 hl
      simp only [v, if_neg hl, if_neg hn]
  obtain ⟨gc, hrot, hglue, hgc⟩ := exists_cornerValue hcap hopen hv
  have hlake : ∀ d, Y.kind d = .lake → gc d = g (tailGap P hP cell path face d) := fun d hd' => by
    rw [hgc d (by rw [hd']; decide)]
    exact if_pos hd'
  have hcap0 : ∀ d, Y.kind d = .cap → gc d = 0 := fun d hd' => by
    rw [hgc d (by rw [hd']; decide)]
    exact if_neg (by rw [hd']; decide)
  refine ⟨gc, fun d => ?_, hrot, hglue, hcap0, hlake⟩
  have key : ∀ e, Y.kind e ≠ .glued → 0 ≤ gc e := fun e he => by
    rw [hgc e he]
    simp only [v]
    split
    · exact hg0 _
    · exact le_rfl
  rcases hcap d with h₁ | h₁ | h₁
  · exact key d h₁
  · simpa [hrot] using key _ h₁
  · simpa [hrot] using key _ h₁

omit hd in
/-- The numbers of points of a part: those of the lakes along their edges, on the other edges
enough to fall from the value at one end to zero and rise to that at the other. -/
theorem exists_pushedCount {gc : Fin Y.size → ℤ} (hgc0 : ∀ d, 0 ≤ gc d)
    (hrot : ∀ d, gc (Y.rot d) = gc d)
    (hgcglue : ∀ d, Y.kind d = .glued → gc (Y.next (Y.glue d)) = gc d) :
    ∃ count : Fin Y.size → ℕ, (∀ d, count (Y.flip d) = count d) ∧
      (∀ d, count (Y.glue d) = count d) ∧ (∀ d, Y.kind d = .cap → count d = 0) ∧
      (∀ d, Y.kind d = .lake → count d = refCount P hP cell path face d) ∧
      ∀ d, (∀ e, circleSetoid Y.flip Y.glue d e → Y.kind e = .glued) →
        (count d : ℤ) = gc d + gc (Y.flip d) := by
  classical
  have hhead : ∀ d, gc (Y.next d) = gc (Y.flip d) := fun d => by rw [next_apply, hrot]
  let base : Fin Y.size → ℕ := fun e =>
    if Y.kind e = .lake then refCount P hP cell path face e else 0
  let IsEnd : Fin Y.size → Prop := fun d => ∃ e, Y.kind e ≠ .glued ∧
    circleSetoid Y.flip Y.glue d e
  let count : Fin Y.size → ℕ := fun d =>
    if hh : IsEnd d then base hh.choose else (gc d).toNat + (gc (Y.flip d)).toNat
  have hcountEnd : ∀ d e, Y.kind e ≠ .glued → circleSetoid Y.flip Y.glue d e →
      count d = base e := fun d e he hde => by
    have hh : IsEnd d := ⟨e, he, hde⟩
    simp only [count, dif_pos hh]
    rcases eq_or_eq_boundaryMate he hh.choose_spec.1
      (Setoid.trans' _ (Setoid.symm' _ hde) hh.choose_spec.2) with e' | e' <;> rw [e']
    simp only [base, h.kind_boundaryMate_iff]
    split
    · exact h.refCount_boundaryMate e
    · rfl
  have hinv : ∀ d d', circleSetoid Y.flip Y.glue d d' →
      (gc d').toNat + (gc (Y.flip d')).toNat = (gc d).toNat + (gc (Y.flip d)).toNat →
      count d' = count d := by
    intro d d' hdd hsum
    by_cases hh : IsEnd d
    · obtain ⟨e, he, hde⟩ := hh
      rw [hcountEnd d e he hde, hcountEnd d' e he (Setoid.trans' _ (Setoid.symm' _ hdd) hde)]
    · have hh' : ¬ IsEnd d' := fun ⟨e, he, hde⟩ => hh ⟨e, he, Setoid.trans' _ hdd hde⟩
      simp only [count, dif_neg hh, dif_neg hh']
      exact hsum
  refine ⟨count, fun d => hinv d _ (circleSetoid_left Y.flip Y.glue d) (by
      rw [Y.flip_flip, Nat.add_comm]), fun d => hinv d _ (circleSetoid_right Y.flip Y.glue d) ?_,
    fun d hd' => ?_, fun d hd' => ?_, fun d hb => ?_⟩
  · by_cases hk : Y.kind d = .glued
    · have h₁ := hgcglue (Y.glue d) (by rw [Y.kind_glue, hk])
      rw [Y.glue_glue, hhead] at h₁
      rw [← h₁, ← hhead (Y.glue d), hgcglue d hk, Nat.add_comm]
    · rw [Y.glue_eq_self hk]
  · rw [hcountEnd d d (by rw [hd']; decide) (Setoid.refl' _ _)]
    simp [base, hd']
  · rw [hcountEnd d d (by rw [hd']; decide) (Setoid.refl' _ _)]
    simp only [base, if_pos hd']
  · have hn : ¬ IsEnd d := fun ⟨e, he, hde⟩ => he (hb e hde)
    simp only [count, dif_neg hn, Nat.cast_add, Int.toNat_of_nonneg (hgc0 _)]

open Classical in
/-- The depth in the lakes and a height elsewhere make a height. -/
private theorem isHeight_pushed {count : Fin Y.size → ℕ}
    (hlake : ∀ d, Y.kind d = .lake → count d = refCount P hP cell path face d)
    {G : Place count → ℤ} (hG : IsHeight G) :
    IsHeight fun x : Place count =>
      if Y.kind x.1 = .lake then hP (refGap P hP cell path face x.1 x.2.1) else G x := by
  let H : Place count → ℤ := fun x =>
    if Y.kind x.1 = .lake then hP (refGap P hP cell path face x.1 x.2.1) else G x
  show IsHeight H
  exact
  { corner := fun d => by
      have hk : Y.kind (Y.next d) = Y.kind d := by rw [next_apply, Y.kind_next]
      by_cases hl : Y.kind d = .lake
      · rw [show H ⟨Y.next d, 0⟩ = _ from if_pos (hk.trans hl),
          show H ⟨d, Fin.last _⟩ = _ from if_pos hl,
          show ((Fin.last (count d) : Fin (count d + 1)) : ℕ) = refCount P hP cell path face d
            from hlake d hl]
        exact (hd.apply_eq (h.faceSetoid_refGap_zero hd (Y.next d))).trans
          (hd.apply_eq (h.faceSetoid_refGap_last hd hl)).symm
      · rw [show H ⟨Y.next d, 0⟩ = _ from if_neg (by rw [hk]; exact hl),
          show H ⟨d, Fin.last _⟩ = _ from if_neg hl]
        exact hG.corner d
    step := fun p => by
      by_cases hl : Y.kind p.1 = .lake
      · rw [show H p.place = hP (refGap P hP cell path face p.1 (p.2.1 + 1)) from if_pos hl,
          show H p.before = hP (refGap P hP cell path face p.1 p.2.1) from if_pos hl]
        obtain ⟨q, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ :=
          h.exists_refGap_succ hd hl (i := p.2.1) (hlake p.1 hl ▸ p.2.2) <;>
          have := hd.height.step q <;> have := hd.apply_eq h₁ <;>
          have := hd.apply_eq h₂ <;> omega
      · rw [show H p.place = _ from if_neg hl, show H p.before = _ from if_neg hl]
        exact hG.step p }

/-- **A pattern of the cell is pushed into the part.** -/
theorem exists_isPushed (hcap : Y.IsVertexCapped) (hopen : Y.HasOpenSideEdges)
    (hg : IsHeight g) (hg0 : ∀ x, 0 ≤ g x)
    (hgflip : ∀ x, g (P.reverseGap X.flip P.count_flip x) = g x)
    (hgarc : ∀ p, g (P.arc p).place = g p.before) :
    ∃ (Q : Y.Pattern) (H G : Place Q.count → ℤ), IsPushed cell path face P hP g Q H G := by
  classical
  obtain ⟨gc, hgc0, hrot, hgcglue, hgccap, hgclake⟩ :=
    h.exists_tailValue hd hcap hopen hg hg0 hgflip hgarc
  obtain ⟨count, hflip, hglue, hcapCount, hlake, hbridge⟩ :=
    h.exists_pushedCount (P := P) (hP := hP) hgc0 hrot hgcglue
  let v : Fin Y.size → ℕ → ℤ := fun e i =>
    if Y.kind e = .lake then g (refGap P hP cell path face e i) else 0
  have hkcap : ∀ {e}, Y.kind e ≠ .glued → ¬ Y.kind e = .lake → Y.kind e = .cap :=
    fun {e} h₁ h₂ => by cases hk : Y.kind e <;> simp_all
  obtain ⟨G, hG, hG0, hGflip, hGglue, hGv, hGb⟩ :=
    exists_edgeHeight (v := v) hflip hglue hgc0 hrot hgcglue
      (fun e he => by
        by_cases hl : Y.kind e = .lake
        · rw [show v e 0 = _ from if_pos hl, hgclake e hl]
          exact hg.apply_eq_of_arc hgarc (h.faceSetoid_refGap_zero hd e)
        · rw [show v e 0 = _ from if_neg hl, hgccap e (hkcap he hl)])
      (fun e he => by
        have hhead : gc (Y.flip e) = gc (Y.next e) := by rw [next_apply, hrot]
        by_cases hl : Y.kind e = .lake
        · rw [show v e (count e) = _ from if_pos hl, hhead,
            hgclake _ (by rwa [next_apply, Y.kind_next]), hlake e hl]
          exact hg.apply_eq_of_arc hgarc (h.faceSetoid_refGap_last hd hl)
        · rw [show v e (count e) = _ from if_neg hl, hhead,
            hgccap _ (by rw [next_apply, Y.kind_next]; exact hkcap he hl)])
      (fun e _ i hi => by
        by_cases hl : Y.kind e = .lake
        · simp only [v, if_pos hl, if_pos (h.kind_mate e hl)]
          rw [hlake e hl] at hi ⊢
          exact h.apply_refGap_boundaryMate hd hgflip hl hi
        · simp only [v, if_neg hl, if_neg (mt (h.kind_boundaryMate_iff e).1 hl)])
      (fun e he i hi => by
        by_cases hl : Y.kind e = .lake
        · simp only [v, if_pos hl]
          rw [hlake e hl] at hi
          obtain ⟨q, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h.exists_refGap_succ hd hl hi <;>
            have := hg.step q <;> have := hg.apply_eq_of_arc hgarc h₁ <;>
            have := hg.apply_eq_of_arc hgarc h₂ <;> omega
        · rw [hcapCount e (hkcap he hl)] at hi
          omega)
      (fun e _ i _ => by
        by_cases hl : Y.kind e = .lake
        · simp only [v, if_pos hl, hg0]
        · simp only [v, if_neg hl, le_refl])
      hbridge
  let H : Place count → ℤ := fun x =>
    if Y.kind x.1 = .lake then hP (refGap P hP cell path face x.1 x.2.1) else G x
  have hH : IsHeight H := h.isHeight_pushed hd hlake hG
  have hside : ∀ x y : Place count, Y.kind x.1 = .glued → y.1 = Y.glue x.1 →
      x.2.1 + y.2.1 = count x.1 → H y = H x := fun x y hk hy hs => by
    rw [show H y = _ from if_neg (by rw [hy, Y.kind_glue, hk]; decide),
      show H x = _ from if_neg (by rw [hk]; decide)]
    exact hGglue x y hk hy hs
  refine ⟨hH.pattern hflip hglue hcapCount hside, H, G, ?_⟩
  exact
    { count_lake := hlake
      height := hH
      arc := fun _ => rfl
      apply_lake := fun x hx => if_pos hx
      apply_ne_lake := fun x hx => if_neg hx
      side_lake := fun x hx => (hGv x (by rw [hx]; decide)).trans (if_pos hx)
      side_height := hG
      side_nonneg := hG0
      side_flip := fun x => hGflip x _ rfl (by
        show x.2.1 + (count x.1 - x.2.1) = count x.1
        have : x.2.1 < count x.1 + 1 := x.2.2
        omega)
      side_glue := fun x hk => hGglue x _ hk rfl (by
        show x.2.1 + (count x.1 - x.2.1) = count x.1
        have : x.2.1 < count x.1 + 1 := x.2.2
        omega)
      side_cap := fun x hx => (hGv x (by rw [hx]; decide)).trans (if_neg (by rw [hx]; decide))
      bridge := fun d hb => ⟨(gc d).toNat, by
          show (gc d).toNat ≤ count d
          have := hbridge d hb
          have := hgc0 (Y.flip d)
          omega, fun j => by
          rw [Int.toNat_of_nonneg (hgc0 d)]
          exact hGb ⟨d, j⟩ hb⟩ }

end IsRefinement

end NormalSurfaces.Knottedness.PatternedComplex
