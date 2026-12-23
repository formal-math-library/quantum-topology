/-
The copies at a following sheet are connected.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Coherent
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.RimPath
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.ExchangeLayers

/-!
# The layers at a shifted pair

Of the copies at a shifted pair of sets the upper ones belong to the first set and the lower ones
to the points off the second.  The gluing keeps the layer as long as the point stays, and where it
leaves leads to the other layer of the neighbour beyond the gap.  So when the pair is a band disc
and the sheet that follows it, both lists of copies are connected.

## Main results

* `PatternedComplex.Pattern.IsShiftPair.exists_glue_layerCopy`: the gluing of the layers.
* `PatternedComplex.Pattern.IsFollowingSheet.isConnected_blow`, `isConnected_blow_symm`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I u : Point P.count → Prop} {hA : IsArcSystem P.arc}

open Classical in
/-- Where the copy on one side of a point lies. -/
private theorem cast_layerCopy_val (b : Bool) (p : Point P.count)
    (hp : 0 < P.followWeight A u p) :
    ((layerCopy hA s (P.followWeight A u) b p hp).2.1 : ℤ) =
      (P.selfCarrier hA).copyStart (P.followWeight A u) p +
        if s p = b then (P.followWeight A u p : ℤ) - 1 else 0 := by
  rw [(layerCopy_spec b p hp).2]
  split <;> push_cast <;> omega

/-- Seen from glued regions, neighbours across a gap are neighbours. -/
private theorem upperGap_gluePoint_eq_lowerGap (hs : P.IsCoorientation s) {f q : Point P.count}
    (hk : C.kind f.1 = .glued) (he : P.upperGap s f = P.lowerGap s q) :
    P.upperGap s (P.gluePoint f) = P.lowerGap s (P.gluePoint q) := by
  have hkq : C.kind q.1 = .glued := by
    rw [← (adjacent_of_upperGap_eq_lowerGap he).1]
    exact hk
  rw [upperGap_gluePoint hs hk, he]
  exact (upperGap_gluePoint hs.not hkq).symm

/-- The gap below determines the neighbour above. -/
private theorem eq_of_lowerGap_eq {f q q' : Point P.count}
    (h : P.upperGap s f = P.lowerGap s q) (h' : P.upperGap s f = P.lowerGap s q') : q = q' :=
  eq_of_upperGap_eq_lowerGap (s := fun r => !s r) (f := q') (q := f)
    (by rw [lowerGap_not]; exact h'.symm) (by rw [lowerGap_not]; exact h.symm)

namespace IsShiftPair

variable (h : P.IsShiftPair s A u)
include h

omit h in
open Classical in
/-- The copies of neighbours follow one another. -/
private theorem start_above {f q : Point P.count} (he : P.upperGap s f = P.lowerGap s q) :
    ((P.selfCarrier hA).copyStart (P.followWeight A u) q : ℤ) +
        (if s q = false then (P.followWeight A u q : ℤ) - 1 else 0) =
      (P.selfCarrier hA).copyStart (P.followWeight A u) f +
        (if s f = true then (P.followWeight A u f : ℤ) - 1 else 0) + sideSign (s f) := by
  obtain ⟨hd, ⟨hf, hq, hi⟩ | ⟨hf, hq, hi⟩⟩ := adjacent_of_upperGap_eq_lowerGap he
  · have := Carrier.copyStart_eq_add (R := P.selfCarrier hA) (P.followWeight A u) (p := f)
      (q := q) hd hi
    simp [hf, hq, sideSign]
    omega
  · have := Carrier.copyStart_eq_add (R := P.selfCarrier hA) (P.followWeight A u) (p := q)
      (q := f) hd.symm hi
    simp [hf, hq, sideSign]
    omega

open Classical in
/-- **The gluing of the layers.** It keeps the layer, or leads from the upper one to the lower one
of the neighbour above, or from the lower one to the upper one of the neighbour below. -/
theorem exists_glue_layerCopy (hμ : (P.selfCarrier hA).SolvesMatching (P.followWeight A u))
    {x : Point P.count} (hk : C.kind x.1 = .glued) (b : Bool) (hb : if b then A x else ¬ u x)
    (hx : 0 < P.followWeight A u x) :
    ∃ y c, ∃ hy : 0 < P.followWeight A u y,
      (Carrier.blow hμ).gluePoint (layerCopy hA s (P.followWeight A u) b x hx) =
        layerCopy hA s (P.followWeight A u) c y hy ∧
      ((c = b ∧ y = P.gluePoint x ∧ if b then A y else ¬ u y) ∨
        (b = true ∧ c = false ∧ ¬ A (P.gluePoint x) ∧ ¬ u y ∧ u (P.gluePoint y) ∧
          P.lowerGap s (P.gluePoint y) = P.upperGap s x) ∨
        (b = false ∧ c = true ∧ u (P.gluePoint x) ∧ A y ∧
          P.upperGap s (P.gluePoint y) = P.lowerGap s x)) := by
  have hs := h.coorientation.glue x hk
  have hxv := P.val_gluePoint hk
  have e := h.copyStart_gluePoint hA x hk
  have hw := P.followWeight_gluePoint (A := A) (u := u) x
  simp only [layerChange] at e hw
  have hpos : ∀ y, A y ∨ ¬ u y → 0 < P.followWeight A u y := fun y hy => by
    by_cases a : A y <;> by_cases c : u y <;> simp [followWeight, a, c] at hy ⊢
  have hglue : ∀ y c (hy : 0 < P.followWeight A u y), y.1 = C.glue x.1 →
      ((P.selfCarrier hA).copyStart (P.followWeight A u) x : ℤ) +
          (if s x = b then (P.followWeight A u x : ℤ) - 1 else 0) +
        ((P.selfCarrier hA).copyStart (P.followWeight A u) y +
          (if s y = c then (P.followWeight A u y : ℤ) - 1 else 0)) + 1 =
        (P.selfCarrier hA).blownCount (P.followWeight A u) x.1 →
      (Carrier.blow hμ).gluePoint (layerCopy hA s _ b x hx) = layerCopy hA s _ c y hy := by
    intro y c hy hf e
    refine blow_gluePoint_layerCopy hμ b c x y hx hy hk hf ?_
    rw [← cast_layerCopy_val (hA := hA) b x hx, ← cast_layerCopy_val (hA := hA) c y hy] at e
    exact_mod_cast e
  cases b
  · simp only [Bool.false_eq_true, if_false] at hb
    by_cases hu' : u (P.gluePoint x)
    · have hne : P.layerChange u x ≠ 0 := by simp [layerChange, hb, hu']
      obtain ⟨f, hf⟩ : ∃ f, P.upperGap s f = P.lowerGap s x :=
        by_contra fun hn => hne (h.lower x hk fun f e => hn ⟨f, e⟩)
      obtain ⟨hd, -⟩ := adjacent_of_upperGap_eq_lowerGap hf
      have hf' := upperGap_gluePoint_eq_lowerGap h.coorientation (hd ▸ hk : C.kind f.1 = .glued) hf
      obtain ⟨hd', hsign⟩ := adjacent_of_upperGap_eq_lowerGap hf'
      have hA' : A (P.gluePoint f) := by
        have := h.step f x hk hf
        by_contra hn
        by_cases a : A f <;> simp [layerChange, hb, hu', hn, a] at this
      refine ⟨P.gluePoint f, true, hpos _ (Or.inl hA'), hglue _ _ _ ?_ ?_,
        Or.inr (Or.inr ⟨rfl, rfl, hu', hA', by rw [P.gluePoint_gluePoint]; exact hf⟩)⟩
      · rw [hd', fst_gluePoint]
      · have := start_above (hA := hA) (A := A) (u := u) hf'
        rw [hs] at this hsign
        simp only [if_neg hb, if_pos hu'] at e hw
        rcases hsign with ⟨g₁, g₂, -⟩ | ⟨g₁, g₂, -⟩ <;>
          cases hsx : s x <;> simp [hsx, g₁, sideSign] at e hw this g₂ ⊢ <;> omega
    · refine ⟨P.gluePoint x, false, hpos _ (Or.inr hu'), hglue _ _ _ (P.fst_gluePoint x) ?_,
        Or.inl ⟨rfl, rfl, by simpa using hu'⟩⟩
      rw [hs]
      simp only [if_neg hb, if_neg hu'] at e hw
      cases hsx : s x <;> simp [hsx] at e hw ⊢ <;> omega
  · simp only [if_true] at hb
    by_cases hA' : A (P.gluePoint x)
    · refine ⟨P.gluePoint x, true, hpos _ (Or.inl hA'), hglue _ _ _ (P.fst_gluePoint x) ?_,
        Or.inl ⟨rfl, rfl, by simpa using hA'⟩⟩
      rw [hs]
      simp only [if_pos hb, if_pos hA'] at e hw
      cases hsx : s x <;> simp [hsx] at e hw ⊢ <;> omega
    · have hne : P.layerChange A x ≠ 0 := by simp [layerChange, hb, hA']
      obtain ⟨q, hq⟩ := h.exists_above hk hne
      obtain ⟨hd, -⟩ := adjacent_of_upperGap_eq_lowerGap hq
      have hq' := upperGap_gluePoint_eq_lowerGap h.coorientation hk hq
      obtain ⟨hd', hsign⟩ := adjacent_of_upperGap_eq_lowerGap hq'
      have hstep := h.step x q (hd ▸ hk) hq
      have hu : u q ∧ ¬ u (P.gluePoint q) := by
        by_cases a : u q <;> by_cases c : u (P.gluePoint q) <;>
          simp [layerChange, hb, hA', a, c] at hstep ⊢
      refine ⟨P.gluePoint q, false, hpos _ (Or.inr hu.2), hglue _ _ _ ?_ ?_,
        Or.inr (Or.inl ⟨rfl, rfl, hA', hu.2, by rw [P.gluePoint_gluePoint]; exact hu.1,
          by rw [P.gluePoint_gluePoint]; exact hq.symm⟩)⟩
      · rw [← hd', fst_gluePoint]
      · have := start_above (hA := hA) (A := A) (u := u) hq'
        rw [hs] at this hsign
        simp only [if_pos hb, if_neg hA'] at e hw
        rcases hsign with ⟨g₁, g₂, -⟩ | ⟨g₁, g₂, -⟩ <;>
          cases hsx : s x <;> simp [hsx, g₂, sideSign] at e hw this g₁ ⊢ <;> omega

open Classical in
omit h in
/-- Every copy is an upper one of the first set or a lower one off the second. -/
private theorem exists_side (x : Σ p : Point P.count, Fin (P.followWeight A u p)) :
    ∃ b, (if b then A x.1 else ¬ u x.1) ∧ (P.selfCarrier hA).copyPoint _ x =
      layerCopy hA s (P.followWeight A u) b x.1 x.2.pos := by
  obtain ⟨b, hb⟩ := exists_layerCopy (s := s) (hA := hA) x.1 x.2
    (by have := P.followWeight_add (A := A) (u := u) x.1; omega)
  have hc := x.2.pos
  by_cases hA' : A x.1 <;> by_cases hu : u x.1
  · exact ⟨true, by simp [hA'], hb.trans (layerCopy_eq_of_one b true _ _
      (by simp [followWeight, hA', hu]))⟩
  · exact ⟨b, by cases b <;> simp [hA', hu], hb⟩
  · simp [followWeight, hA', hu] at hc
  · exact ⟨false, by simp [hu], hb.trans (layerCopy_eq_of_one b false _ _
      (by simp [followWeight, hA', hu]))⟩

variable (hP : P.IsConnected) (hA)
include hP

open Classical in
/-- Copies are connected when the upper ones are joined and every lower one off which the
surface has a point. -/
private theorem isConnected_blow_of_upper {a q : Point P.count} (ha : A a) (hq : u q)
    (hup : ∀ x (_hx : A x) (h₀ : 0 < P.followWeight A u a) (h₁ : 0 < P.followWeight A u x),
      Relation.EqvGen (fun x y => y = (Carrier.blow (h.solvesMatching hA)).arc x ∨
        y = (Carrier.blow (h.solvesMatching hA)).flipPoint x ∨
        y = (Carrier.blow (h.solvesMatching hA)).gluePoint x)
        (layerCopy hA s (P.followWeight A u) true a h₀)
        (layerCopy hA s (P.followWeight A u) true x h₁)) :
    (Carrier.blow (h.solvesMatching hA)).IsConnected := by
  have hμ := h.solvesMatching hA
  have hs := h.coorientation
  set T := Carrier.blow (h.solvesMatching hA)
  let R := Relation.EqvGen fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
  have htr : ∀ {x y z}, R x y → R y z → R x z := fun e e' => .trans _ _ _ e e'
  have hsymm : ∀ {x y}, R x y → R y x := fun e => .symm _ _ e
  have h₀ : 0 < P.followWeight A u a := by
    by_cases c : u a <;> simp [followWeight, ha, c]
  let root := layerCopy hA s (P.followWeight A u) true a h₀
  let W : Point P.count → Prop := fun p =>
    ¬ u p ∧ ∃ hp, ¬ R root (layerCopy hA s (P.followWeight A u) false p hp)
  have hW : ∀ p, ¬ W p := by
    intro p hp
    refine (hP.of_closed (G := W) ?_ ?_ ?_ hp q).1 hq
    · rintro x ⟨hu, hx, hn⟩
      refine ⟨fun e => hu ((h.arc_snd x).1 e), lt_of_lt_of_eq hx ((h.isWeight hA).arc x).symm,
        fun e => hn (htr e (hsymm ?_))⟩
      exact .rel _ _ (Or.inl (blow_arc_layerCopy hs hμ false x _).symm)
    · rintro x ⟨hu, hx, hn⟩
      refine ⟨fun e => hu ((h.flip_snd x).1 e), lt_of_lt_of_eq hx ((h.isWeight hA).flip x).symm,
        fun e => hn (htr e (hsymm ?_))⟩
      exact .rel _ _ (Or.inr (Or.inl (blow_flipPoint_layerCopy hs hμ false x _).symm))
    · rintro x ⟨hu, hx, hn⟩
      by_cases hk : C.kind x.1 = .glued
      swap
      · rw [P.gluePoint_eq_self hk]
        exact ⟨hu, hx, hn⟩
      obtain ⟨y, c, hy, e, ⟨rfl, rfl, hu'⟩ | ⟨e', -⟩ | ⟨-, rfl, -, hAy, -⟩⟩ :=
        h.exists_glue_layerCopy hμ hk false hu hx
      · exact ⟨by simpa using hu', hy,
          fun e' => hn (htr e' (hsymm (.rel _ _ (Or.inr (Or.inr e.symm)))))⟩
      · exact absurd e' (by simp)
      · exact absurd (htr (hup y hAy h₀ hy) (hsymm (.rel _ _ (Or.inr (Or.inr e.symm))))) hn
  have hreach : ∀ z, R root z := by
    intro z
    obtain ⟨x, rfl⟩ := ((P.selfCarrier hA).copyPoint (P.followWeight A u)).surjective z
    obtain ⟨b, hb, hx⟩ := exists_side (s := s) (hA := hA) x
    rw [hx]
    cases b
    · exact by_contra fun hn => hW x.1 ⟨by simpa using hb, _, hn⟩
    · exact hup x.1 (by simpa using hb) h₀ x.2.pos
  exact fun x y => htr (hsymm (hreach x)) (hreach y)

end IsShiftPair

namespace IsFollowingSheet

variable (h : P.IsFollowingSheet s A I u) (hP : P.IsConnected) (hA)
include h hP

open Classical in
/-- **Two copies of the disc and none of the following sheet are connected.** -/
theorem isConnected_blow :
    (Carrier.blow (h.isShiftPair.solvesMatching hA)).IsConnected := by
  have hS := h.isShiftPair
  have hμ := hS.solvesMatching hA
  have hs := h.coorientation
  obtain ⟨a, ha, hI⟩ := h.disc.exists_frontier
  obtain ⟨q, hq⟩ := h.coherent a ha hI
  refine hS.isConnected_blow_of_upper hA hP ha
    ((h.following a q ⟨a, Setoid.refl' _ a, ha, hI⟩ hq).2 ha) fun p hp h₀ h₁ => ?_
  set T := Carrier.blow (hS.solvesMatching hA)
  let R := Relation.EqvGen fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
  have hpos : ∀ {p}, A p → 0 < P.followWeight A u p := fun {p} hp => by
    by_cases c : u p <;> simp [followWeight, hp, c]
  let up : ∀ p, A p → Point T.count := fun p hp =>
    layerCopy hA s (P.followWeight A u) true p (hpos hp)
  suffices key : ∀ x y, Relation.EqvGen
      (fun a b => A a ∧ (b = P.arc a ∨ b = P.flipPoint a ∨ b = P.pieceGlue I a)) x y →
      (A x ↔ A y) ∧ ∀ hx hy, R (up x hx) (up y hy) from
    (key a p (h.disc.connected a p ha hp)).2 ha hp
  intro x y hxy
  induction hxy with
  | rel x y e =>
    obtain ⟨hx, rfl | rfl | rfl⟩ := e
    · exact ⟨(h.disc.arc x).symm, fun _ _ =>
        .rel _ _ (Or.inl (blow_arc_layerCopy hs hμ true x _).symm)⟩
    · exact ⟨(h.disc.flip x).symm, fun _ _ =>
        .rel _ _ (Or.inr (Or.inl (blow_flipPoint_layerCopy hs hμ true x _).symm))⟩
    by_cases hI' : I x ∧ C.kind x.1 = .glued
    · have hy : A (P.gluePoint x) := (h.disc.mem x hI'.1).2
      refine ⟨iff_of_true hx (by rwa [pieceGlue, if_pos hI'.1]), fun _ hy' => ?_⟩
      obtain ⟨y, c, _, e, ⟨rfl, rfl, -⟩ | ⟨-, -, hn, -⟩ | ⟨e', -⟩⟩ :=
        hS.exists_glue_layerCopy hμ hI'.2 true hx (hpos hx)
      · refine .rel _ _ (Or.inr (Or.inr ?_))
        rw [show up (P.pieceGlue I x) hy' = _ from
          layerCopy_congr true (if_pos hI'.1 : P.pieceGlue I x = P.gluePoint x) _, e]
      · exact absurd hy hn
      · exact absurd e' (by simp)
    · have e : P.pieceGlue I x = x := by
        by_cases hI₁ : I x
        · rw [pieceGlue, if_pos hI₁, P.gluePoint_eq_self fun hk => hI' ⟨hI₁, hk⟩]
        · rw [pieceGlue, if_neg hI₁]
      refine ⟨iff_of_true hx (e.symm ▸ hx), fun _ hy' => ?_⟩
      rw [show up (P.pieceGlue I x) hy' = up x hx from layerCopy_congr true e _]
      exact .refl _
  | refl x => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx => .symm _ _ (ih.2 hx hy)⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx hz =>
      .trans _ _ _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩

open Classical in
/-- **Two copies of the following sheet and none of the disc are connected.** -/
theorem isConnected_blow_symm :
    (Carrier.blow (h.isShiftPair.symm.solvesMatching hA)).IsConnected := by
  have hS := h.isShiftPair.symm
  have hν := hS.solvesMatching hA
  have hs := h.coorientation
  obtain ⟨a, ha, hI⟩ := h.disc.exists_frontier
  have hra : P.IsCutRim A I a := ⟨a, Setoid.refl' _ a, ha, hI⟩
  obtain ⟨q₀, hq₀⟩ := h.coherent a ha hI
  have hu₀ : u q₀ := (h.following a q₀ hra hq₀).2 ha
  refine hS.isConnected_blow_of_upper hA hP hu₀ ha fun p hp h₀ h₁ => ?_
  set T := Carrier.blow (hS.solvesMatching hA)
  let R := Relation.EqvGen fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
  have htr : ∀ {x y z}, R x y → R y z → R x z := fun e e' => .trans _ _ _ e e'
  have hsymm : ∀ {x y}, R x y → R y x := fun e => .symm _ _ e
  have hpos : ∀ {p}, u p → 0 < P.followWeight u A p := fun {p} hp => by
    by_cases c : A p <;> simp [followWeight, hp, c]
  let low : ∀ p, u p → Point T.count := fun p hp =>
    layerCopy hA (fun v => !s v) (P.followWeight u A) true p (hpos hp)
  let root := low q₀ hu₀
  -- along the rim the sheet above is one layer
  let S : Point P.count → Prop := fun x => A x ∧ P.IsCutRim A I x ∧
    ∃ q, P.lowerGap s q = P.upperGap s x ∧ ∃ hq : u q, R root (low q hq)
  have hSflip : ∀ x, S x → S (P.flipPoint x) := by
    rintro x ⟨hx, hr, q, hq, hu, hR⟩
    refine ⟨(h.disc.flip x).2 hx, (isCutRim_congr (circleSetoid_left _ _ x)).1 hr,
      P.flipPoint q, ?_, (h.flip q).2 hu,
      htr hR (.rel _ _ (Or.inr (Or.inl (blow_flipPoint_layerCopy hs.not hν true q _).symm)))⟩
    rw [lowerGap, upperGap_flipPoint hs.not, upperGap_flipPoint hs]
    exact congrArg P.flipGap hq
  have hSarc : ∀ x, ¬ I x → S x → S (P.arc x) := by
    rintro x hIx ⟨hx, -, q, hq, hu, hR⟩
    obtain ⟨hx', hI'⟩ := h.disc.frontier_arc ⟨hx, hIx⟩
    refine ⟨hx', ⟨_, Setoid.refl' _ _, hx', hI'⟩, P.arc q, ?_, (h.arc q).2 hu,
      htr hR (.rel _ _ (Or.inl (blow_arc_layerCopy hs.not hν true q _).symm))⟩
    rw [lowerGap, upperGap_arc hs.not (p := q) (show P.IsStrip (P.lowerGap s q) by
        rw [hq]; exact h.disc.strip x hx hIx),
      upperGap_arc hs (h.disc.strip x hx hIx)]
    exact congrArg P.stripMate hq
  have hSglue : ∀ x, I x → C.kind x.1 = .glued → S x → S (P.gluePoint x) := by
    rintro x hIx hk ⟨hx, hr, q, hq, hu, hR⟩
    have hr' := (isCutRim_congr (circleSetoid_right _ _ x)).1 hr
    have hq' := upperGap_gluePoint_eq_lowerGap hs hk hq.symm
    have hu' : u (P.gluePoint q) :=
      (h.following _ _ hr' hq'.symm).2 (h.disc.mem x hIx).2
    have hkq : C.kind q.1 = .glued := (adjacent_of_upperGap_eq_lowerGap hq.symm).1 ▸ hk
    refine ⟨(h.disc.mem x hIx).2, hr', P.gluePoint q, hq'.symm, hu', htr hR ?_⟩
    obtain ⟨y, c, _, e, ⟨rfl, rfl, -⟩ | ⟨-, -, hn, -⟩ | ⟨e', -⟩⟩ :=
      hS.exists_glue_layerCopy hν hkq true hu (hpos hu)
    · exact .rel _ _ (Or.inr (Or.inr e.symm))
    · exact absurd hu' hn
    · exact absurd e' (by simp)
  have hpath : ∀ x y, Relation.EqvGen (P.IsRimStep A I) x y → (S x ↔ S y) := by
    intro x y hxy
    induction hxy with
    | rel x y e =>
      obtain ⟨hx, -, rfl | ⟨hIx, rfl⟩ | ⟨hIx, hk, rfl⟩⟩ := e
      · exact ⟨hSflip x, fun e => P.flipPoint_flipPoint x ▸ hSflip _ e⟩
      · exact ⟨hSarc x hIx, fun e => P.arc_arc x ▸
          hSarc _ (fun e' => hIx ((h.disc.side_arc x).1 e')) e⟩
      · exact ⟨hSglue x hIx hk, fun e => P.gluePoint_gluePoint x ▸
          hSglue _ ((h.disc.side_glue x).2 hIx) (by rw [fst_gluePoint, C.kind_glue, hk]) e⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have hS₀ : S a := ⟨ha, hra, q₀, hq₀, hu₀, .refl _⟩
  -- a part of the sheet apart would be all
  let W : Point P.count → Prop := fun p => ∃ hp, ¬ R root (low p hp)
  have hW : ∀ p, ¬ W p := by
    intro p hp
    refine (hP.of_closed (G := W) ?_ ?_ ?_ hp q₀).elim fun _ hn => hn (.refl _)
    · exact fun x ⟨hu, hn⟩ => ⟨(h.arc x).2 hu, fun e => hn (htr e
        (hsymm (.rel _ _ (Or.inl (blow_arc_layerCopy hs.not hν true x _).symm))))⟩
    · exact fun x ⟨hu, hn⟩ => ⟨(h.flip x).2 hu, fun e => hn (htr e
        (hsymm (.rel _ _ (Or.inr (Or.inl (blow_flipPoint_layerCopy hs.not hν true x _).symm)))))⟩
    · rintro x ⟨hu, hn⟩
      by_cases hk : C.kind x.1 = .glued
      swap
      · rw [P.gluePoint_eq_self hk]
        exact ⟨hu, hn⟩
      obtain ⟨y, c, hy, e, ⟨rfl, rfl, hu'⟩ | ⟨-, -, -, hy', hf, hgap⟩ | ⟨e', -⟩⟩ :=
        hS.exists_glue_layerCopy hν hk true hu (hpos hu)
      · exact ⟨by simpa using hu',
          fun e' => hn (htr e' (hsymm (.rel _ _ (Or.inr (Or.inr e.symm)))))⟩
      · -- it is above a frontier side
        rw [lowerGap_not] at hgap
        have hIf : ¬ I (P.gluePoint y) := fun e' =>
          hy' (P.gluePoint_gluePoint y ▸ (h.disc.mem _ e').2)
        obtain ⟨-, -, q, hq, hu', hR⟩ :=
          (hpath a _ (h.disc.eqvGen_rimStep ⟨ha, hI⟩ ⟨hf, hIf⟩)).1 hS₀
        obtain rfl : q = x := eq_of_lowerGap_eq hq.symm hgap
        exact absurd hR hn
      · exact absurd e' (by simp)
  exact not_not.1 fun hn => hW p ⟨hp, hn⟩

end IsFollowingSheet

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
