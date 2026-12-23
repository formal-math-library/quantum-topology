/-
A surface compressed along a disc in its complement, as a lifted pushoff.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Anchor
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.DiscShadow
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftSign
import Canon.Lemmas.NormalSurfaces.Knottedness.RunSign

/-!
# Compression by pushing off

Let a disc in the complex cut along a two-sided surface have its rim on one side `b` of the
surface. In the complex cut also along the disc take the regions on the side `b` of the surface
and both copies of the disc. The surface parallel to them is the surface compressed along the
disc: it has no point on either cut, so it lifts to the complex, with at most one point for each
point of the surface and two for each point of the disc.

## Main definitions

* `PatternedComplex.Pattern.IsCompressor`: a pattern in the cut complex on one side.
* `PatternedComplex.Pattern.IsCompressor.compressed`, with `compressedPoint`, `compressedSide`.

## Main results

* `PatternedComplex.Pattern.IsCompressor.card_compressed_le`.
* `PatternedComplex.Pattern.IsCompressor.isHeadMark_iff`, `isTailMark_iff`: where the points are.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern}

/-- A dart of a new lake on the side `b` of the surface. -/
def OnSide (s : Point P.count → Bool) (b : Bool) : P.CutDart → Prop
  | .beside p => (!s p) = b
  | _ => False

variable (D : (C.cut P).Pattern) (s : Point P.count → Bool) (b : Bool)

/-- The darts of the new lakes on the side `b` and of both copies of the disc. -/
def InPushSet : D.CutDart → Prop
  | .seg y => OnSide s b ((cutEquiv P).symm y.1)
  | .along q => OnSide s b (cutDart q)
  | .beside _ => True

open Classical in
/-- The regions pushed off by a compression. -/
noncomputable def pushSet : Finset (Fin ((C.cut P).cut D).size) :=
  Finset.univ.filter fun e => InPushSet D s b ((cutEquiv D).symm e)

/-- Membership of the regions pushed off. -/
theorem mem_pushSet (u : D.CutDart) : cutEquiv D u ∈ pushSet D s b ↔ InPushSet D s b u := by
  simp [pushSet]

/-- A disc of the cut complex with all its points on cuts on the side `b` of the surface and none
on an old lake. -/
structure IsCompressor : Prop where
  /-- The surface is two-sided. -/
  coorientation : P.IsCoorientation s
  /-- Points in lakes are in new lakes. -/
  lake : ∀ q : Point D.count, (C.cut P).kind q.1 ≠ .glued → ∃ p, q.1 = cutEquiv P (.beside p)
  /-- Points in new lakes are on the side `b`. -/
  side : ∀ q : Point D.count, ∀ p, q.1 = cutEquiv P (.beside p) → (!s p) = b

variable {D s b}

/-- The new lakes on a side are whole. -/
theorem onSide_cutNext (hs : P.IsCoorientation s) (u : P.CutDart) :
    OnSide s b (P.cutNext u) ↔ OnSide s b u := by
  rcases u with x | p | p
  · simp only [cutNext]
    split_ifs <;> exact Iff.rfl
  · exact Iff.rfl
  · show (!s (P.arc (P.flipPoint p))) = b ↔ (!s p) = b
    rw [hs.arc, hs.flip, Bool.not_not]

/-- Glued regions see the side alike. -/
theorem onSide_cutFlip_cutGlue (hs : P.IsCoorientation s) (u : P.CutDart) :
    OnSide s b (P.cutFlip (P.cutGlue u)) ↔ OnSide s b (P.cutFlip u) := by
  rcases u with x | p | p
  · by_cases hk : C.kind x.1 = .glued
    · rw [cutGlue, if_pos hk]
      exact Iff.rfl
    · rw [cutGlue, if_neg hk]
  · by_cases hk : C.kind p.1 = .glued
    · rw [cutGlue, if_pos hk]
      show (!s (P.gluePoint (P.arc p))) = b ↔ (!s p) = b
      rw [hs.glue _ ((P.kind_arc p).trans hk), hs.arc, Bool.not_not]
    · rw [cutGlue, if_neg hk]
  · exact Iff.rfl

namespace IsCompressor

variable (h : IsCompressor D s b)
include h

/-- A cut on the other side has no point. -/
theorem count_eq_zero {p : Point P.count} (hp : (!s p) ≠ b) :
    D.count (cutEquiv P (.beside p)) = 0 := by
  by_contra hne
  exact hp (h.side ⟨_, ⟨0, Nat.pos_of_ne_zero hne⟩⟩ p rfl)

/-- The regions can be pushed off. -/
theorem isPushable : ((C.cut P).cut D).IsPushable (pushSet D s b) where
  next_mem e := by
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
    rw [cut_next, mem_pushSet, mem_pushSet]
    rcases u with y | q | q
    · simp only [cutNext]
      split_ifs with hy
      · exact Iff.rfl
      · show OnSide s b ((cutEquiv P).symm ((C.cut P).next y.1)) ↔ _
        obtain ⟨v, hv⟩ := (cutEquiv P).surjective y.1
        rw [InPushSet, ← hv, cut_next, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact onSide_cutNext h.coorientation v
    · show OnSide s b (cutDart (D.arc q)) ↔ OnSide s b (cutDart q)
      obtain ⟨n, hn⟩ := (sameRegion_cutDart_arc q).exists_nat_pow_eq
      rw [Perm.coe_pow, iterate_cut_next] at hn
      rw [← (cutEquiv P).injective hn]
      clear hn
      induction n with
      | zero => exact Iff.rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (onSide_cutNext h.coorientation _).trans ih
    · exact iff_of_true trivial trivial
  not_glued e he := by
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
    rw [mem_pushSet] at he
    rw [cut_kind]
    rcases u with y | q | q
    · show (C.cut P).kind y.1 ≠ .glued
      obtain ⟨v, hv⟩ := (cutEquiv P).surjective y.1
      rw [InPushSet, ← hv, Equiv.symm_apply_apply] at he
      rw [← hv, cut_kind]
      rcases v with x | p | p <;> simp_all [OnSide, cutKind]
    · show (C.cut P).kind q.1 ≠ .glued
      replace he : OnSide s b (cutDart q) := he
      rw [← cutEquiv_cutDart q, cut_kind]
      generalize cutDart q = v at he
      rcases v with x | p | p <;> simp_all [OnSide, cutKind]
    · simp [cutKind]
  flip_notMem_of_cap e he := by
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
    rw [cut_kind] at he
    rw [cut_flip, mem_pushSet]
    rcases u with y | q | q
    · show ¬ OnSide s b ((cutEquiv P).symm ((C.cut P).flip y.1))
      obtain ⟨v, hv⟩ := (cutEquiv P).surjective y.1
      replace he : (C.cut P).kind y.1 = .cap := he
      rw [← hv, cut_kind] at he
      rw [← hv, cut_flip, Equiv.symm_apply_apply]
      rcases v with x | p | p
      · exact not_false
      · exact absurd (P.count_eq_zero_of_cap p.1 he) (Nat.ne_zero_of_lt p.2.2)
      · simp [cutKind] at he
    · exact absurd (D.count_eq_zero_of_cap q.1 he) (Nat.ne_zero_of_lt q.2.2)
    · simp [cutKind] at he
  flip_glue_mem e := by
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
    rw [cut_glue, cut_flip, cut_flip, mem_pushSet, mem_pushSet]
    rcases u with y | q | q
    · by_cases hk : (C.cut P).kind y.1 = .glued
      · rw [cutGlue, if_pos hk]
        show OnSide s b ((cutEquiv P).symm ((C.cut P).flip ((C.cut P).glue y.1))) ↔
          OnSide s b ((cutEquiv P).symm ((C.cut P).flip y.1))
        obtain ⟨v, hv⟩ := (cutEquiv P).surjective y.1
        rw [← hv, cut_glue, cut_flip, cut_flip, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact onSide_cutFlip_cutGlue h.coorientation v
      · rw [cutGlue, if_neg hk]
    · simp only [cutGlue]
      split_ifs <;> exact Iff.rfl
    · exact Iff.rfl

/-- **Where the points near heads are**: on segments of old edges before a point of the disc or
before a point of the surface seen from the side `b`. -/
theorem isHeadMark_iff (u : D.CutDart) :
    IsHeadMark (pushSet D s b) (cutEquiv D u) ↔
      ∃ (x : Place P.count) (y : Place D.count), u = .seg y ∧ y.1 = cutEquiv P (.seg x) ∧
        (y.2.1 < D.count y.1 ∨ ∃ hx : x.2.1 < P.count x.1, (!s ⟨x.1, ⟨x.2.1, hx⟩⟩) = b) := by
  simp only [IsHeadMark, cut_next, cut_flip, mem_pushSet]
  constructor
  · rintro ⟨hu, hf, hn⟩
    rcases u with y | q | q
    rotate_left
    · exact absurd trivial hf
    · exact absurd trivial hu
    obtain ⟨v, hv⟩ := (cutEquiv P).surjective y.1
    replace hu : ¬ OnSide s b ((cutEquiv P).symm y.1) := hu
    replace hf : ¬ OnSide s b ((cutEquiv P).symm ((C.cut P).flip y.1)) := hf
    rw [← hv, Equiv.symm_apply_apply] at hu
    rw [← hv, cut_flip, Equiv.symm_apply_apply] at hf
    by_cases hy : y.2.1 < D.count y.1
    · rcases v with x | p | p
      · exact ⟨x, y, rfl, hv.symm, Or.inl hy⟩
      · have := h.count_eq_zero (p := p) hf
        have e := D.count_flip (cutEquiv P (.beside p))
        rw [cut_flip] at e
        change D.count (cutEquiv P (.along p)) = _ at e
        have := congrArg D.count hv
        omega
      · have := h.count_eq_zero (p := p) hu
        have := congrArg D.count hv
        omega
    · rw [cutNext, dif_neg hy] at hn
      change OnSide s b ((cutEquiv P).symm ((C.cut P).flip ((C.cut P).next y.1))) at hn
      rw [← hv, cut_next, cut_flip, Equiv.symm_apply_apply] at hn
      rcases v with x | p | p
      · by_cases hx : x.2.1 < P.count x.1
        · rw [cutNext, dif_pos hx] at hn
          exact ⟨x, y, rfl, hv.symm, Or.inr ⟨hx, hn⟩⟩
        · rw [cutNext, dif_neg hx] at hn
          exact hn.elim
      · exact hn.elim
      · exact hn.elim
  · rintro ⟨x, y, rfl, hy, hor⟩
    refine ⟨fun e => ?_, fun e => ?_, ?_⟩
    · change OnSide s b ((cutEquiv P).symm y.1) at e
      rw [hy, Equiv.symm_apply_apply] at e
      exact e
    · change OnSide s b ((cutEquiv P).symm ((C.cut P).flip y.1)) at e
      rw [hy, cut_flip, Equiv.symm_apply_apply] at e
      exact e
    · by_cases hlt : y.2.1 < D.count y.1
      · rw [cutNext, dif_pos hlt]
        trivial
      · obtain ⟨hx, hside⟩ := hor.resolve_left hlt
        rw [cutNext, dif_neg hlt]
        show OnSide s b ((cutEquiv P).symm ((C.cut P).flip ((C.cut P).next y.1)))
        rw [hy, cut_next, cut_flip, Equiv.symm_apply_apply, cutNext, dif_pos hx]
        exact hside

/-- **Where the points near tails are.** -/
theorem isTailMark_iff (u : D.CutDart) :
    IsTailMark (pushSet D s b) (cutEquiv D u) ↔
      ∃ (x : Place P.count) (y : Place D.count), u = .seg y ∧ y.1 = cutEquiv P (.seg x) ∧
        (0 < y.2.1 ∨ ∃ p : Point P.count, p.place = x ∧ s p = b) := by
  have hflip : IsTailMark (pushSet D s b) (cutEquiv D u) ↔
      IsHeadMark (pushSet D s b) (cutEquiv D (D.cutFlip u)) := by
    rw [← cut_flip, h.isPushable.isHeadMark_flip]
  rw [hflip, h.isHeadMark_iff]
  constructor
  · rintro ⟨x, y, hu, hy, hor⟩
    obtain rfl : u = D.cutFlip (.seg y) := by rw [← hu, D.cutFlip_cutFlip]
    obtain ⟨x', hx'⟩ : ∃ x', P.cutFlip (.seg x) = .seg x' := ⟨_, rfl⟩
    refine ⟨x', _, rfl, by show (C.cut P).flip y.1 = _; rw [hy, cut_flip, hx'], ?_⟩
    rcases hor with hlt | ⟨hx, hside⟩
    · exact Or.inl (show 0 < D.count y.1 - y.2.1 by omega)
    · refine Or.inr ⟨P.flipPoint ⟨x.1, ⟨x.2.1, hx⟩⟩, ?_, by rw [h.coorientation.flip]; exact hside⟩
      simp only [cutFlip, CutDart.seg.injEq] at hx'
      rw [← hx']
      refine Place.ext_val (P.fst_flipPoint ⟨x.1, ⟨x.2.1, hx⟩⟩) ?_
      simp only [Point.place, Fin.val_succ, val_flipPoint]
      omega
  · rintro ⟨x, y, rfl, hy, hor⟩
    obtain ⟨x', hx'⟩ : ∃ x', P.cutFlip (.seg x) = .seg x' := ⟨_, rfl⟩
    refine ⟨x', _, rfl, by show (C.cut P).flip y.1 = _; rw [hy, cut_flip, hx'], ?_⟩
    rcases hor with hlt | ⟨p, rfl, hside⟩
    · exact Or.inl (show D.count y.1 - y.2.1 < D.count ((C.cut P).flip y.1) by
        rw [D.count_flip]; have := y.2.2; omega)
    · simp only [cutFlip, CutDart.seg.injEq] at hx'
      have := p.2.2
      have e₁ : x'.1 = (P.flipPoint p).1 := by rw [← hx', P.fst_flipPoint]; rfl
      have e₂ : x'.2.1 = (P.flipPoint p).2.1 := by
        rw [← hx', val_flipPoint]
        show P.count p.1 - (p.2.1 + 1) = _
        omega
      have hlt : x'.2.1 < P.count x'.1 := by
        have e₃ := congrArg P.count e₁
        rw [P.fst_flipPoint, P.count_flip] at e₃
        rw [e₂, val_flipPoint]
        omega
      refine Or.inr ⟨hlt, ?_⟩
      rw [show (⟨x'.1, ⟨x'.2.1, hlt⟩⟩ : Point P.count) = P.flipPoint p from
        Point.ext_val e₁ e₂, h.coorientation.flip, Bool.not_not, hside]

/-- A point of the pushoff is on a segment of an old edge. -/
theorem exists_seg_of_point (z : Point (pushoff h.isPushable).count) :
    ∃ (x : Place P.count) (y : Place D.count),
      z.1 = cutEquiv D (.seg y) ∧ y.1 = cutEquiv P (.seg x) := by
  obtain ⟨u, hu⟩ := (cutEquiv D).surjective z.1
  rcases eq_tailPoint_or_headPoint z with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;>
    change cutEquiv D u = e at hu <;> subst hu
  · obtain ⟨x, y, rfl, hy, -⟩ := (h.isTailMark_iff u).1 he
    exact ⟨x, y, rfl, hy⟩
  · obtain ⟨x, y, rfl, hy, -⟩ := (h.isHeadMark_iff u).1 he
    exact ⟨x, y, rfl, hy⟩

/-- The pushoff has no point on the sides of the disc. -/
theorem isOnSegments : IsOnSegments (pushoff h.isPushable) := fun q => by
  by_contra hne
  obtain ⟨x, y, e, -⟩ := h.exists_seg_of_point ⟨_, ⟨0, Nat.pos_of_ne_zero hne⟩⟩
  simp at e

/-- Nor on the sides of the surface. -/
theorem isOnSegments_lift : IsOnSegments (Pattern.lift h.isOnSegments) := fun p => by
  show liftCount (pushoff h.isPushable) (cutEquiv P (.along p)) = 0
  rw [liftCount]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hne
  obtain ⟨x, y, e, hy⟩ := h.exists_seg_of_point ⟨_, ⟨0, Nat.pos_of_ne_zero hne⟩⟩
  have := (cutEquiv D).injective e
  rw [CutDart.seg.injEq] at this
  subst this
  simp at hy

/-- **The compressed surface.** -/
noncomputable def compressed : C.Pattern :=
  Pattern.lift h.isOnSegments_lift

/-- The points of the compressed surface are those of the pushoff. -/
noncomputable def compressedPoint :
    Point (pushoff h.isPushable).count ≃ Point h.compressed.count :=
  (liftPoint h.isOnSegments).trans (liftPoint h.isOnSegments_lift)

/-- The side of the compressed surface that agrees with the surface. -/
noncomputable def compressedSide (u : Point h.compressed.count) : Bool :=
  markSide (h.compressedPoint.symm u) == b

/-- The compressed surface is two-sided. -/
theorem isCoorientation_compressedSide :
    h.compressed.IsCoorientation h.compressedSide := by
  have e := ((h.isPushable.isRunMarking.isCoorientation).lift h.isOnSegments).lift
    h.isOnSegments_lift
  cases b
  · refine (show h.compressedSide = fun u => ! _ from funext fun u => ?_) ▸ e.not
    exact (beq_false _ : _)
  · refine (show h.compressedSide = _ from funext fun u => ?_) ▸ e
    exact beq_true _

/-- **The compressed surface is small.** -/
theorem card_compressed_le : Fintype.card (Point h.compressed.count) ≤
    Fintype.card (Point P.count) + 2 * Fintype.card (Point D.count) := by
  classical
  rw [← Fintype.card_congr h.compressedPoint]
  let g : Point P.count ⊕ Point D.count × Bool → Fin ((C.cut P).cut D).size × Bool :=
    Sum.elim
      (fun p => if s p = b then (cutEquiv D (.seg ⟨cutEquiv P (.seg p.place), 0⟩), true)
        else (cutEquiv D (.seg ⟨cutEquiv P (.seg (P.gapBefore p)), Fin.last _⟩), false))
      fun q => (cutEquiv D (.seg (if q.2 then q.1.place else D.gapBefore q.1)), q.2)
  let f : Point (pushoff h.isPushable).count → Fin ((C.cut P).cut D).size × Bool := fun z =>
    (z.1, markSide z)
  have hf : Function.Injective f := by
    intro z z' e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    change z.1 = z'.1 at e₁
    change markSide z = markSide z' at e₂
    rcases eq_tailPoint_or_headPoint z with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ <;>
      rcases eq_tailPoint_or_headPoint z' with ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩
    · exact tailPoint_congr e₁ hd hd'
    · simp [markSide_tailPoint, markSide_headPoint] at e₂
    · simp [markSide_tailPoint, markSide_headPoint] at e₂
    · exact headPoint_congr e₁ hd hd'
  have hsub : Finset.univ.image f ⊆ Finset.univ.image g := by
    intro v hv
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hv
    refine Finset.mem_image.2 ?_
    rcases eq_tailPoint_or_headPoint z with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;>
      obtain ⟨u, rfl⟩ := (cutEquiv D).surjective e
    · obtain ⟨x, y, rfl, hy, hor⟩ := (h.isTailMark_iff u).1 he
      by_cases h0 : 0 < y.2.1
      · refine ⟨Sum.inr (⟨y.1, ⟨y.2.1 - 1, by have := y.2.2; omega⟩⟩, true),
          Finset.mem_univ _, Prod.ext ?_ (markSide_tailPoint he).symm⟩
        exact congrArg (fun w => cutEquiv D (.seg w)) (Place.ext_val (x := Point.place
          (⟨y.1, ⟨y.2.1 - 1, _⟩⟩ : Point D.count)) (y := y) rfl
            (show y.2.1 - 1 + 1 = y.2.1 by omega))
      · obtain ⟨p, rfl, hp⟩ := hor.resolve_left h0
        refine ⟨Sum.inl p, Finset.mem_univ _, ?_⟩
        show (if s p = b then _ else _) = _
        rw [if_pos hp]
        refine Prod.ext ?_ (markSide_tailPoint he).symm
        exact congrArg (fun w => cutEquiv D (.seg w)) (Place.ext_val (x := ⟨_, 0⟩) (y := y) hy.symm
          (show 0 = y.2.1 by omega))
    · obtain ⟨x, y, rfl, hy, hor⟩ := (h.isHeadMark_iff u).1 he
      by_cases h0 : y.2.1 < D.count y.1
      · exact ⟨Sum.inr (⟨y.1, ⟨y.2.1, h0⟩⟩, false), Finset.mem_univ _,
          Prod.ext rfl (markSide_headPoint he).symm⟩
      · obtain ⟨hx, hp⟩ := hor.resolve_left h0
        refine ⟨Sum.inl ⟨x.1, ⟨x.2.1, hx⟩⟩, Finset.mem_univ _, ?_⟩
        show (if s _ = b then _ else _) = _
        rw [if_neg (fun e => by rw [e] at hp; exact absurd hp (by cases b <;> decide))]
        refine Prod.ext ?_ (markSide_headPoint he).symm
        refine congrArg (fun w => cutEquiv D (.seg w)) (Place.ext_val (x := ⟨_, Fin.last _⟩)
          (y := y) ?_ ?_)
        · exact hy.symm
        · have e : D.count y.1 = D.count (cutEquiv P (.seg x)) := by rw [hy]
          have := y.2.2
          show D.count (cutEquiv P (.seg x)) = y.2.1
          omega
  have := (Finset.card_image_of_injective Finset.univ hf).symm.trans_le
    ((Finset.card_le_card hsub).trans Finset.card_image_le)
  simpa [Fintype.card_sum, Fintype.card_prod, mul_comm] using this

end IsCompressor

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
