/-
The parallel copy above a face of a labelling flow.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Layer
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Inward

/-!
# The parallel copy above a face

When every point of a face has a neighbour of its type on the upper side, these neighbours make a
copy of the face. It has one of the two coorientations with its far gaps on the upper sides, and
for that coorientation less room above it.

## Main definitions

* `PatternedComplex.Pattern.roomAbove`: the points of the dart on the upper side of a point.

## Main results

* `PatternedComplex.Pattern.IsLabelling.exists_isLayer_upperMate`: the parallel copy.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)

/-- The number of points of the dart on the upper side of a point. -/
def roomAbove (p : Point P.count) : ℕ :=
  if s p then P.count p.1 - 1 - p.2.1 else p.2.1

variable {P s} {ℓ : Point P.count → Bool} {p₀ p : Point P.count}

/-- With a parallel above, the neighbour on the upper side is on the dart, of the type, and next
to the point. -/
theorem HasParallelAbove.upperMate (h : P.HasParallelAbove s p) :
    (P.upperMate s p).1 = p.1 ∧ P.curveType (P.upperMate s p) = P.curveType p ∧
      (s p = true ∧ (P.upperMate s p).2.1 = p.2.1 + 1 ∨
        s p = false ∧ (P.upperMate s p).2.1 + 1 = p.2.1) := by
  obtain ⟨q, hd, ht, hq⟩ := h.exists_adjacent
  have he : P.upperMate s p = q := by
    have := q.2.2
    have hc : P.count q.1 = P.count p.1 := congrArg P.count hd
    rcases hq with ⟨hsp, hq⟩ | ⟨hsp, hq⟩
    · simp only [Pattern.upperMate, hsp, if_true]
      rw [dif_pos (by omega)]
      exact Point.ext_val hd.symm (by exact hq)
    · simp only [Pattern.upperMate, hsp, Bool.false_eq_true, if_false]
      rw [dif_pos (by omega)]
      exact Point.ext_val hd.symm (show p.2.1 - 1 = q.2.1 by omega)
  rw [he]
  exact ⟨hd, ht, hq.imp (And.imp_right Eq.symm) id⟩

/-- A parallel above is seen from the other end of the edge. -/
theorem HasParallelAbove.upperMate_flipPoint (hs : P.IsCoorientation s)
    (h : P.HasParallelAbove s p) :
    P.upperMate s (P.flipPoint p) = P.flipPoint (P.upperMate s p) := by
  obtain ⟨hd, -, hq⟩ := h.upperMate
  have hp := p.2.2
  have hm := (P.upperMate s p).2.2
  have hc : P.count (P.upperMate s p).1 = P.count p.1 := congrArg P.count hd
  have hv := val_flipPoint P p
  have hv' := val_flipPoint P (P.upperMate s p)
  have hf : P.count (P.flipPoint p).1 = P.count p.1 := by rw [fst_flipPoint, P.count_flip]
  have e₁ : (P.flipPoint p).1 = (P.flipPoint (P.upperMate s p)).1 := by
    rw [fst_flipPoint, fst_flipPoint, hd]
  rcases hq with ⟨hsp, hq⟩ | ⟨hsp, hq⟩
  · show (if s (P.flipPoint p) then _ else _) = _
    rw [hs.flip, hsp]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [dif_pos (by omega)]
    exact Point.ext_val e₁ (show (P.flipPoint p).2.1 - 1 = _ by omega)
  · show (if s (P.flipPoint p) then _ else _) = _
    rw [hs.flip, hsp]
    simp only [Bool.not_false, if_true]
    rw [dif_pos (by omega)]
    exact Point.ext_val e₁ (show (P.flipPoint p).2.1 + 1 = _ by omega)

/-- A parallel above is seen from the glued region. -/
theorem HasParallelAbove.upperMate_gluePoint (hs : P.IsCoorientation s)
    (h : P.HasParallelAbove s p) :
    P.upperMate s (P.gluePoint p) = P.gluePoint (P.upperMate s p) := by
  obtain ⟨hd, -, hq⟩ := h.upperMate
  by_cases hk : C.kind p.1 = .glued
  swap
  · rw [P.gluePoint_eq_self hk, P.gluePoint_eq_self (by rwa [hd])]
  have hk' : C.kind (P.upperMate s p).1 = .glued := by rw [hd, hk]
  have hp := p.2.2
  have hm := (P.upperMate s p).2.2
  have hc : P.count (P.upperMate s p).1 = P.count p.1 := congrArg P.count hd
  have hv := P.val_gluePoint hk
  have hv' := P.val_gluePoint hk'
  have hf : P.count (P.gluePoint p).1 = P.count p.1 := by rw [fst_gluePoint, P.count_glue]
  have e₁ : (P.gluePoint p).1 = (P.gluePoint (P.upperMate s p)).1 := by
    rw [fst_gluePoint, fst_gluePoint, hd]
  rcases hq with ⟨hsp, hq⟩ | ⟨hsp, hq⟩
  · show (if s (P.gluePoint p) then _ else _) = _
    rw [hs.glue p hk, hsp]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [dif_pos (by omega)]
    exact Point.ext_val e₁ (show (P.gluePoint p).2.1 - 1 = _ by omega)
  · show (if s (P.gluePoint p) then _ else _) = _
    rw [hs.glue p hk, hsp]
    simp only [Bool.not_false, if_true]
    rw [dif_pos (by omega)]
    exact Point.ext_val e₁ (show (P.gluePoint p).2.1 + 1 = _ by omega)

/-- A parallel above follows the arc. -/
theorem HasParallelAbove.upperMate_arc (hN : P.IsNormal) (hs : P.IsCoorientation s)
    (h : P.HasParallelAbove s p) (h' : P.HasParallelAbove s (P.arc p)) :
    P.upperMate s (P.arc p) = P.arc (P.upperMate s p) := by
  obtain ⟨hd, ht, hq⟩ := h.upperMate
  obtain ⟨hrd, hrt, hr⟩ := h'.upperMate
  have hqa : (P.arc (P.upperMate s p)).1 = (P.arc p).1 := hN.fst_arc_eq ht hd
  have hra : (P.arc (P.upperMate s (P.arc p))).1 = p.1 := by
    rw [hN.fst_arc_eq hrt hrd, P.arc_arc]
  rcases hq with ⟨hsp, hq⟩ | ⟨hsp, hq⟩
  · obtain ⟨-, hr⟩ := hr.resolve_left fun e => by simp [hs.arc, hsp] at e
    exact eq_arc_of_adjacent hN.isArcSystem hd.symm hq.symm hqa hrd hr hra
  · obtain ⟨-, hr⟩ := hr.resolve_right fun e => by simp [hs.arc, hsp] at e
    have he : P.upperMate s p = P.arc (P.upperMate s (P.arc p)) :=
      eq_arc_of_adjacent hN.isArcSystem hrd.symm hr.symm (by rw [hra, P.arc_arc])
        (by rw [hd, P.arc_arc]) (by rw [P.arc_arc]; exact hq) hqa
    rw [he, P.arc_arc]

/-- Seen with its own coorientation the parallel above has the gap between on its lower side. -/
theorem HasParallelAbove.upperGap_upperMate {s' : Point P.count → Bool}
    (h : P.HasParallelAbove s p) (he : s' (P.upperMate s p) = s p) :
    P.upperGap (fun q => !s' q) (P.upperMate s p) = P.upperGap s p ∧
      P.roomAbove s' (P.upperMate s p) < P.roomAbove s p := by
  obtain ⟨hd, -, hq⟩ := h.upperMate
  have hm := (P.upperMate s p).2.2
  have hc : P.count (P.upperMate s p).1 = P.count p.1 := congrArg P.count hd
  rcases hq with ⟨hsp, hq⟩ | ⟨hsp, hq⟩
  · refine ⟨?_, ?_⟩
    · rw [upperGap_of_up hsp, upperGap_of_down (by simp [he, hsp]), P.gapBefore_eq_iff]
      exact ⟨hd, by simpa [Point.place] using hq⟩
    · simp only [roomAbove, he, hsp, if_true]
      omega
  · refine ⟨?_, ?_⟩
    · rw [upperGap_of_down hsp, upperGap_of_up (by simp [he, hsp])]
      refine Place.ext_val hd ?_
      simpa [Point.place, gapBefore] using hq
    · simp only [roomAbove, he, hsp, Bool.false_eq_true, if_false]
      omega

/-- **The neighbours above a face make a copy of it**, for the coorientation that turns their
upper sides away from it. -/
theorem IsLabelling.exists_isLayer_upperMate (h : P.IsLabelling ℓ) (hs : P.IsCoorientation s)
    (hN : P.IsNormal) (hpar : ∀ q, P.InLabelFace s ℓ p₀ q → P.HasParallelAbove s q) :
    ∃ s', (s' = s ∨ s' = fun q => !s q) ∧
      (∀ q, P.InLabelFace s ℓ p₀ q → s' (P.upperMate s q) = s q) ∧
      P.IsLayer s s' ℓ ℓ p₀ (P.upperMate s) := by
  classical
  have hA := hN.isArcSystem
  let η : Point P.count → Bool := fun q => s (P.upperMate s q) == s q
  have hη : ∀ q, P.InLabelFace s ℓ p₀ q → η q = η p₀ := fun q hq => by
    refine h.forall_inLabelFace hA hs (Q := fun q => η q = η p₀) (fun a ha e => ?_)
      (fun a ha e => ?_) (fun a ha h0 e => ?_) (Setoid.refl' _ p₀) rfl hq
    · simp only [η] at e ⊢
      rw [(hpar a ha).upperMate_arc hN hs (hpar _ (inLabelFace_arc.2 ha)), hs.arc, hs.arc, ← e]
      cases s (P.upperMate s a) <;> cases s a <;> rfl
    · simp only [η] at e ⊢
      rw [(hpar a ha).upperMate_flipPoint hs, hs.flip, hs.flip, ← e]
      cases s (P.upperMate s a) <;> cases s a <;> rfl
    · by_cases hk : C.kind a.1 = .glued
      · simp only [η] at e ⊢
        rw [(hpar a ha).upperMate_gluePoint hs,
          hs.glue _ (by rw [(hpar a ha).upperMate.1, hk]), hs.glue a hk, ← e]
        cases s (P.upperMate s a) <;> cases s a <;> rfl
      · rw [P.gluePoint_eq_self hk]
        exact e
  let s' : Point P.count → Bool := fun q => if η p₀ then s q else !s q
  have hs' : s' = s ∨ s' = fun q => !s q := by
    cases he : η p₀
    · exact .inr (funext fun q => by simp [s', he])
    · exact .inl (funext fun q => by simp [s', he])
  have he : ∀ q, P.InLabelFace s ℓ p₀ q → s' (P.upperMate s q) = s q := fun q hq => by
    have := hη q hq
    simp only [s', ← this, η]
    cases s (P.upperMate s q) <;> cases s q <;> rfl
  refine ⟨s', hs', he, ⟨fun q hq => (hpar q hq).upperMate_arc hN hs
      (hpar _ (inLabelFace_arc.2 hq)), fun q hq => (hpar q hq).upperMate_flipPoint hs,
    fun q hq _ => (hpar q hq).upperMate_gluePoint hs, fun q hq => (hpar q hq).upperMate.1,
    fun a b ha hb e => ?_, fun q hq hk => ?_⟩⟩
  · obtain ⟨hda, -, qa⟩ := (hpar a ha).upperMate
    obtain ⟨hdb, -, qb⟩ := (hpar b hb).upperMate
    have hsab : s a = s b := by rw [← he a ha, ← he b hb, e]
    have hd : a.1 = b.1 := hda.symm.trans ((congrArg Sigma.fst e).trans hdb)
    refine Point.ext_val hd ?_
    rw [← e] at qb
    rcases qa with ⟨hsa, qa⟩ | ⟨hsa, qa⟩ <;> rcases qb with ⟨hsb, qb⟩ | ⟨hsb, qb⟩
    · omega
    · simp [hsa, hsb] at hsab
    · simp [hsa, hsb] at hsab
    · omega
  · obtain ⟨hd, -, -⟩ := (hpar q hq).upperMate
    have hadd := labelFlow_add (s := s') (ℓ := ℓ) (p := P.upperMate s q) (by rw [hd, hk])
    have hlow : P.labelFlow (fun r => !s' r) ℓ (P.upperMate s q) = -P.labelFlow s ℓ q := by
      simp only [labelFlow, ((hpar q hq).upperGap_upperMate (he q hq)).1, hd, he q hq,
        sideSign_not]
      split <;> ring
    omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
