/-
Relabelled codes of plane diagrams of tangles.
-/
import Canon.Lemmas.Tangle.MarkingPoints

/-!
# Relabelled codes of plane diagrams of tangles

Two oriented codes of the plane diagram of one tangle differ by a relabelling
(`TangleB.RawPD.Presents.isoCarrying`). This file has the converse: a relabelling of an oriented
code of the plane diagram of a tangle is again a code of this diagram.

## Main results

* `TangleB.RawPD.Presents.of_isoCarrying`
-/

open Set

namespace TangleB.RawPD

variable {a b k l : ℕ} {D D' : RawPD a b}

/-- The darts of a relabelled code, as darts of the first code. -/
def dartInv (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) : D'.Dart → D.Dart
  | Sum.inl x => Sum.inl (e.symm x.1, x.2 - r (e.symm x.1))
  | Sum.inr p => Sum.inr p

/-- Relabelling takes the darts back. -/
theorem dartMap_dartInv (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (d : D'.Dart) :
    dartMap e r (dartInv e r d) = d := by
  rcases d with x | p <;> simp [dartMap, dartInv]

/-- The relabelled darts taken back are the darts themselves. -/
theorem dartInv_dartMap (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) :
    dartInv e r (dartMap e r d) = d := by
  rcases d with x | p <;> simp [dartMap, dartInv]

/-- A relabelling that carries arcs to arcs carries them back. -/
theorem dartInv_edge {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : ∀ d, D'.edge (dartMap e r d) = dartMap e r (D.edge d)) (d : D'.Dart) :
    dartInv e r (D'.edge d) = D.edge (dartInv e r d) := by
  rw [← dartInv_dartMap e r (D.edge _), ← h, dartMap_dartInv]

/-- The opposite end at a crossing of a relabelled code. -/
theorem dartInv_opp (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (x : D'.Crossing × ZMod 4) : dartInv e r (Sum.inl (D'.opp x)) =
      Sum.inl (D.opp (e.symm x.1, x.2 - r (e.symm x.1))) :=
  congrArg Sum.inl (Prod.ext rfl (by simp [opp]; ring))

/-- The orientation of a relabelled code. -/
def Orientation.relabel (o : D.Orientation) {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : ∀ d, D'.edge (dartMap e r d) = dartMap e r (D.edge d)) : D'.Orientation where
  out d := o.out (dartInv e r d)
  out_edge d := (congrArg o.out (dartInv_edge h d)).trans (o.out_edge _)
  out_opp x := (congrArg o.out (dartInv_opp e r x)).trans (o.out_opp _)
  loopDir _ := true

/-- A relabelling of an oriented code of the plane diagram of a tangle is a code of this diagram. -/
theorem Presents.of_isoCarrying {T : TangleB k l} {o : D.Orientation} {o' : D'.Orientation}
    (h : D.Presents o T) (hD : IsoCarrying D D' o.out o'.out) : D'.Presents o' T := by
  obtain ⟨hT, comp, par, hm⟩ := h
  obtain ⟨hl, e, r, hedge, hover, hdir⟩ := hD
  have hout (d : D'.Dart) : o'.out d = o.out (dartInv e r d) := by
    rw [← hdir, dartMap_dartInv]
  let x (c : D'.Crossing) : D.Crossing × ZMod 4 := (e.symm c, 0 - r (e.symm c))
  have h1 (c : D'.Crossing) : dartInv e r (Sum.inl (c, 1)) = Sum.inl (D.rot (x c)) :=
    congrArg Sum.inl (Prod.ext rfl (by simp [x, rot]; ring))
  have h0 (c : D'.Crossing) : dartInv e r (Sum.inl (c, 0)) = Sum.inl (x c) := rfl
  obtain ⟨m1, m2, -, -, -, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := id hm
  refine ⟨hT, comp ∘ dartInv e r, par ∘ dartInv e r, fun y => ?_, fun d => m2 _, fun c => ?_,
    fun c => ?_, fun c => ?_, ?_, fun i => ?_, m8, m9, fun i => ?_, m11, m12, fun d hd => ?_,
    hl.symm.trans m14⟩
  · simp only [Function.comp_apply, dartInv_opp]
    exact m1 _
  · simp only [Function.comp_apply, h0, h1]
    exact ⟨(hm.markPoint_rot_ne (x c)).symm, (hm.proj_markPoint_rot (x c)).symm⟩
  · have hov : D'.oddOver c = D.isOver (D.rot (x c)) := by
      rw [← hover]
      simp [x, rot, isOver]
    have hop : markPoint T comp par (Sum.inl (D.rot (D.rot (x c)))) =
        markPoint T comp par (Sum.inl (x c)) := by
      rw [← hm.markPoint_opp (x c)]
      exact congrArg (fun z => markPoint T comp par (Sum.inl z))
        (Prod.ext rfl (by simp [rot, opp]; ring))
    simp only [Function.comp_apply, h0, h1]
    rw [hov, hm.isOver_iff, hop]
    rfl
  · have hdet := hm.det2_markDir_rot_pos hT (x c)
    simp only [Function.comp_apply, h0, h1, hout]
    unfold markDir at hdet
    cases hx : o.out (Sum.inl (x c)) <;> cases hx' : o.out (Sum.inl (D.rot (x c))) <;>
      simp only [hx, hx', if_true, Bool.false_eq_true, if_false, det2_neg_left, det2_neg_right,
        neg_neg, reduceCtorEq, true_iff, false_iff, not_lt] at hdet ⊢ <;> linarith
  · have : (fun c : D'.Crossing => proj (T.curve ((comp ∘ dartInv e r) (Sum.inl (c, 0)))
        ((par ∘ dartInv e r) (Sum.inl (c, 0))))) =
        (fun c : D.Crossing => proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) ∘
          e.symm := funext fun c => hm.proj_markPoint_eq (x c)
    rw [this]
    exact m6.comp (e.symm.bijective.bijOn_univ)
  · simpa [hout, dartInv] using m7 i
  · simpa [hout, dartInv] using m10 i
  · simp only [Function.comp_apply, dartInv_edge hedge]
    exact m13 _ (hout d ▸ hd)

end TangleB.RawPD
