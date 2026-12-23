/-
The ends of strands of an oriented link diagram and the points of its based Gauss diagram.
-/
import Canon.GaussDiagram.BasedRealizable
import Canon.Lemmas.Diagram.LastRelation
import Canon.Lemmas.GaussDiagram.BasedCut
import Canon.Lemmas.GaussDiagram.StateSum
import Canon.Lemmas.Virtual.Arrow.ClassicalCode
import Canon.Lemmas.WKnot.CutOpenLabels

/-!
# Labellings of a classical long diagram

A knot diagram in the plane, cut open at a base point, is a long diagram. Each of the four ends of
strands at a crossing lies just before or just after a passage of the long diagram. Since the
diagram is planar, a labelling of the pieces of the long diagram by elements of a group, subject to
the relations of the crossings, takes the same value on the first and on the last piece.

## Main definitions

* `BasedGaussDiagram.IsPlacing w o θ`: the bijection `θ` tells where the ends of strands of the
  diagram with the orientation `o` lie on the line of `w`.
* `BasedGaussDiagram.pieceOf θ d`: the piece of the line with the end `d`.

## Main results

* `BasedGaussDiagram.IsCutOf.exists_isPlacing`.
* `BasedGaussDiagram.IsPlacing.apply_two_mul_arrows`: the first and the last label agree.
-/

open Diagram PD Reidemeister ComplementaryLemmas.GaussWord

namespace BasedGaussDiagram

variable {P : PD} {o : P.Orientation} {w : BasedGaussDiagram}
  {θ : P.Dart ≃ Fin (2 * w.arrows) × Bool}

/-- The ends of strands at the crossings of an oriented diagram **lie on a line** at the points of a
based Gauss diagram, after a point if the strand leaves the crossing there and before it otherwise.
The upper strand at a crossing is at the tail of an arrow, the lower strand at its head, and the
edges of the diagram lead from each point to the next one, and from the last to the first. -/
structure IsPlacing (w : BasedGaussDiagram) (o : P.Orientation)
    (θ : P.Dart ≃ Fin (2 * w.arrows) × Bool) : Prop where
  snd_eq (d : P.Dart) : (θ d).2 = o.out d
  isHead (d : P.Dart) : w.isHead (θ d).1 = !P.isOver d
  sign (d : P.Dart) : P.sign o d.1 = w.sign (θ d).1
  rot (d : P.Dart) : (θ (P.rot d)).1 = w.partner (θ d).1
  edge (d : P.Dart) : o.out d = true → ((θ (P.edge d)).1 : ℕ) = ((θ d).1 + 1) % (2 * w.arrows)

/-- If the crossings of a diagram are the arrows of a Gauss diagram on a circle, then the ends of
strands lie on the line that is cut from the circle. -/
theorem IsCutOf.exists_isPlacing {G : GaussDiagramB 1} (hw : w.IsCutOf G)
    (e : P.Crossing ≃ Fin G.arrows) (hsgn : ∀ c, G.sign (e c) = 1 ↔ (gaussOfPD P o).sgn c = true)
    (hnxt : ∀ q : P.Crossing × Bool, G.next (e q.1, !q.2) =
      (e ((gaussOfPD P o).nxt q).1, !((gaussOfPD P o).nxt q).2)) :
    ∃ θ, w.IsPlacing o θ := by
  obtain ⟨E, hE, hE'⟩ := exists_equiv_of_cut hw
  let θ := (GaussDiagramB.dartSide P o G e).trans (E.symm.prodCongr (Equiv.refl Bool))
  have hθ (d) : E (θ d).1 = (e d.1, !P.isOver d) := E.apply_symm_apply _
  refine ⟨θ, fun d => rfl, fun d => ?_, fun d => ?_, fun d => ?_, fun d hd => ?_⟩
  · rw [← (hE' _).1, hθ]
  · rw [← (hE' _).2.2, hθ]
    have hs := hsgn d.1
    rw [gaussOfPD_sgn] at hs
    unfold PD.sign
    rcases Int.units_eq_one_or (G.sign (e d.1)) with h | h
    · rw [if_pos (hs.1 h), h]
      rfl
    · rw [if_neg fun hb => by rw [hs.2 hb] at h; exact absurd h (by decide), h]
      rfl
  · refine E.injective ?_
    rw [(hE' _).2.1, hθ, hθ]
    exact Prod.ext rfl (congrArg (!·) (P.isOver_rot d.1 d.2))
  · have h1 := hnxt (pdPassage P d)
    rw [gaussOfPD_nxt_pdPassage P o d hd] at h1
    have h2 := next_pow_apply E hE (θ d).1 1
    rw [pow_one, hθ] at h2
    exact congrArg Fin.val (E.injective ((hθ (P.edge d)).trans (h1.symm.trans h2)))

/-- The ends of a strand at a crossing are on the two sides of a point. -/
theorem IsPlacing.opp (hθ : w.IsPlacing o θ) (d : P.Dart) : (θ (P.opp d)).1 = (θ d).1 := by
  have h : P.opp d = P.rot (P.rot d) :=
    Prod.ext rfl (by rw [PD.rot, PD.rot, add_assoc]; rfl)
  rw [h, hθ.rot, hθ.rot, w.partner_partner]

/-- Where a lower strand arrives at a crossing, the upper strand leaves at the next end, seen
counterclockwise, exactly if the crossing is positive. -/
theorem sign_eq_of_under {d : P.Dart} (h : P.isOver d = false) (h' : o.out d = false) :
    P.sign o d.1 = if o.out (P.rot d) then 1 else -1 := by
  have h1 := gaussOfPD_sgn_eq P o d.1 d.2
  rw [gaussOfPD_sgn, P.isOver_rot, show P.isOver (d.1, d.2) = false from h,
    show o.out (d.1, d.2) = false from h'] at h1
  unfold PD.sign
  rw [h1]
  change _ = if o.out (d.1, d.2 + 1) = true then (1 : ℤ) else -1
  cases o.out (d.1, d.2 + 1) <;> rfl

/-- The piece of the line on which an end of a strand lies. -/
def pieceOf (θ : P.Dart ≃ Fin (2 * w.arrows) × Bool) (d : P.Dart) : ℕ :=
  if (θ d).2 then (θ d).1 + 1 else (θ d).1

variable {G : Type*} [Group G] {x : ℕ → G}

/-- The label of an end of a strand: that of its piece, or the inverse if the strand arrives at the
crossing there. -/
def dartLabel (θ : P.Dart ≃ Fin (2 * w.arrows) × Bool) (x : ℕ → G) (d : P.Dart) : G :=
  if (θ d).2 then x (pieceOf θ d) else (x (pieceOf θ d))⁻¹

/-- The product of the labels around a crossing is trivial. -/
theorem IsPlacing.prod_dartLabel (hθ : w.IsPlacing o θ) (hx : (cutOpen w).IsLabelling x)
    (c : P.Crossing) : dartLabel θ x (c, 0) * dartLabel θ x (c, 1) * dartLabel θ x (c, 2) *
      dartLabel θ x (c, 3) = 1 := by
  obtain ⟨d, rfl, h, h'⟩ : ∃ d : P.Dart, d.1 = c ∧ P.isOver d = false ∧ o.out d = false := by
    have h := pdPassage_pdInDart P o (c, false)
    exact ⟨_, congrArg Prod.fst h, congrArg Prod.snd h, out_pdInDart P o (c, false)⟩
  have h1 := isLabelling_cutOpen_iff.1 hx (w.partner (θ d).1)
    (by rw [w.isHead_partner, hθ.isHead, h]; rfl)
  rw [w.partner_partner, w.sign_partner, ← hθ.sign, sign_eq_of_under h h'] at h1
  have h2 : dartLabel θ x d * dartLabel θ x (P.rot d) * dartLabel θ x (P.opp d) *
      dartLabel θ x (P.opp (P.rot d)) = 1 := by
    simp only [dartLabel, pieceOf, hθ.snd_eq, hθ.opp, hθ.rot, o.out_opp, h']
    cases h3 : o.out (P.rot d) <;> rw [h3] at h1 <;> simp [h1, mul_assoc]
  exact prod_rotate (u := fun k => dartLabel θ x (d.1, k)) (i := d.2)
    (by simpa [PD.rot, PD.opp, add_assoc, show (1 + 2 : ZMod 4) = 3 from rfl] using h2) 0

/-- **The first and the last piece have the same label**, because the diagram is planar. -/
theorem IsPlacing.apply_two_mul_arrows (hθ : w.IsPlacing o θ) (hx : (cutOpen w).IsLabelling x) :
    x (2 * w.arrows) = x 0 := by
  obtain h0 | h0 := Nat.eq_zero_or_pos (2 * w.arrows)
  · rw [h0]
  let y (p : ℕ) : G := x (p % (2 * w.arrows))
  let d := θ.symm (⟨2 * w.arrows - 1, Nat.sub_one_lt h0.ne'⟩, true)
  have hd : θ d = (⟨2 * w.arrows - 1, Nat.sub_one_lt h0.ne'⟩, true) := θ.apply_symm_apply _
  have h1 (e : P.Dart) (he : e ≠ d) : dartLabel θ y e = dartLabel θ x e := by
    have h : y (pieceOf θ e) = x (pieceOf θ e) := by
      refine congrArg x (Nat.mod_eq_of_lt ?_)
      unfold pieceOf
      split_ifs with h
      · have h2 : ((θ e).1 : ℕ) ≠ 2 * w.arrows - 1 := fun h3 =>
          he (θ.injective (hd ▸ Prod.ext (Fin.ext h3) h))
        omega
      · exact (θ e).1.2
    rw [dartLabel, dartLabel, h]
  have h2 (e : P.Dart) (he : o.out e = true) : dartLabel θ y (P.edge e) = (dartLabel θ y e)⁻¹ := by
    simp [dartLabel, pieceOf, hθ.snd_eq, o.out_edge, he, hθ.edge e he, y]
  have h3 (e : P.Dart) : dartLabel θ y (P.edge e) = (dartLabel θ y e)⁻¹ := by
    cases he : o.out e
    · have h4 := h2 (P.edge e) (by rw [o.out_edge, he]; rfl)
      rw [P.edge_edge] at h4
      rw [h4, inv_inv]
    · exact h2 e he
  have h4 := P.prod_eq_one_of_away h3 d.1 fun c hc => by
    rw [h1 _ fun e => hc (congrArg Prod.fst e), h1 _ fun e => hc (congrArg Prod.fst e),
      h1 _ fun e => hc (congrArg Prod.fst e), h1 _ fun e => hc (congrArg Prod.fst e)]
    exact hθ.prod_dartLabel hx c
  have h5 (k : ZMod 4) (hk : k ≠ 0) : dartLabel θ y (d.1, d.2 + k) = dartLabel θ x (d.1, d.2 + k) :=
    h1 _ fun e => hk (by simpa using congrArg Prod.snd e)
  have h6 := prod_rotate (u := fun k => dartLabel θ y (d.1, k)) (i := 0) h4 d.2
  have h7 := prod_rotate (u := fun k => dartLabel θ x (d.1, k)) (i := 0) (hθ.prod_dartLabel hx d.1)
    d.2
  rw [h5 1 (by decide), h5 2 (by decide), h5 3 (by decide), ← h7] at h6
  have h8 : dartLabel θ y d = dartLabel θ x d := by simpa using h6
  simpa [dartLabel, pieceOf, hd, y, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0.ne')]
    using h8.symm

end BasedGaussDiagram
