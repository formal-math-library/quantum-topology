/-
The double cover of a gluing by signs.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.EdgeColumns
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair

/-!
# The double cover by signs

Each tetrahedron is taken twice, once with each sign, and the two copies are glued so that the
signs go over across every face.  The cover has a signing, so its edges have columns.  When the
gluing reverses no edge no column of the cover holds both copies of one prism, so columns can be
read below.

## Main definitions and results

* `NormalSurfaces.signCover`, `NormalSurfaces.isSigning_signCover`,
  `NormalSurfaces.coverMap`: the cover and its map.
* `NormalSurfaces.eq_of_sameCycle_signCover`: one copy of a prism in a column.
* `NormalSurfaces.exists_lift_endPair`: the edges of the cover over an edge.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Function Set TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The gluing of two signed copies of each tetrahedron. -/
def signCover : TetrahedralGluing (τ × ZMod 2) where
  partner f := (((g.partner (f.1.1, f.2)).1,
    f.1.2 + if Perm.sign (g.vertexMap (f.1.1, f.2)) = 1 then 1 else 0), (g.partner (f.1.1, f.2)).2)
  vertexMap f := g.vertexMap (f.1.1, f.2)
  partner_partner := fun ⟨⟨t, b⟩, a⟩ => by
    dsimp only
    rw [Prod.mk.eta, g.partner_partner, g.vertexMap_partner, Perm.sign_inv, add_assoc]
    exact Prod.ext (Prod.ext rfl (add_eq_left.2 (CharTwo.add_self_eq_zero _))) rfl
  partner_ne := fun ⟨⟨t, b⟩, a⟩ h => g.partner_ne (t, a)
    (Prod.ext (congrArg (fun x : (τ × ZMod 2) × Fin 4 => x.1.1) h)
      (congrArg (fun x : (τ × ZMod 2) × Fin 4 => x.2) h))
  vertexMap_self f := g.vertexMap_self _
  vertexMap_partner f := by
    dsimp only
    rw [Prod.mk.eta, g.vertexMap_partner]

/-- The copies carry their signs. -/
theorem isSigning_signCover : IsSigning (signCover g) (Prod.snd : τ × ZMod 2 → ZMod 2) :=
  fun _ => rfl

/-- The map of the cover. -/
def coverMap : (signCover g).space → g.space :=
  Quot.lift (fun p => Quot.mk g.Glued ⟨p.1.1, p.2⟩) fun _ _ ⟨a, ha, hq, hc⟩ =>
    Quot.sound ⟨a, ha, congrArg Prod.fst hq, hc⟩

/-- The map is continuous. -/
theorem continuous_coverMap : Continuous (coverMap g) :=
  continuous_quot_lift _ (continuous_sigma fun t =>
    continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := t.1)))

variable {g}

/-- Glued points lift from any point above. -/
theorem exists_lift_of_coverMap_eq {z : (signCover g).space}
    {q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : coverMap g z = Quot.mk g.Glued q) :
    ∃ b, Quot.mk (signCover g).Glued ⟨(q.1, b), q.2⟩ = z := by
  obtain ⟨⟨⟨t, b⟩, y⟩, rfl⟩ := Quot.exists_rep z
  refine mem_of_mk_eq (S := {q : Σ _ : τ, stdSimplex ℝ (Fin 4) | ∃ c,
    Quot.mk (signCover g).Glued ⟨(q.1, c), q.2⟩ = Quot.mk (signCover g).Glued ⟨(t, b), y⟩})
    (fun p hp p' hpp => ?_) (p := ⟨t, y⟩) ⟨b, rfl⟩ h
  obtain ⟨c, hc⟩ := hp
  obtain ⟨a, ha, rfl⟩ := exists_eq_acrossFace g hpp
  exact ⟨_, (Quot.sound (glued_acrossFace (signCover g) (y := ⟨(p.1, c), p.2⟩) ha)).symm.trans hc⟩

/-- End pairs of the cover lie over end pairs. -/
theorem endPair_eq_of_signCover {x y : (τ × ZMod 2) × Fin 4 × Fin 4}
    (h : (signCover g).endPair x = (signCover g).endPair y) :
    g.endPair (x.1.1, x.2) = g.endPair (y.1.1, y.2) :=
  congrArg (Quot.lift (r := (signCover g).PairGlued) (fun x => g.endPair (x.1.1, x.2))
    fun x z ⟨a, hi, hj, e⟩ => by
      subst e
      exact (g.endPair_map (t := x.1.1) hi hj).symm) h

/-- Over each member of an edge class lies one of a given class above. -/
theorem exists_lift_endPair {x y : τ × Fin 4 × Fin 4} (h : g.endPair x = g.endPair y)
    (b : ZMod 2) :
    ∃ c, (signCover g).endPair ((y.1, c), y.2) = (signCover g).endPair ((x.1, b), x.2) := by
  suffices key : ∀ x y, Relation.EqvGen g.PairGlued x y →
      (∀ b, ∃ c, (signCover g).endPair ((y.1, c), y.2) = (signCover g).endPair ((x.1, b), x.2)) ∧
      ∀ b, ∃ c, (signCover g).endPair ((x.1, c), x.2) = (signCover g).endPair ((y.1, b), y.2) from
    (key x y (Quot.eqvGen_exact h)).1 b
  intro x y hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨a, hi, hj, rfl⟩ := h
    refine ⟨fun b => ⟨_, (signCover g).endPair_map (t := (x.1, b)) hi hj⟩, fun b => ?_⟩
    refine ⟨b + if Perm.sign (g.vertexMap (x.1, a)) = 1 then 1 else 0, ?_⟩
    rw [← (signCover g).endPair_map (t := (x.1, _)) hi hj]
    show (signCover g).endPair ((((g.partner (x.1, a)).1, _) : τ × ZMod 2), _, _) = _
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rfl
  | refl x => exact ⟨fun b => ⟨b, rfl⟩, fun b => ⟨b, rfl⟩⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z _ _ ih ih' =>
    refine ⟨fun b => ?_, fun b => ?_⟩
    · obtain ⟨c, hc⟩ := ih.1 b
      obtain ⟨d, hd⟩ := ih'.1 c
      exact ⟨d, hd.trans hc⟩
    · obtain ⟨c, hc⟩ := ih'.2 b
      obtain ⟨d, hd⟩ := ih.2 c
      exact ⟨d, hd.trans hc⟩

/-- A walk that turns round the edge and crosses the face does not end at the turned label. -/
theorem iterate_rimAcross_ne (g : TetrahedralGluing τ) (d : ℕ) (L : RimLabel τ) :
    (fun M => rimAcross g (rimAlong (fun _ => none) M))^[d] L ≠ rimAlong (fun _ => none) L := by
  have hA : ∀ M, rimAcross g M ≠ M := fun M e => g.partner_ne (M.1, M.2 0) <|
    Prod.ext (congrArg Prod.fst e :) ((rimAcross_face g M).symm.trans
      (congrArg (fun N : RimLabel τ => N.2 0) e))
  have hs : ∀ M : RimLabel τ, rimAlong (fun _ => none) M ≠ M := fun M e =>
    absurd (mul_eq_left.1 (congrArg Prod.snd e : M.2 * swap 0 2 = M.2)) (by decide)
  induction d using Nat.twoStepInduction generalizing L with
  | zero => exact (hs L).symm
  | one => exact hA _
  | more d ih _ =>
    intro e
    refine ih (rimAcross g (rimAlong (fun _ => none) L)) ?_
    rw [iterate_succ_apply', iterate_succ_apply] at e
    rw [← rimAcross_rimAcross g (rimAlong (fun _ => none) L)] at e
    have := congrArg (fun M => rimAlong (fun _ => none) (rimAcross g M)) e
    simpa only [rimAcross_rimAcross, rimAlong_rimAlong] using this

/-- **A column of the cover holds one copy of each prism**, when no edge is reversed. -/
theorem eq_of_sameCycle_signCover [Finite τ] (hrev : g.HasNoReversedEdge)
    {L M : PositiveLabel (Prod.snd : τ × ZMod 2 → ZMod 2)}
    (h : (edgeWalk (isSigning_signCover g)).SameCycle L M) (ht : L.1.1.1 = M.1.1.1)
    (he : L.1.2 1 = M.1.2 1 ∧ L.1.2 3 = M.1.2 3 ∨ L.1.2 1 = M.1.2 3 ∧ L.1.2 3 = M.1.2 1) :
    L = M := by
  set hμ := isSigning_signCover g
  obtain ⟨d, hd⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow] at hd
  let base : RimLabel (τ × ZMod 2) → RimLabel τ := fun N => (N.1.1, N.2)
  have hstep : ∀ N, base (edgeWalk hμ N).1 =
      rimAcross g (rimAlong (fun _ => none) (base N.1)) := fun N => by
    rw [coe_edgeWalk]
    simp [base, rimAcross, rimAlong, signCover]
  have hbase : ∀ k N, base ((edgeWalk hμ)^[k] N).1 =
      (fun K => rimAcross g (rimAlong (fun _ => none) K))^[k] (base N.1) := fun k N => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', hstep, ih]
  -- the directed edge goes along the walk
  have hends : ∀ N, g.endPair (edgeEnds (base (edgeWalk hμ N).1)) =
      g.endPair (edgeEnds (base N.1)) := fun N => by
    rw [hstep]
    simp only [rimAcross, rimAlong, edgeEnds, Option.elim, Perm.mul_apply,
      swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide) (show (1 : Fin 4) ≠ 2 by decide),
      swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide) (show (3 : Fin 4) ≠ 2 by decide)]
    exact g.endPair_map ((base N.1).2.injective.ne (by decide))
      ((base N.1).2.injective.ne (by decide))
  have hE : g.endPair (edgeEnds (base L.1)) = g.endPair (edgeEnds (base M.1)) := by
    rw [← hd]
    clear hd
    induction d with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hends]; exact ih
  obtain ⟨h1, h3⟩ : L.1.2 1 = M.1.2 1 ∧ L.1.2 3 = M.1.2 3 := he.resolve_right fun ⟨h1, h3⟩ =>
    hrev L.1.1.1 (L.1.2 1) (L.1.2 3) (L.1.2.injective.ne (by decide)) (by
      simpa [edgeEnds, base, ← h1, ← h3, ← ht] using hE)
  obtain ⟨⟨⟨t, b⟩, e⟩, hL⟩ := L
  obtain ⟨⟨⟨t', c⟩, e'⟩, hM⟩ := M
  obtain rfl : t = t' := ht
  have key : ∀ e e' : Perm (Fin 4), e 1 = e' 1 → e 3 = e' 3 → e' = e ∨ e' = e * swap 0 2 := by
    decide
  rcases key e e' h1 h3 with rfl | rfl
  · obtain rfl : b = c := add_right_cancel (hL.trans hM.symm : _ + signBit e' = _ + signBit e')
    rfl
  · refine absurd ?_ (iterate_rimAcross_ne g d (t, e))
    show _ = (t, e * swap 0 2)
    rw [← show base ((edgeWalk hμ)^[d] _).1 = _ from hbase d ⟨((t, b), e), hL⟩, hd]

end NormalSurfaces
