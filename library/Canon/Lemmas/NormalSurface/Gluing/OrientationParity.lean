/-
The parity of the orientations of the tetrahedra round the edges.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellParity

/-!
# Orientation parity

When no edge is glued to itself reversed, the tetrahedra round every edge can be oriented
coherently: there is a value in `ZMod 2` on each tetrahedron with one of its edges, the same for
both orientations of the edge, that goes over to the next tetrahedron round the edge as the
orientations do (`TetrahedralGluing.exists_edgeParity`).  The faces round an edge alternate
between the two sides of their tetrahedra, and the order of the corners with the face on the
chosen side gives the value.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace NormalSurface

variable {τ : Type}

/-- A tetrahedron with a face and an oriented edge in it. -/
abbrev FaceEdge (τ : Type) : Type :=
  {p : τ × Fin 4 × Fin 4 × Fin 4 //
    p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2}

/-- The edge. -/
def FaceEdge.edge (p : FaceEdge τ) : TetrahedralGluing.OrientedEdge τ :=
  ⟨(p.1.1, p.1.2.2.1, p.1.2.2.2), p.2.2.2⟩

/-- The other face at the edge. -/
def faceTurn (p : FaceEdge τ) : FaceEdge τ :=
  ⟨(p.1.1, fourthCorner p.1.2.1 p.1.2.2.1 p.1.2.2.2, p.1.2.2.1, p.1.2.2.2),
    (fourthCorner_ne _ _ _ p.2.1 p.2.2.1 p.2.2.2).2.1,
    (fourthCorner_ne _ _ _ p.2.1 p.2.2.1 p.2.2.2).2.2, p.2.2.2⟩

/-- Turning twice gives the face back. -/
theorem faceTurn_faceTurn (p : FaceEdge τ) : faceTurn (faceTurn p) = p :=
  Subtype.ext (Prod.ext rfl (Prod.ext
    (fourthCorner_fourthCorner p.1.2.1 p.1.2.2.1 p.1.2.2.2).2.1 rfl))

/-- Two involutions without fixed point have a function that both change. -/
theorem exists_alternating {Φ : Type*} {u v : Perm Φ} (hu : ∀ x, u (u x) = x) (huf : ∀ x, u x ≠ x)
    (hv : ∀ x, v (v x) = x) (hvf : ∀ x, v x ≠ x) :
    ∃ κ : Φ → ZMod 2, (∀ x, κ (u x) = κ x + 1) ∧ ∀ x, κ (v x) = κ x + 1 := by
  classical
  let S := circleSetoid u v
  let rep : Φ → Φ := fun x => (Quotient.mk S x).out
  have hrep : ∀ {x y}, S x y → rep x = rep y := fun h => congrArg Quotient.out (Quotient.sound h)
  have hside : ∀ x, (v * u).SameCycle (rep x) x ↔ ¬ (v * u).SameCycle (rep x) (u x) := by
    intro x
    constructor
    · exact fun h h' => not_sameCycle_alpha hu huf hv hvf x (h.symm.trans h')
    · intro h
      rcases (circleSetoid_iff_sameCycle hu hv _ _).1 (Quotient.mk_out (s := S) x) with e | e
      · exact e
      · exact absurd ((sameCycle_alpha_iff hu hv (rep x) (u x)).1 (by rwa [hu])) h
  let κ : Φ → ZMod 2 := fun x => if (v * u).SameCycle (rep x) x then 0 else 1
  have hκu : ∀ x, κ (u x) = κ x + 1 := fun x => by
    simp only [κ, ← hrep (circleSetoid_left u v x : S x (u x))]
    by_cases h : (v * u).SameCycle (rep x) x
    · rw [if_pos h, if_neg ((hside x).1 h), zero_add]
    · rw [if_neg h, if_pos (not_not.1 fun h' => h ((hside x).2 h')), CharTwo.add_self_eq_zero]
  refine ⟨κ, hκu, fun x => ?_⟩
  have h1 : κ ((v * u) (u x)) = κ (u x) := by
    simp only [κ]
    rw [show rep ((v * u) (u x)) = rep (u x) from hrep (Setoid.symm' S
      (Setoid.trans' S (circleSetoid_left u v (u x)) (circleSetoid_right u v _)))]
    exact if_congr Perm.sameCycle_apply_right rfl rfl
  rw [Perm.mul_apply, hu] at h1
  rw [h1, hκu]

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The face on the other side. -/
def faceAcross (p : FaceEdge τ) : FaceEdge τ :=
  ⟨((g.partner (p.1.1, p.1.2.1)).1, (g.partner (p.1.1, p.1.2.1)).2,
      g.vertexMap (p.1.1, p.1.2.1) p.1.2.2.1, g.vertexMap (p.1.1, p.1.2.1) p.1.2.2.2),
    g.vertexMap_self (p.1.1, p.1.2.1) ▸ (g.vertexMap _).injective.ne p.2.1,
    g.vertexMap_self (p.1.1, p.1.2.1) ▸ (g.vertexMap _).injective.ne p.2.2.1,
    (g.vertexMap _).injective.ne p.2.2.2⟩

/-- Crossing twice gives the face back. -/
theorem faceAcross_faceAcross (p : FaceEdge τ) : g.faceAcross (g.faceAcross p) = p := by
  have h1 := g.partner_partner (p.1.1, p.1.2.1)
  have h2 := g.vertexMap_partner (p.1.1, p.1.2.1)
  exact Subtype.ext (by simp [faceAcross, h1, h2])

/-- The class of the edge is the same on both sides. -/
theorem edgeClass_faceAcross (p : FaceEdge τ) :
    g.edgeClass (g.faceAcross p).edge = g.edgeClass p.edge :=
  Subtype.ext (g.endPair_map p.2.1 p.2.2.1)

/-- **Without a reversed edge the tetrahedra round the edges have coherent orientations.** -/
theorem exists_edgeParity (hrev : g.HasNoReversedEdge) :
    ∃ s : OrientedEdge τ → ZMod 2, (∀ o, s o.reverse = s o) ∧
      ∀ p : FaceEdge τ, s (g.faceAcross p).edge =
        s p.edge + if Perm.sign (g.vertexMap (p.1.1, p.1.2.1)) = 1 then 1 else 0 := by
  classical
  obtain ⟨κ, hκu, hκv⟩ := exists_alternating
    (u := Function.Involutive.toPerm faceTurn faceTurn_faceTurn)
    (v := Function.Involutive.toPerm g.faceAcross g.faceAcross_faceAcross)
    faceTurn_faceTurn
    (fun p e => (fourthCorner_ne _ _ _ p.2.1 p.2.2.1 p.2.2.2).1
      (congrArg (fun q : FaceEdge τ => q.1.2.1) e))
    g.faceAcross_faceAcross
    (fun p e => g.partner_ne (p.1.1, p.1.2.1)
      (Prod.ext (congrArg (fun q : FaceEdge τ => q.1.1) e)
        (congrArg (fun q : FaceEdge τ => q.1.2.1) e)))
  let w : FaceEdge τ → ZMod 2 := fun p => frameParity p.1.2.1 p.1.2.2.1 p.1.2.2.2 + κ p
  let s₀ : OrientedEdge τ → ZMod 2 := fun o =>
    w ⟨(o.1.1, thirdCorner o.1.2.1 o.1.2.2, o.1.2.1, o.1.2.2),
      (thirdCorner_ne _ _).1, (thirdCorner_ne _ _).2, o.2⟩
  have hturn : ∀ p, w (faceTurn p) = w p := fun p => by
    have h : κ (faceTurn p) = κ p + 1 := hκu p
    show frameParity (fourthCorner p.1.2.1 p.1.2.2.1 p.1.2.2.2) p.1.2.2.1 p.1.2.2.2 +
      κ (faceTurn p) = frameParity p.1.2.1 p.1.2.2.1 p.1.2.2.2 + κ p
    rw [(frameParity_flips _ _ _ p.2.1 p.2.2.1 p.2.2.2).2.1, h, add_add_add_comm,
      CharTwo.add_self_eq_zero, add_zero]
  have hw : ∀ p, w p = s₀ p.edge := fun p => by
    obtain ⟨⟨t, a, b, e⟩, hab, hae, hbe⟩ := p
    obtain ⟨hc1, hc2⟩ := thirdCorner_ne b e
    by_cases hca : thirdCorner b e = a
    · subst hca
      rfl
    · refine (hturn _).symm.trans (congrArg w (Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))))
      exact (eq_fourthCorner a b e _ hab hae hbe hca hc1 hc2).symm
  have hacross : ∀ p, s₀ (g.faceAcross p).edge =
      s₀ p.edge + if Perm.sign (g.vertexMap (p.1.1, p.1.2.1)) = 1 then 1 else 0 := fun p => by
    rw [← hw, ← hw]
    have h : κ (g.faceAcross p) = κ p + 1 := hκv p
    have hm := frameParity_map (g.vertexMap (p.1.1, p.1.2.1)) p.2.1 p.2.2.1 p.2.2.2
    rw [g.vertexMap_self (p.1.1, p.1.2.1)] at hm
    show frameParity (g.partner (p.1.1, p.1.2.1)).2 (g.vertexMap (p.1.1, p.1.2.1) p.1.2.2.1)
        (g.vertexMap (p.1.1, p.1.2.1) p.1.2.2.2) + κ (g.faceAcross p) =
      frameParity p.1.2.1 p.1.2.2.1 p.1.2.2.2 + κ p + _
    rw [hm, h]
    split_ifs <;> ring_nf
    rw [show (2 : ZMod 2) = 0 from rfl]
    ring
  let D : g.EdgeClass → Prop := fun C => (s(C, g.reverseClass C)).out.1 = C
  have hne : ∀ o, g.edgeClass o.reverse ≠ g.edgeClass o := fun o h =>
    hrev o.1.1 o.1.2.1 o.1.2.2 o.2 (Subtype.ext_iff.1 h).symm
  have hD : ∀ o : OrientedEdge τ, D (g.edgeClass o.reverse) ↔ ¬ D (g.edgeClass o) := fun o => by
    simp only [D, g.reverseClass_edgeClass]
    rw [show o.reverse.reverse = o from rfl,
      Sym2.eq_swap (a := g.edgeClass o.reverse) (b := g.edgeClass o)]
    set z := (s(g.edgeClass o, g.edgeClass o.reverse)).out
    have hz : Quot.mk _ z = s(g.edgeClass o, g.edgeClass o.reverse) := Quot.out_eq _
    rcases Sym2.eq_iff.1 (show s(z.1, z.2) = s(g.edgeClass o, g.edgeClass o.reverse) from hz) with
      ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp [hne o, (hne o).symm]
  refine ⟨fun o => if D (g.edgeClass o) then s₀ o else s₀ o.reverse, fun o => ?_, fun p => ?_⟩
  · show ite _ _ _ = ite _ _ _
    by_cases h : D (g.edgeClass o)
    · rw [if_pos h, if_neg fun h' => (hD o).1 h' h]
      rfl
    · rw [if_neg h, if_pos ((hD o).2 h)]
  · show ite _ _ _ = ite _ _ _ + _
    simp only [g.edgeClass_faceAcross]
    by_cases h : D (g.edgeClass p.edge)
    · rw [if_pos h, if_pos h]
      exact hacross p
    · rw [if_neg h, if_neg h]
      exact hacross ⟨(p.1.1, p.1.2.1, p.1.2.2.2, p.1.2.2.1), p.2.2.1, p.2.1, p.2.2.2.symm⟩

end TetrahedralGluing
