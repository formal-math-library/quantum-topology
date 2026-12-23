/-
The rims of the central regions.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Crush
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.NormalSurfaces.Signing

/-!
# The rims of the central regions

A rim corner is a place on the central hexagon of a face at which the thin strip along a side
meets the arc at a corner: the label `(t, e)` stands for the face `e 0` of `t`, the corner `e 1`,
and the side from `e 1` to `e 3`, on which the coordinate `e 2` is small.  Three fixed-point-free
involutions act on the labels: along the boundary of the central region, to the other end of the
side, and over to the glued face.  Walking alternately along and over gives the circles in which
the central regions meet the parallel ones; when the tetrahedra have signs these circles are
oriented, and none contains the other end of one of its own sides.

## Main definitions and results

* `NormalSurfaces.rimAlong`, `NormalSurfaces.rimOther`, `NormalSurfaces.rimAcross`.
* `NormalSurfaces.rimWalk`: the walk on the positive labels.
* `NormalSurfaces.not_sameCycle_rimFlip`: the other side of a circle is another circle.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

variable {τ : Type}

/-- A place on a rim. -/
abbrev RimLabel (τ : Type) : Type := τ × Perm (Fin 4)

variable (g : TetrahedralGluing τ) (q : τ → Option (Fin 3))

/-- Along the boundary of the central region to the next face. -/
def rimAlong (L : RimLabel τ) : RimLabel τ :=
  (L.1, (q L.1).elim (L.2 * swap 0 2) fun k => swap (L.2 0) (squareMate k (L.2 0)) * L.2)

/-- The other end of the same side in the same face. -/
def rimOther (L : RimLabel τ) : RimLabel τ := (L.1, L.2 * swap 1 3)

/-- Over to the glued face. -/
def rimAcross (L : RimLabel τ) : RimLabel τ :=
  ((g.partner (L.1, L.2 0)).1, g.vertexMap (L.1, L.2 0) * L.2)

/-- The face reached on going over is the partner of the face of the label. -/
theorem rimAcross_face (L : RimLabel τ) :
    (rimAcross g L).2 0 = (g.partner (L.1, L.2 0)).2 := g.vertexMap_self _

/-- Going along the region twice gives the label back. -/
theorem rimAlong_rimAlong (L : RimLabel τ) : rimAlong q (rimAlong q L) = L := by
  obtain ⟨t, e⟩ := L
  rcases h : q t with _ | k
  · simp [rimAlong, h, mul_assoc]
  · simp [rimAlong, h, squareMate_squareMate, swap_comm, ← mul_assoc]

/-- Taking the other end twice gives the label back. -/
theorem rimOther_rimOther (L : RimLabel τ) : rimOther (rimOther L) = L := by
  simp [rimOther, mul_assoc]

/-- Going over to the glued face twice gives the label back. -/
theorem rimAcross_rimAcross (L : RimLabel τ) : rimAcross g (rimAcross g L) = L := by
  have hf : ((rimAcross g L).1, (rimAcross g L).2 0) = g.partner (L.1, L.2 0) :=
    Prod.ext rfl (rimAcross_face g L)
  show ((g.partner ((rimAcross g L).1, (rimAcross g L).2 0)).1,
    g.vertexMap ((rimAcross g L).1, (rimAcross g L).2 0) * (rimAcross g L).2) = L
  rw [hf, g.partner_partner, g.vertexMap_partner]
  exact Prod.ext rfl (inv_mul_cancel_left _ _)

/-- Taking the other end commutes with going along the region. -/
theorem rimOther_rimAlong (L : RimLabel τ) :
    rimOther (rimAlong q L) = rimAlong q (rimOther L) := by
  obtain ⟨t, e⟩ := L
  have hc : (swap (0 : Fin 4) 2) * swap 1 3 = swap 1 3 * swap 0 2 := by decide
  rcases h : q t with _ | k
  · simp [rimAlong, rimOther, h, mul_assoc, hc]
  · simp [rimAlong, rimOther, h, mul_assoc, swap_apply_of_ne_of_ne]

/-- Taking the other end commutes with going over to the glued face. -/
theorem rimOther_rimAcross (L : RimLabel τ) :
    rimOther (rimAcross g L) = rimAcross g (rimOther L) := by
  simp [rimAcross, rimOther, mul_assoc, swap_apply_of_ne_of_ne]

/-- The side of a label: its parity corrected by the sign of the tetrahedron. -/
def rimParity (μ : τ → ZMod 2) (L : RimLabel τ) : ZMod 2 := μ L.1 + signBit L.2

/-- Going along the region changes the side of a label. -/
theorem rimParity_rimAlong (μ : τ → ZMod 2) (L : RimLabel τ) :
    rimParity μ (rimAlong q L) = rimParity μ L + 1 := by
  obtain ⟨t, e⟩ := L
  rcases h : q t with _ | k
  · simp [rimAlong, rimParity, h, signBit_mul, signBit_swap]
    ring
  · simp [rimAlong, rimParity, h, signBit_mul, signBit_swap (squareMate_ne k (e 0)).symm]
    ring

/-- Taking the other end changes the side of a label. -/
theorem rimParity_rimOther (μ : τ → ZMod 2) (L : RimLabel τ) :
    rimParity μ (rimOther L) = rimParity μ L + 1 := by
  simp [rimOther, rimParity, signBit_mul, signBit_swap]
  ring

variable {g} {μ : τ → ZMod 2}

/-- Under a signing, going over to the glued face changes the side of a label. -/
theorem rimParity_rimAcross (hμ : IsSigning g μ) (L : RimLabel τ) :
    rimParity μ (rimAcross g L) = rimParity μ L + 1 := by
  rw [rimParity, rimParity, rimAcross, hμ, signBit_mul, signBit]
  rcases Int.units_eq_one_or (Perm.sign (g.vertexMap (L.1, L.2 0))) with h | h <;>
    simp [h] <;> ring

variable (g)

/-- The labels from which the circles set out along their region. -/
abbrev PositiveLabel (μ : τ → ZMod 2) : Type := {L : RimLabel τ // rimParity μ L = 0}

/-- Along the region and over to the next one: a step on a circle. -/
def rimWalk (hμ : IsSigning g μ) : Perm (PositiveLabel μ) where
  toFun L := ⟨rimAcross g (rimAlong q L.1),
    by rw [rimParity_rimAcross hμ, rimParity_rimAlong, L.2]; rfl⟩
  invFun L := ⟨rimAlong q (rimAcross g L.1),
    by rw [rimParity_rimAlong, rimParity_rimAcross hμ, L.2]; rfl⟩
  left_inv L := Subtype.ext (by simp [rimAcross_rimAcross, rimAlong_rimAlong])
  right_inv L := Subtype.ext (by simp [rimAcross_rimAcross, rimAlong_rimAlong])

/-- The positive label of the side at whose other end the given one is. -/
def rimFlip : Perm (PositiveLabel μ) where
  toFun L := ⟨rimAlong q (rimOther L.1),
    by rw [rimParity_rimAlong, rimParity_rimOther, L.2]; rfl⟩
  invFun L := ⟨rimAlong q (rimOther L.1),
    by rw [rimParity_rimAlong, rimParity_rimOther, L.2]; rfl⟩
  left_inv L := Subtype.ext (by simp [rimOther_rimAlong, rimOther_rimOther, rimAlong_rimAlong])
  right_inv L := Subtype.ext (by simp [rimOther_rimAlong, rimOther_rimOther, rimAlong_rimAlong])

variable {g q}

/-- The two ends of the sides run in opposite directions. -/
theorem rimFlip_rimWalk (hμ : IsSigning g μ) (L : PositiveLabel μ) :
    rimWalk g q hμ (rimFlip q (rimWalk g q hμ L)) = rimFlip q L := by
  refine Subtype.ext ?_
  simp [rimWalk, rimFlip, rimAlong_rimAlong, rimOther_rimAlong, rimOther_rimAcross,
    rimAcross_rimAcross]

/-- The flip fixes no positive label. -/
theorem rimFlip_ne (L : PositiveLabel μ) : rimFlip q L ≠ L := by
  intro h
  obtain ⟨⟨t, e⟩, hL⟩ := L
  have h' := congrArg (fun L : PositiveLabel μ => L.1.2) h
  rcases hq : q t with _ | k
  · simp [rimFlip, rimAlong, rimOther, hq, mul_assoc] at h'
    exact absurd h' (by decide)
  · simp [rimFlip, rimAlong, rimOther, hq] at h'
    have := congrArg (fun p : Perm (Fin 4) => p 0) h'
    simp [swap_apply_of_ne_of_ne, squareMate_ne] at this

/-- The other end of a side is never the next place on the circle. -/
theorem rimFlip_ne_rimWalk (hμ : IsSigning g μ) (L : PositiveLabel μ) :
    rimFlip q L ≠ rimWalk g q hμ L := by
  intro h
  have h' : rimOther (rimAlong q L.1) = rimAcross g (rimAlong q L.1) := by
    simpa [rimFlip, rimWalk, Subtype.ext_iff, rimOther_rimAlong] using h
  generalize rimAlong q L.1 = M at h'
  refine g.partner_ne (M.1, M.2 0) (Prod.ext ?_ ?_)
  · exact (congrArg (fun N : RimLabel τ => N.1) h').symm
  · rw [← rimAcross_face g M, ← h']
    simp [rimOther, swap_apply_of_ne_of_ne]

/-- The flip turns a walk of any length into the opposite walk. -/
theorem rimFlip_zpow (hμ : IsSigning g μ) (k : ℤ) (L : PositiveLabel μ) :
    rimFlip q ((rimWalk g q hμ ^ k) L) = (rimWalk g q hμ ^ (-k)) (rimFlip q L) := by
  have h : rimFlip q * rimWalk g q hμ * (rimFlip q)⁻¹ = (rimWalk g q hμ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right (Perm.ext fun M => ?_)
    have hM := rimFlip_rimWalk (q := q) hμ ((rimFlip q).symm M)
    rw [Equiv.apply_symm_apply] at hM
    exact hM
  have hk := congrArg (fun p : Perm (PositiveLabel μ) => p ^ k) h
  simp only [conj_zpow, inv_zpow'] at hk
  simpa [Perm.mul_apply] using congrArg (fun p : Perm (PositiveLabel μ) => p (rimFlip q L)) hk

/-- A circle never contains the other end of one of its own sides. -/
theorem not_sameCycle_rimFlip (hμ : IsSigning g μ) (L : PositiveLabel μ) :
    ¬(rimWalk g q hμ).SameCycle L (rimFlip q L) := by
  rintro ⟨k, hk⟩
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · refine rimFlip_ne ((rimWalk g q hμ ^ j) L) ?_ (q := q)
    rw [rimFlip_zpow hμ, ← hk, ← Perm.mul_apply, ← zpow_add]
    congr 2
    ring
  · refine rimFlip_ne_rimWalk (q := q) hμ ((rimWalk g q hμ ^ j) L) ?_
    rw [rimFlip_zpow hμ, ← hk, ← Perm.mul_apply, ← zpow_add, ← Perm.mul_apply,
      show rimWalk g q hμ * rimWalk g q hμ ^ j = rimWalk g q hμ ^ (1 + j) by
        rw [zpow_add, zpow_one]]
    congr 2
    ring

end NormalSurfaces
