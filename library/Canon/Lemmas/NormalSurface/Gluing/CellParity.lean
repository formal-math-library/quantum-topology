/-
The orientation of the cells of two-sided coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellHomology
import Canon.Lemmas.NormalSurface.Gluing.Coorientation
import Mathlib.GroupTheory.Perm.Sign

/-!
# The orientation of the cells

A flag orders the corners of its tetrahedron: the corner that the arc cuts off, the far corner,
the far corner of the other end, the face.  The parity of this order, together with the side of
the piece (`TetrahedralGluing.IsCoorientable`) and an orientation of the tetrahedron of every
piece, is a sign that the three involutions of the flags change.  Hence connected octagon-free
cells with both have an even Euler characteristic.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace NormalSurface

/-- The parity of the order `b`, `e`, the fourth corner, `a`. -/
def frameParity (a b e : Fin 4) : ZMod 2 :=
  (if e < b then 1 else 0) + (if fourthCorner a b e < b then 1 else 0) +
    (if a < b then 1 else 0) + (if fourthCorner a b e < e then 1 else 0) +
    (if a < e then 1 else 0) + (if a < fourthCorner a b e then 1 else 0)

/-- A transposition changes the parity of an order. -/
theorem frameParity_swap : ∀ y z a b e : Fin 4, y ≠ z → a ≠ b → a ≠ e → b ≠ e →
    frameParity (swap y z a) (swap y z b) (swap y z e) = frameParity a b e + 1 := by
  decide +kernel

/-- A renaming of the corners changes the parity by its own. -/
theorem frameParity_map (f : Perm (Fin 4)) {a b e : Fin 4} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) : frameParity (f a) (f b) (f e) =
      frameParity a b e + if Perm.sign f = 1 then 0 else 1 := by
  induction f using Perm.swap_induction_on with
  | one => simp
  | swap_mul f y z hyz ih =>
    rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
      frameParity_swap y z _ _ _ hyz (f.injective.ne hab) (f.injective.ne hae)
        (f.injective.ne hbe), ih, map_mul, Perm.sign_swap hyz]
    rcases Int.units_eq_one_or (Perm.sign f) with h | h <;> rw [h]
    · simp
    · rw [if_neg (by decide), if_pos (by decide), add_zero, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]

/-- The other end, and the other face at a point cut off at the same corner, change the parity;
the other face at a point cut off at the far corner keeps it. -/
theorem frameParity_flips : ∀ a b e : Fin 4, a ≠ b → a ≠ e → b ≠ e →
    frameParity a b (fourthCorner a b e) = frameParity a b e + 1 ∧
      frameParity (fourthCorner a b e) b e = frameParity a b e + 1 ∧
      frameParity (fourthCorner a b e) e b = frameParity a b e := by
  decide +kernel

/-- A square reads its side differently at the two ends of an edge that it crosses. -/
theorem layerReversal_of_arcNumber : ∀ (k : Fin 10) (a c b e : Fin 4), k.val < 7 → b ≠ e →
    arcNumber k a b = 1 → arcNumber k c e = 1 → e ≠ a → b ≠ c → a ≠ c →
      layerReversal k e = layerReversal k b + 1 := by
  decide +kernel

end NormalSurface

namespace TetrahedralGluing

open NormalSurface FlagSurface

variable {τ : Type} (g : TetrahedralGluing τ) {x : τ × Fin 10 → ℕ}
  (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
  (hc : IsCompatible x) [Fintype τ] (hrev : g.HasNoReversedEdge)

include hx hc hrev in
/-- **Two-sided connected cells over oriented tetrahedra have an even Euler characteristic.**
The orientation `μ` of the tetrahedron of a piece agrees across the arcs. -/
theorem HasEulerCharacteristic.even {χ : ℤ} (hχ : g.HasEulerCharacteristic x χ)
    (hcon : g.IsConnectedCoordinates x) (ho : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0)
    (hco : g.IsCoorientable x)
    {μ : τ × Fin 10 × ℕ → ZMod 2}
    (hμ : ∀ p q : τ × Fin 10 × ℕ, ∀ a b i, a ≠ b → IsPieceArc x p a b i →
      q.1 = (g.partner (p.1, a)).1 →
      IsPieceArc x q (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) i →
        μ q = μ p + if Perm.sign (g.vertexMap (p.1, a)) = 1 then 1 else 0) :
    Even χ := by
  obtain ⟨ν, hν⟩ := hco
  have hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1 := fun t k h => (ho t k h).trans_le zero_le_one
  let p (φ : CellFlag x) : τ × Fin 10 × ℕ := φ.pieceOf hc
  have hp1 : ∀ φ, (p φ).1 = φ.tetrahedron := fun φ => (φ.pieceOf_spec hc).1
  have hp : ∀ φ, IsPieceArc x (p φ) φ.face φ.corner φ.index := fun φ => (φ.pieceOf_spec hc).2
  let v (φ : CellFlag x) : ZMod 2 := frameParity φ.face φ.corner φ.far + μ (p φ) +
    (ν (p φ) + layerReversal (p φ).2.1 φ.corner)
  have hv : ∀ z : ZMod 2, decide (z + 1 = 1) = !decide (z = 1) := by decide
  have h₀ : ∀ φ, v φ.endFlip = v φ + 1 := by
    intro φ
    have hq : p φ = p φ.endFlip := (φ.endPerm_pieceOf hc).1.symm
    change frameParity φ.face φ.corner (fourthCorner φ.face φ.corner φ.far) + μ (p φ.endFlip) +
      (ν (p φ.endFlip) + layerReversal (p φ.endFlip).2.1 φ.corner) = _
    rw [← hq, (frameParity_flips _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).1]
    ring
  have h₁ : ∀ φ, v φ.sideFlip = v φ + 1 := by
    intro φ
    have hfl := frameParity_flips _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
    have hfc := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
    have hq : p φ = p φ.sideFlip := (φ.sidePerm_pieceOf hc hoct).1.symm
    have harc := hq ▸ hp φ.sideFlip
    simp only [v, ← hq]
    by_cases h : φ.index < arcSum x (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner
    · rw [show φ.sideFlip = _ from flagAt_of_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index
        φ.index_lt_edgeCount h]
      simp only [CellFlag.edge]
      rw [hfl.2.1]
      ring
    · obtain ⟨h', e⟩ := flagAt_of_not_lt φ.edge _ hfc.2.1 hfc.2.2 φ.index φ.index_lt_edgeCount h
      rw [show φ.sideFlip = _ from e] at harc ⊢
      simp only [CellFlag.edge] at harc ⊢
      have hk : (p φ).2.1.val < 7 := by
        by_contra hk
        have h1 := (hp φ).1
        rw [ho _ _ (not_lt.1 hk)] at h1
        omega
      rw [hfl.2.2, layerReversal_of_arcNumber (p φ).2.1 φ.face
        (fourthCorner φ.face φ.corner φ.far) φ.corner φ.far hk φ.corner_ne_far (hp φ).2.1
        harc.2.1 φ.face_ne_far.symm hfc.2.1.symm hfc.1.symm]
      ring
  have h₂ : ∀ φ, v (g.sheetFlip hx φ) = v φ + 1 := by
    intro φ
    obtain ⟨hq1, hq⟩ := And.intro (hp1 (g.sheetFlip hx φ)) (hp (g.sheetFlip hx φ))
    have hfm := frameParity_map (g.vertexMap (φ.tetrahedron, φ.face)) φ.face_ne_corner
      φ.face_ne_far φ.corner_ne_far
    rw [g.vertexMap_self (φ.tetrahedron, φ.face)] at hfm
    have hμ' := hμ (p φ) (p (g.sheetFlip hx φ)) φ.face φ.corner φ.index φ.face_ne_corner (hp φ)
      (by rw [hp1 φ]; exact hq1) (by rw [hp1 φ]; exact hq)
    have hν' := hν (p φ) (p (g.sheetFlip hx φ)) φ.face φ.corner φ.index φ.face_ne_corner (hp φ)
      (by rw [hp1 φ]; exact hq1) (by rw [hp1 φ]; exact hq)
    rw [hp1 φ] at hμ' hν'
    change frameParity (g.partner (φ.tetrahedron, φ.face)).2
      (g.vertexMap (φ.tetrahedron, φ.face) φ.corner) (g.vertexMap (φ.tetrahedron, φ.face) φ.far) +
      μ (p (g.sheetFlip hx φ)) +
      (ν (p (g.sheetFlip hx φ)) + layerReversal (p (g.sheetFlip hx φ)).2.1
        (g.vertexMap (φ.tetrahedron, φ.face) φ.corner)) = _
    rw [hfm, hμ', ← hν']
    split_ifs <;> simp only [v] <;> ring
  rw [HasEulerCharacteristic.eq_eulerChar g hx hc hoct hrev hχ]
  exact (g.isFlagSurface hx).even_eulerChar (hcon.isConnected hc hoct hx)
      (ε := fun φ => decide (v φ = 1))
    (fun φ => by rw [endPerm_apply, h₀, hv]) (fun φ => by rw [sidePerm_apply, h₁, hv])
    fun φ => by rw [sheetPerm_apply, h₂, hv]

end TetrahedralGluing
