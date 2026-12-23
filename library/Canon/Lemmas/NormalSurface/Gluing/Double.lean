/-
The double of the cells of given coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.Coorientation
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Logic.Relation

/-!
# Doubles

Twice the coordinates of a connected surface without octagon describe the boundary of its tubular
neighbourhood: the piece `j` becomes the two pieces `2 j` and `2 j + 1`, and they go over to the
two at a neighbour as the sides do.  Hence the double is connected unless the surface is
coorientable (`TetrahedralGluing.isConnectedCoordinates_two_nsmul_or`).

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurface

variable {τ : Type}

/-- The copy `e` of the piece `p` in the double. -/
def doublePiece (p : (τ × Fin 10 × ℕ) × ZMod 2) : τ × Fin 10 × ℕ :=
  (p.1.1, p.1.2.1, 2 * p.1.2.2 + p.2.val)

/-- The numbering of the two copies at a corner. -/
theorem pieceLayer_two_nsmul {y : τ × Fin 10 → ℕ} {t : τ} {k : Fin 10} {j : ℕ} (e : ZMod 2)
    (b : Fin 4) (hk : k.val < 7) (hj : j < y (t, k)) :
    pieceLayer (2 • y) t k (2 * j + e.val) b =
      2 * pieceLayer y t k j b + (e + layerReversal k b).val := by
  have he : e = 0 ∨ e = 1 := by
    revert e
    decide
  simp only [pieceLayer, layerReversal, Pi.smul_apply, smul_eq_mul]
  rcases he with rfl | rfl <;> split_ifs <;>
    simp only [add_zero, zero_add, ZMod.val_zero, ZMod.val_one, CharTwo.add_self_eq_zero] <;>
    omega

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ) {y : τ × Fin 10 → ℕ}

/-- Two copies are neighbours when the pieces share an arc and the sides agree there. -/
def CopiesAdjacent (y : τ × Fin 10 → ℕ) (p q : (τ × Fin 10 × ℕ) × ZMod 2) : Prop :=
  ∃ a b i, a ≠ b ∧ IsPieceArc y p.1 a b i ∧ q.1.1 = (g.partner (p.1.1, a)).1 ∧
    IsPieceArc y q.1 (g.partner (p.1.1, a)).2 (g.vertexMap (p.1.1, a) b) i ∧
    p.2 + layerReversal p.1.2.1 b = q.2 + layerReversal q.1.2.1 (g.vertexMap (p.1.1, a) b)

/-- Neighbours are neighbours both ways. -/
theorem CopiesAdjacent.symm {p q : (τ × Fin 10 × ℕ) × ZMod 2} (h : g.CopiesAdjacent y p q) :
    g.CopiesAdjacent y q p := by
  obtain ⟨a, b, i, hab, hp, ht, hq, he⟩ := h
  have hf : (q.1.1, (g.partner (p.1.1, a)).2) = g.partner (p.1.1, a) := by rw [ht]
  have hb : g.vertexMap (g.partner (p.1.1, a)) (g.vertexMap (p.1.1, a) b) = b := by
    rw [g.vertexMap_partner, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  refine ⟨(g.partner (p.1.1, a)).2, g.vertexMap (p.1.1, a) b, i, ?_, hq, ?_, ?_, ?_⟩
  · exact g.vertexMap_self (p.1.1, a) ▸ (g.vertexMap (p.1.1, a)).injective.ne hab
  · rw [hf, g.partner_partner]
  · rwa [hf, g.partner_partner, hb]
  · rw [hf, hb]
    exact he.symm

/-- Neighbouring copies are neighbours in the double. -/
theorem CopiesAdjacent.piecesAdjacent (ho : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0)
    {p q : (τ × Fin 10 × ℕ) × ZMod 2} (h : g.CopiesAdjacent y p q) :
    g.PiecesAdjacent (2 • y) (doublePiece p) (doublePiece q) := by
  obtain ⟨a, b, i, hab, ⟨hp, hpk, hpi⟩, ht, ⟨hq, hqk, hqi⟩, he⟩ := h
  have hk : ∀ r : τ × Fin 10 × ℕ, r.2.2 < y (r.1, r.2.1) → r.2.1.val < 7 := fun r hr => by
    by_contra h7
    have h0 := ho r.1 r.2.1 (by omega)
    omega
  have hlt : ∀ r : (τ × Fin 10 × ℕ) × ZMod 2, r.1.2.2 < y (r.1.1, r.1.2.1) →
      (doublePiece r).2.2 < (2 • y) ((doublePiece r).1, (doublePiece r).2.1) := fun r hr => by
    have := r.2.val_lt
    simp only [doublePiece, Pi.smul_apply, smul_eq_mul]
    omega
  refine ⟨a, b, 2 * i + (p.2 + layerReversal p.1.2.1 b).val, hab, ⟨hlt p hp, hpk, ?_⟩, ht,
    ⟨hlt q hq, hqk, ?_⟩⟩
  · exact (pieceLayer_two_nsmul p.2 b (hk _ hp) hp).trans (by rw [hpi])
  · exact (pieceLayer_two_nsmul q.2 _ (hk _ hq) hq).trans (by
      dsimp only [doublePiece]
      rw [← he, hqi])

/-- A path of pieces lifts from either copy of its start. -/
theorem exists_reflTransGen_copiesAdjacent {p q : τ × Fin 10 × ℕ}
    (h : Relation.ReflTransGen (g.PiecesAdjacent y) p q) (e : ZMod 2) :
    ∃ d, Relation.ReflTransGen (g.CopiesAdjacent y) (p, e) (q, d) := by
  induction h with
  | refl => exact ⟨e, Relation.ReflTransGen.refl⟩
  | @tail r s _ hrs ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨a, b, i, hab, hr, ht, hs⟩ := hrs
    refine ⟨d + layerReversal r.2.1 b + layerReversal s.2.1 (g.vertexMap (r.1, a) b),
      hd.tail ⟨a, b, i, hab, hr, ht, hs, ?_⟩⟩
    rw [add_assoc _ (layerReversal s.2.1 _), CharTwo.add_self_eq_zero, add_zero]

/-- Exchanging the copies keeps paths. -/
theorem reflTransGen_copiesAdjacent_add {p q : (τ × Fin 10 × ℕ) × ZMod 2} (c : ZMod 2)
    (h : Relation.ReflTransGen (g.CopiesAdjacent y) p q) :
    Relation.ReflTransGen (g.CopiesAdjacent y) (p.1, p.2 + c) (q.1, q.2 + c) :=
  h.lift (fun r => (r.1, r.2 + c)) fun r s ⟨a, b, i, hab, hr, ht, hs, he⟩ =>
    ⟨a, b, i, hab, hr, ht, hs, by rw [add_right_comm, he, add_right_comm]⟩

/-- **The double of a connected surface without octagon is connected, or the surface is
coorientable.** -/
theorem isConnectedCoordinates_two_nsmul_or (hy : g.IsConnectedCoordinates y)
    (ho : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0) :
    g.IsConnectedCoordinates (2 • y) ∨ g.IsCoorientable y := by
  obtain ⟨⟨⟨t₀, k₀⟩, h₀⟩, hcon⟩ := hy
  let p₀ : τ × Fin 10 × ℕ := (t₀, k₀, 0)
  let reach := Relation.ReflTransGen (g.CopiesAdjacent y) (p₀, 0)
  have hsymm : ∀ {u v}, Relation.ReflTransGen (g.CopiesAdjacent y) u v →
      Relation.ReflTransGen (g.CopiesAdjacent y) v u := fun {u v} huv => by
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.head hbc.symm
  have hex : ∀ q : τ × Fin 10 × ℕ, q.2.2 < y (q.1, q.2.1) → ∃ d, reach (q, d) := fun q hq =>
    g.exists_reflTransGen_copiesAdjacent (hcon p₀ q h₀ hq) 0
  by_cases hboth : reach (p₀, 1)
  · left
    have hall : ∀ q : τ × Fin 10 × ℕ, q.2.2 < y (q.1, q.2.1) → ∀ d, reach (q, d) := fun q hq d => by
      obtain ⟨d₀, hd₀⟩ := hex q hq
      rcases (by decide : ∀ a b : ZMod 2, a = b ∨ a = b + 1) d d₀ with rfl | rfl
      · exact hd₀
      · have h1 := g.reflTransGen_copiesAdjacent_add 1 hd₀
        rw [zero_add] at h1
        exact hboth.trans h1
    refine ⟨⟨(t₀, k₀), by simpa using h₀⟩, fun p q hp hq => ?_⟩
    have hsplit : ∀ r : τ × Fin 10 × ℕ, r.2.2 < (2 • y) (r.1, r.2.1) →
        ∃ s e, s.2.2 < y (s.1, s.2.1) ∧ doublePiece (s, e) = r := fun r hr => by
      refine ⟨(r.1, r.2.1, r.2.2 / 2), (r.2.2 : ZMod 2), ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul] at hr
        show r.2.2 / 2 < y (r.1, r.2.1)
        omega
      · simp only [doublePiece, ZMod.val_natCast, Nat.div_add_mod]
    obtain ⟨u, e, hu, rfl⟩ := hsplit p hp
    obtain ⟨v, d, hv, rfl⟩ := hsplit q hq
    exact ((hsymm (hall u hu e)).trans (hall v hv d)).lift doublePiece
      fun _ _ h => h.piecesAdjacent g ho
  · right
    have huniq : ∀ q d d', reach (q, d) → reach (q, d') → d = d' := fun q d d' hd hd' => by
      rcases (by decide : ∀ a b : ZMod 2, a = b ∨ a = b + 1) d d' with h | rfl
      · exact h
      · refine absurd ?_ hboth
        have h1 := g.reflTransGen_copiesAdjacent_add 1 hd'
        rw [zero_add] at h1
        exact hd.trans (hsymm h1)
    classical
    refine ⟨fun q => if h : ∃ d, reach (q, d) then h.choose else 0,
      fun p q a b i hab hp ht hq => ?_⟩
    obtain hP := hex p hp.1
    obtain hQ := hex q hq.1
    simp only [dif_pos hP, dif_pos hQ]
    have hstep : reach (q, hP.choose + layerReversal p.2.1 b +
        layerReversal q.2.1 (g.vertexMap (p.1, a) b)) := hP.choose_spec.tail
      ⟨a, b, i, hab, hp, ht, hq, by
        rw [add_assoc _ (layerReversal q.2.1 _), CharTwo.add_self_eq_zero, add_zero]⟩
    rw [huniq q _ _ hQ.choose_spec hstep, add_assoc _ (layerReversal q.2.1 _),
      CharTwo.add_self_eq_zero, add_zero]

end TetrahedralGluing
