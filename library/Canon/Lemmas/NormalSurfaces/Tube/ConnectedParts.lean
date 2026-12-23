/-
A class of adjacent pieces as connected coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum
import Mathlib.Data.Nat.Nth

/-!
# The part of one component

The pieces reached from one piece through shared arcs are numbered again by their rank among
them.  Shared arcs stay shared, so their numbers are connected coordinates.

## Main results

* `NormalSurfaces.isConnectedCoordinates_piecePart`: the numbers of one class.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}

/-- **The numbers of the pieces of one class are connected coordinates.** -/
theorem isConnectedCoordinates_piecePart (hc : IsCompatible x)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    {p₀ : τ × Fin 10 × ℕ} (hp₀ : p₀.2.2 < x (p₀.1, p₀.2.1)) :
    g.IsConnectedCoordinates
      (piecePart x {r | Relation.ReflTransGen (g.PiecesAdjacent x) p₀ r}) := by
  classical
  set R : Set (τ × Fin 10 × ℕ) := {r | Relation.ReflTransGen (g.PiecesAdjacent x) p₀ r}
  have hR : IsPieceSet g x R := fun a b e =>
    ⟨fun h => h.tail e, fun h => h.tail (piecesAdjacent_symm g e)⟩
  have harc : ∀ r a b i, r ∈ R → IsPieceArc x r a b i →
      IsPieceArc (piecePart x R) (partPiece R r) a b (Nat.count (IsArcInSet x R (r.1, a) b) i) :=
    fun r a b i hr h => ⟨partPiece_lt hr h.1, h.2.1, pieceLayer_partPiece hc hr h⟩
  have hpath : ∀ r ∈ R, Relation.ReflTransGen (g.PiecesAdjacent (piecePart x R))
      (partPiece R p₀) (partPiece R r) := fun r hr => by
    induction hr with
    | refl => exact .refl
    | tail h1 hadj ih =>
      rename_i r s
      obtain ⟨a, b, i, hab, hra, hs, hsa⟩ := id hadj
      refine ih.tail ⟨a, b, _, hab, harc r a b i h1 hra, hs, ?_⟩
      have hcount : Nat.count (IsArcInSet x R (r.1, a) b) i =
          Nat.count (IsArcInSet x R (g.partner (r.1, a)) (g.vertexMap (r.1, a) b)) i := by
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        exact congrArg Finset.card (Finset.filter_congr fun e he => hR.isArcInSet_iff_partner hc
          hx hab ((Finset.mem_range.1 he).trans hra.lt_arcSum))
      rw [hcount, show g.partner (r.1, a) = (s.1, (g.partner (r.1, a)).2) from
        Prod.ext hs.symm rfl]
      exact harc s _ _ i (h1.tail hadj) hsa
  have hsurj : ∀ r : τ × Fin 10 × ℕ, r.2.2 < piecePart x R (r.1, r.2.1) →
      ∃ s ∈ R, partPiece R s = r := by
    rintro ⟨t, k, j⟩ hj
    change j < Nat.count (fun e => (t, k, e) ∈ R) (x (t, k)) at hj
    have hfin : ∀ h : {e | (t, k, e) ∈ R}.Finite, j < h.toFinset.card := fun h =>
      lt_of_lt_of_le hj (Nat.count_le_card h _)
    exact ⟨(t, k, Nat.nth (fun e => (t, k, e) ∈ R) j), Nat.nth_mem _ hfin,
      by simp only [partPiece, Nat.count_nth hfin]⟩
  have hsymm : ∀ {u v}, Relation.ReflTransGen (g.PiecesAdjacent (piecePart x R)) u v →
      Relation.ReflTransGen (g.PiecesAdjacent (piecePart x R)) v u := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h2 ih => exact ih.head (piecesAdjacent_symm g h2)
  refine ⟨⟨(p₀.1, p₀.2.1),
    (Nat.zero_le _).trans_lt (partPiece_lt (Relation.ReflTransGen.refl : p₀ ∈ R) hp₀)⟩,
    fun p q hp hq => ?_⟩
  obtain ⟨p', hp', rfl⟩ := hsurj p hp
  obtain ⟨q', hq', rfl⟩ := hsurj q hq
  exact (hsymm (hpath p' hp')).trans (hpath q' hq')

end NormalSurfaces
