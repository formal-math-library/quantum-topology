/-
The Ptolemy move along the inverse flip.
-/
import Canon.Teichmuller.IdealArc
import Canon.Lemmas.Surface.FlipSide
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.IdealRealization.ExchangeUnique
import Canon.Lemmas.Topology.Isotopy

/-!
# Ptolemy moves are symmetric

The flip at the new arc of a Ptolemy move gives back the old triangulation up to isotopy, and the
Ptolemy value of the old arc is the old number: the move is a symmetric relation.

## Main results

* `Teichmuller.IsotopyClass.IsPtolemyMove.symm`.
-/

noncomputable section

namespace Teichmuller

namespace IsotopyClass

open Surface

universe u

variable {S : Type u} [TopologicalSpace S]

/-- The number on a member of the set of classes is positive. -/
theorem weightValue_pos {a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}} {c : IsotopyClass S}
    (hc : c ∈ a.1) : 0 < weightValue a c := by
  rw [weightValue, dif_pos hc]
  exact (a.2 ⟨c, hc⟩).2

/-- Isotopic triangulations have the same classes of edges. -/
theorem mk_edgeSet_eq_of_isIsotopic {F F' E : Type} {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E} (h : T.IsIsotopic T' (Equiv.refl E)) (e : E) :
    mk (T.edgeSet e) = mk (T'.edgeSet e) := by
  obtain ⟨φ, hφ, he⟩ := h
  exact Quot.sound ⟨φ, hφ.symm, he e⟩

/-- **The inverse flip restores the numbers**: Ptolemy moves are symmetric. -/
theorem IsPtolemyMove.symm {a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}}
    (h : IsPtolemyMove a b) : IsPtolemyMove b a := by
  classical
  obtain ⟨F, E, T, T', f₁, f₂, k₁, k₂, x, y, hne, hex, ha, hb, hx, hy, hother, hnew⟩ := h
  have hd : T.side f₁ k₁ = T.side f₂ k₂ := hex.2.1
  have hs : T'.side = flipSide T.side f₁ k₁ f₂ k₂ := hex.2.2.1
  have e₁ : T'.side f₁ k₁ = T.side f₁ k₁ := by rw [hs, flipSide_fst T.side f₁ k₁ f₂ k₂ hne]
  have e₁' : T'.side f₁ (k₁ + 1) = T.side f₁ (k₁ + 2) := by
    rw [hs, flipSide_fst_add_one T.side f₁ k₁ f₂ k₂ hne]
  have e₁'' : T'.side f₁ (k₁ + 2) = T.side f₂ (k₂ + 1) := by
    rw [hs, flipSide_fst_add_two T.side f₁ k₁ f₂ k₂ hne]
  have e₂' : T'.side f₂ (k₂ + 1) = T.side f₂ (k₂ + 2) := by
    rw [hs, flipSide_snd_add_one T.side f₁ k₁ f₂ k₂ hne]
  have e₂'' : T'.side f₂ (k₂ + 2) = T.side f₁ (k₁ + 1) := by
    rw [hs, flipSide_snd_add_two T.side f₁ k₁ f₂ k₂ hne]
  have hd' : T'.side f₁ k₁ = T'.side f₂ k₂ := by
    rw [e₁, hd, hs, flipSide_snd T.side f₁ k₁ f₂ k₂ hne]
  set T'' := T'.diagonalExchange hne hd'
  have hex' : T'.IsDiagonalExchange T'' f₁ k₁ f₂ k₂ :=
    T'.isDiagonalExchange_diagonalExchange hne hd'
  have hmk : ∀ e, mk (T''.edgeSet e) = mk (T.edgeSet e) := fun e =>
    (mk_edgeSet_eq_of_isIsotopic (hex.isIsotopic_twice hex') e).symm
  have hxpos : ∀ e, 0 < x e := fun e => hx e ▸ weightValue_pos (ha.ge ⟨e, rfl⟩)
  -- the four other sides of the square are not the diagonal
  have hside : ∀ f k, (f, k) ≠ (f₁, k₁) → (f, k) ≠ (f₂, k₂) →
      y (T.side f k) = x (T.side f k) := fun f k h₁ h₂ => hother _ fun he => by
    rcases T.side_le_two (f₁, k₁) (f₂, k₂) (f, k) hd (hd.symm.trans he.symm) with h | h | h
    · exact hne (congrArg Prod.fst h)
    · exact h₂ h.symm
    · exact h₁ h.symm
  have h₁' := hside f₁ (k₁ + 1) (fun h => fin_three_add_one_ne k₁ (congrArg Prod.snd h))
    fun h => hne (congrArg Prod.fst h)
  have h₁'' := hside f₁ (k₁ + 2) (fun h => fin_three_add_two_ne k₁ (congrArg Prod.snd h))
    fun h => hne (congrArg Prod.fst h)
  have h₂' := hside f₂ (k₂ + 1) (fun h => hne (congrArg Prod.fst h).symm)
    fun h => fin_three_add_one_ne k₂ (congrArg Prod.snd h)
  have h₂'' := hside f₂ (k₂ + 2) (fun h => hne (congrArg Prod.fst h).symm)
    fun h => fin_three_add_two_ne k₂ (congrArg Prod.snd h)
  refine ⟨F, E, T', T'', f₁, f₂, k₁, k₂, y, x, hne, by convert hex', hb,
    by simp only [hmk]; exact ha, hy, fun e => by rw [hmk, hx e],
    fun e he => (hother e (e₁ ▸ he)).symm, ?_⟩
  rw [e₁, e₁', e₁'', e₂', e₂'', h₁', h₁'', h₂', h₂'', hnew]
  have hN : 0 < x (T.side f₁ (k₁ + 1)) * x (T.side f₂ (k₂ + 1)) +
      x (T.side f₁ (k₁ + 2)) * x (T.side f₂ (k₂ + 2)) :=
    add_pos (mul_pos (hxpos _) (hxpos _)) (mul_pos (hxpos _) (hxpos _))
  rw [div_div_eq_mul_div, eq_div_iff hN.ne']
  ring

end IsotopyClass

end Teichmuller

end
