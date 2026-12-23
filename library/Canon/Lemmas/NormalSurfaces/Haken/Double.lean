/-
The two-sided double of a connected candidate.
-/
import Canon.Lemmas.NormalSurface.Gluing.Double

/-!
# Two-sided candidates

The sides of the pieces of twice any coordinates without octagon agree across the arcs: a piece
and its neighbour are on the same side of the pieces that they double.  So of connected
coordinates or their double one is connected and coorientable, which is the two-sided candidate
of the Haken test.

## Main results

* `NormalSurfaces.Haken.isCoorientable_two_nsmul`: a double is coorientable.
* `NormalSurfaces.Haken.exists_twoSided_candidate`: the coordinates or their double.
-/

namespace NormalSurfaces.Haken

open NormalSurface TetrahedralGluing

variable {τ : Type} (g : TetrahedralGluing τ) {y : τ × Fin 10 → ℕ}

/-- **A double is coorientable**: the side of a piece is the parity of its number. -/
theorem isCoorientable_two_nsmul (ho : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0) :
    g.IsCoorientable (2 • y) := by
  refine ⟨fun p => (p.2.2 : ZMod 2), ?_⟩
  have key : ∀ (p : τ × Fin 10 × ℕ) (b : Fin 4) (i : ℕ), p.2.2 < (2 • y) (p.1, p.2.1) →
      pieceLayer (2 • y) p.1 p.2.1 p.2.2 b = i →
        (p.2.2 : ZMod 2) + layerReversal p.2.1 b = i := by
    intro p b i hp hi
    have hp' : p.2.2 < 2 * y (p.1, p.2.1) := hp
    have hk : p.2.1.val < 7 := by
      by_contra h7
      have h0 := ho p.1 p.2.1 (by omega)
      omega
    have h := pieceLayer_two_nsmul (p.2.2 : ZMod 2) b hk
      (j := p.2.2 / 2) (show p.2.2 / 2 < y (p.1, p.2.1) by omega)
    rw [ZMod.val_natCast, Nat.div_add_mod] at h
    rw [← hi, h, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul,
      zero_add,
      ZMod.natCast_val, ZMod.cast_id]
  intro p q a b i _ ⟨hp, _, hpi⟩ _ ⟨hq, _, hqi⟩
  exact (key p b i hp hpi).trans (key q _ i hq hqi).symm

/-- **The two-sided candidate**: connected coordinates without octagon or their double are
connected and coorientable. -/
theorem exists_twoSided_candidate (hy : g.IsConnectedCoordinates y)
    (ho : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0) :
    ∃ m ∈ ({1, 2} : Finset ℕ), g.IsConnectedCoordinates (m • y) ∧ g.IsCoorientable (m • y) := by
  rcases g.isConnectedCoordinates_two_nsmul_or hy ho with h | h
  · exact ⟨2, by simp, h, isCoorientable_two_nsmul g ho⟩
  · exact ⟨1, by simp, by rwa [one_smul], by rwa [one_smul]⟩

end NormalSurfaces.Haken
