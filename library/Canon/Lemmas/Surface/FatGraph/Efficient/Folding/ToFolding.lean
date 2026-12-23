/-
Gluing data give foldings of rectangles.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.LongMap

/-!
# From gluing data to foldings

The rectangles of gluing data, folded along their short sides by the chords and along their long
left sides at the cusps, satisfy the conditions under which the stretched map is glued to a map
of a closed-up surface.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.toFolding`: the folding of gluing data.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

namespace FatMap.GluingData

variable {G : FatGraph} {g : FatMap G G} (D : g.GluingData)

/-- The corner of a dart, seen from the dart before it on its boundary cycle. -/
theorem exists_next_eq (d : G.Dart) : ∃ c, G.next c = d ∧ G.σ (G.τ c) = d :=
  ⟨G.τ (G.σ.symm d), by rw [next, G.τ_τ, Equiv.apply_symm_apply],
    by rw [G.τ_τ, Equiv.apply_symm_apply]⟩

/-- The folding of gluing data. -/
def toFolding : g.Folding where
  toRectangles := D.rectangles
  cross_noPeak _ _ ht := cross_noPeak ht
  along_noPeak _ _ ht := along_noPeak ht
  not_peak d := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨c, hc, rfl⟩ := (along_isPeak_iff (D := D)).1 h₂
    have h : (D.chain (G.τ c)).length = 1 := (cross_isPeak_iff (D := D)).1 h₁
    have := D.two_le_chain c hc
    omega
  height_link d := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨c, hc, hσ⟩ := exists_next_eq d
    have hlen : 2 ≤ (D.chain (G.τ c)).length := by
      have h0 := List.length_pos_of_ne_nil (D.chain_ne_nil (G.τ c))
      have : (D.chain (G.τ c)).length ≠ 1 := fun h =>
        h₁ (hσ ▸ (cross_isPeak_iff (D := D)).2 h)
      omega
    have hcusp : c ∉ D.cusps := fun h => h₂ ((along_isPeak_iff (D := D)).2 ⟨c, h, hc⟩)
    exact hc ▸ along_height_link hcusp hlen
  corner_unique _ _ h := cross_corner_unique h
  corner_ne_zero d _ := D.cross_start_ne_zero d
  link_ne_zero d _ := D.cross_start_ne_zero d
  two_zeros _ hd := cross_two_zeros hd
  junction _ _ h₁ h₂ _ hy := cross_junction D h₁ h₂ hy
  cross_invariant d d' t ht t' ht' h := cross_rel_tailPoint (p := (d, t)) (q := (d', t')) ht ht' h
  along_invariant d d' t ht t' ht' h _ _ hp hq :=
    related_of_along_rel (p := (d, t)) (q := (d', t')) ht ht' h hp hq
  height_marked _ hd _ ht := cross_height_tailPoint hd ht
  along_zero _ _ ht h _ hp := exists_along_zero ht h hp

/-- The rectangles of the folding are those of the gluing data. -/
@[simp] theorem toFolding_toRectangles : D.toFolding.toRectangles = D.rectangles :=
  rfl

end FatMap.GluingData

end FatGraph

end Surface

end
