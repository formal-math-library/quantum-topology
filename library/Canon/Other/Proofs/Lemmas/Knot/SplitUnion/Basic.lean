import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink

/-!
# Split unions of framed links

A framed link is a split union of two others when, up to isotopy, copies of these two make it up
from the two sides of a plane. Any two framed links have one.

## Main results

* `Canon.SpatialFramedLink.exists_isSplitUnion`
-/

noncomputable section

open scoped ContDiff
open Function Set

namespace Canon.SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- `L` is a split union of `A` and `B`: it is isotopic to the union of a link isotopic to `A` in
the half-space where the first coordinate is negative and one isotopic to `B` where it is
positive. -/
def IsSplitUnion (A B L : SpatialFramedLink) : Prop :=
  ∃ (A' B' : SpatialFramedLink) (h : A'.IsApart B'), A.IsIsotopic A' ∧ B.IsIsotopic B' ∧
    (∀ i t, A'.curve i t 0 < 0) ∧ (∀ j t, 0 < B'.curve j t 0) ∧ L.IsIsotopic (A'.join B' h)

/-- A framed link lies in some ball. -/
theorem exists_norm_curve_le (F : SpatialFramedLink) : ∃ R, ∀ i t, ‖F.curve i t‖ ≤ R := by
  obtain ⟨R, hR, -⟩ := F.isIsotopic_refl.exists_join
  exact ⟨R, hR⟩

/-- Any two framed links have a split union. -/
theorem exists_isSplitUnion (A B : SpatialFramedLink) : ∃ L, A.IsSplitUnion B L := by
  obtain ⟨R, hR⟩ := A.exists_norm_curve_le
  obtain ⟨S, hS⟩ := B.exists_norm_curve_le
  set a : E := EuclideanSpace.single 0 (-(R + 1))
  set b : E := EuclideanSpace.single 0 (S + 1)
  have hA : ∀ i t, (A.moved one_ne_zero a).curve i t 0 < 0 := fun i t => by
    have h : |A.curve i t 0| ≤ R := le_trans (by
      simpa using PiLp.norm_apply_le (p := 2) (A.curve i t) 0) (hR i t)
    simp only [moved, a, one_smul, PiLp.add_apply, PiLp.single_apply, if_true]
    linarith [(abs_le.1 h).2]
  have hB : ∀ j t, 0 < (B.moved one_ne_zero b).curve j t 0 := fun j t => by
    have h : |B.curve j t 0| ≤ S := le_trans (by
      simpa using PiLp.norm_apply_le (p := 2) (B.curve j t) 0) (hS j t)
    simp only [moved, b, one_smul, PiLp.add_apply, PiLp.single_apply, if_true]
    linarith [(abs_le.1 h).1]
  exact ⟨_, _, _, fun i j s t e => lt_asymm (hA i s) (e ▸ hB j t), A.isIsotopic_moved a,
    B.isIsotopic_moved b, hA, hB, isIsotopic_refl _⟩

/-- Split union depends on the three links only up to isotopy. -/
theorem IsSplitUnion.congr {A A₁ B B₁ L L₁ : SpatialFramedLink} (h : A.IsSplitUnion B L)
    (hA : A₁.IsIsotopic A) (hB : B₁.IsIsotopic B) (hL : L₁.IsIsotopic L) :
    A₁.IsSplitUnion B₁ L₁ :=
  let ⟨A', B', ha, h₁, h₂, h₃, h₄, h₅⟩ := h
  ⟨A', B', ha, hA.trans h₁, hB.trans h₂, h₃, h₄, hL.trans h₅⟩

end Canon.SpatialFramedLink

end
