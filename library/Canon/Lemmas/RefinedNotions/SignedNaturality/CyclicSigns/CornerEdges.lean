/-
Changes of frame along the edges of a triangle that end in a turn of the last corner.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.EdgeChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.TurnedCorner

/-!
# Edges that end in a turned corner

Let changes of frame along the two edges at the last corner of a triangle start at one and be
constant near the corner.  They are a turn of the corner followed by changes that are one near all
corners, and these are joined to one.

## Main definitions

* `RefinedNotions.SignedNaturality.IsCornerEdge`: changes along an edge that ends in a turned corner.

## Main results

* `RefinedNotions.SignedNaturality.exists_isChangePath_corner`: the changes over the triangle.
-/

open Set HeegaardFloer SingularInstanton FarFloer.Signs FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {c c' : Fin d → ℝ} {A B E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {m q q' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {δ δ' R R' T : ℝ}

/-- A path of real changes along a line, one at its start and before the time `δ`, and the path `q`
after the time `R`. -/
structure IsCornerEdge (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (q : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (δ R : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ B
  isRealMap : ∀ p, IsRealMap (B p)
  start : ∀ t, B (0, t) = 1
  early : ∀ h, ∀ t ≤ δ, B (h, t) = 1
  late : ∀ h t, R ≤ t → B (h, t) = q h

namespace IsCornerEdge

variable (hB : IsCornerEdge B q δ R)
include hB

/-- The path at the corner is smooth, real, and starts at one. -/
theorem path : ContDiff ℝ ∞ q ∧ (∀ t, IsRealMap (q t)) ∧ q 0 = 1 := by
  have e : q = fun h => B (h, R) := funext fun h => (hB.late h R le_rfl).symm
  exact ⟨e ▸ hB.contDiff.comp (contDiff_id.prodMk contDiff_const), fun t => e ▸ hB.isRealMap _,
    e ▸ hB.start R⟩

/-- What is left of the change after a turn of the corner at the time `2 T`. -/
theorem isEdgeField (T : ℝ) : IsEdgeField (fun p =>
      Ring.inverse (B (Real.smoothTransition (p.2 - 2 * T), p.2)) *
        B (p.1 + (1 - p.1) * Real.smoothTransition (p.2 - 2 * T), p.2))
      (max (|δ|) (2 * |T| + 1)) := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (p.2 - 2 * T) :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => B (Real.smoothTransition (p.2 - 2 * T), p.2) :=
    hB.contDiff.comp (hθ.prodMk contDiff_snd)
  have hone : ∀ t, Ring.inverse (B (Real.smoothTransition (t - 2 * T), t)) *
      B (Real.smoothTransition (t - 2 * T), t) = 1 := fun t =>
    Ring.inverse_mul_cancel _ (hB.isRealMap _).isUnit
  refine ⟨?_, fun p => (hB.isRealMap _).inverse.mul (hB.isRealMap _), fun t => ?_, fun u t ht => ?_⟩
  · refine ContDiff.mul ?_ (hB.contDiff.comp ((contDiff_fst.add ((contDiff_const.sub
      contDiff_fst).mul hθ)).prodMk contDiff_snd))
    rw [← contDiffOn_univ] at h1 ⊢
    exact contDiffOn_inverse h1 fun p _ => (hB.isRealMap _).isUnit
  · simp only [zero_add, sub_zero, one_mul, hone]
  · rcases le_total t 0 with h | h
    · rw [abs_of_nonpos h] at ht
      have : t ≤ δ := by linarith [neg_abs_le δ, (le_max_left (|δ|) (2 * |T| + 1)).trans ht]
      simp only [hB.early _ t this, Ring.inverse_one, one_mul]
    · rw [abs_of_nonneg h] at ht
      have h2 := (le_max_right (|δ|) (2 * |T| + 1)).trans ht
      have e : Real.smoothTransition (t - 2 * T) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [le_abs_self T])
      have := hone t
      simp only [e] at this ⊢
      rw [mul_one, add_sub_cancel, this]

/-- The turn of the corner followed by what is left is the whole change. -/
theorem mul_eq (hT : R ≤ 2 * T) (t : ℝ) : q (Real.smoothTransition (t - 2 * T)) *
    (Ring.inverse (B (Real.smoothTransition (t - 2 * T), t)) *
      B (1 + (1 - 1) * Real.smoothTransition (t - 2 * T), t)) = B (1, t) := by
  have e : q (Real.smoothTransition (t - 2 * T)) = B (Real.smoothTransition (t - 2 * T), t) := by
    rcases le_total (2 * T) t with h | h
    · exact (hB.late _ t (hT.trans h)).symm
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), hB.start, hB.path.2.2]
  rw [e, ← mul_assoc, Ring.mul_inverse_cancel _ (hB.isRealMap _).isUnit, one_mul, sub_self,
    zero_mul, add_zero]

end IsCornerEdge

/-- **The change over a triangle.**  After a turn of the last corner with given edges what is left
of the changes along the edges is filled by a path of changes that are one near the corners. -/
theorem exists_isChangePath_corner (hA : IsCornerEdge A q δ R) (hB : IsCornerEdge B q' δ' R')
    (hδ : 0 < δ') (hE : ∀ t, E (1, t) = q (Real.smoothTransition t) ∧
      E (0, t) = q' (Real.smoothTransition t)) (hT : R ≤ 2 * T) (hT' : R' ≤ 2 * T) :
    ∃ Λ V ρ, IsChangePath Λ V ∧ 0 < ρ ∧ (∀ u, ∀ p ∈ strip, ‖p‖ < ρ → Λ (u, p) = 1) ∧
      ∀ t, lateField E T (1, t) * Λ (1, (1, t)) = A (1, t) ∧
        lateField E T (0, t) * Λ (1, (0, t)) = B (1, t) := by
  obtain ⟨Λ, hΛ, h1, h0⟩ := exists_isChangePath ((hA.isEdgeField T).mono (le_max_left _ _))
    ((hB.isEdgeField T).mono (le_max_right _ _))
  refine ⟨Λ, _, min (1 / 2) δ', hΛ, lt_min (by norm_num) hδ, fun u p hp hn => ?_, fun t => ⟨?_, ?_⟩⟩
  · have e1 := (le_abs_self p.1).trans (norm_fst_le p)
    have e2 := (le_abs_self p.2).trans (norm_snd_le p)
    rw [show p = (p.1, p.2) from rfl, h0 u p.1 (by linarith [min_le_left (1 / 2) δ']) p.2]
    simp only [hB.early _ p.2 (by linarith [min_le_right (1 / 2) δ']), Ring.inverse_one, mul_one]
  · rw [h1, lateField, (hE _).1]
    exact hA.mul_eq hT t
  · rw [h0 1 0 (by norm_num), lateField, (hE _).2]
    exact hB.mul_eq hT' t

end RefinedNotions.SignedNaturality

end
