/-
The cross model of a crossing at the height zero is the plane model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossRibbons
import Canon.Lemmas.Skein.ChebyshevFrobenius.Staircase

/-!
# The cross model at the height zero

A cross model `j` of a crossing of two bands (`Skein.KCF.IsCrossModel`) is an embedding of the
thickened once-punctured torus.  This file reads it at the height zero, over the points of the
plane at distance at most `r` from the lines `x ∈ ℤ + 1/2` or `y ∈ ℤ + 1/2`: there it is the plane
model of the crossing (`Skein.KCF.planeModel`), the map which is the ball in the window of the
crossing and the two bands themselves along the two lines.

## Main results

* `Skein.KCF.proj_eq_proj_offHalf`: a point of the plane and the point of the unit square with
  the same signed distances from the half-integers have the same image in the punctured torus.
* `Skein.KCF.IsCrossModel.apply_proj_zero`: the cross model at the height zero is the plane
  model, over the thin cross.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

open Skein.Punctured

/-- A point of the plane and the point of the unit square with the same signed distances from
the half-integers have the same image in the punctured torus. -/
theorem proj_eq_proj_offHalf (q : ℝ × ℝ) :
    proj q = proj (1 / 2 + offHalf q.1, 1 / 2 + offHalf q.2) :=
  proj_eq_proj_of_sub_mem_lattice (mem_lattice_of_eq_intCast (m := round (q.1 - 1 / 2))
    (n := round (q.2 - 1 / 2)) (by simp only [offHalf]; ring)
    (by simp only [offHalf]; ring))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {S₁ S₂ : ℝ → ℝ} {e₁ e₂ r : ℝ}
  {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M} {j : Surface.puncturedTorus × ℝ → M}

omit [IsManifold I ∞ M] in
/-- A band read after a reparametrisation which shifts by `1` or `-1` when the variable grows by
`1` takes the same value at a number and at the point of the unit interval with the same signed
distance from the half-integers. -/
theorem band_shift_offHalf (hb : IsBandFamily I b) (i : Fin n) {S : ℝ → ℝ}
    (hS : ∃ m : ℤ, |m| = 1 ∧ ∀ x, S (x + 1) = S x + m) (x t : ℝ) :
    b i (S (1 / 2 + offHalf x), t) = b i (S x, t) := by
  obtain ⟨m, -, hm⟩ := hS
  have hp : Function.Periodic (fun s => b i (s, t)) 1 := fun s => hb.2.1 i s t
  have h1 := apply_add_intCast_of_shift hm (1 / 2 + offHalf x) (round (x - 1 / 2))
  rw [← eq_offHalf_add] at h1
  have h2 := (hp.int_mul (round (x - 1 / 2) * m)) (S (1 / 2 + offHalf x))
  simp only [mul_one] at h2
  rw [h1, ← h2]
  push_cast
  rfl

/-- **The cross model at the height zero is the plane model.**  Over a point of the plane at
distance at most `r` from one of the lines `x ∈ ℤ + 1/2`, `y ∈ ℤ + 1/2`, a cross model of radius
`r < 5/16` of the crossing of the bands `b i₁`, `b i₂` takes at the height zero the value of the
plane model of the crossing. -/
theorem IsCrossModel.apply_proj_zero (hj : IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j)
    (hb : IsBandFamily I b) (hr : r < 5 / 16) {q : ℝ × ℝ}
    (hq : |offHalf q.1| ≤ r ∨ |offHalf q.2| ≤ r) :
    j (proj q, 0) = planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q := by
  have hX := abs_offHalf_le q.1
  have hY := abs_offHalf_le q.2
  rw [proj_eq_proj_offHalf q]
  unfold planeModel
  split_ifs with hw h1
  · -- the window
    rw [hj.window _ _ _ (by
      simp only [add_sub_cancel_left]
      rcases hq with h | h
      · exact Or.inr ⟨h, hw.2⟩
      · exact Or.inl ⟨hw.1, h⟩)]
    simp only [slabPoint, add_sub_cancel_left, slabHeight_zero]
  · -- the first arm
    have hy : |offHalf q.2| ≤ r := by
      rcases hq with h | h
      · exact absurd ⟨by linarith, by linarith⟩ hw
      · exact h
    have hx : 5 / 16 < |offHalf q.1| := by
      by_contra hx
      exact hw ⟨not_lt.1 hx, by linarith⟩
    rw [hj.arm₁ _ _ _ (by simp only [add_sub_cancel_left]; linarith)
      (by simpa only [add_sub_cancel_left] using hX)
      (by simpa only [add_sub_cancel_left] using hy), level_zero,
      hj.tube₁.flat _ _ (by simpa only [add_sub_cancel_left] using hy)]
    simp only [add_sub_cancel_left]
    exact band_shift_offHalf hb i₁ hj.tube₁.shift q.1 _
  · -- the second arm
    have hx : |offHalf q.1| ≤ r := by
      rcases hq with h | h
      · exact h
      · linarith [not_lt.1 h1]
    have hy : 5 / 16 < |offHalf q.2| := by
      by_contra hy
      exact hw ⟨by linarith, not_lt.1 hy⟩
    rw [hj.arm₂ _ _ _ (by simpa only [add_sub_cancel_left] using hx)
      (by simp only [add_sub_cancel_left]; linarith)
      (by simpa only [add_sub_cancel_left] using hY), level_zero,
      hj.tube₂.flat _ _ (by
        rw [show (1 : ℝ) / 2 - (1 / 2 + offHalf q.1) = -offHalf q.1 by ring, abs_neg]
        exact hx)]
    rw [show -(32 * e₂) * (1 / 2 - (1 / 2 + offHalf q.1)) = 32 * e₂ * offHalf q.1 by ring]
    exact band_shift_offHalf hb i₂ hj.tube₂.shift q.2 _

end Skein.KCF
