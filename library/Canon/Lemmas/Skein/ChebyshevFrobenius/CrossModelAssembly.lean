/-
The map of the thickened punctured torus carried by the model map of a crossing is a cross model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.AdaptedTubeBasic
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossDescent
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossMapLocal

/-!
# The model map of a crossing gives a cross model

Let a ball `φ` and two tubes `π₁`, `π₂` of radius `6 r`, adapted to the ball along the two strands
of the standard crossing, be as in `Skein.KCF.IsCrossData`.  The model map
`Skein.KCF.crossMap φ π₁ π₂ r` over the cross of the plane, composed with the squeeze of the plane
onto the cross, induces the map `Skein.KCF.crossEmbedding φ π₁ π₂ r` of the thickened punctured
torus.  This file proves that the composite descends to the thickened punctured torus, reads the
values of the induced map off the model map, and concludes that the induced map is a model of the
crossing in the sense of `Skein.KCF.IsCrossModel`.

## Main results

* `Skein.KCF.IsCrossData.isSpaceDescentData`: the model map after the squeeze descends to the
  thickened punctured torus.
* `Skein.KCF.IsCrossData.crossEmbedding_proj`: near the two lines of the cross the induced map is
  the model map.
* `Skein.KCF.IsCrossData.isCrossModel`: the cross model.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

open Skein.Punctured

/-! ### The nearest integer -/

/-- A real number of absolute value less than `1/2` is its own difference from the nearest
integer. -/
private theorem sub_round_eq_self {a : ℝ} (ha : |a| < 1 / 2) : a - round a = a := by
  have h := abs_lt.1 ha
  rw [round_eq_zero_iff.2 ⟨h.1.le, h.2⟩, Int.cast_zero, sub_zero]

/-- The difference of a real number of absolute value at most `1/2` from the nearest integer has
the same absolute value. -/
private theorem abs_sub_round_eq_abs {a : ℝ} (ha : |a| ≤ 1 / 2) : |a - round a| = |a| := by
  rcases ha.lt_or_eq with h | h
  · rw [sub_round_eq_self h]
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h with h' | h'
    · have h1 : round a = 1 := by
        rw [round_eq_iff, h']
        norm_num
      rw [h1, h']
      norm_num
    · have h1 : round a = 0 := by
        rw [round_eq_iff, h']
        norm_num
      rw [h1, h']
      norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {c₁ c₂ : ℝ × ℝ → M} {S₁ S₂ : ℝ → ℝ} {e₁ e₂ r : ℝ}
  {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M}

/-! ### The descent -/

/-- The model map composed with the squeeze onto the cross of half-width `6 r` descends to an
orientation-preserving embedding of the thickened punctured torus. -/
theorem IsCrossData.isSpaceDescentData (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂) :
    IsSpaceDescentData o fun p : EuclideanSpace ℝ (Fin 3) =>
      crossMap φ π₁ π₂ r
        !₂[(squeeze (6 * r) (p 0, p 1)).1, (squeeze (6 * r) (p 0, p 1)).2, p 2] := by
  have hr := h.radius_pos
  have hr' := h.radius_le
  exact isSpaceDescentData_comp_squeeze o (by linarith) (by linarith)
    (fun p hp => (h.contMDiffAt_preservesAt_crossMap p hp).1)
    (fun p hp => (h.contMDiffAt_preservesAt_crossMap p hp).2)
    (fun p p' _ hmem ht => (h.crossMap_eq_iff p p').2 ⟨hmem, ht⟩)
    fun p p' _ _ heq => (h.crossMap_eq_iff p p').1 heq

/-! ### The values of the induced map -/

/-- Over a point of the plane at distance at most `r` from one of the lines `x = 1/2`,
`y = 1/2`, the map of the thickened punctured torus is the model map: the squeeze fixes the
point. -/
theorem IsCrossData.crossEmbedding_proj (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂)
    {x y : ℝ} (hxy : |x - 1 / 2| ≤ r ∨ |y - 1 / 2| ≤ r) (t : ℝ) :
    crossEmbedding φ π₁ π₂ r (proj (x, y), t) = crossMap φ π₁ π₂ r !₂[x, y, t] := by
  have hr := h.radius_pos
  have hr' := h.radius_le
  have hmem : ((x, y) : ℝ × ℝ) ∈ cross (6 * r / 5) := by
    rw [mem_cross_iff_exists]
    rcases hxy with hx | hy
    · exact Or.inl ⟨0, by rw [Int.cast_zero, zero_add]; exact hx.trans_lt (by linarith)⟩
    · exact Or.inr ⟨0, by rw [Int.cast_zero, zero_add]; exact hy.trans_lt (by linarith)⟩
  have hlat : ((x, y) : ℝ × ℝ) ∉ lattice :=
    not_mem_lattice_of_mem_cross (by linarith) hmem
  have hsq : squeeze (6 * r) (x, y) = (x, y) :=
    squeeze_eq_self (by linarith) (by linarith) hmem
  rw [crossEmbedding, h.isSpaceDescentData.spaceDescent_proj hlat t]
  change crossMap φ π₁ π₂ r !₂[(squeeze (6 * r) (x, y)).1, (squeeze (6 * r) (x, y)).2, t] = _
  rw [hsq]

omit [TopologicalSpace M] in
/-- Over the window of the crossing the model map is the ball after the model of the thickened
crossing. -/
private theorem crossMap_window {x y : ℝ} (hx : |x - 1 / 2| ≤ 5 / 16) (hy : |y - 1 / 2| ≤ 5 / 16)
    (t : ℝ) : crossMap φ π₁ π₂ r !₂[x, y, t] = φ (slabPoint r x y t) := by
  have hx' : x - 1 / 2 - round (x - 1 / 2) = x - 1 / 2 :=
    sub_round_eq_self (hx.trans_lt (by norm_num))
  have hy' : y - 1 / 2 - round (y - 1 / 2) = y - 1 / 2 :=
    sub_round_eq_self (hy.trans_lt (by norm_num))
  have hx1 : |x - 1 / 2 - round (x - 1 / 2)| ≤ 5 / 16 := by rwa [hx']
  have hy1 : |y - 1 / 2 - round (y - 1 / 2)| ≤ 5 / 16 := by rwa [hy']
  have key : crossMap φ π₁ π₂ r !₂[x, y, t] =
      φ (slabPoint r (1 / 2 + (x - 1 / 2 - round (x - 1 / 2)))
        (1 / 2 + (y - 1 / 2 - round (y - 1 / 2))) t) :=
    crossMap_eq_ball (q := !₂[x, y, t]) hx1 hy1
  rw [key, hx', hy', add_sub_cancel, add_sub_cancel]

/-! ### The cross model -/

/-- **The cross model of two bands.**  Let the ball `φ` and the tubes `π₁`, `π₂` around two bands
`b i₁`, `b i₂` of a family be as in `Skein.KCF.IsCrossData`, the tubes missing the other bands
and no other band entering the ball.  Then the map of the thickened punctured torus induced by
the model map is a model of the crossing of the two bands. -/
theorem IsCrossData.isCrossModel (h : IsCrossData o φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ r π₁ π₂)
    (h₁ : ∀ k, k ≠ i₁ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 → b k p ∉ range π₁)
    (h₂ : ∀ k, k ≠ i₂ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 → b k p ∉ range π₂)
    (hball : ∀ k, k ≠ i₁ → k ≠ i₂ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 → b k p ∉ φ '' standardBall) :
    IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ (crossEmbedding φ π₁ π₂ r) := by
  have hr := h.radius_pos
  have hr' := h.radius_le
  have hd := h.isSpaceDescentData
  refine
    { tube₁ := h.tube₁.mono hr (by linarith)
      tube₂ := h.tube₂.mono hr (by linarith)
      disjoint_tubes := h.disjoint_tubes
      notMem_tube₁ := h₁
      notMem_tube₂ := h₂
      contMDiff := hd.contMDiff
      injective := hd.injective
      preserves := hd.preserves
      notMem_range := ?_
      arm₁ := ?_
      arm₂ := ?_
      window := ?_ }
  · rintro k hk₁ hk₂ p hp ⟨x, hx⟩
    change crossMap φ π₁ π₂ r _ = b k p at hx
    rcases h.crossMap_cases _ with ⟨hq, hv⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
    · exact hball k hk₁ hk₂ p hp ⟨_, innerCube_subset_standardBall hq, hv.symm.trans hx⟩
    · exact h₁ k hk₁ p hp ⟨_, hv.symm.trans hx⟩
    · exact h₂ k hk₂ p hp ⟨_, hv.symm.trans hx⟩
  · intro x y t hx hx' hy
    have hy' : y - 1 / 2 - round (y - 1 / 2) = y - 1 / 2 :=
      sub_round_eq_self (hy.trans_lt (by linarith))
    have hy1 : |y - 1 / 2 - round (y - 1 / 2)| ≤ 6 * r := by
      rw [hy']
      exact hy.trans (by linarith)
    have hx1 : 1 / 8 ≤ |x - 1 / 2 - round (x - 1 / 2)| := by
      rw [abs_sub_round_eq_abs hx']
      exact le_trans (by norm_num) hx
    have key : crossMap φ π₁ π₂ r !₂[x, y, t] =
        π₁ !₂[x, y - 1 / 2 - round (y - 1 / 2), level r t] :=
      h.crossMap_eq_tube₁ (q := !₂[x, y, t]) hy1 hx1
    rw [h.crossEmbedding_proj (Or.inr hy), key, hy']
  · intro x y t hx hy hy'
    have hx' : x - 1 / 2 - round (x - 1 / 2) = x - 1 / 2 :=
      sub_round_eq_self (hx.trans_lt (by linarith))
    have hx1 : |x - 1 / 2 - round (x - 1 / 2)| ≤ 6 * r := by
      rw [hx']
      exact hx.trans (by linarith)
    have hy1 : 1 / 8 ≤ |y - 1 / 2 - round (y - 1 / 2)| := by
      rw [abs_sub_round_eq_abs hy']
      exact le_trans (by norm_num) hy
    have key : crossMap φ π₁ π₂ r !₂[x, y, t] =
        π₂ !₂[y, -(x - 1 / 2 - round (x - 1 / 2)), level r t] :=
      h.crossMap_eq_tube₂ (q := !₂[x, y, t]) hx1 hy1
    rw [h.crossEmbedding_proj (Or.inl hx), key, hx', neg_sub]
  · intro x y t hxy
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [h.crossEmbedding_proj (Or.inr hy), crossMap_window hx (hy.trans (by linarith))]
    · rw [h.crossEmbedding_proj (Or.inl hx), crossMap_window (hx.trans (by linarith)) hy]

end Skein.KCF
