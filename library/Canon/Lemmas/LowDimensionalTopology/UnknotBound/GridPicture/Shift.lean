/-
Pictures of corner data read from another corner on.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Isotopy
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Reparam

/-!
# Reading corner data from another corner

Corner data and levels read `k` corners later are again corner data and levels, their curve is
that of the old data run from a later parameter, and so their pictures are plane isotopic to the
old ones.

## Main results

* `LowDimensionalTopology.GridPicture.IsPicture.planeIsotopic_shift`.
-/

open Real Set Grid.RoundStair

open scoped ContDiff Manifold Real

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c : ℝ} {a b lev : ℤ → ℝ} {D D' : Diagram.PlaneDiagram 1}

/-- Loose data read `k` corners later are loose. -/
theorem IsLoose.shift_index (h : IsLoose n K a b) (k : ℤ) :
    IsLoose n K (fun q => a (q + k)) fun q => b (q + k) where
  periodic_fst q := by rw [← h.periodic_fst (q + k)]; congr 1; ring
  periodic_snd q := by rw [← h.periodic_snd (q + k)]; congr 1; ring
  step_fst q := by simpa [add_right_comm q 1 k] using h.step_fst (q + k)
  step_snd q := by simpa [add_right_comm q 1 k] using h.step_snd (q + k)
  sep_fst q q' hq := by
    simpa [add_right_comm _ 1 k] using h.sep_fst (q + k) (q' + k) hq
  sep_snd q q' hq := by
    simpa [sub_add_eq_add_sub] using h.sep_snd (q + k) (q' + k) hq

/-- Levels read `k` corners later are levels of the data read so. -/
theorem IsLevels.shift_index (h : IsLevels n a b lev) (k : ℤ) :
    IsLevels n (fun q => a (q + k)) (fun q => b (q + k)) fun m => lev (m + 2 * k) where
  periodic m := by rw [← h.periodic (m + 2 * k)]; congr 1; ring
  ne q p hx := by
    have hx' : Crosses a b (q + k) (p + k) := by
      simpa [Crosses, add_right_comm _ 1 k] using hx
    simpa [mul_add, add_right_comm _ 1 (2 * k)] using h.ne _ _ hx'

/-- The weight has period two. -/
theorem weight_add_two_mul (c τ : ℝ) (k : ℤ) : weight c (τ + 2 * k) = weight c τ := by
  rw [weight, weight, show π * (τ + 2 * (k : ℝ)) = π * τ + (k : ℝ) * (2 * π) by ring,
    sin_add_int_mul_two_pi]

/-- The height of shifted levels. -/
theorem level_shift_index (lev : ℤ → ℝ) (c τ : ℝ) (k : ℤ) :
    level (fun m => lev (m + 2 * k)) c τ = level lev c (τ + 2 * k) := by
  have e₁ := stair_shift (fun q => lev (2 * q)) k (shift c τ)
  have e₂ := stair_shift (fun q => lev (2 * q - 1)) k (shift c (τ + 1))
  simp only [mul_add] at e₁ e₂
  rw [level, level, weight_add_two_mul, add_right_comm τ, shift_add_two_mul, shift_add_two_mul,
    ← e₁, ← e₂]
  simp only [sub_add_eq_add_sub]

/-- The curve of shifted data is the old curve from a later parameter on. -/
theorem curve_shift_index (hn : 0 < n) (a b : ℤ → ℝ) (c s : ℝ) (k : ℤ) :
    curve n (fun q => a (q + k)) (fun q => b (q + k)) c s =
      curve n a b c (s + 2 * k * (π / n)) := by
  have hd : π / n ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  rw [curve, curve, add_div, mul_div_cancel_right₀ _ hd, add_right_comm (s / (π / n)),
    shift_add_two_mul, shift_add_two_mul, stair_shift, stair_shift]

/-- **Reading corner data from a later corner gives plane isotopic pictures.** -/
theorem IsPicture.planeIsotopic_shift (hD : IsPicture n a b lev D) (k : ℤ)
    (hD' : IsPicture n (fun q => a (q + k)) (fun q => b (q + k)) (fun m => lev (m + 2 * k)) D') :
    D.PlaneIsotopic D' := by
  obtain ⟨K, c, L, hn, hc', hc, h, hl, hL, hp⟩ := hD
  obtain ⟨L', hL'⟩ := exists_link (h.shift_index k) (hl.shift_index k) hn hc hc'
  obtain ⟨E, hE⟩ := Diagram.exists_isProjectionOf_of_isGeneric L' (by
    simpa only [vertProj_eq_curve hL'] using isGeneric_curve (h.shift_index k) hn hc hc')
  refine Diagram.PlaneDiagram.PlaneIsotopic.trans ?_ (IsPicture.planeIsotopic
    ⟨K, c, L', hn, hc', hc, h.shift_index k, hl.shift_index k, hL', hE⟩ hD')
  set δ : ℝ := 2 * k * (π / n) with hδ
  have hd : π / n ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  have hLL : ∀ s, L' 0 s = L 0 (s + δ) := fun s => by
    rw [hL', hL, curve_shift_index hn, level_shift_index, hδ, add_div,
      mul_div_cancel_right₀ _ hd]
  have hcur : ∀ i s, E i s = D i (s + δ) := fun i s => by
    rw [hE.1, hp.1, Subsingleton.elim i 0, hLL]
  have hφ : Diagram.IsCircleReparam fun t => t + δ :=
    ⟨contDiff_id.add contDiff_const, fun t => by ring, fun t => by simp⟩
  refine planeIsotopic_of_reparam (φ := fun _ t => t + δ) (fun _ => hφ) hcur
    fun i j u v he hne => ?_
  have he' : D i (u + δ) = D j (v + δ) := by rw [← hcur, ← hcur, he]
  rw [hE.2 i j u v he hne, hp.2 i j _ _ he' (by simpa [Diagram.SameParam] using hne),
    Subsingleton.elim i 0, Subsingleton.elim j 0, hLL, hLL]

end LowDimensionalTopology.GridPicture
