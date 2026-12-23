/-
The roots of the polynomials of a limit at late times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelRoots

/-!
# Roots at late times

Near the short orbit the limits of solutions are given by polynomials. At late times their roots are
near those of the polynomial at the end. If all polynomials have the root zero with the same
multiplicity, this holds for the other roots, too.

## Main result

* `SeibergWitten.HeegaardPlug.HasPolynomials.eventually_forall_mem`
-/

open Complex Filter Metric Set Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {B E : ℂ → ℂ → ℕ∞} {k : ℕ} {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ}
  {f : ℂ → Polynomial ℂ}

/-- **The roots at late times**: the other roots of the polynomials lie in an open set if those at
the end do. -/
theorem HasPolynomials.eventually_forall_mem (hf : HasPolynomials F B E k δ η k₀ f) {l : ℕ}
    (hl : ∀ X ∈ ball 0 1, Polynomial.X ^ l ∣ f X) (h0 : (f 0).rootMultiplicity 0 = l) {G : Set ℂ}
    (hG : IsOpen G) (hr : ∀ Y, (f 0).eval Y = 0 → Y ≠ 0 → Y ∈ G) :
    ∀ᶠ X in 𝓝 (0 : ℂ), ∀ Y, (f X).eval Y = 0 → Y ≠ 0 → Y ∈ G := by
  have hb : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨R, hR⟩ := hf.exists_forall_eval_ne_zero (isCompact_closedBall (0 : ℂ) (1 / 2))
    (closedBall_subset_ball (by norm_num))
  -- the quotients by the power of the variable
  let h (x : ℂ × ℂ) : ℂ := ∑ j ∈ Finset.range (k + 1), (f x.1).coeff (j + l) * x.2 ^ j
  have hh (X : ℂ) (hX : X ∈ ball 0 1) (Y : ℂ) : (f X).eval Y = Y ^ l * h (X, Y) := by
    obtain ⟨q, hq⟩ := hl X hX
    have h1 (j : ℕ) : (f X).coeff (j + l) = q.coeff j := by rw [hq, Polynomial.coeff_X_pow_mul]
    have h2 : q.natDegree < k + 1 := by
      have h3 := (hf.monic X hX).1.ne_zero
      have h4 := (hf.monic X hX).2
      rw [hq] at h3 h4
      rw [Polynomial.natDegree_mul (left_ne_zero_of_mul h3) (right_ne_zero_of_mul h3),
        Polynomial.natDegree_X_pow] at h4
      omega
    simp only [h, h1]
    rw [← Polynomial.eval_eq_sum_range' h2, hq, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
  have h1 : ContinuousAt h 0 := tendsto_finsetSum _ fun j _ =>
    ((hf.analyticOnNhd_coeff (j + l) 0 hb).continuousAt.comp_of_eq continuousAt_fst rfl).mul
      (continuousAt_snd.pow j)
  have h2 : h 0 ≠ 0 := fun h2 => by
    have h3 : (f 0).coeff l = 0 := by
      simpa [h, Finset.sum_range_succ'] using h2
    have h4 : Polynomial.X ^ (l + 1) ∣ f 0 := Polynomial.X_pow_dvd_iff.2 fun d hd => by
      obtain h4 | rfl := (Nat.lt_succ_iff.1 hd).lt_or_eq
      exacts [Polynomial.X_pow_dvd_iff.1 (hl 0 hb) d h4, h3]
    have h5 : l + 1 ≤ (f 0).rootMultiplicity 0 := by
      rwa [Polynomial.le_rootMultiplicity_iff (hf.monic 0 hb).1.ne_zero, Polynomial.C_0, sub_zero]
    omega
  obtain ⟨r, hr0, h3⟩ := eventually_nhds_iff_ball.1 (h1.eventually_ne h2)
  have h4 := hf.eventually_eval_ne_zero (V := closedBall 0 R \ (G ∪ ball 0 r))
    ((isCompact_closedBall 0 R).diff (hG.union isOpen_ball)) fun Y hY hY0 => hY.2 <| by
      obtain rfl | h4 := eq_or_ne Y 0
      exacts [.inr (mem_ball_self hr0), .inl (hr Y hY0 h4)]
  filter_upwards [h4, closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2),
    ball_mem_nhds 0 hr0] with X h5 h6 h7 Y hY hY0
  by_contra hYG
  refine h5 Y ⟨?_, fun h8 => h8.elim hYG fun h8 => ?_⟩ hY
  · exact mem_closedBall_zero_iff.2 (not_lt.1 fun h8 => hR X h6 Y h8.le hY)
  · rw [hh X (closedBall_subset_ball (by norm_num) h6), mul_eq_zero] at hY
    refine hY.elim (pow_ne_zero l hY0) (h3 (X, Y) ?_)
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.1 h7) (mem_ball_zero_iff.1 h8)

end SeibergWitten.HeegaardPlug
