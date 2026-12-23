/-
Threading along two moving star-shaped loops in the twice-punctured disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# Two moving star-shaped loops

Two closed plane curves in the interior of the twice-punctured disc are given in polar form about
two points of the horizontal axis, with smooth heights.  When the radii and the heights move in a
smooth one-parameter family and the heights of the two curves stay different over their common
points, threading polynomials along the vertical bands over the curves gives the same element of
the skein module at both ends of the family, for any half-heights which keep the bands apart at the
two ends.

## Main results

* `Skein.TwicePuncturedDisc.isBandFamily_polarPair`: the vertical bands over two such loops.
* `Skein.TwicePuncturedDisc.thread_polarPair_eq`,
  `Skein.TwicePuncturedDisc.exists_thread_polarPair_eq`: threading along two moving loops.
-/

open scoped Manifold ContDiff
open Real Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### One loop in polar form -/

/-- The velocity of a closed plane curve in polar form. -/
theorem hasDerivAt_polar {a t ρ' φ' : ℝ} {ρ φ : ℝ → ℝ} (hρ : HasDerivAt ρ ρ' t)
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun t => (!₂[a + ρ t * cos (φ t), ρ t * sin (φ t)] : EuclideanSpace ℝ (Fin 2)))
      !₂[ρ' * cos (φ t) - ρ t * (sin (φ t) * φ'), ρ' * sin (φ t) + ρ t * (cos (φ t) * φ')] t := by
  have h1 : HasDerivAt (fun t => a + ρ t * cos (φ t))
      (ρ' * cos (φ t) - ρ t * (sin (φ t) * φ')) t := by
    refine ((hρ.mul hφ.cos).const_add a).congr_deriv ?_
    ring
  exact hasDerivAt_euclidean_two h1 (hρ.mul hφ.sin)

/-- A closed curve with positive radius and increasing angle, which gains `2π` in a period, has no
double points. -/
theorem polar_eq_imp {a t t' : ℝ} {ρ φ φ' : ℝ → ℝ} (hρp : ∀ t, ρ (t + 1) = ρ t)
    (hφp : ∀ t, φ (t + 1) = φ t + 2 * π) (hφd : ∀ t, HasDerivAt φ (φ' t) t)
    (hφpos : ∀ t, 0 < φ' t) (hρ : ∀ t, 0 < ρ t)
    (h1 : a + ρ t * cos (φ t) = a + ρ t' * cos (φ t'))
    (h2 : ρ t * sin (φ t) = ρ t' * sin (φ t')) : ∃ k : ℤ, t' = t + k := by
  rcases signedPolar_eq_imp hρp hφp hφd hφpos (fun s s' _ => (add_pos (hρ s) (hρ s')).ne')
    (t := t) (t' := t') (by linarith) h2 with hk | ⟨h0, -⟩
  · exact hk
  · exact absurd h0 (hρ t).ne'

/-! ### Two loops in polar form -/

variable {a : Fin 2 → ℝ} {φ φ' : Fin 2 → ℝ → ℝ}

/-- **The vertical bands over two loops in polar form**, whose intervals of heights are disjoint
over the common points of the loops, form a family of bands. -/
theorem isBandFamily_polarPair {ρ h : Fin 2 → ℝ → ℝ} {r : Fin 2 → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hρp : ∀ i t, ρ i (t + 1) = ρ i t) (hφp : ∀ i t, φ i (t + 1) = φ i t + 2 * π)
    (hhp : ∀ i t, h i (t + 1) = h i t) (hφd : ∀ i t, HasDerivAt (φ i) (φ' i t) t)
    (hφpos : ∀ i t, 0 < φ' i t) (hρpos : ∀ i t, 0 < ρ i t)
    (hmem : ∀ i t, !₂[a i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)] ∈
      Opens.interior twicePuncturedDisc) (hr : ∀ i, 0 < r i)
    (hsep : ∀ t t', a 0 + ρ 0 t * cos (φ 0 t) = a 1 + ρ 1 t' * cos (φ 1 t') →
      ρ 0 t * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') → r 0 + r 1 < |h 0 t - h 1 t'|) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun i => verticalBand
      (fun t => toDisc !₂[a i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)]) (h i) (r i) := by
  have e : ∀ i, (fun t => (toDisc (!₂[a i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)]) :
      EuclideanSpace ℝ (Fin 2))) = fun t => !₂[a i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)] :=
    fun i => funext fun t => coe_toDisc (hmem i t)
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun t => toDisc !₂[a i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)] := fun i =>
    contMDiff_of_contDiff_coe (by
      rw [e]
      exact contDiff_euclidean_two
        (contDiff_const.add ((hρ i).mul (contDiff_cos.comp (hφ i))))
        ((hρ i).mul (contDiff_sin.comp (hφ i))))
  refine isBandFamily_verticalBand hr hγ hh (fun i t => ?_) hhp (fun i t => ?_)
    (fun i j t t' heq => ?_) fun _ _ => BoundarylessManifold.isInteriorPoint
  · simp only [hρp i t, hφp i t, cos_add_two_pi, sin_add_two_pi]
  · have hd := hasDerivAt_polar (a := a i) ((hρ i).differentiable (by simp) t).hasDerivAt (hφd i t)
    rw [← e] at hd
    exact mfderiv_ne_zero_of_hasDerivAt_coe ((hγ i).mdifferentiableAt (by simp)) hd
      (signedPolar_velocity_ne_zero (hφpos i t) fun h0 => absurd h0 (hρpos i t).ne')
  · obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 (toDisc_injOn (hmem i t) (hmem j t') heq)
    fin_cases i <;> fin_cases j
    · exact Or.inl ⟨rfl, polar_eq_imp (hρp 0) (hφp 0) (hφd 0) (hφpos 0) (hρpos 0) e1 e2⟩
    · exact Or.inr (hsep t t' e1 e2)
    · refine Or.inr ?_
      have := hsep t' t e1.symm e2.symm
      rw [abs_sub_comm, add_comm]
      exact this
    · exact Or.inl ⟨rfl, polar_eq_imp (hρp 1) (hφp 1) (hφd 1) (hφpos 1) (hρpos 1) e1 e2⟩

/-! ### Two moving loops -/

variable {R : Type*} [CommRing R] (A : Rˣ) {σ : Fin 2 → ℝ × ℝ → ℝ}
  {h : Fin 2 → ℝ × ℝ → ℝ}

/-- **Two moving loops with moving half-heights.**  Let `t ↦ (a i + σ i cos φ i, σ i sin φ i)`, for
`i = 0, 1`, be two closed curves with positive radii `σ i (u, t)` and increasing angles `φ i t`,
which gain `2π` in a period, in the interior of the twice-punctured disc.  If the intervals of
heights over the common points of the two curves are disjoint for every `u` in `[0, 1]`, threading
along the vertical bands over them gives the same for `u = 0` and `u = 1`. -/
theorem thread_polarPair_eq_of_lt {r : Fin 2 → ℝ → ℝ} (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hσp : ∀ i u t, σ i (u, t + 1) = σ i (u, t)) (hφp : ∀ i t, φ i (t + 1) = φ i t + 2 * π)
    (hhp : ∀ i u t, h i (u, t + 1) = h i (u, t)) (hφd : ∀ i t, HasDerivAt (φ i) (φ' i t) t)
    (hφpos : ∀ i t, 0 < φ' i t) (hσpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, 0 < σ i (u, t))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, !₂[a i + σ i (u, t) * cos (φ i t),
      σ i (u, t) * sin (φ i t)] ∈ Opens.interior twicePuncturedDisc)
    (hrpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, 0 < r i u)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', a 0 + σ 0 (u, t) * cos (φ 0 t) =
        a 1 + σ 1 (u, t') * cos (φ 1 t') → σ 0 (u, t) * sin (φ 0 t) = σ 1 (u, t') * sin (φ 1 t') →
      r 0 u + r 1 u < |h 0 (u, t) - h 1 (u, t')|) (P : Fin 2 → R[X]) :
    threadFamily (thickenedOrientation orientation) A P (fun i => verticalBand
        (fun t => toDisc !₂[a i + σ i (0, t) * cos (φ i t), σ i (0, t) * sin (φ i t)])
        (fun t => h i (0, t)) (r i 0)) =
      threadFamily (thickenedOrientation orientation) A P fun i => verticalBand
        (fun t => toDisc !₂[a i + σ i (1, t) * cos (φ i t), σ i (1, t) * sin (φ i t)])
        (fun t => h i (1, t)) (r i 1) := by
  refine thread_verticalBand_eq_of_planeFamily (thickenedOrientation orientation) A
    (c := fun i q => !₂[a i + σ i q * cos (φ i q.2), σ i q * sin (φ i q.2)])
    (c' := fun i u t => !₂[deriv (fun t => σ i (u, t)) t * cos (φ i t) -
        σ i (u, t) * (sin (φ i t) * φ' i t),
      deriv (fun t => σ i (u, t)) t * sin (φ i t) + σ i (u, t) * (cos (φ i t) * φ' i t)])
    (fun i => contDiff_euclidean.2 fun k => ?_) hh hr (fun i u t => ?_) hhp hrpos hmem
    (fun u _ i t => ?_) (fun u hu i t => ?_) (fun u hu i j t t' heq => ?_) P
  · fin_cases k
    · exact contDiff_const.add ((hσ i).mul (contDiff_cos.comp ((hφ i).comp contDiff_snd)))
    · exact (hσ i).mul (contDiff_sin.comp ((hφ i).comp contDiff_snd))
  · simp only [hσp i u t, hφp i t, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_polar (((hσ i).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt (hφd i t)
  · exact signedPolar_velocity_ne_zero (hφpos i t) fun h0 => absurd h0 (hσpos u hu i t).ne'
  · obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 heq
    fin_cases i <;> fin_cases j
    · exact Or.inl ⟨rfl, polar_eq_imp (ρ := fun t => σ 0 (u, t)) (hσp 0 u) (hφp 0) (hφd 0)
        (hφpos 0) (hσpos u hu 0) e1 e2⟩
    · exact Or.inr (hsep u hu t t' e1 e2)
    · refine Or.inr ?_
      have := hsep u hu t' t e1.symm e2.symm
      rw [abs_sub_comm, add_comm]
      exact this
    · exact Or.inl ⟨rfl, polar_eq_imp (ρ := fun t => σ 1 (u, t)) (hσp 1 u) (hφp 1) (hφd 1)
        (hφpos 1) (hσpos u hu 1) e1 e2⟩

/-- If the heights of two moving loops are different over their common points, they are uniformly
apart there. -/
theorem exists_le_abs_sub_of_polarPair (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hσp : ∀ i u t, σ i (u, t + 1) = σ i (u, t)) (hφp : ∀ i t, φ i (t + 1) = φ i t + 2 * π)
    (hhp : ∀ i u t, h i (u, t + 1) = h i (u, t))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', a 0 + σ 0 (u, t) * cos (φ 0 t) =
        a 1 + σ 1 (u, t') * cos (φ 1 t') → σ 0 (u, t) * sin (φ 0 t) = σ 1 (u, t') * sin (φ 1 t') →
      h 0 (u, t) ≠ h 1 (u, t')) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', a 0 + σ 0 (u, t) * cos (φ 0 t) =
        a 1 + σ 1 (u, t') * cos (φ 1 t') → σ 0 (u, t) * sin (φ 0 t) = σ 1 (u, t') * sin (φ 1 t') →
      δ ≤ |h 0 (u, t) - h 1 (u, t')| := by
  have hX : ∀ i, Continuous fun q : ℝ × ℝ => a i + σ i q * cos (φ i q.2) := fun i =>
    continuous_const.add ((hσ i).continuous.mul
      (continuous_cos.comp ((hφ i).continuous.comp continuous_snd)))
  have hY : ∀ i, Continuous fun q : ℝ × ℝ => σ i q * sin (φ i q.2) := fun i =>
    (hσ i).continuous.mul (continuous_sin.comp ((hφ i).continuous.comp continuous_snd))
  have hper : ∀ i u, Function.Periodic (fun t => (a i + σ i (u, t) * cos (φ i t),
      σ i (u, t) * sin (φ i t), h i (u, t))) 1 := fun i u t => by
    simp only [hσp i u t, hφp i t, hhp i u t, cos_add_two_pi, sin_add_two_pi]
  -- the distance of the two curves and of their heights has a positive minimum
  set f : ℝ × ℝ × ℝ → ℝ := fun p =>
    |a 0 + σ 0 (p.1, p.2.1) * cos (φ 0 p.2.1) - (a 1 + σ 1 (p.1, p.2.2) * cos (φ 1 p.2.2))| +
      |σ 0 (p.1, p.2.1) * sin (φ 0 p.2.1) - σ 1 (p.1, p.2.2) * sin (φ 1 p.2.2)| +
        |h 0 (p.1, p.2.1) - h 1 (p.1, p.2.2)| with hf
  have h0 : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.2) := by fun_prop
  have hfc : Continuous f := ((((hX 0).comp h0).sub ((hX 1).comp h1)).abs.add
    (((hY 0).comp h0).sub ((hY 1).comp h1)).abs).add
      (((hh 0).continuous.comp h0).sub ((hh 1).continuous.comp h1)).abs
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMinOn
    (s := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    ⟨(0, 0, 0), by simp⟩ hfc.continuousOn
  have hpos : 0 < f p := by
    refine lt_of_le_of_ne (by positivity) fun hzero => ?_
    have e1 := abs_nonneg (a 0 + σ 0 (p.1, p.2.1) * cos (φ 0 p.2.1) -
      (a 1 + σ 1 (p.1, p.2.2) * cos (φ 1 p.2.2)))
    have e2 := abs_nonneg (σ 0 (p.1, p.2.1) * sin (φ 0 p.2.1) -
      σ 1 (p.1, p.2.2) * sin (φ 1 p.2.2))
    have e3 := abs_nonneg (h 0 (p.1, p.2.1) - h 1 (p.1, p.2.2))
    exact hne p.1 hp.1 p.2.1 p.2.2 (sub_eq_zero.1 (abs_eq_zero.1 (by linarith)))
      (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))) (sub_eq_zero.1 (abs_eq_zero.1 (by linarith)))
  refine ⟨f p, hpos, fun u hu t t' hx hy => ?_⟩
  obtain ⟨s, hs, es⟩ := (hper 0 u).exists_mem_Ico₀ one_pos t
  obtain ⟨s', hs', es'⟩ := (hper 1 u).exists_mem_Ico₀ one_pos t'
  simp only [Prod.mk.injEq] at es es'
  have key := hmin (show (u, s, s') ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) from
    ⟨hu, Ico_subset_Icc_self hs, Ico_subset_Icc_self hs'⟩)
  have key' : f p ≤ f (u, s, s') := key
  simp only [hf] at key'
  rw [← es.1, ← es.2.1, ← es.2.2, ← es'.1, ← es'.2.1, ← es'.2.2, hx, hy, sub_self, sub_self,
    abs_zero, zero_add, zero_add] at key'
  exact key'

/-- **Two moving loops.**  Let `t ↦ (a i + σ i cos φ i, σ i sin φ i)`, for `i = 0, 1`, be two closed
curves with positive radii `σ i (u, t)` and increasing angles `φ i t`, which gain `2π` in a period,
in the interior of the twice-punctured disc, and let the heights `h i (u, t)` of the two curves be
different over their common points for every `u` in `[0, 1]`.  Threading along the vertical bands
over them gives the same for `u = 0` and `u = 1`, with any half-heights which keep the two bands
apart. -/
theorem thread_polarPair_eq {r₀ r₁ : Fin 2 → ℝ} (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hσp : ∀ i u t, σ i (u, t + 1) = σ i (u, t)) (hφp : ∀ i t, φ i (t + 1) = φ i t + 2 * π)
    (hhp : ∀ i u t, h i (u, t + 1) = h i (u, t)) (hφd : ∀ i t, HasDerivAt (φ i) (φ' i t) t)
    (hφpos : ∀ i t, 0 < φ' i t) (hσpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, 0 < σ i (u, t))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, !₂[a i + σ i (u, t) * cos (φ i t),
      σ i (u, t) * sin (φ i t)] ∈ Opens.interior twicePuncturedDisc)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', a 0 + σ 0 (u, t) * cos (φ 0 t) =
        a 1 + σ 1 (u, t') * cos (φ 1 t') → σ 0 (u, t) * sin (φ 0 t) = σ 1 (u, t') * sin (φ 1 t') →
      h 0 (u, t) ≠ h 1 (u, t'))
    (hr₀ : ∀ i, 0 < r₀ i) (hr₁ : ∀ i, 0 < r₁ i)
    (hs₀ : ∀ t t', a 0 + σ 0 (0, t) * cos (φ 0 t) = a 1 + σ 1 (0, t') * cos (φ 1 t') →
      σ 0 (0, t) * sin (φ 0 t) = σ 1 (0, t') * sin (φ 1 t') →
      r₀ 0 + r₀ 1 < |h 0 (0, t) - h 1 (0, t')|)
    (hs₁ : ∀ t t', a 0 + σ 0 (1, t) * cos (φ 0 t) = a 1 + σ 1 (1, t') * cos (φ 1 t') →
      σ 0 (1, t) * sin (φ 0 t) = σ 1 (1, t') * sin (φ 1 t') →
      r₁ 0 + r₁ 1 < |h 0 (1, t) - h 1 (1, t')|) (P : Fin 2 → R[X]) :
    threadFamily (thickenedOrientation orientation) A P (fun i => verticalBand
        (fun t => toDisc !₂[a i + σ i (0, t) * cos (φ i t), σ i (0, t) * sin (φ i t)])
        (fun t => h i (0, t)) (r₀ i)) =
      threadFamily (thickenedOrientation orientation) A P fun i => verticalBand
        (fun t => toDisc !₂[a i + σ i (1, t) * cos (φ i t), σ i (1, t) * sin (φ i t)])
        (fun t => h i (1, t)) (r₁ i) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_le_abs_sub_of_polarPair hσ hφ hh hσp hφp hhp hne
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- changing the half-heights of the bands at one end
  have hwidth : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ r r' : Fin 2 → ℝ, (∀ i, 0 < r i) → (∀ i, 0 < r' i) →
      (∀ t t', a 0 + σ 0 (u₀, t) * cos (φ 0 t) = a 1 + σ 1 (u₀, t') * cos (φ 1 t') →
        σ 0 (u₀, t) * sin (φ 0 t) = σ 1 (u₀, t') * sin (φ 1 t') →
        r 0 + r 1 < |h 0 (u₀, t) - h 1 (u₀, t')|) →
      (∀ t t', a 0 + σ 0 (u₀, t) * cos (φ 0 t) = a 1 + σ 1 (u₀, t') * cos (φ 1 t') →
        σ 0 (u₀, t) * sin (φ 0 t) = σ 1 (u₀, t') * sin (φ 1 t') →
        r' 0 + r' 1 < |h 0 (u₀, t) - h 1 (u₀, t')|) →
      threadFamily (thickenedOrientation orientation) A P (fun i => verticalBand
          (fun t => toDisc !₂[a i + σ i (u₀, t) * cos (φ i t), σ i (u₀, t) * sin (φ i t)])
          (fun t => h i (u₀, t)) (r i)) =
        threadFamily (thickenedOrientation orientation) A P fun i => verticalBand
          (fun t => toDisc !₂[a i + σ i (u₀, t) * cos (φ i t), σ i (u₀, t) * sin (φ i t)])
          (fun t => h i (u₀, t)) (r' i) := by
    intro u₀ hu₀ r r' hr hr' hs hs'
    have key := thread_polarPair_eq_of_lt A (a := a) (σ := fun i q => σ i (u₀, q.2)) (φ := φ)
      (φ' := φ') (h := fun i q => h i (u₀, q.2)) (r := fun i u => (1 - u) * r i + u * r' i)
      (fun i => (hσ i).comp (contDiff_const.prodMk contDiff_snd)) hφ
      (fun i => (hh i).comp (contDiff_const.prodMk contDiff_snd))
      (fun i => ((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)) (fun i _ => hσp i u₀) hφp (fun i _ => hhp i u₀) hφd
      hφpos (fun _ _ => hσpos u₀ hu₀) (fun _ _ => hmem u₀ hu₀)
      (fun u hu i => convex_Ioi (0 : ℝ) (hr i) (hr' i) (sub_nonneg.2 hu.2) hu.1
        (sub_add_cancel 1 u))
      (fun u hu t t' hx hy => ?_) P
    · simpa only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using key
    · have := convex_Ioi (0 : ℝ) (sub_pos.2 (hs t t' hx hy)) (sub_pos.2 (hs' t t' hx hy))
        (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
      rw [mem_Ioi, smul_eq_mul, smul_eq_mul] at this
      simp only
      linarith
  -- bands of small half-height can be moved
  have hsmall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', a 0 + σ 0 (u, t) * cos (φ 0 t) =
        a 1 + σ 1 (u, t') * cos (φ 1 t') → σ 0 (u, t) * sin (φ 0 t) = σ 1 (u, t') * sin (φ 1 t') →
      δ / 3 + δ / 3 < |h 0 (u, t) - h 1 (u, t')| := fun u hu t t' hx hy => by
    linarith [hδ' u hu t t' hx hy]
  rw [hwidth 0 h0 r₀ (fun _ => δ / 3) hr₀ (fun _ => by positivity) hs₀ (hsmall 0 h0),
    hwidth 1 h1 r₁ (fun _ => δ / 3) hr₁ (fun _ => by positivity) hs₁ (hsmall 1 h1)]
  exact thread_polarPair_eq_of_lt A (r := fun _ _ => δ / 3) hσ hφ hh (fun _ => contDiff_const) hσp
    hφp hhp hφd hφpos hσpos hmem (fun _ _ _ => by positivity) hsmall P

/-- **Two moving loops, with a small half-height at the end.**  In the situation of
`Skein.TwicePuncturedDisc.thread_polarPair_eq` there is a half-height for `u = 1` which keeps the
two bands apart. -/
theorem exists_thread_polarPair_eq {r₀ : Fin 2 → ℝ} (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hσp : ∀ i u t, σ i (u, t + 1) = σ i (u, t)) (hφp : ∀ i t, φ i (t + 1) = φ i t + 2 * π)
    (hhp : ∀ i u t, h i (u, t + 1) = h i (u, t)) (hφd : ∀ i t, HasDerivAt (φ i) (φ' i t) t)
    (hφpos : ∀ i t, 0 < φ' i t) (hσpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, 0 < σ i (u, t))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, !₂[a i + σ i (u, t) * cos (φ i t),
      σ i (u, t) * sin (φ i t)] ∈ Opens.interior twicePuncturedDisc)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', a 0 + σ 0 (u, t) * cos (φ 0 t) =
        a 1 + σ 1 (u, t') * cos (φ 1 t') → σ 0 (u, t) * sin (φ 0 t) = σ 1 (u, t') * sin (φ 1 t') →
      h 0 (u, t) ≠ h 1 (u, t'))
    (hr₀ : ∀ i, 0 < r₀ i)
    (hs₀ : ∀ t t', a 0 + σ 0 (0, t) * cos (φ 0 t) = a 1 + σ 1 (0, t') * cos (φ 1 t') →
      σ 0 (0, t) * sin (φ 0 t) = σ 1 (0, t') * sin (φ 1 t') →
      r₀ 0 + r₀ 1 < |h 0 (0, t) - h 1 (0, t')|) (P : Fin 2 → R[X]) :
    ∃ r : ℝ, 0 < r ∧ (∀ t t', a 0 + σ 0 (1, t) * cos (φ 0 t) = a 1 + σ 1 (1, t') * cos (φ 1 t') →
        σ 0 (1, t) * sin (φ 0 t) = σ 1 (1, t') * sin (φ 1 t') →
        r + r < |h 0 (1, t) - h 1 (1, t')|) ∧
      threadFamily (thickenedOrientation orientation) A P (fun i => verticalBand
          (fun t => toDisc !₂[a i + σ i (0, t) * cos (φ i t), σ i (0, t) * sin (φ i t)])
          (fun t => h i (0, t)) (r₀ i)) =
        threadFamily (thickenedOrientation orientation) A P fun i => verticalBand
          (fun t => toDisc !₂[a i + σ i (1, t) * cos (φ i t), σ i (1, t) * sin (φ i t)])
          (fun t => h i (1, t)) r := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_le_abs_sub_of_polarPair hσ hφ hh hσp hφp hhp hne
  have hs₁ : ∀ t t', a 0 + σ 0 (1, t) * cos (φ 0 t) = a 1 + σ 1 (1, t') * cos (φ 1 t') →
      σ 0 (1, t) * sin (φ 0 t) = σ 1 (1, t') * sin (φ 1 t') →
      δ / 3 + δ / 3 < |h 0 (1, t) - h 1 (1, t')| := fun t t' hx hy => by
    linarith [hδ' 1 ⟨zero_le_one, le_rfl⟩ t t' hx hy]
  exact ⟨δ / 3, by positivity, hs₁, thread_polarPair_eq A hσ hφ hh hσp hφp hhp hφd hφpos hσpos hmem
    hne hr₀ (fun _ => by positivity) hs₀ hs₁ P⟩

end Skein.TwicePuncturedDisc
