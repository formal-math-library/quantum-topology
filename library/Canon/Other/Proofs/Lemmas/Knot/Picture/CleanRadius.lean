import Canon.Other.Proofs.Lemmas.Knot.MorsePosition
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Discs

/-!
# Radii with clean rims

About every centre almost every radius gives a circle that a picture in general position crosses
transversally and at no crossing.

## Main results

* `Canon.Link.IsGeneric.exists_cleanRadius`.
-/

noncomputable section

open Set MeasureTheory

namespace Canon.Link

variable {L : Link}

/-- Between any two radii is one whose circle the picture crosses transversally, and at no
crossing. -/
theorem IsGeneric.exists_cleanRadius (hL : L.IsGeneric) (c : ℝ × ℝ) {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀)
    (h : r₀ < r₁) :
    ∃ r ∈ Ioo r₀ r₁, ∀ i s,
      ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0 ∧
        ∀ j t, L.shadow i s = L.shadow j t → L.curve i s = L.curve j t := by
  obtain ⟨N, P, -, -, hP⟩ := exists_crossingsIn hL univ
  set f : Fin L.numComponents → ℝ → ℝ := fun i s =>
    ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2
  set bad : Set ℝ := (⋃ i, f i '' {s | HasDerivAt (f i) 0 s}) ∪
    range fun x => ((P x).1 - c.1) ^ 2 + ((P x).2 - c.2) ^ 2
  have hbad : volume bad = 0 :=
    measure_union_null (measure_iUnion_null fun i =>
      MorsePosition.null_image_of_hasDerivAt_zero fun _ hs => hs)
      ((finite_range _).measure_zero _)
  obtain ⟨q, hq, hqbad⟩ : ∃ q ∈ Ioo (r₀ ^ 2) (r₁ ^ 2), q ∉ bad := by
    by_contra hall
    push Not at hall
    have hle := measure_mono (μ := volume) hall
    rw [hbad, nonpos_iff_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hle
    nlinarith
  have hq₀ : 0 ≤ q := (sq_nonneg r₀).trans hq.1.le
  refine ⟨√q, ⟨?_, ?_⟩, fun i s hs => ?_⟩
  · rw [← Real.sqrt_sq h₀]
    exact Real.sqrt_lt_sqrt (sq_nonneg r₀) hq.1
  · rw [← Real.sqrt_sq (h₀.trans h.le)]
    exact Real.sqrt_lt_sqrt hq₀ hq.2
  rw [Real.sq_sqrt hq₀] at hs
  refine ⟨fun h0 => hqbad (.inl (mem_iUnion.2 ⟨i, s, ?_, hs⟩)), fun j t hst => ?_⟩
  · have hd : HasDerivAt (L.shadow i) (deriv (L.shadow i) s) s :=
      (((contDiff_euclidean.1 (L.smooth i) 0).prodMk
        (contDiff_euclidean.1 (L.smooth i) 1)).differentiable (by simp) s).hasDerivAt
    have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).sub_const c.1
    have h₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).sub_const c.2
    refine ((h₁.pow 2).add (h₂.pow 2)).congr_deriv ?_
    simp only [radialSpeed] at h0
    simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    norm_num
    linear_combination 2 * h0
  · by_contra hne
    obtain ⟨x, hx⟩ := hP i j s t hst hne (mem_univ _)
    exact hqbad (.inr ⟨x, by simpa [hx, f] using hs⟩)

end Canon.Link
