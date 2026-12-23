/-
What a family of vertical bands says about its curves and heights.
-/
import Canon.Skein.BoundaryTangle
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# The curves and heights of vertical bands

The vertical bands `Skein.verticalBand (γ i) (h i) (r i) : (t, s) ↦ (γ i t, h i t + r i * s)`
over immersed closed curves of a surface, with heights that separate the curves wherever they
meet, form a family of bands (`Skein.isBandFamily_verticalBand`).  This file proves the converse:
a family of bands of this form has smooth immersed curves of period `1`, smooth heights of period
`1`, and heights which differ by more than the half-widths wherever two strands lie over the same
point.

## Main statements

* `Skein.IsBandFamily.of_verticalBand`: the curves, heights and half-widths of a family of
  vertical bands.
* `Skein.IsTangleParam.of_verticalBand`: the curve, height and half-width of a vertical knot, a
  boundary tangle which is a single vertical band.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- **The data of a family of vertical bands.**  If the vertical bands over the curves `γ i` with
the heights `h i` and the half-widths `r i` form a family of bands, then the curves are smooth
immersed closed curves of period `1` in the interior of the surface, the heights are smooth of
period `1`, no half-width is zero, and whenever two parameters give the same point of the
surface, either they are parameters of the same curve differing by an integer, or the heights
there differ by more than `|r i| + |r j|`.  This is the converse of
`Skein.isBandFamily_verticalBand`. -/
theorem IsBandFamily.of_verticalBand {n : ℕ} {γ : Fin n → ℝ → F} {h : Fin n → ℝ → ℝ}
    {r : Fin n → ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (h i) (r i)) :
    (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) ∧ (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ i, Periodic (γ i) 1) ∧ (∀ i, Periodic (h i) 1) ∧ (∀ i, r i ≠ 0) ∧
      (∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0) ∧
      (∀ i j t t', γ i t = γ j t' →
        (i = j ∧ ∃ k : ℤ, t' = t + k) ∨ |r i| + |r j| < |h i t - h j t'|) ∧
      ∀ i t, I.IsInteriorPoint (γ i t) := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hb
  have hzero : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (t, (0 : ℝ))) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) := fun i => ((hsm i).comp hzero).fst
  have hh : ∀ i, ContDiff ℝ ∞ (h i) := fun i => by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => h i t + r i * 0) := ((hsm i).comp hzero).snd
    simpa using contMDiff_iff_contDiff.1 h1
  -- the differential of the `i`-th band at a point of its middle curve
  have hd : ∀ i t, Injective
      (((mfderiv 𝓘(ℝ, ℝ) I (γ i) t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (deriv (h i) t • ContinuousLinearMap.fst ℝ ℝ ℝ +
          r i • ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun i t => by
    have h1 := himm i t 0 (by simp)
    rwa [mfderiv_verticalBand (r i) (p := (t, 0)) ((hγ i).mdifferentiableAt (by simp))
      ((hh i).differentiable (by simp) _)] at h1
  have hr : ∀ i, r i ≠ 0 := fun i hri => by
    have h1 : ((0 : ℝ), (1 : ℝ)) = (0, 0) := hd i 0 (Prod.ext rfl (by simp [hri]))
    simp at h1
  refine ⟨hγ, hh, fun i t => congrArg Prod.fst (hper i t 0), fun i t => ?_, hr, fun i t h0 => ?_,
    fun i j t t' htt' => ?_, fun i t => isInteriorPoint_prod_real_iff.1 (hint i t 0 (by simp))⟩
  · simpa using congrArg Prod.snd (hper i t 0)
  · have h1 : (r i, -deriv (h i) t) = ((0 : ℝ), (0 : ℝ)) := hd i t (Prod.ext
      (by
        show mfderiv 𝓘(ℝ, ℝ) I (γ i) t (r i) = mfderiv 𝓘(ℝ, ℝ) I (γ i) t 0
        rw [h0]
        rfl)
      (by
        show deriv (h i) t * r i + r i * -deriv (h i) t = deriv (h i) t * 0 + r i * 0
        ring))
    exact hr i (congrArg Prod.fst h1)
  · by_contra hcon
    rw [not_or, not_lt] at hcon
    obtain ⟨hcon1, hcon2⟩ := hcon
    -- two points of the bands over the common point at the same height
    have hpos : 0 < |r i| + |r j| := by
      have := abs_pos.2 (hr i)
      have := abs_nonneg (r j)
      linarith
    set c : ℝ := (h j t' - h i t) / (|r i| + |r j|) with hc
    have hc1 : |c| ≤ 1 := by
      rw [hc, abs_div, abs_of_pos hpos, div_le_one hpos, abs_sub_comm]
      exact hcon2
    have hs : ∀ x : ℝ, x ≠ 0 → |(SignType.sign x : ℝ) * c| ≤ 1 := fun x hx => by
      rw [abs_mul]
      rcases lt_or_gt_of_ne hx with hx | hx
      · simpa [sign_neg hx] using hc1
      · simpa [sign_pos hx] using hc1
    have hs' : |-((SignType.sign (r j) : ℝ) * c)| ≤ 1 := by
      rw [abs_neg]
      exact hs _ (hr j)
    have heq : verticalBand (γ i) (h i) (r i) (t, SignType.sign (r i) * c) =
        verticalBand (γ j) (h j) (r j) (t', -(SignType.sign (r j) * c)) := by
      refine Prod.ext htt' ?_
      show h i t + r i * (SignType.sign (r i) * c) = h j t' + r j * -(SignType.sign (r j) * c)
      have e1 : r i * (SignType.sign (r i) * c) = |r i| * c := by
        rw [← mul_assoc, self_mul_sign]
      have e2 : r j * -(SignType.sign (r j) * c) = -(|r j| * c) := by
        rw [mul_neg, ← mul_assoc, self_mul_sign]
      have e3 : (|r i| + |r j|) * c = h j t' - h i t := by
        rw [hc]
        field_simp
      rw [e1, e2]
      linarith
    obtain ⟨hij, -, hk⟩ := hinj i j t _ t' _ (hs _ (hr i)) hs' heq
    exact hcon1 ⟨hij, hk⟩

/-- **The data of a vertical knot.**  If the vertical band over the curve `γ` with the height
`h` and the half-width `r` alone parametrises a boundary tangle, then `γ` is a smooth immersed
closed curve of period `1` in the interior of the surface, `h` is smooth of period `1`, `r` is
not zero, and the heights of two parameters of one point of the curve which are not congruent
modulo `1` differ by more than `2 * |r|`. -/
theorem IsTangleParam.of_verticalBand {X : Set F} {γ : ℝ → F} {h : ℝ → ℝ} {r : ℝ}
    (hT : IsTangleParam I X (fun _ : Fin 1 => verticalBand γ h r) (fun j : Fin 0 => j.elim0)) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ContDiff ℝ ∞ h ∧ Periodic γ 1 ∧ Periodic h 1 ∧ r ≠ 0 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧
      (∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨ 2 * |r| < |h s - h s'|) ∧
      ∀ t, I.IsInteriorPoint (γ t) := by
  obtain ⟨hγ, hh, hγp, hhp, hr, himm, hsep, hint⟩ :=
    IsBandFamily.of_verticalBand (γ := fun _ : Fin 1 => γ) (h := fun _ => h) (r := fun _ => r)
      hT.1.1
  refine ⟨hγ 0, hh 0, hγp 0, hhp 0, hr 0, himm 0, fun s s' hss' => ?_, hint 0⟩
  rcases hsep 0 0 s s' hss' with ⟨-, hk⟩ | hlt
  · exact Or.inl hk
  · exact Or.inr (by linarith)

end Skein
