/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.BandGerm

/-!
# Narrowing the bands of a relative framed link

The bands of a relative framed link can be made narrower inside themselves: a closed band
`b i` is replaced by the band `(s, t) ↦ b i (s, c * t)` of width `c ≤ 1`, and a rectangle `a j`
by `(s, t) ↦ a j (s, w j s * t)`, where the width `w j` is a smooth function with values in
`(0, 1]` on `[0, 1]` which is `1` at the two ends, so that the ends of the rectangle are the
same framed points.  The narrower bands parametrise a relative framed link with the same cores,
and the linear change of the widths is an isotopy of bands.

## Main definitions

* `Skein.KRel.narrowArc w a`: the rectangles `a j` with the widths `w j`.

## Main results

* `Skein.KRel.injective_mfderivWithin_comp`: the differential within a set of a composition
  with an immersion of normed spaces is injective.
* `Skein.IsRelLinkParam.narrow`: narrower bands parametrise a relative framed link.
* `Skein.IsRelLinkParam.relBandIsotopic_narrow`: it is joined to the given one by an isotopy of
  bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The rectangles `a j` with the widths `w j`: the point of parameter `(s, t)` is
`a j (s, w j s * t)`. -/
def narrowArc {m : ℕ} (w : Fin m → ℝ → ℝ) (a : Fin m → ℝ × ℝ → W) (j : Fin m) (q : ℝ × ℝ) : W :=
  a j (q.1, w j q.1 * q.2)

omit [TopologicalSpace W] in
/-- The points of the narrower rectangles. -/
theorem narrowArc_apply {m : ℕ} (w : Fin m → ℝ → ℝ) (a : Fin m → ℝ × ℝ → W) (j : Fin m)
    (s t : ℝ) : narrowArc w a j (s, t) = a j (s, w j s * t) := rfl

omit [TopologicalSpace W] in
/-- The width `1` changes nothing. -/
theorem narrowArc_one {m : ℕ} (a : Fin m → ℝ × ℝ → W) : narrowArc (fun _ _ => 1) a = a := by
  funext j q
  simp [narrowArc]

/-- The change of the second variable by a width depending on the first one has, at every
point, the derivative `(x, y) ↦ (x, w' s * t * x + w s * y)`. -/
theorem hasFDerivAt_narrow {w : ℝ → ℝ} (q : ℝ × ℝ) (hw : DifferentiableAt ℝ w q.1) :
    HasFDerivAt (fun q : ℝ × ℝ => ((q.1, w q.1 * q.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((q.2 * deriv w q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          w q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => w q.1)
      (deriv w q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    have := hw.hasDerivAt.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
    refine this.congr_fderiv ?_
    ext <;> simp [mul_comm]
  have h2 := hasFDerivAt_fst.prodMk (h1.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
  refine h2.congr_fderiv ?_
  ext <;> simp [smul_smul, add_comm]

/-- The change of the second variable by a nonzero width is an immersion. -/
theorem injective_fderiv_narrow {w : ℝ → ℝ} (q : ℝ × ℝ) (hw : DifferentiableAt ℝ w q.1)
    (h0 : w q.1 ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => ((q.1, w q.1 * q.2) : ℝ × ℝ)) q) := by
  rw [(hasFDerivAt_narrow q hw).fderiv]
  intro v v' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
  rw [h1] at h2
  exact Prod.ext h1 (mul_left_cancel₀ h0 (add_left_cancel h2))

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The differential within a set `D₁` of a composition `f ∘ ρ`, where `ρ` is a map of normed
spaces which is differentiable with injective derivative at the point and sends `D₁` into a set
`D` on which `f` is smooth, is injective where the differential of `f` within `D` is. -/
theorem injective_mfderivWithin_comp {f : E₂ → W} {D : Set E₂}
    (hf : ContMDiffOn 𝓘(ℝ, E₂) I ∞ f D) {ρ : E₁ → E₂} {D₁ : Set E₁} (hD₁ : UniqueDiffOn ℝ D₁)
    (hmaps : MapsTo ρ D₁ D) {x : E₁} (hx : x ∈ D₁) (hρ : DifferentiableAt ℝ ρ x)
    (hρinj : Function.Injective (fderiv ℝ ρ x))
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, E₂) I f D (ρ x))) :
    Function.Injective (mfderivWithin 𝓘(ℝ, E₁) I (f ∘ ρ) D₁ x) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E₁) D₁ x := (hD₁ x hx).uniqueMDiffWithinAt
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E₂) I f D (ρ x) :=
    (hf (ρ x) (hmaps hx)).mdifferentiableWithinAt (by simp)
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ρ D₁ x :=
    hρ.mdifferentiableAt.mdifferentiableWithinAt
  have hf' : mfderivWithin 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ρ D₁ x = fderiv ℝ ρ x := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hρ.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hD₁ x hx)
  have hcomp := mfderivWithin_comp x hg hfd hmaps hu
  rw [hf'] at hcomp
  rw [hcomp]
  exact hinj.comp hρinj

end KRel

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Narrower bands parametrise a relative framed link.**  If the closed bands of a
parametrisation of a relative framed link are replaced by the bands of width `c ≤ 1` and the
rectangles by the rectangles with smooth widths `w j`, with values in `(0, 1]` on `[0, 1]` and
equal to `1` at the two ends, the result parametrises a relative framed link with the same
framed points. -/
theorem IsRelLinkParam.narrow (h : IsRelLinkParam I N ξ b a) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) {w : Fin m → ℝ → ℝ} (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hw0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < w j s) (hw1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, w j s ≤ 1)
    (hwe : ∀ j, w j 0 = 1 ∧ w j 1 = 1) :
    IsRelLinkParam I N ξ (thinBand c b) (narrowArc w a) := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hba, hbd, hend, hall⟩ := h
  have habs : ∀ t : ℝ, |t| ≤ 1 → |c * t| ≤ 1 := fun t ht => by
    rw [abs_mul, abs_of_pos hc0]
    exact (mul_le_of_le_one_right hc0.le ht).trans hc1
  have hmaps : ∀ j, MapsTo (fun q : ℝ × ℝ => ((q.1, w j q.1 * q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro j ⟨s, t⟩ ⟨hs, ht⟩
    refine ⟨hs, abs_le.1 ?_⟩
    rw [abs_mul, abs_of_pos (hw0 j s hs)]
    exact (mul_le_of_le_one_right (hw0 j s hs).le (abs_le.2 ht)).trans (hw1 j s hs)
  have hρ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, w j q.1 * q.2) : ℝ × ℝ) := fun j =>
    contDiff_fst.prodMk (((hw j).comp contDiff_fst).mul contDiff_snd)
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  refine ⟨hb.thinBand hc0 hc1, fun i s t ht => ?_, fun j => ?_, fun j p hp => ?_,
    fun j j' p hp p' hp' heq => ?_, fun i j s t ht p hp => ?_, fun j p hp => ?_, fun j => ?_,
    fun i => ?_⟩
  · rw [thinBand_apply]
    exact hbN i s (c * t) (habs t ht)
  · exact (hsm j).comp (hρ j).contMDiff.contMDiffOn (hmaps j)
  · have hwd : DifferentiableAt ℝ (w j) p.1 := ((hw j).differentiable (by simp)).differentiableAt
    exact injective_mfderivWithin_comp (hsm j) hD (hmaps j) hp
      ((hρ j).differentiable (by simp)).differentiableAt
      (injective_fderiv_narrow p hwd (hw0 j p.1 hp.1).ne') (himm j _ (hmaps j hp))
  · obtain ⟨hjj, hpp⟩ := hinj j j' _ (hmaps j hp) _ (hmaps j' hp') heq
    subst hjj
    refine ⟨rfl, ?_⟩
    have hpp' : ((p.1, w j p.1 * p.2) : ℝ × ℝ) = (p'.1, w j p'.1 * p'.2) := hpp
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpp'
    rw [← h1] at h2
    exact Prod.ext h1 (mul_left_cancel₀ (hw0 j p.1 hp.1).ne' h2)
  · rw [thinBand_apply]
    exact hba i j s (c * t) (habs t ht) _ (hmaps j hp)
  · exact hbd j _ (hmaps j hp)
  · obtain ⟨i, i', hii⟩ := hend j
    refine ⟨i, i', fun t ht => ?_⟩
    rw [narrowArc_apply, narrowArc_apply, (hwe j).1, (hwe j).2, one_mul]
    exact hii t ht
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, ?_⟩
    rw [narrowArc_apply, narrowArc_apply, mul_zero, mul_zero]
    exact hj

/-- **Narrowing the bands is an isotopy.**  The relative framed link swept out by narrower
bands (closed bands of width `c ≤ 1`, rectangles with smooth widths `w j` with values in
`(0, 1]` on `[0, 1]`, equal to `1` at the two ends) is joined to the given one by an isotopy of
bands: the widths change linearly. -/
theorem IsRelLinkParam.relBandIsotopic_narrow (h : IsRelLinkParam I N ξ b a) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {w : Fin m → ℝ → ℝ} (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hw0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < w j s) (hw1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, w j s ≤ 1)
    (hwe : ∀ j, w j 0 = 1 ∧ w j 1 = 1) :
    Directed.RelBandIsotopic I N ξ (bandSet b ∪ arcSet a)
      (bandSet (thinBand c b) ∪ arcSet (narrowArc w a)) := by
  -- the time, clamped to `[0, 1]`
  set φ : ℝ → ℝ := Real.smoothTransition with hφ
  have hφsm : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφ0 : ∀ u, 0 ≤ φ u := Real.smoothTransition.nonneg
  have hφ1 : ∀ u, φ u ≤ 1 := Real.smoothTransition.le_one
  have hconv : ∀ (u x : ℝ), 0 < x → x ≤ 1 → 0 < (1 - φ u) + φ u * x ∧ (1 - φ u) + φ u * x ≤ 1 := by
    intro u x hx0 hx1
    constructor
    · rcases (hφ0 u).eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 hx0
        linarith [hφ1 u]
    · have := mul_le_mul_of_nonneg_left hx1 (hφ0 u)
      linarith
  refine ⟨n, m, fun u => thinBand ((1 - φ u) + φ u * c) b,
    fun u => narrowArc (fun j s => (1 - φ u) + φ u * w j s) a, fun i => ?_, fun j => ?_,
    fun u _ => ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        ((p.2.1, ((1 - φ p.1) + φ p.1 * c) * p.2.2) : ℝ × ℝ) :=
      contDiff_snd.fst.prodMk (((contDiff_const.sub (hφsm.comp contDiff_fst)).add
        ((hφsm.comp contDiff_fst).mul contDiff_const)).mul contDiff_snd.snd)
    have h2 : (fun p : ℝ × ℝ × ℝ => thinBand ((1 - φ p.1) + φ p.1 * c) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => ((p.2.1, ((1 - φ p.1) + φ p.1 * c) * p.2.2) : ℝ × ℝ) := by
      funext p
      simp [thinBand, widthAffine]
    rw [h2]
    exact (h.1.1 i).comp h1.contMDiff
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        ((p.2.1, ((1 - φ p.1) + φ p.1 * w j p.2.1) * p.2.2) : ℝ × ℝ) :=
      contDiff_snd.fst.prodMk (((contDiff_const.sub (hφsm.comp contDiff_fst)).add
        ((hφsm.comp contDiff_fst).mul ((hw j).comp contDiff_snd.fst))).mul contDiff_snd.snd)
    have h2 : MapsTo (fun p : ℝ × ℝ × ℝ =>
        ((p.2.1, ((1 - φ p.1) + φ p.1 * w j p.2.1) * p.2.2) : ℝ × ℝ))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      rintro ⟨u, s, t⟩ ⟨-, hs, ht⟩
      obtain ⟨h3, h4⟩ := hconv u (w j s) (hw0 j s hs) (hw1 j s hs)
      refine ⟨hs, abs_le.1 ?_⟩
      rw [abs_mul, abs_of_pos h3]
      exact (mul_le_of_le_one_right h3.le (abs_le.2 ht)).trans h4
    exact (h.2.2.1 j).comp h1.contMDiff.contMDiffOn h2
  · refine h.narrow (hconv u c hc0 hc1).1 (hconv u c hc0 hc1).2 (fun j => ?_)
      (fun j s hs => (hconv u _ (hw0 j s hs) (hw1 j s hs)).1)
      (fun j s hs => (hconv u _ (hw0 j s hs) (hw1 j s hs)).2) (fun j => ?_)
    · exact contDiff_const.add (contDiff_const.mul (hw j))
    · rw [(hwe j).1, (hwe j).2]
      constructor <;> ring
  · have h0 : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    simp only [h0, sub_zero, zero_mul, add_zero, thinBand_one]
    rw [narrowArc_one]
  · have h1 : φ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    simp only [h1, sub_self, one_mul, zero_add]

end Skein
