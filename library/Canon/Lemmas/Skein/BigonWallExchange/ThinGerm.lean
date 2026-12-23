/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BandWindow
import Canon.Lemmas.Skein.BigonGermValue
import Canon.Lemmas.Skein.Wall.ThinEnds

/-!
# The thin bands of a germ of a tangle

The thin bands `Skein.thinBand w` of a germ of a tangle, `(s, t) ↦ b (s, w * t)` for a width
`w > 0`, are a germ of a tangle with the same cores and the same tangent planes along them.
For the germs of the thickened strip they have the same values.  This is used to bring a germ
which is known only near its cores, for `|t| ≤ τ`, into the range `|t| ≤ 1/2` which the
transversals of a germ read.

## Main statements

* `Skein.KRel.IsTangleGerm.thinBand`: the thin bands of a germ of a tangle are a germ of a
  tangle.
* `Skein.KRel.IsTangleGerm.isReparam_thinBand`: they are the germ with other parameters.
* `Skein.Bigon.IsGermValue.thinBand`: a value of a germ of the strip is a value of its thin
  bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The differential of a thin band along the strip over `[0, 1]`, at a point of the core, is
the differential of the band after the change of width. -/
theorem mfderivWithin_thinBand_strip {j : Fin m}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ)) (w : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Skein.thinBand w a j) (Icc (0 : ℝ) 1 ×ˢ univ)
        (t, 0) =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  have hp : ((t, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).uniqueMDiffOn _ hp
  have hsub : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆
      widthAffine 0 w ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun q hq => ⟨hq.1, mem_univ _⟩
  have e : widthAffine 0 w (t, 0) = (t, 0) := by simp [widthAffine]
  have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ)
      (widthAffine 0 w (t, 0)) := by
    rw [e]
    exact (ha _ hp).mdifferentiableWithinAt (by simp)
  have hfd := hasFDerivAt_widthAffine 0 w (t, 0)
  have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 w)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) :=
    hfd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hf' : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 w)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hfd.hasFDerivWithinAt.fderivWithin hu.uniqueDiffWithinAt
  have h := mfderivWithin_comp (t, 0) hg hf hsub hu
  rw [hf', e] at h
  exact h

/-- **The thin bands of a germ of a tangle are a germ of a tangle.** -/
theorem IsTangleGerm.thinBand [IsManifold I ∞ S] (h : IsTangleGerm I X c a) {w : ℝ}
    (hw : 0 < w) : IsTangleGerm I X (Skein.thinBand w c) (Skein.thinBand w a) := by
  have happ : ∀ (j : Fin m) (t s : ℝ), Skein.thinBand w a j (t, s) = a j (t, w * s) :=
    fun j t s => thinBand_apply w a j t s
  have hcore : ∀ (j : Fin m) (t : ℝ), Skein.thinBand w a j (t, 0) = a j (t, 0) := fun j t => by
    rw [happ, mul_zero]
  have hccore : ∀ (i : Fin n) (s : ℝ), Skein.thinBand w c i (s, 0) = c i (s, 0) := fun i s => by
    rw [thinBand_apply, mul_zero]
  refine ⟨IsBandGerm.thinBand h.closed hw.ne', fun j => ?_, fun j t ht => ?_,
    fun j j' t ht t' ht' he => ?_, fun i s j t ht => ?_, fun j t ht s => ?_,
    fun j t ht s => ?_, fun j t ht => ?_,
    fun j j' t ht t' ht' hc he => ?_⟩
  · exact (h.contMDiffOn j).comp (contDiff_widthAffine 0 w).contMDiff.contMDiffOn
      fun p hp => ⟨hp.1, mem_univ _⟩
  · rw [mfderivWithin_thinBand_strip (h.contMDiffOn j) w ht]
    exact (h.injective_mfderivWithin j t ht).comp (injective_fderiv_widthAffine hw.ne')
  · rw [hcore, hcore] at he
    exact h.arc_injective j j' t ht t' ht' he
  · rw [hccore, hcore]
    exact h.closed_ne_arc i s j t ht
  · rw [happ]
    exact h.mem_boundary_iff j t ht (w * s)
  · rw [happ, hcore]
    exact h.end_vertical j t ht (w * s)
  · have e : (fun s => (Skein.thinBand w a j (t, s)).2) = fun s => (a j (t, w * s)).2 :=
      funext fun s => by rw [happ]
    rw [e, deriv_comp_mul_left w (fun s => (a j (t, s)).2) 0, mul_zero, smul_eq_mul]
    exact mul_pos hw (h.end_upward j t ht)
  · rw [hcore, hcore] at hc he
    exact h.end_height j j' t ht t' ht' hc he

/-- **The thin bands of a germ of a tangle are the germ with other parameters**: the cores and
the tangent planes along them are the same. -/
theorem IsTangleGerm.isReparam_thinBand [IsManifold I ∞ S] (h : IsTangleGerm I X c a) {w : ℝ}
    (hw : 0 < w) : IsReparam I c a (Skein.thinBand w c) (Skein.thinBand w a) := by
  have hsurj : Function.Surjective
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    rintro ⟨u, v⟩
    refine ⟨(u, v / w), ?_⟩
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', FunLike.coe_smul,
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul]
    rw [mul_div_cancel₀ v hw.ne']
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => id, fun _ => id, fun i => ?_, fun j => ?_⟩
  · refine ⟨contDiff_id, fun s => by simp, Or.inl fun s => rfl, fun s => ⟨?_, ?_⟩⟩
    · show Skein.thinBand w c i (s, 0) = c i (s, 0)
      rw [thinBand_apply, mul_zero]
    · show LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Skein.thinBand w c i)
        (s, 0)).toLinearMap = _
      have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 w) (s, 0) :=
        (hasFDerivAt_widthAffine 0 w (s, 0)).differentiableAt.mdifferentiableAt
      have e : widthAffine 0 w (s, 0) = (s, 0) := by simp [widthAffine]
      have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (widthAffine 0 w (s, 0)) :=
        (h.closed.1 i).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (s, 0) hf' hA
      rw [mfderiv_eq_fderiv, (hasFDerivAt_widthAffine 0 w (s, 0)).fderiv, e] at hcomp
      have hcomp' : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Skein.thinBand w c i) (s, 0) =
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) := hcomp
      rw [hcomp']
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := hsurj z
        exact ⟨x, rfl⟩
  · refine ⟨contDiff_id, fun t => by simp, image_id _, fun t ht => ⟨?_, ?_⟩⟩
    · show Skein.thinBand w a j (t, 0) = a j (t, 0)
      rw [thinBand_apply, mul_zero]
    · show LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Skein.thinBand w a j)
        bandRect (t, 0)).toLinearMap = LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ)
        (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, 0)).toLinearMap
      have hrect : bandRect = (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩ (univ ×ˢ Icc (-1 : ℝ) 1) := by
        ext q
        exact ⟨fun hq => ⟨⟨hq.1, mem_univ _⟩, mem_univ _, hq.2⟩, fun hq => ⟨hq.1.1, hq.2.2⟩⟩
      have hnhds : ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ∈ nhds ((t, 0) : ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
      rw [hrect, mfderivWithin_inter hnhds, mfderivWithin_inter hnhds,
        mfderivWithin_thinBand_strip (h.contMDiffOn j) w ht]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := hsurj z
        exact ⟨x, rfl⟩

end Skein.KRel

namespace Skein.Bigon

open Skein.KRel

variable {n m : ℕ} {R : Type*} [CommRing R] {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **A value of a germ is a value of its thin bands.** -/
theorem IsGermValue.thinBand {w : Rˣ} {b : Bool}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {s t : List ℤˣ} {v : R}
    (hv : IsGermValue w b c a s t v) {η : ℝ} (hη : 0 < η) :
    IsGermValue w b (Skein.thinBand η c) (Skein.thinBand η a) s t v :=
  IsGermValue.of_isReparam hg (hg.thinBand hη) (hg.isReparam_thinBand hη) hv

end Skein.Bigon
