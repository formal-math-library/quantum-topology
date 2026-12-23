/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.Subbands
import Canon.Lemmas.Skein.SameBands.NormalizedLift
import Canon.Lemmas.Skein.MoebiusTwist

/-!
# Two parametrisations of one annulus: from one core band to the other

Let the band `b' i'` of a family of annuli be, as a set, the band `b i` of another family.  The
band of width `c'` about the core of `b' i'` is joined to the band of width `c` about the core of
`b i` by a smooth family of embedded annuli inside the common band
(`Skein.IsBandFamily.exists_annulus_junction`).  All maps of the family are smooth on the whole
plane, as the definition of a family of annuli asks; this is why the family is not simply the
second parametrisation after a narrowing of the change of parameters, which is smooth only on
the closed strip.  The family has three stages:

* in the parametrisation `b' i'` the band about the core is moved to a thin band about a level
  near the upper edge (`Skein.KRel.liftLevel`);
* there the change of parameters maps the levels to graphs over the length variable of `b i`,
  stacked in the order of the levels, and the thin band is moved vertically to the band about the
  core of `b i` (`Skein.KRel.levelStraighten`);
* the points are moved along the levels until the length variable is that of `b i`, up to its
  direction (`Skein.KRel.levelSlide`).

## Main results

* `Skein.IsBandFamily.exists_annulus_junction`: the family of annuli from the core band of one
  parametrisation to the core band of the other, which it reaches in the form
  `(s, t) ↦ b i (κ * s, e * (c * t))` for two signs `κ` and `e`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

/-- Reading the first variable modulo `2π` instead of modulo `1` does not change a band. -/
theorem band_comp_div_two_pi {X : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → X) (i : Fin n) :
    band (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) i = band b i := by
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1 / (2 * Real.pi), p.2), ⟨mem_univ _, hp.2⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(2 * Real.pi * p.1, p.2), ⟨mem_univ _, hp.2⟩, ?_⟩
    change b i (2 * Real.pi * p.1 / (2 * Real.pi), p.2) = b i p
    rw [mul_div_cancel_left₀ _ hpi]

/-- The band `b i` of width `c`, run through in either direction and with either side up, sweeps
out the band of width `c` about the core of `b i`. -/
theorem image_strip_comp_sign {X : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → X) (i : Fin n) (c : ℝ)
    {κ e : ℝ}
    (hκ : κ = 1 ∨ κ = -1) (he : e = 1 ∨ e = -1) :
    (fun p : ℝ × ℝ => b i (κ * p.1, e * (c * p.2))) '' (univ ×ˢ Icc (-1 : ℝ) 1) =
      Skein.thinBand c b i '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
  have hee : e * e = 1 := by rcases he with h1 | h1 <;> rw [h1] <;> norm_num
  have hκκ : κ * κ = 1 := by rcases hκ with h1 | h1 <;> rw [h1] <;> norm_num
  have habse : ∀ t : ℝ, |e * t| = |t| := by
    intro t
    rcases he with h1 | h1 <;> rw [h1] <;> simp
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(κ * p.1, e * p.2), ⟨mem_univ _, abs_le.1 ((habse p.2).trans_le (abs_le.2 hp.2))⟩, ?_⟩
    rw [thinBand_apply, mul_left_comm]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(κ * q.1, e * q.2), ⟨mem_univ _, abs_le.1 ((habse q.2).trans_le (abs_le.2 hq.2))⟩, ?_⟩
    change b i (κ * (κ * q.1), e * (c * (e * q.2))) = Skein.thinBand c b i q
    rw [← mul_assoc, hκκ, one_mul, mul_left_comm e c, ← mul_assoc e e, hee, one_mul]
    exact (thinBand_apply c b i q.1 q.2).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W}

/-- **Reading a band through a map of the strip.**  Let `G` be a smooth map of the plane which
commutes with the translations by the integer multiples of `2π` along the strip, maps the closed
strip `ℝ × [-1, 1]` into itself, is injective on it and has an injective derivative at its points.
A band `b i` of a family of annuli, reflected by the signs `κ` and `e`, after `G` is an embedded
annulus inside the band. -/
theorem IsBandFamily.isAnnulusIn_comp_stripMap (hb : IsBandFamily I b) (i : Fin n)
    {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ (k : ℤ) (p : ℝ × ℝ),
      G (p.1 + k * (2 * Real.pi), p.2) = ((G p).1 + k * (2 * Real.pi), (G p).2))
    (hmem : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → |(G p).2| ≤ 1)
    (hd : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → Injective (fderiv ℝ G p))
    (hinj : ∀ p p' : ℝ × ℝ, |p.2| ≤ 1 → |p'.2| ≤ 1 → G p = G p' → p = p')
    {κ e : ℝ} (hκ : κ = 1 ∨ κ = -1) (he : e = 1 ∨ e = -1) :
    IsAnnulusIn I (band b i) fun p : ℝ × ℝ =>
      b i (κ / (2 * Real.pi) * (G (2 * Real.pi * p.1, p.2)).1,
        e * (G (2 * Real.pi * p.1, p.2)).2) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi' : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
  have hκ0 : κ ≠ 0 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  have he0 : e ≠ 0 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hκκ : κ * κ = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  have hκint : ∃ k : ℤ, κ = k := by
    rcases hκ with h | h
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num⟩
  have habs : ∀ {p : ℝ × ℝ}, |p.2| ≤ 1 → |e * (G (2 * Real.pi * p.1, p.2)).2| ≤ 1 := by
    intro p hp
    have h1 := hmem (2 * Real.pi * p.1, p.2) hp
    rcases he with h | h <;> rw [h]
    · simpa using h1
    · simpa using h1
  -- the two linear changes of variables
  set L₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL₁
  set L₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((κ / (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (e • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL₂
  have hL₁app : ∀ q : ℝ × ℝ, L₁ q = (2 * Real.pi * q.1, q.2) := fun q => rfl
  have hL₂app : ∀ q : ℝ × ℝ, L₂ q = (κ / (2 * Real.pi) * q.1, e * q.2) := fun q => rfl
  have hL₁inj : Injective L₁ := by
    intro q q' hqq
    rw [hL₁app, hL₁app] at hqq
    exact Prod.ext (mul_left_cancel₀ hpi' (Prod.mk.inj hqq).1) (Prod.mk.inj hqq).2
  have hL₂inj : Injective L₂ := by
    intro q q' hqq
    rw [hL₂app, hL₂app] at hqq
    exact Prod.ext (mul_left_cancel₀ (div_ne_zero hκ0 hpi') (Prod.mk.inj hqq).1)
      (mul_left_cancel₀ he0 (Prod.mk.inj hqq).2)
  refine ⟨fun s t => ?_, fun s t ht => ?_, fun s t s' t' ht ht' h => ?_, fun s t ht => ?_⟩
  · -- the period
    have h1 := hper 1 (2 * Real.pi * s, t)
    simp only [Int.cast_one, one_mul] at h1
    obtain ⟨k, hk⟩ := hκint
    change b i (κ / (2 * Real.pi) * (G (2 * Real.pi * (s + 1), t)).1, _) =
      b i (κ / (2 * Real.pi) * (G (2 * Real.pi * s, t)).1, _)
    rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, h1]
    have h2 : κ / (2 * Real.pi) * ((G (2 * Real.pi * s, t)).1 + 2 * Real.pi) =
        κ / (2 * Real.pi) * (G (2 * Real.pi * s, t)).1 + (k : ℝ) := by
      rw [← hk]
      field_simp
    rw [h2]
    exact hb.apply_add_int i _ _ k
  · -- the differential
    have hG' : HasFDerivAt (fun p : ℝ × ℝ => L₂ (G (L₁ p)))
        (L₂.comp ((fderiv ℝ G (L₁ (s, t))).comp L₁)) (s, t) :=
      L₂.hasFDerivAt.comp (s, t)
        ((hG.differentiable (by simp) _).hasFDerivAt.comp (s, t) L₁.hasFDerivAt)
    have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ => L₂ (G (L₁ p))) (s, t) :=
      hG'.differentiableAt.mdifferentiableAt
    have hbd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (L₂ (G (L₁ (s, t)))) :=
      (hb.1 i).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (s, t) hbd hGd
    rw [mfderiv_eq_fderiv, hG'.fderiv] at hcomp
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i ∘ fun p : ℝ × ℝ => L₂ (G (L₁ p))) (s, t))
    rw [hcomp]
    have hstr : Injective (fderiv ℝ G (L₁ (s, t))) := hd (L₁ (s, t)) ht
    have hbinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (L₂ (G (L₁ (s, t))))) :=
      hb.2.2.1 i _ _ (habs (p := (s, t)) ht)
    exact hbinj.comp (hL₂inj.comp (hstr.comp hL₁inj))
  · -- injectivity
    obtain ⟨-, h2, k, hk⟩ := hb.2.2.2.1 i i _ _ _ _ (habs (p := (s, t)) ht)
      (habs (p := (s', t')) ht') h
    have h2' : (G (2 * Real.pi * s, t)).2 = (G (2 * Real.pi * s', t')).2 :=
      mul_left_cancel₀ he0 h2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, κ * (k : ℝ) = m := by
      rcases hκ with h1 | h1
      · exact ⟨k, by rw [h1, one_mul]⟩
      · exact ⟨-k, by rw [h1]; push_cast; ring⟩
    have h3 : (G (2 * Real.pi * s', t')).1 = (G (2 * Real.pi * s, t)).1 + m * (2 * Real.pi) := by
      have h4 : κ * (κ / (2 * Real.pi) * (G (2 * Real.pi * s', t')).1) =
          κ * (κ / (2 * Real.pi) * (G (2 * Real.pi * s, t)).1 + k) := by
        rw [hk]
      have h5 : κ * (κ / (2 * Real.pi) * (G (2 * Real.pi * s', t')).1) =
          (G (2 * Real.pi * s', t')).1 / (2 * Real.pi) := by
        rw [← mul_assoc, ← mul_div_assoc, hκκ, one_div, inv_mul_eq_div]
      have h6 : κ * (κ / (2 * Real.pi) * (G (2 * Real.pi * s, t)).1 + k) =
          (G (2 * Real.pi * s, t)).1 / (2 * Real.pi) + m := by
        rw [mul_add, ← mul_assoc, ← mul_div_assoc, hκκ, one_div, inv_mul_eq_div, hm]
      rw [h5, h6] at h4
      field_simp at h4
      linarith
    have h7 := hper m (2 * Real.pi * s, t)
    simp only at h7
    have h8 : G (2 * Real.pi * s', t') = G (2 * Real.pi * s + m * (2 * Real.pi), t) := by
      rw [h7]
      exact Prod.ext h3 h2'.symm
    have h9 := hinj (2 * Real.pi * s', t') (2 * Real.pi * s + m * (2 * Real.pi), t) ht' ht h8
    have h10 : 2 * Real.pi * s' = 2 * Real.pi * s + m * (2 * Real.pi) := congrArg Prod.fst h9
    have h11 : t' = t := congrArg Prod.snd h9
    refine ⟨h11.symm, m, ?_⟩
    have h12 : 2 * Real.pi * s' = 2 * Real.pi * (s + m) := by rw [h10]; ring
    exact mul_left_cancel₀ hpi' h12
  · exact ⟨_, ⟨mem_univ _, abs_le.1 (habs (p := (s, t)) ht)⟩, rfl⟩

/-- **The second stage.**  Let `ψ` be a strip immersion commuting with the translation by `2π`
and `η` the height of a collar of graphs of its upper edge.  A band `b i` of a family of annuli,
reflected by the signs `κ` and `e`, after the vertical straightening `Skein.KRel.levelStraighten` is
an embedded annulus inside the band. -/
theorem IsBandFamily.isAnnulusIn_levelStraighten (hb : IsBandFamily I b) (i : Fin n)
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : IsStripImmersion ψ)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, p.2) = ((ψ p).1 + 2 * Real.pi, (ψ p).2))
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hcol : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 ∧
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 *
            (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).2 -
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).1 *
            (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).2)
    {κ e : ℝ} (hκ : κ = 1 ∨ κ = -1) (he : e = 1 ∨ e = -1) {c v : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IsAnnulusIn I (band b i) fun p : ℝ × ℝ =>
      b i (κ / (2 * Real.pi) * (levelStraighten ψ η c v (2 * Real.pi * p.1, p.2)).1,
        e * (levelStraighten ψ η c v (2 * Real.pi * p.1, p.2)).2) :=
  hb.isAnnulusIn_comp_stripMap i
    ((contDiff_levelStraighten hψ hη hη1 c).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => (v, p)))
    (fun k p => levelStraighten_add_int_mul hη hη1 hper c v k p)
    (fun _ hp => abs_levelStraighten_snd_le hψ hη hη1 hc.le hc1 hv hp)
    (fun _ hp => injective_fderiv_levelStraighten hψ hη hη1 hcol hc hv hp)
    (fun _ _ hp hp' h => levelStraighten_injective hψ Real.two_pi_pos hper hη hη1
      (fun u hu s => (hcol u hu s).1) hc hv hp hp' h)
    hκ he

/-- **The third stage.**  In the setting of the second stage, the band `b i` reflected by the
signs `κ` and `e`, after the slide along the levels `Skein.KRel.levelSlide`, is an embedded annulus
inside the band. -/
theorem IsBandFamily.isAnnulusIn_levelSlide (hb : IsBandFamily I b) (i : Fin n)
    {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : IsStripImmersion ψ)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, p.2) = ((ψ p).1 + 2 * Real.pi, (ψ p).2))
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1)
    {κ e : ℝ} (hκ : κ = 1 ∨ κ = -1) (he : e = 1 ∨ e = -1) {c v : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IsAnnulusIn I (band b i) fun p : ℝ × ℝ =>
      b i (κ / (2 * Real.pi) * (levelSlide ψ η c v (2 * Real.pi * p.1, p.2)).1,
        e * (levelSlide ψ η c v (2 * Real.pi * p.1, p.2)).2) :=
  hb.isAnnulusIn_comp_stripMap i
    ((contDiff_levelSlide hψ hη hη1 c).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => (v, p)))
    (fun k p => levelSlide_add_int_mul hη hη1 hper c v k p)
    (fun p hp => by
      change |c * p.2| ≤ 1
      rw [abs_mul, abs_of_pos hc]
      exact (mul_le_of_le_one_right hc.le hp).trans hc1)
    (fun _ hp => injective_fderiv_levelSlide hψ hη hη1 hA hc.ne' hv hp)
    (fun _ _ _ _ h => levelSlide_injective hψ hη hη1 hA hc.ne' hv h)
    hκ he

variable [T2Space W] [IsManifold I ∞ W]

/-- **The junction of two parametrisations of an annulus.**  Let the band `b' i'` of a family of
annuli be, as a set, the band `b i` of another family.  There is a family of maps `β u`, smooth
jointly in `u` and the point of the plane, each parametrising for `0 ≤ u ≤ 1` an embedded annulus
inside the common band, which starts at the band of width `c'` about the core of `b' i'` and
ends at the band of width `c` about the core of `b i`, run through in one of the two directions
and with one of its two sides up: `β 1 (s, t) = b i (κ * s, e * (c * t))` for two signs `κ` and
`e`. -/
theorem IsBandFamily.exists_annulus_junction (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    {i : Fin n} {i' : Fin n'} (h : band b' i' = band b i) {c c' : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hc' : 0 < c') (hc1' : c' ≤ 1) :
    ∃ (κ e : ℝ) (β : ℝ → ℝ × ℝ → W), (κ = 1 ∨ κ = -1) ∧ (e = 1 ∨ e = -1) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => β q.1 q.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsAnnulusIn I (band b i) (β u)) ∧ β 0 = Skein.thinBand c' b' i' ∧
      ∀ p : ℝ × ℝ, β 1 p = b i (κ * p.1, e * (c * p.2)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi' : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
  have hB := hb.isTwistedBandFamily
  have hB' := hb'.isTwistedBandFamily
  have hband : band (fun i (x : ℝ × ℝ) => b' i (x.1 / (2 * Real.pi), x.2)) i' =
      band (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) i := by
    rw [band_comp_div_two_pi, band_comp_div_two_pi, h]
  obtain ⟨κ, e, ψ, hκ, he, hψ, hlift, hequi⟩ := hB'.exists_isStripImmersion hB hband
  -- the bands are annuli: going once around is a translation
  have hwind : windSign (fun i (x : ℝ × ℝ) => b' i (x.1 / (2 * Real.pi), x.2)) i' 1 = 1 := by
    unfold windSign
    rw [if_pos]
    intro s u
    change b' i' ((s + 2 * Real.pi) / (2 * Real.pi), u) = b' i' (s / (2 * Real.pi), u)
    rw [add_div, div_self hpi']
    exact hb'.2.1 i' _ u
  have hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, p.2) = ((ψ p).1 + 2 * Real.pi, (ψ p).2) := by
    intro p hp
    have h1 := hequi p hp
    rwa [hwind, one_mul, one_mul] at h1
  have hlift' : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      b i (κ * (ψ p).1 / (2 * Real.pi), e * (ψ p).2) = b' i' (p.1 / (2 * Real.pi), p.2) :=
    hlift
  obtain ⟨η, hη, hη1, hcol⟩ := hψ.exists_graph_collar hpi hper
  have hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 := fun u hu s =>
    (hcol u hu s).1
  have hφ : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hφsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  -- the three stages
  set S₁ : ℝ → ℝ × ℝ → W := fun u p =>
    b' i' (liftLevel η c' (Real.smoothTransition (5 * u)) p) with hS₁
  set S₂ : ℝ → ℝ × ℝ → W := fun u p =>
    b i (κ / (2 * Real.pi) *
        (levelStraighten ψ η c (Real.smoothTransition (5 * u - 2)) (2 * Real.pi * p.1, p.2)).1,
      e * (levelStraighten ψ η c (Real.smoothTransition (5 * u - 2)) (2 * Real.pi * p.1, p.2)).2)
    with hS₂
  set S₃ : ℝ → ℝ × ℝ → W := fun u p =>
    b i (κ / (2 * Real.pi) *
        (levelSlide ψ η c (Real.smoothTransition (5 * u - 4)) (2 * Real.pi * p.1, p.2)).1,
      e * (levelSlide ψ η c (Real.smoothTransition (5 * u - 4)) (2 * Real.pi * p.1, p.2)).2)
    with hS₃
  have hS₁sm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => S₁ q.1 q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        liftLevel η c' (Real.smoothTransition (5 * q.1)) q.2 :=
      (contDiff_liftLevel η c').comp
        ((hφsm.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    exact (hb'.1 i').comp h1.contMDiff
  have hS₂sm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => S₂ q.1 q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        levelStraighten ψ η c (Real.smoothTransition (5 * q.1 - 2)) (2 * Real.pi * q.2.1, q.2.2) :=
      (contDiff_levelStraighten hψ hη hη1 c).comp
        ((hφsm.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
          ((contDiff_const.mul contDiff_snd.fst).prodMk contDiff_snd.snd))
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (κ / (2 * Real.pi) * (levelStraighten ψ η c (Real.smoothTransition (5 * q.1 - 2))
            (2 * Real.pi * q.2.1, q.2.2)).1,
          e * (levelStraighten ψ η c (Real.smoothTransition (5 * q.1 - 2))
            (2 * Real.pi * q.2.1, q.2.2)).2) :=
      (contDiff_const.mul h1.fst).prodMk (contDiff_const.mul h1.snd)
    exact (hb.1 i).comp h2.contMDiff
  have hS₃sm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => S₃ q.1 q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        levelSlide ψ η c (Real.smoothTransition (5 * q.1 - 4)) (2 * Real.pi * q.2.1, q.2.2) :=
      (contDiff_levelSlide hψ hη hη1 c).comp
        ((hφsm.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
          ((contDiff_const.mul contDiff_snd.fst).prodMk contDiff_snd.snd))
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (κ / (2 * Real.pi) * (levelSlide ψ η c (Real.smoothTransition (5 * q.1 - 4))
            (2 * Real.pi * q.2.1, q.2.2)).1,
          e * (levelSlide ψ η c (Real.smoothTransition (5 * q.1 - 4))
            (2 * Real.pi * q.2.1, q.2.2)).2) :=
      (contDiff_const.mul h1.fst).prodMk (contDiff_const.mul h1.snd)
    exact (hb.1 i).comp h2.contMDiff
  -- consecutive stages agree while the first has ended and the second has not begun
  have hmid₁ : ∀ u ∈ Icc (1 / 5 : ℝ) (2 / 5), S₁ u = S₂ u := by
    intro u hu
    funext p
    have h1 : Real.smoothTransition (5 * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hu.1])
    have h2 : Real.smoothTransition (5 * u - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
    have h3 := hlift' (2 * Real.pi * p.1, topLevel η p.2) (abs_topLevel_lt hη hη1 p.2).le
    rw [mul_div_cancel_left₀ _ hpi', mul_div_right_comm] at h3
    change b' i' (liftLevel η c' (Real.smoothTransition (5 * u)) p) =
      b i (κ / (2 * Real.pi) *
        (levelStraighten ψ η c (Real.smoothTransition (5 * u - 2)) (2 * Real.pi * p.1, p.2)).1,
      e * (levelStraighten ψ η c (Real.smoothTransition (5 * u - 2)) (2 * Real.pi * p.1, p.2)).2)
    rw [h1, h2, liftLevel_one, levelStraighten_zero]
    exact h3.symm
  have hmid₂ : ∀ u ∈ Icc (3 / 5 : ℝ) (4 / 5), S₂ u = S₃ u := by
    intro u hu
    funext p
    have h1 : Real.smoothTransition (5 * u - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hu.1])
    have h2 : Real.smoothTransition (5 * u - 4) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
    change b i (κ / (2 * Real.pi) *
        (levelStraighten ψ η c (Real.smoothTransition (5 * u - 2)) (2 * Real.pi * p.1, p.2)).1,
      e * (levelStraighten ψ η c (Real.smoothTransition (5 * u - 2)) (2 * Real.pi * p.1, p.2)).2) =
      b i (κ / (2 * Real.pi) *
        (levelSlide ψ η c (Real.smoothTransition (5 * u - 4)) (2 * Real.pi * p.1, p.2)).1,
      e * (levelSlide ψ η c (Real.smoothTransition (5 * u - 4)) (2 * Real.pi * p.1, p.2)).2)
    rw [h1, h2, levelStraighten_one, levelSlide_zero]
  set β : ℝ → ℝ × ℝ → W := fun u =>
    if u < 3 / 10 then S₁ u else if u < 7 / 10 then S₂ u else S₃ u with hβ
  have hβ₁ : ∀ u : ℝ, u < 2 / 5 → β u = S₁ u := by
    intro u hu
    change (if u < 3 / 10 then S₁ u else if u < 7 / 10 then S₂ u else S₃ u) = S₁ u
    split_ifs with h1 h2
    · rfl
    · exact (hmid₁ u ⟨by linarith, hu.le⟩).symm
    · exact absurd (by linarith : u < 7 / 10) h2
  have hβ₂ : ∀ u : ℝ, 1 / 5 < u → u < 4 / 5 → β u = S₂ u := by
    intro u hu hu'
    change (if u < 3 / 10 then S₁ u else if u < 7 / 10 then S₂ u else S₃ u) = S₂ u
    split_ifs with h1 h2
    · exact hmid₁ u ⟨hu.le, by linarith⟩
    · rfl
    · exact (hmid₂ u ⟨by linarith, hu'.le⟩).symm
  have hβ₃ : ∀ u : ℝ, 3 / 5 < u → β u = S₃ u := by
    intro u hu
    change (if u < 3 / 10 then S₁ u else if u < 7 / 10 then S₂ u else S₃ u) = S₃ u
    split_ifs with h1 h2
    · exact absurd h1 (by linarith)
    · exact hmid₂ u ⟨hu.le, by linarith⟩
    · rfl
  refine ⟨κ, e, β, hκ, he, fun q => ?_, fun u hu => ?_, ?_, fun p => ?_⟩
  · -- smoothness, by the three formulas
    rcases lt_or_ge q.1 (2 / 5) with hq | hq
    · have hev : (fun q : ℝ × ℝ × ℝ => β q.1 q.2) =ᶠ[𝓝 q] fun q => S₁ q.1 q.2 := by
        filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hq] with q' hq'
        rw [hβ₁ q'.1 hq']
      exact (hS₁sm q).congr_of_eventuallyEq hev
    · rcases lt_or_ge q.1 (4 / 5) with hq' | hq'
      · have hq₁ : (1 / 5 : ℝ) < q.1 := by linarith
        have hev : (fun q : ℝ × ℝ × ℝ => β q.1 q.2) =ᶠ[𝓝 q] fun q => S₂ q.1 q.2 := by
          filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hq₁,
            (isOpen_Iio.preimage continuous_fst).mem_nhds hq'] with q'' h1 h2
          rw [hβ₂ q''.1 h1 h2]
        exact (hS₂sm q).congr_of_eventuallyEq hev
      · have hq₁ : (3 / 5 : ℝ) < q.1 := by linarith
        have hev : (fun q : ℝ × ℝ × ℝ => β q.1 q.2) =ᶠ[𝓝 q] fun q => S₃ q.1 q.2 := by
          filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hq₁] with q'' h1
          rw [hβ₃ q''.1 h1]
        exact (hS₃sm q).congr_of_eventuallyEq hev
  · -- the annuli
    rcases lt_or_ge u (2 / 5) with hu' | hu'
    · rw [hβ₁ u hu', ← h]
      exact hb'.isAnnulusIn_liftLevel i' hη hη1 hc' hc1' (hφ _)
    · rcases lt_or_ge u (4 / 5) with hu'' | hu''
      · rw [hβ₂ u (by linarith) hu'']
        exact hb.isAnnulusIn_levelStraighten i hψ hper hη hη1 hcol hκ he hc hc1 (hφ _)
      · rw [hβ₃ u (by linarith)]
        exact hb.isAnnulusIn_levelSlide i hψ hper hη hη1 hA hκ he hc hc1 (hφ _)
  · -- the start
    rw [hβ₁ 0 (by norm_num)]
    funext p
    change b' i' (liftLevel η c' (Real.smoothTransition (5 * 0)) p) = Skein.thinBand c' b' i' p
    rw [mul_zero, Real.smoothTransition.zero, liftLevel_zero]
    exact (thinBand_apply c' b' i' p.1 p.2).symm
  · -- the end
    rw [hβ₃ 1 (by norm_num)]
    change b i (κ / (2 * Real.pi) *
        (levelSlide ψ η c (Real.smoothTransition (5 * 1 - 4)) (2 * Real.pi * p.1, p.2)).1,
      e * (levelSlide ψ η c (Real.smoothTransition (5 * 1 - 4)) (2 * Real.pi * p.1, p.2)).2) = _
    rw [show (5 : ℝ) * 1 - 4 = 1 by norm_num, Real.smoothTransition.one, levelSlide_one]
    have h1 : κ / (2 * Real.pi) * (2 * Real.pi * p.1) = κ * p.1 := by
      field_simp
    rw [h1]

end Skein
