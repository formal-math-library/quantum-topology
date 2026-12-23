import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CurveWord
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Exchange

/-!
# Crossings in opposite senses

On an oriented surface the sense in which one curve crosses a second, told by the height in a band
about the second, is opposite to the sense in which the second crosses the first. So two crossings
which are opposite for the one curve are opposite for the other. Near parallels miss an arc between
opposite crossings.

## Main results

* `Canon.IsAnnularBand.exists_parallel_disjoint_arc`
* `Canon.IsAnnularBand.deriv_height_mul_mul_pos`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F}

namespace IsAnnularBand

variable (he : IsAnnularBand (𝓡 2) e)
include he

/-- The height in a band run in the other sense across its core is the negative of the height. -/
theorem bandHeight_flip (p : F) :
    bandHeight (fun q => e (q.1, -q.2)) p = -bandHeight e p := by
  by_cases h : ∃ q, e q = p
  · obtain ⟨q, rfl⟩ := h
    conv_lhs => rw [show e q = (fun q : ℝ × ℝ => e (q.1, -q.2)) (q.1, -q.2) by simp]
    rw [he.flip.bandHeight_apply, he.bandHeight_apply]
  · have h' : ¬ ∃ q : ℝ × ℝ, e (q.1, -q.2) = p := fun ⟨q, hq⟩ => h ⟨_, hq⟩
    simp [bandHeight, extend_apply' _ _ _ h, extend_apply' _ _ _ h']

/-- Of the band and the band run in the other sense across its core one is positive. -/
theorem exists_isPositive_band [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F) :
    ∃ (b : SignedBand F) (σ : ℝ), σ ≠ 0 ∧ b.IsPositive o ∧ (∀ x, b.band (x, 0) = e (x, 0)) ∧
      ∀ p, bandHeight b.band p = σ * bandHeight e p := by
  rcases SignedBand.isPositive_or_flip o he 1 with h | h
  · exact ⟨_, 1, one_ne_zero, h, fun x => rfl, fun p => (one_mul _).symm⟩
  · exact ⟨_, -1, by norm_num, h, fun x => by simp, fun p => by
      rw [he.bandHeight_flip, neg_one_mul]⟩

/-- The derivative of the height along a path is the second variable of its velocity. -/
theorem deriv_height_eq {c : ℝ → F} {t : ℝ} {q z : ℝ × ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) (𝓡 2) c t) (hq : c t = e q)
    (hz : (mfderiv 𝓘(ℝ) (𝓡 2) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q z) :
    deriv (fun u => bandHeight e (c u)) t = z.2 := by
  have h := mfderiv_comp (I' := 𝓡 2) t (g := bandHeight e) (f := c)
    (hq ▸ (he.contMDiffAt_bandHeight q).mdifferentiableAt (by simp)) hc
  rw [mfderiv_eq_fderiv] at h
  refine (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h).trans ?_
  change mfderiv (𝓡 2) 𝓘(ℝ) (bandHeight e) (c t) (mfderiv 𝓘(ℝ) (𝓡 2) c t (1 : ℝ)) = z.2
  rw [show (mfderiv 𝓘(ℝ) (𝓡 2) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = _ from hz, hq]
  exact he.mfderiv_bandHeight q z

end IsAnnularBand

/-- At a crossing of the cores of two positive bands the heights change in opposite senses. -/
theorem SignedBand.IsPositive.deriv_height_mul_neg [IsManifold (𝓡 2) ∞ F]
    {o : ManifoldOrientation (𝓡 2) F} {b b' : SignedBand F} (hb : b.IsPositive o)
    (hb' : b'.IsPositive o) {s t : ℝ} (h : b.band (s, 0) = b'.band (t, 0))
    (hne : deriv (fun u => bandHeight b'.band (b.band (u, 0))) s ≠ 0) :
    deriv (fun u => bandHeight b.band (b'.band (u, 0))) t *
      deriv (fun u => bandHeight b'.band (b.band (u, 0))) s < 0 := by
  have he := b.isAnnularBand
  have he' := b'.isAnnularBand
  set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band (s, 0)
  set B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b'.band (t, 0)
  have hA : Bijective A := he.bijective_mfderiv (s, 0)
  have hB : Bijective B := he'.bijective_mfderiv (t, 0)
  obtain ⟨u, hu⟩ := hB.2 (A (1, 0))
  obtain ⟨v, hv⟩ := hB.2 (A (0, 1))
  obtain ⟨z, hz⟩ := hA.2 (B (1, 0))
  have hcore : ∀ (x : ℝ) {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f),
      (mfderiv 𝓘(ℝ) (𝓡 2) (fun r => f (r, 0)) x (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (x, 0) (1, 0) := fun x f hf =>
    (hf.isBandOn (w := 1) one_pos).velocity_core (g := hf.parallel 0) (fun _ => rfl) x
  have hd : deriv (fun r => bandHeight b'.band (b.band (r, 0))) s = u.2 :=
    he'.deriv_height_eq ((he.parallel 0).contMDiff_toFun.mdifferentiableAt (by simp)) h
      ((hcore s he).trans hu.symm)
  have hd' : deriv (fun r => bandHeight b.band (b'.band (r, 0))) t = z.2 :=
    he.deriv_height_eq ((he'.parallel 0).contMDiff_toFun.mdifferentiableAt (by simp)) h.symm
      ((hcore t he').trans hz.symm)
  have hpos := hb.det_pos hb' h (u := u) (v := v) hu.symm hv.symm
  have hzsplit : B (z.1 • u + z.2 • v) = B (1, 0) := by
    rw [map_add, map_smul, map_smul, hu, hv, ← map_smul, ← map_smul, ← map_add, ← hz]
    congr 1
    ext <;> simp
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hB.1 hzsplit)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  rw [hd] at hne ⊢
  rw [hd']
  have hkey : z.2 * (u.1 * v.2 - v.1 * u.2) = -u.2 := by
    linear_combination u.1 * h₂ - u.2 * h₁
  have hneg : z.2 * u.2 * (u.1 * v.2 - v.1 * u.2) < 0 := by
    rw [show z.2 * u.2 * (u.1 * v.2 - v.1 * u.2) = u.2 * (z.2 * (u.1 * v.2 - v.1 * u.2)) by ring,
      hkey, mul_neg, neg_neg_iff_pos]
    exact mul_self_pos.2 hne
  exact neg_of_mul_neg_left hneg hpos.le

variable {e' : ℝ × ℝ → F}

/-- Two crossings of the cores of two bands are opposite for the one exactly when they are for the
other. -/
theorem IsAnnularBand.deriv_height_mul_mul_pos [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) (he : IsAnnularBand (𝓡 2) e)
    (he' : IsAnnularBand (𝓡 2) e') (ht : (he'.parallel 0).IsTransverse (he.parallel 0))
    {s₀ t₀ s₁ t₁ : ℝ} (h₀ : e (s₀, 0) = e' (t₀, 0)) (h₁ : e (s₁, 0) = e' (t₁, 0)) :
    0 < (deriv (fun u => bandHeight e (e' (u, 0))) t₀ *
        deriv (fun u => bandHeight e (e' (u, 0))) t₁) *
      (deriv (fun u => bandHeight e' (e (u, 0))) s₀ *
        deriv (fun u => bandHeight e' (e (u, 0))) s₁) := by
  obtain ⟨b, σ, hσ, hb, hcore, hh⟩ := he.exists_isPositive_band o
  obtain ⟨b', σ', hσ', hb', hcore', hh'⟩ := he'.exists_isPositive_band o
  set d := fun t => deriv (fun u => bandHeight e (e' (u, 0))) t
  set d' := fun s => deriv (fun u => bandHeight e' (e (u, 0))) s
  have hkey : ∀ {s t}, e (s, 0) = e' (t, 0) → σ * d t * (σ' * d' s) < 0 := by
    intro s t hst
    have hr : e (s, 0) ∈ (he'.parallel 0).range := ⟨t, hst.symm⟩
    obtain ⟨hm, hm'⟩ := he'.mem_range_parallel_iff.1 hr
    have hne : d' s ≠ 0 := (he'.isTransverse_parallel_iff _ 0).1 ht s hm hm'
    have h := hb.deriv_height_mul_neg hb' (s := s) (t := t) (by rw [hcore, hcore', hst]) (by
      simp only [hcore, hh', deriv_const_mul_field']
      exact mul_ne_zero hσ' hne)
    simpa only [hcore, hcore', hh, hh', deriv_const_mul_field'] using h
  have := mul_pos_of_neg_of_neg (hkey h₀) (hkey h₁)
  rw [show σ * d t₀ * (σ' * d' s₀) * (σ * d t₁ * (σ' * d' s₁)) =
    (σ * σ') ^ 2 * (d t₀ * d t₁ * (d' s₀ * d' s₁)) by ring] at this
  exact pos_of_mul_pos_right this (sq_nonneg _)

/-- An arc between consecutive opposite crossings with the core is missed by some parallel as near
as desired. -/
theorem IsAnnularBand.exists_parallel_disjoint_arc [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) (he : IsAnnularBand (𝓡 2) e)
    {g : SimpleClosedCurve (𝓡 2) F} (hg : (he.parallel 0).IsTransverse g) {t₀ t₁ : ℝ}
    (h₀ : g t₀ ∈ (he.parallel 0).range) (hfree : ∀ t ∈ Ioo t₀ t₁, g t ∉ (he.parallel 0).range)
    (hopp : deriv (fun u => bandHeight e (g u)) t₀ * deriv (fun u => bandHeight e (g u)) t₁ < 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, s ≠ 0 ∧ |s| < δ ∧ (he.parallel s).IsTransverse g ∧
      Disjoint (he.parallel s).range (g.toFun '' Ioo t₀ t₁) := by
  obtain ⟨η, hη, hη1, hgap⟩ := exists_crossing_gap_Icc o hg t₀ t₁
  obtain ⟨δ', hδ', hcont⟩ := he.exists_continuation hg hη
  set d := fun t => deriv (fun u => bandHeight e (g u)) t
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨s, hs0, hsd, hs₀⟩ : ∃ s, s ≠ 0 ∧ |s| < min δ δ' ∧ s * d t₀ < 0 := by
    rcases (left_ne_zero_of_mul hopp.ne : d t₀ ≠ 0).lt_or_gt with h | h
    · exact ⟨min δ δ' / 2, by positivity, by rw [abs_of_pos (by positivity)]; linarith,
        mul_neg_of_pos_of_neg (by positivity) h⟩
    · exact ⟨-(min δ δ' / 2), by simp [hmin.ne'],
        by rw [abs_neg, abs_of_pos (by positivity)]; linarith,
        mul_neg_of_neg_of_pos (by linarith) h⟩
  have hs₁ : 0 < s * d t₁ := by
    by_contra! h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hs₀.le h, mul_self_pos.2 hs0]
  obtain ⟨htr, τ, hτ, hsurj⟩ := hcont s (hsd.trans_le (min_le_right _ _))
  refine ⟨s, hs0, hsd.trans_le (min_le_left _ _), htr, disjoint_right.2 ?_⟩
  rintro - ⟨t, htI, rfl⟩ hmem
  obtain ⟨z, hzZ, rfl⟩ := hsurj t hmem
  obtain ⟨hτ₁, hτ₂⟩ := abs_lt.1 (hτ z hzZ).2.1
  have hsign : 0 < s * d z * τ z := (hτ z hzZ).2.2.1 hs0
  obtain ⟨hg₁, hg₂⟩ := hgap z ⟨⟨by linarith [htI.1], by linarith [htI.2]⟩, hzZ⟩
  rcases lt_trichotomy z t₀ with h | rfl | h
  · linarith [hg₁ h, htI.1]
  · nlinarith [htI.1]
  rcases lt_trichotomy z t₁ with h' | rfl | h'
  · exact hfree z ⟨h, h'⟩ hzZ
  · nlinarith [htI.2]
  · linarith [hg₂ h', htI.2]

end Canon
