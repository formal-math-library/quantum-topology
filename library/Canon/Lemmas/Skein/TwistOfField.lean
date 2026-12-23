/-
A positive twist of the framing is one more full turn of the normal field.
-/
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.FramingPushoff
import Canon.Lemmas.Skein.Kauffman.Twist

/-!
# Twists of the framing, in terms of normal fields

A framed link of `ℝ³` can be given by its curves with a normal field.  In these terms a positive
twist of the framing, `Skein.IsFramingTwist`, is one more full turn of the field about one of the
curves.

## Main results

* `Skein.exists_isFramingTwist_iff`: two isotopy classes of framed links of `ℝ³` have
  representatives related by a positive twist of the framing exactly when they are the classes of
  some curves with a normal field and of the same curves with the field given one more full turn
  about one of them.
* `Skein.isotopicB_twist_ofBands`: the two fields of a twist of the framing of one band.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {n : ℕ}

/-- The total framing of a framed link of `ℝ³` swept out by a family of bands is the sum, over the
bands, of the linking integrals of the core with its push-off along the field of the band. -/
theorem exists_pos_framing_eq_sum_pushoff {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    {L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      4 * Real.pi * (L.framing : ℝ) = ∑ i, Knot.linkingIntegral
        ((Knot.FramedLink.ofBands b hb).toFun i) ((Knot.FramedLink.ofBands b hb).pushoff i ε) := by
  obtain ⟨ε₀, h0, hw⟩ := (Knot.FramedLink.ofBands b hb).exists_pos_isBandFamily
  refine ⟨ε₀, h0, fun ε hε hle => ?_⟩
  rw [← Knot.FramedLink.framing_bandLink _ (hw ε₀ h0 le_rfl) h0 hε hle]
  have h1 := (Knot.FramedLink.ofBands b hb).skeinClass_eq h0 (hw ε₀ h0 le_rfl)
  rw [Knot.FramedLink.skeinClass_ofBands b hb hL] at h1
  rw [FramedLink.IsotopicB.framing_eq (Quotient.exact h1)]

/-- Let two families of bands of `ℝ³` have the same cores and differ only in the band `i₀`.  If
the framed link of the second is obtained from that of the first by a positive twist of the
framing, then its field is, up to isotopy, the field of the first with one more full turn about
the component `i₀`. -/
theorem isotopicB_twist_ofBands {b b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b') (i₀ : Fin n)
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) (hne : ∀ i, i ≠ i₀ → b' i = b i)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b)
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b')
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    (Knot.FramedLink.ofBands b' hb').IsotopicB
      ((Knot.FramedLink.ofBands b hb).twist (Pi.single i₀ 1)) := by
  obtain ⟨ε₁, h₁, e₁⟩ := exists_pos_framing_eq_sum_pushoff hb hL
  obtain ⟨ε₂, h₂, e₂⟩ := exists_pos_framing_eq_sum_pushoff hb' hL'
  obtain ⟨ε₃, h₃, e₃⟩ :=
    (Knot.FramedLink.ofBands b hb).exists_pos_forall_linkingIntegral_pushoff_twist (Pi.single i₀ 1)
  have hfun : ∀ i, (Knot.FramedLink.ofBands b' hb').toFun i =
    (Knot.FramedLink.ofBands b hb).toFun i := fun i => funext fun θ => hcore i _
  have hlink : (Knot.FramedLink.ofBands b' hb').toLink = (Knot.FramedLink.ofBands b hb).toLink :=
    Knot.Link.ext fun i θ => hcore i _
  have hpush : ∀ i, i ≠ i₀ → ∀ ε, (Knot.FramedLink.ofBands b' hb').pushoff i ε =
      (Knot.FramedLink.ofBands b hb).pushoff i ε := by
    intro i hi ε
    funext θ
    simp only [Knot.FramedLink.pushoff, Knot.FramedLink.ofBands_framing, hfun, hne i hi]
  refine Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq
    (by rw [Knot.FramedLink.twist_toLink, hlink]; exact Knot.Link.IsotopicB.refl _)
    ⟨min ε₁ (min ε₂ ε₃), lt_min h₁ (lt_min h₂ h₃), fun ε hε hle i => ?_⟩
  have hle1 : ε ≤ ε₁ := hle.trans (min_le_left _ _)
  have hle2 : ε ≤ ε₂ := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hle3 : ε ≤ ε₃ := (hle.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine Eq.trans ?_ (e₃ ε hε hle3 i).symm
  by_cases hi : i = i₀
  · subst hi
    have s₁ := e₁ ε hε hle1
    have s₂ := e₂ ε hε hle2
    rw [KauffmanSphere.IsFramingTwist.framing_eq h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj => by
        rw [hpush j (Finset.ne_of_mem_erase hj) ε, hfun]] at s₂
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at s₁
    rw [Pi.single_eq_same]
    push_cast at s₂ ⊢
    linarith
  · rw [Pi.single_eq_of_ne hi, hpush i hi, hfun]
    simp

open StripSurgery in
/-- A surgery along a strip with the core of the flat strip does not change the cores of the
bands. -/
theorem surgery_apply_zero {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i₀ : Fin n} {t₀ c e : ℝ}
    (h : IsWide 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0])
    (hcore : ∀ t, S (t, 0) = !₂[t, 0, 0]) (i : Fin (n + 0)) (τ : ℝ) :
    surgery b φ i₀ t₀ c e S ℓ i (τ, 0) = b i (τ, 0) := by
  induction i using Fin.addCases with
  | left i =>
    rw [surgery_castAdd]
    exact KauffmanSphere.strip_apply_zero h hend hcore i τ
  | right j => exact j.elim0

open StripSurgery in
/-- The surgery along a strip changes the band `i₀` only. -/
theorem surgery_apply_of_ne {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i₀ : Fin n} {t₀ c e : ℝ}
    (S S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin (n + 0)) (hi : i ≠ i₀) :
    surgery b φ i₀ t₀ c e S ℓ i = surgery b φ i₀ t₀ c e S' ℓ i := by
  induction i using Fin.addCases with
  | left i =>
    have hi' : i ≠ i₀ := fun h => hi (by rw [h]; rfl)
    rw [surgery_castAdd, surgery_castAdd]
    funext p
    rw [strip_eq_of_ne hi', strip_eq_of_ne hi']
  | right j => exact j.elim0

open StripSurgery in
/-- The surgery along the flat strip gives back the bands. -/
theorem surgery_flat_apply {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i₀ : Fin n} {t₀ c e : ℝ}
    (h : IsWide 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ∀ t s, S (t, s) = !₂[t, s / 4, 0])
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin (n + 0)) (τ : ℝ) {s : ℝ}
    (hs : |s| ≤ 1) : surgery b φ i₀ t₀ c e S ℓ i (τ, s) = b i (τ, s) := by
  induction i using Fin.addCases with
  | left i =>
    rw [surgery_castAdd]
    rcases strip_cases h (fun t s _ => hS t s) i τ hs with ⟨rfl, hτ, heq⟩ | ⟨heq, -, -⟩
    · rw [heq, hS]
      exact (h.apply_eq hτ hs).symm
    · exact heq
  | right j => exact j.elim0

open StripSurgery in
/-- **A positive twist of the framing is one more full turn of the field.**  Two isotopy classes
`c` and `c'` of framed links of `ℝ³` have representatives of which the second is obtained from the
first by a positive twist of the framing exactly when there are curves with a normal field `K`
such that `c` is the class of the thin bands along `K`, and `c'` is the class of the thin bands
along the same curves after the field has been given one more full turn about one of them. -/
theorem exists_isFramingTwist_iff
    (c c' : LinkClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    (∃ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        IsFramingTwist (Manifold.Orientation.euclidean 3) L L' ∧
          Quotient.mk (FramedLink.isotopySetoid _ _) L = c ∧
            Quotient.mk (FramedLink.isotopySetoid _ _) L' = c') ↔
      ∃ (n : ℕ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n),
        K.skeinClass = c ∧ (K.twist (Pi.single i 1)).skeinClass = c' := by
  constructor
  · rintro ⟨L, L', h, rfl, rfl⟩
    obtain ⟨n, b, φ, i₀, t₀, c, e, hw, hL, hL'⟩ := KauffmanSphere.IsFramingTwist.exists_surgery h
    have hb := isBandFamily_surgery hw (isStripOn_flat KauffmanSphere.noLoops)
    have hb' := isBandFamily_surgery hw (isStripOn_twistedStrip KauffmanSphere.noLoops)
    refine ⟨n, Knot.FramedLink.ofBands _ hb, i₀, Knot.FramedLink.skeinClass_ofBands _ hb hL, ?_⟩
    rw [← Knot.FramedLink.skeinClass_ofBands _ hb' hL']
    refine (isotopicB_twist_ofBands hb hb' i₀ (fun i s => ?_) (fun i hi => ?_) hL hL'
      h).skeinClass_eq.symm
    · rw [surgery_apply_zero hw (isStripOn_twistedStrip KauffmanSphere.noLoops).flat
        KauffmanSphere.twistedStrip_apply_zero,
        surgery_apply_zero hw (isStripOn_flat KauffmanSphere.noLoops).flat (fun t => by simp)]
    · exact surgery_apply_of_ne _ _ _ i hi
  · rintro ⟨n, K, i, rfl, rfl⟩
    obtain ⟨ε, hε, hfam⟩ := K.exists_pos_isBandFamily
    obtain ⟨c, -, w₀, hw₀, hW⟩ := exists_isWide_thinBand_at (Manifold.Orientation.euclidean 3)
      (by simp) (hfam ε hε le_rfl).isBandGerm i 0
    obtain ⟨φ, hφ⟩ := hW w₀ hw₀ le_rfl
    have hb := isBandFamily_surgery hφ (isStripOn_turnAngle 0 Fin.elim0)
    have hb' := isBandFamily_surgery hφ (isStripOn_turnAngleSucc 0 Fin.elim0)
    have hflat : ∀ t s, angleStrip (turnAngle 0) (t, s) = !₂[t, s / 4, 0] := fun t s => by
      simp [angleStrip, turnAngle]
    have hcore : ∀ t, angleStrip (turnAngleSucc 0) (t, 0) = !₂[t, 0, 0] := fun t => by
      simp [angleStrip]
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    have hband : ∀ (j : Fin n) (t : ℝ) {s : ℝ}, |s| ≤ 1 →
        surgery (thinBand w₀ (K.bandOfWidth ε)) φ i 0 c 1 (angleStrip (turnAngle 0)) Fin.elim0 j
          (t / (2 * Real.pi), s) = K.toFun j t + (ε * w₀ * s) • K.framing j t := by
      intro j t s hs
      rw [surgery_flat_apply hφ hflat _ _ _ hs, thinBand_apply, Knot.FramedLink.bandOfWidth,
        mul_div_cancel₀ _ hpi, mul_assoc]
    have hfr : ∀ (j : Fin n) (t : ℝ),
        (Knot.FramedLink.ofBands _ hb).framing j t = (ε * w₀) • K.framing j t := by
      intro j t
      rw [Knot.FramedLink.ofBands_framing]
      have h1 : HasDerivAt (fun s : ℝ => ((t / (2 * Real.pi), s) : ℝ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have h2 := ((hb.1 j).contDiff.differentiable (by simp)
        (t / (2 * Real.pi), 0)).hasFDerivAt.comp_hasDerivAt 0 h1
      refine h2.unique ?_
      have h3 : HasDerivAt (fun s : ℝ => K.toFun j t + (ε * w₀ * s) • K.framing j t)
          ((ε * w₀) • K.framing j t) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (ε * w₀)).smul_const
          (K.framing j t)).const_add (K.toFun j t)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      exact hband j t (by simpa using (mem_ball_zero_iff.1 hs).le)
    have hK : (Knot.FramedLink.ofBands _ hb).IsotopicB K := by
      have hfun : ∀ (j : Fin n) (t : ℝ), (Knot.FramedLink.ofBands _ hb).toFun j t = K.toFun j t :=
        fun j t => (hband j t (by simp)).trans (by simp)
      refine Knot.FramedLink.isotopic_of_framing_segment _ _ hfun fun u hu j t a ha => ?_
      have hpos : 0 < (1 - u) * (ε * w₀) + u := by
        rcases hu.1.eq_or_lt with h0 | h0
        · rw [← h0]
          simp only [sub_zero, one_mul, add_zero]
          positivity
        · have := mul_nonneg (sub_nonneg.2 hu.2) (mul_pos hε hw₀).le
          linarith
      rw [hfr, smul_smul, ← add_smul, funext (hfun j)] at ha
      refine K.not_tangent j t (((1 - u) * (ε * w₀) + u)⁻¹ * a) ?_
      rw [mul_smul, ← ha, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    refine ⟨surgeryLink hφ (isStripOn_turnAngle 0 Fin.elim0),
      surgeryLink hφ (isStripOn_turnAngleSucc 0 Fin.elim0),
      isFramingTwist_turnAngleSucc hφ Fin.elim0 0, ?_, ?_⟩
    · rw [← hK.skeinClass_eq]
      exact (Knot.FramedLink.skeinClass_ofBands _ hb rfl).symm
    · rw [← (hK.twist (Pi.single i 1)).skeinClass_eq]
      refine (Knot.FramedLink.skeinClass_ofBands _ hb' rfl).symm.trans
        (isotopicB_twist_ofBands hb hb' i (fun j s => ?_) (fun j hj => ?_) rfl rfl
          (isFramingTwist_turnAngleSucc hφ Fin.elim0 0)).skeinClass_eq
      · rw [surgery_apply_zero hφ (isStripOn_turnAngleSucc 0 Fin.elim0).flat hcore,
          surgery_flat_apply hφ hflat _ _ _ (by simp)]
      · exact surgery_apply_of_ne _ _ _ j hj

end Skein
