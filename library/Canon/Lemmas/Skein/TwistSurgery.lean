/-
The framing relation by strip surgery: reduction of a positive twist of the framing to a surgery.
-/
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Skein.Kauffman
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The framing relation by strip surgery

A positive twist of the framing (`Skein.IsFramingTwist`) replaces a flat strip of a band of a
framed link, inside an oriented coordinate ball, by the twisted strip.  This file reduces the
relation `[L'] = -A³ [L]` of the Kauffman bracket skein module for such a twist to statements
about strips in the standard ball of `ℝ³`, through the strip surgery of
`Canon.Lemmas.Skein.StripSurgery`.

## Main definitions and results

* `Skein.IsOrientedBall.comp_euclidean`: an oriented coordinate ball of `ℝ³` inside the standard
  ball, followed by an oriented coordinate ball of `M`, is an oriented coordinate ball of `M`.
* `Skein.SkeinModule.mk_eq_neg_pow_three_smul_of_kink`: the framing relation from a skein triple
  whose smoothings are a framed link with a trivial component and the framed link alone.
* `Skein.StripSurgery.exists_isWide`: a lengthwise flat strip of a band is a wide flat strip of a
  band family sweeping out the same subset.
* `Skein.StripSurgery.isStripOn_twistedStrip`: the twisted strip is an embedded band of the
  standard ball.
* `Skein.StripSurgery.mk_surgeryLink_twistedStrip`: the surgery along the twisted strip has the
  class `-A³` times the class of the surgery along the flat strip, from a curl in `ℝ³`: strips
  `K`, `Z`, `D` of the standard ball which are a crossing and its two smoothings in a smaller
  ball, with families of germs of strips joining them to the twisted and the flat strip.
* `Skein.StripSurgery.mk_eq_of_isFramingTwist`: the framing relation for every positive twist of
  the framing follows from the relation between the surgeries along the twisted and the flat
  strip.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented coordinate ball of `ℝ³` which maps the standard ball into itself, followed by an
oriented coordinate ball of `M`, is an oriented coordinate ball of `M`. -/
theorem IsOrientedBall.comp_euclidean {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : IsOrientedBall (Manifold.Orientation.euclidean 3) α)
    (hsub : α '' standardBall ⊆ standardBall) : IsOrientedBall o fun p => φ (α p) :=
  ⟨hφ.1.comp hα.1,
    fun x => Manifold.Orientation.PreservesAt.comp (f := α) (g := φ) (hφ.2.1 (α x)) (hα.2.1 x)
      (hφ.1.mdifferentiableAt (by simp)) (hα.1.mdifferentiableAt (by simp)),
    fun p hp q hq hpq => hα.2.2 hp hq (hφ.2.2 (hsub ⟨p, hp, rfl⟩) (hsub ⟨q, hq, rfl⟩) hpq)⟩

namespace SkeinModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The framing relation from a kink.  Let the framed link `T` be isotopic to the first link `P`
of a skein triple whose `0`-smoothing is isotopic to the union of a trivial framed knot and a
framed link isotopic to `Lf`, and whose `∞`-smoothing is isotopic to `Lf`.  Then
`[T] = -A³ [Lf]`. -/
theorem mk_eq_neg_pow_three_smul_of_kink {T P L0 L0' Li Lf Lf' : FramedLink I M}
    (hTP : T.IsotopicB P) (htri : IsSkeinTriple o P L0 Li) (h0 : L0.IsotopicB L0')
    (htriv : IsTrivialUnion o Lf' L0') (hf : Lf'.IsotopicB Lf) (hi : Li.IsotopicB Lf) :
    mk o R A T = -((A : R) ^ 3 • mk o R A Lf) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [mk_eq_of_isotopic o R A hTP, mk_skeinTriple o R A htri, mk_eq_of_isotopic o R A h0,
    mk_eq_of_isotopic o R A hi, mk_trivialUnion o R A htriv, mk_eq_of_isotopic o R A hf]
  simp only [smul_neg, smul_smul]
  rw [neg_add_eq_sub, ← sub_smul, ← neg_smul]
  congr 1
  linear_combination (-((A⁻¹ : Rˣ) : R)) * hA

end SkeinModule

namespace StripSurgery

variable {n m : ℕ} {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {t₀ c e : ℝ}

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The part of the flat strip in the standard ball is the image of the rectangle
`[-3, 3] × [-1, 1]`. -/
theorem flatStrip_image_inter :
    flatStrip '' stripDomain ∩ standardBall = flatStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨⟨⟨t, s⟩, hs, rfl⟩, hp⟩
    refine ⟨(t, s), ⟨abs_le.1 ?_, abs_le.1 hs⟩, rfl⟩
    have := hp 0
    simpa [flatStrip] using this
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact ⟨⟨(t, s), abs_le.2 hs, rfl⟩, flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs)⟩

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The part of the twisted strip in the standard ball is the image of the rectangle
`[-3, 3] × [-1, 1]`. -/
theorem twistedStrip_image_inter :
    twistedStrip '' stripDomain ∩ standardBall =
      twistedStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨⟨⟨t, s⟩, hs, rfl⟩, hp⟩
    refine ⟨(t, s), ⟨abs_le.1 ?_, abs_le.1 hs⟩, rfl⟩
    have := hp 0
    simpa [twistedStrip] using this
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨⟨(t, s), abs_le.2 hs, rfl⟩, fun k => ?_⟩
    have hs4 : |s / 4| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have := abs_le.2 hs
      linarith
    have hc : |s / 4 * Real.cos (twistAngle t)| ≤ 3 := by
      rw [abs_mul]
      have := Real.abs_cos_le_one (twistAngle t)
      nlinarith [abs_nonneg (s / 4), abs_nonneg (Real.cos (twistAngle t))]
    have hsn : |s / 4 * Real.sin (twistAngle t)| ≤ 3 := by
      rw [abs_mul]
      have := Real.abs_sin_le_one (twistAngle t)
      nlinarith [abs_nonneg (s / 4), abs_nonneg (Real.sin (twistAngle t))]
    fin_cases k
    · simpa [twistedStrip] using abs_le.2 ht
    · simpa [twistedStrip] using hc
    · simpa [twistedStrip] using hsn

/-- A band family with a lengthwise flat strip in an oriented coordinate ball, which it meets in
this strip only, sweeps out the same subset as a band family with a wide flat strip there: the
bands can be changed outside the strips `ℝ × [-1, 1]` so as to run through the ball as the flat
strip somewhat beyond the band. -/
theorem exists_isWide [T2Space M] (hb : IsBandFamily I b) (hφ : IsOrientedBall o φ)
    (hstrip : IsCrossStrip b φ flatStrip)
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall)) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (i₀ : Fin n) (t₀ c e : ℝ),
      IsWide I o b' φ i₀ t₀ c e ∧ bandSet b' = bandSet b := by
  obtain ⟨i₀, t₀, c, e, hc, he, hs⟩ := hstrip
  obtain ⟨b', hb', hbb, hwide⟩ := hb.exists_wide_strip hφ hc he hs
  have hset : bandSet b' = bandSet b := by
    ext x
    constructor
    · rintro ⟨i, τ, s, hs', rfl⟩
      exact ⟨i, τ, s, hs', (hbb i τ s hs').symm⟩
    · rintro ⟨i, τ, s, hs', rfl⟩
      exact ⟨i, τ, s, hs', hbb i τ s hs'⟩
  refine ⟨b', i₀, t₀, c, e, ⟨hb', hφ, hc, he, fun t ht s hs' => ?_, fun t ht s hs' => ?_, ?_⟩,
    hset⟩
  · exact hwide t (by rwa [neg_div]) s hs'
  · have hes : |e * s| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.2 hs'
    rw [hbb i₀ _ _ hes]
    exact hs t ht s hs'
  · rw [hset, hinter, flatStrip_image_inter]
    rfl

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The angle of the twisted strip is smooth. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle := by
  unfold twistAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The twisted strip is smooth. -/
theorem contDiff_twistedStrip : ContDiff ℝ ∞ twistedStrip := by
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ => twistAngle q.1 := contDiff_twistAngle.comp contDiff_fst
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [twistedStrip] using (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1)
  · simpa [twistedStrip] using
      ((contDiff_snd.div_const 4).mul (hθ.cos) :
        ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 / 4 * Real.cos (twistAngle q.1))
  · simpa [twistedStrip] using
      ((contDiff_snd.div_const 4).mul (hθ.sin) :
        ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 / 4 * Real.sin (twistAngle q.1))

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The twisted strip, without loops, is an embedded band of the standard ball. -/
theorem isStripOn_twistedStrip (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsStripOn 1 twistedStrip ℓ where
  contDiff := contDiff_twistedStrip
  flat t s ht := by
    have hθ : Real.cos (twistAngle t) = 1 ∧ Real.sin (twistAngle t) = 0 := by
      rcases le_abs'.1 ht with h | h
      · have : twistAngle t = 0 := by
          unfold twistAngle
          rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
        rw [this]
        simp
      · have : twistAngle t = 2 * Real.pi := by
          unfold twistAngle
          rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
        rw [this]
        simp
    simp [twistedStrip, hθ.1, hθ.2]
  contDiff_loop j := j.elim0
  loop_add_one j := j.elim0
  mem t ht s hs := by
    have : twistedStrip (t, s) ∈ twistedStrip '' stripDomain ∩ standardBall := by
      rw [twistedStrip_image_inter]
      exact ⟨(t, s), ⟨ht, abs_le.1 hs⟩, rfl⟩
    exact this.2
  inj t _ t' _ s s' _ _ heq := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simp only [twistedStrip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    subst h0
    refine ⟨rfl, ?_⟩
    have hcs := Real.cos_sq_add_sin_sq (twistAngle t)
    linear_combination 4 * Real.cos (twistAngle t) * h1 + 4 * Real.sin (twistAngle t) * h2 -
      (s - s') * hcs
  injective_fderiv t _ s _ := by
    set G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun v =>
      (v 0, 4 * (v 1 * Real.cos (twistAngle (v 0)) + v 2 * Real.sin (twistAngle (v 0)))) with hG
    have hGd : Differentiable ℝ G := by
      have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 1 :=
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      have hθ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => twistAngle (v 0) :=
        contDiff_twistAngle.comp h0
      have : ContDiff ℝ ∞ G :=
        h0.prodMk (contDiff_const.mul ((h1.mul (hθ.cos)).add
          (h2.mul (hθ.sin))))
      exact this.differentiable (by simp)
    have hGF : ∀ q, G (twistedStrip q) = q := by
      intro q
      have hcs := Real.cos_sq_add_sin_sq (twistAngle q.1)
      simp only [hG, twistedStrip, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      refine Prod.ext rfl ?_
      simp only
      linear_combination q.2 * hcs
    have key := injective_mfderiv_of_leftInverse (I := 𝓘(ℝ, ℝ × ℝ))
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f := twistedStrip) (g := G) (x := (t, s))
      ((contDiff_twistedStrip.differentiable (by simp)).differentiableAt.mdifferentiableAt)
      (hGd.differentiableAt.mdifferentiableAt) hGF
    rwa [mfderiv_eq_fderiv] at key
  loop_mem j := j.elim0
  loop_inj j := j.elim0
  loop_injective_fderiv j := j.elim0
  loop_ne j := j.elim0

/-- **The twist relation from a curl.**  Let `K`, `Z`, `D` be embedded strips of the standard
ball and `loop₀`, `loop₁` closed bands beside `Z` such that: `K` is joined to the twisted strip,
and `Z` and `D` to the flat strip, by families of germs of strips; in a smaller oriented ball `α`
the strip `K` is the standard crossing, `Z` with `loop₀` its `0`-smoothing and `D` its
`∞`-smoothing, the three agreeing outside; `loop₀` is joined to `loop₁` beside `Z`, and `loop₁`
is the standard flat annulus of an oriented ball `β` missing `Z`.  Then in every oriented
manifold the surgery along the twisted strip has the class `-A³` times the class of the surgery
along the flat strip. -/
theorem mk_surgeryLink_twistedStrip [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    {K Z D loop₀ loop₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hK : IsStripOn 1 K ℓ) (hZ : IsStripOn 1 Z ℓ) (hD : IsStripOn 1 D ℓ)
    (hZ0 : IsStripOn 1 Z (fun _ : Fin 1 => loop₀)) (hZ1 : IsStripOn 1 Z (fun _ : Fin 1 => loop₁))
    (hKT : StripIsotopic K ℓ twistedStrip ℓ)
    (hZF : StripIsotopic Z ℓ (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ)
    (hDF : StripIsotopic D ℓ (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ)
    (hloop : StripIsotopic Z (fun _ : Fin 1 => loop₀) Z (fun _ : Fin 1 => loop₁))
    {α β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : IsOrientedBall (Manifold.Orientation.euclidean 3) α)
    (hαsub : α '' standardBall ⊆ standardBall)
    (hβ : IsOrientedBall (Manifold.Orientation.euclidean 3) β)
    (hβsub : β '' standardBall ⊆ standardBall)
    (hover : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ K (t₁ + c₁ * t, e₁ * s) = α (overStrip (t, s)))
    (hunder : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ K (t₁ + c₁ * t, e₁ * s) = α (underStrip (t, s)))
    (hpin : stripSet K ℓ ∩ α '' standardBall = α '' (crossingTangle ∩ standardBall))
    (h0in : stripSet Z (fun _ : Fin 1 => loop₀) ∩ α '' standardBall =
      α '' (zeroSmoothing ∩ standardBall))
    (hiin : stripSet D ℓ ∩ α '' standardBall = α '' (inftySmoothing ∩ standardBall))
    (hp0 : stripSet K ℓ \ α '' standardBall =
      stripSet Z (fun _ : Fin 1 => loop₀) \ α '' standardBall)
    (hpi : stripSet K ℓ \ α '' standardBall = stripSet D ℓ \ α '' standardBall)
    (hdisj : Disjoint (β '' standardBall) (stripSet Z ℓ))
    (hunion : stripSet Z (fun _ : Fin 1 => loop₁) = stripSet Z ℓ ∪ β '' standardAnnulus) :
    SkeinModule.mk o R A (surgeryLink h (isStripOn_twistedStrip ℓ)) =
      -((A : R) ^ 3 • SkeinModule.mk o R A (surgeryLink h (isStripOn_flat ℓ))) :=
  SkeinModule.mk_eq_neg_pow_three_smul_of_kink o R A
    (hKT.symm.isotopic h (isStripOn_twistedStrip ℓ) hK)
    (isSkeinTriple_surgery h hK hZ0 hD (h.isOrientedBall.comp_euclidean hα hαsub) hαsub hover
      hunder hpin h0in hiin hp0 hpi)
    (hloop.isotopic h hZ0 hZ1)
    (isTrivialUnion_surgery h hZ hZ1 (h.isOrientedBall.comp_euclidean hβ hβsub) hβsub hdisj
      hunion)
    (hZF.isotopic h hZ (isStripOn_flat ℓ)) (hDF.isotopic h hD (isStripOn_flat ℓ))

/-- **The framing relation from the twisted strip.**  Suppose that for every wide flat strip of a
band in an oriented coordinate ball the surgery along the twisted strip has the class `-A³` times
the class of the surgery along the flat strip.  Then `[L'] = -A³ [L]` whenever the framed link
`L'` is obtained from `L` by one positive twist of the framing. -/
theorem mk_eq_of_isFramingTwist [T2Space M] (R : Type*) [CommRing R] (A : Rˣ)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hcore : ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n}
      {t₀ c e : ℝ} (h : IsWide I o b φ i₀ t₀ c e),
      SkeinModule.mk o R A (surgeryLink h (isStripOn_twistedStrip ℓ)) =
        -((A : R) ^ 3 • SkeinModule.mk o R A (surgeryLink h (isStripOn_flat ℓ))))
    {L L' : FramedLink I M} (hLL' : IsFramingTwist o L L') :
    SkeinModule.mk o R A L' = -((A : R) ^ 3 • SkeinModule.mk o R A L) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hL, hstrip⟩, hin, hin', hout⟩ := hLL'
  obtain ⟨b', i₀, t₀, c, e, hw, hset⟩ := exists_isWide hb hφ hstrip (hL ▸ hin)
  have e1 : L = surgeryLink hw (isStripOn_flat ℓ) :=
    FramedLink.ext (by rw [coe_surgeryLink_flat, hset, hL])
  have e2 : L' = surgeryLink hw (isStripOn_twistedStrip ℓ) := by
    refine FramedLink.ext ?_
    rw [coe_surgeryLink, stripSet, iUnion_of_empty, union_empty, ← twistedStrip_image_inter,
      ← hin', hset, ← hL, hout]
    exact (sdiff_union_inter _ _).symm
  rw [e1, e2]
  exact hcore hw

end StripSurgery

end Skein
