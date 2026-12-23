/-
Skein triples with named data and twists of the framing, for the reversed orientation.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SkeinTripleAt
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.FramingTurns

/-!
# Reversing the orientation: named skein triples and twists of the framing

The reflection `Skein.crossingMirror`, `(x, y, z) ↦ (-x, y, z)`, of `ℝ³` maps the standard
crossing onto itself and exchanges its two smoothings.  It reverses the direction of the upper
band and turns the lower band over, so a skein triple with named data for the reversed
orientation is one for the orientation, with the two smoothings exchanged and the sign of the
product of the two speeds changed.  The reflection also maps the flat strip onto itself and the
twisted strip onto the strip with one full left-handed turn; so a positive twist of the framing
for the reversed orientation is, up to isotopy, a positive twist in the other direction.

These two statements reduce the case of a band that runs through the two strands of a crossing
in opposite senses to the case of a band that runs through them in the same sense.

## Main results

* `Skein.KCF.IsSkeinTripleAt.of_neg`, `Skein.KCF.IsSkeinTripleAt.neg`: a skein triple
  `(L₊, L₀, L∞)` with named data for one orientation is a skein triple `(L₊, L∞, L₀)` for the
  other, in the chart composed with the reflection; the speed `c₁` changes its sign.
* `Skein.KCF.exists_isFramingTwist_of_neg`: if `Y` is `X` with a positive twist of the framing
  for the reversed orientation, then a framed link isotopic to `X` is a framed link isotopic to
  `Y` with a positive twist of the framing for the orientation.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

open StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-! ### Skein triples with named data -/

/-- A skein triple `(L₊, L₀, L∞)` with named data for the reversed orientation is a skein triple
`(L₊, L∞, L₀)` for the orientation, in the chart composed with the reflection
`(x, y, z) ↦ (-x, y, z)`: the upper band is run through in the opposite direction and the lower
band is turned over. -/
theorem IsSkeinTripleAt.of_neg
    (h : IsSkeinTripleAt (-o) φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    IsSkeinTripleAt o (φ ∘ crossingMirror) b i₁ i₂ t₁ (-c₁) e₁ t₂ c₂ (-e₂) Lp Li L0 where
  ball := h.ball.comp_crossingMirror
  bands := h.bands
  coe_eq := h.coe_eq
  speed_over := neg_ne_zero.2 h.speed_over
  side_over := h.side_over
  over t ht s hs := by
    rw [Function.comp_apply, crossingMirror_overStrip,
      ← h.over (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s hs, neg_mul, mul_neg]
  speed_under := h.speed_under
  side_under := by rw [abs_neg, h.side_under]
  under t ht s hs := by
    rw [Function.comp_apply, crossingMirror_underStrip,
      ← h.under t ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, neg_mul, mul_neg]
  inter_crossing := by
    rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_crossingTangle]
    exact h.inter_crossing
  inter_zero := by
    rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_zeroSmoothing]
    exact h.inter_infty
  inter_infty := by
    rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_inftySmoothing]
    exact h.inter_zero
  diff_zero := by
    rw [image_comp_crossingMirror_standardBall]
    exact h.diff_infty
  diff_infty := by
    rw [image_comp_crossingMirror_standardBall]
    exact h.diff_zero

/-- A skein triple `(L₊, L₀, L∞)` with named data is a skein triple `(L₊, L∞, L₀)` for the
reversed orientation, in the chart composed with the reflection `(x, y, z) ↦ (-x, y, z)`. -/
theorem IsSkeinTripleAt.neg (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    IsSkeinTripleAt (-o) (φ ∘ crossingMirror) b i₁ i₂ t₁ (-c₁) e₁ t₂ c₂ (-e₂) Lp Li L0 :=
  IsSkeinTripleAt.of_neg (o := -o) (by rwa [Manifold.Orientation.neg_neg])

/-! ### The reflected strips -/

/-- The reflection reverses the direction of the flat strip. -/
theorem crossingMirror_flatStrip (t s : ℝ) :
    crossingMirror (flatStrip (t, s)) = flatStrip (-t, s) := by
  rw [crossingMirror_apply]
  ext k
  fin_cases k <;> simp [flatStrip]

/-- The angle of the reflected twisted strip: it vanishes up to `-1` and is one full turn in the
negative direction from `1` on. -/
def mirrorAngle (t : ℝ) : ℝ :=
  twistAngle (-t) - 2 * Real.pi

/-- The angle of the reflected twisted strip is smooth. -/
theorem contDiff_mirrorAngle : ContDiff ℝ ∞ mirrorAngle :=
  (contDiff_twistAngle.comp contDiff_neg).sub contDiff_const

/-- The angle of the reflected twisted strip vanishes up to `-1`. -/
theorem mirrorAngle_of_le {t : ℝ} (h : t ≤ -1) : mirrorAngle t = 0 := by
  rw [mirrorAngle, twistAngle_of_ge (by linarith), sub_self]

/-- The angle of the reflected twisted strip is one full turn in the negative direction from `1`
on. -/
theorem mirrorAngle_of_ge {t : ℝ} (h : 1 ≤ t) : mirrorAngle t = ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
  rw [mirrorAngle, twistAngle_of_le (by linarith)]
  push_cast
  ring

/-- The reflection carries the strip with one full left-handed turn to the twisted strip, run
through in the opposite direction. -/
theorem crossingMirror_angleStrip_mirrorAngle (t s : ℝ) :
    crossingMirror (angleStrip mirrorAngle (t, s)) = twistedStrip (-t, s) := by
  rw [crossingMirror_apply]
  ext k
  fin_cases k <;> simp [angleStrip, twistedStrip, mirrorAngle, Real.cos_sub_two_pi,
    Real.sin_sub_two_pi]

/-- The reflection of the band swept out by a strip which it carries to another strip run
through in the opposite direction is the band swept out by the latter. -/
theorem image_crossingMirror_image_stripDomain {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t s, crossingMirror (σ (t, s)) = σ' (-t, s)) :
    crossingMirror '' (σ '' stripDomain) = σ' '' stripDomain := by
  ext p
  constructor
  · rintro ⟨_, ⟨⟨t, s⟩, hs, rfl⟩, rfl⟩
    exact ⟨(-t, s), hs, (h t s).symm⟩
  · rintro ⟨⟨t, s⟩, hs, rfl⟩
    exact ⟨σ (-t, s), ⟨(-t, s), hs, rfl⟩, by rw [h, neg_neg]⟩

/-! ### Twists of the framing -/

variable [T2Space M]

/-- A positive twist of the framing for the reversed orientation is, up to isotopy, a positive
twist in the other direction: if `Y` is `X` with one positive twist of the framing for the
orientation `-o`, then a framed link isotopic to `X` is obtained from a framed link isotopic to
`Y` by one positive twist of the framing for `o`. -/
theorem exists_isFramingTwist_of_neg {X Y : FramedLink I M} (h : IsFramingTwist (-o) X Y) :
    ∃ X' Y' : FramedLink I M, X'.IsotopicB Y ∧ Y'.IsotopicB X ∧ IsFramingTwist o X' Y' := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hXb, hstrip⟩, hin, hin', hout⟩ := h
  have hψ : IsOrientedBall o (φ ∘ crossingMirror) := hφ.comp_crossingMirror
  have hstrip' : IsCrossStrip b (φ ∘ crossingMirror) flatStrip :=
    hstrip.of_eq_reverse fun t s => by rw [Function.comp_apply, crossingMirror_flatStrip]
  have hinψ : (X : Set M) ∩ (φ ∘ crossingMirror) '' standardBall =
      (φ ∘ crossingMirror) '' (flatStrip '' stripDomain ∩ standardBall) := by
    rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_image_stripDomain crossingMirror_flatStrip]
    exact hin
  have hinψ' : (Y : Set M) ∩ (φ ∘ crossingMirror) '' standardBall =
      (φ ∘ crossingMirror) '' (angleStrip mirrorAngle '' stripDomain ∩ standardBall) := by
    rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_image_stripDomain crossingMirror_angleStrip_mirrorAngle]
    exact hin'
  have houtψ : (X : Set M) \ (φ ∘ crossingMirror) '' standardBall =
      (Y : Set M) \ (φ ∘ crossingMirror) '' standardBall := by
    rw [image_comp_crossingMirror_standardBall]
    exact hout
  obtain ⟨b', i₀, t₀, c, e, hw, hset⟩ := exists_isWide hb hψ hstrip' (hXb ▸ hinψ)
  let ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun j => j.elim0
  have h0 : ∀ t : ℝ, t ≤ -2 → mirrorAngle t = 0 := fun t ht => mirrorAngle_of_le (by linarith)
  have h1 : ∀ t : ℝ, 2 ≤ t → mirrorAngle t = ((-1 : ℤ) : ℝ) * (2 * Real.pi) := fun t ht =>
    mirrorAngle_of_ge (by linarith)
  have hz0 : ∀ t : ℝ, t ≤ -2 → (fun _ : ℝ => (0 : ℝ)) t = 0 := fun _ _ => rfl
  have hz1 : ∀ t : ℝ, 2 ≤ t → (fun _ : ℝ => (0 : ℝ)) t = ((0 : ℤ) : ℝ) * (2 * Real.pi) :=
    fun _ _ => by simp
  have e1 : X = surgeryLink hw (isStripOn_angleStrip contDiff_const hz0 hz1 ℓ) := by
    refine FramedLink.ext ?_
    rw [coe_surgeryLink, stripSet, iUnion_of_empty, union_empty, angleStrip_zero,
      ← flatStrip_image_inter, ← hinψ, hset, ← hXb]
    exact (sdiff_union_inter _ _).symm
  have e2 : Y = surgeryLink hw (isStripOn_angleStrip contDiff_mirrorAngle h0 h1 ℓ) := by
    refine FramedLink.ext ?_
    rw [coe_surgeryLink, stripSet, iUnion_of_empty, union_empty, ← angleStrip_image_inter,
      ← hinψ', hset, ← hXb, houtψ]
    exact (sdiff_union_inter _ _).symm
  refine ⟨surgeryLink hw (isStripOn_turnAngle (-1) ℓ),
    surgeryLink hw (isStripOn_turnAngleSucc (-1) ℓ), ?_, ?_,
    isFramingTwist_turnAngleSucc hw ℓ (-1)⟩
  · rw [e2]
    exact (stripIsotopic_angleStrip (contDiff_turnAngle (-1)) contDiff_mirrorAngle
      (fun _ ht => turnAngle_of_le (-1) ht)
      (fun _ ht => turnAngle_of_nonneg (-1) (by linarith)) h0 h1 ℓ).isotopic hw _ _
  · rw [e1]
    exact (stripIsotopic_angleStrip (contDiff_turnAngleSucc (-1)) contDiff_const
      (fun t ht => by rw [turnAngleSucc_of_le (-1) (by linarith), turnAngle_of_le (-1) ht])
      (fun t ht => by rw [turnAngleSucc_of_ge (-1) (by linarith)]; simp) hz0 hz1 ℓ).isotopic
        hw _ _

end Skein.KCF
