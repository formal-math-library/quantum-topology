/-
Several full turns of a band of a framed link, in set form.
-/
import Canon.Lemmas.Skein.TwistCount
import Canon.Lemmas.Skein.TwistSurgery

/-!
# Full turns of a band, in set form

Let two framed links `L`, `L'` of an oriented 3-manifold coincide outside an oriented coordinate
ball, and meet the ball in the flat strip and in a strip making `k` full turns about its axis
(`Skein.StripSurgery.angleStrip`).  Then `[L'] = (-A³)^k [L]` in the Kauffman bracket skein
module.  This is the statement `Skein.StripSurgery.mk_surgeryLink_angleStrip` about surgeries,
freed from the parametrisation of the bands: the hypotheses are those of a positive twist of the
framing (`Skein.IsFramingTwist`), with the twisted strip replaced by an angle strip.

## Main results

* `Skein.StripSurgery.angleStrip_image_inter`: the part of an angle strip in the standard ball.
* `Skein.SkeinModule.mk_eq_zpow_smul_of_angleStrip`: the relation `[L'] = (-A³)^k [L]`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace StripSurgery

/-- The part of an angle strip inside the standard ball is the image of the rectangle
`[-3, 3] × [-1, 1]`. -/
theorem angleStrip_image_inter (θ : ℝ → ℝ) :
    angleStrip θ '' stripDomain ∩ standardBall =
      angleStrip θ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext p
  constructor
  · rintro ⟨⟨⟨t, s⟩, hs, rfl⟩, hp⟩
    refine ⟨(t, s), ⟨abs_le.1 ?_, abs_le.1 hs⟩, rfl⟩
    have := hp 0
    simpa [angleStrip] using this
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨⟨(t, s), abs_le.2 hs, rfl⟩, fun k => ?_⟩
    obtain ⟨h1, h2⟩ := abs_angleStrip_le θ t (abs_le.2 hs)
    fin_cases k
    · simpa [angleStrip] using abs_le.2 ht
    · exact h1
    · exact h2

end StripSurgery

open StripSurgery in
/-- **Full turns of a band.**  Let the framed links `L` and `L'` coincide outside the image of
the standard ball under an oriented coordinate ball `φ`; inside, let `L` be the image of the flat
strip, a piece of a band of `L` run through lengthwise, and `L'` the image of the strip whose
cross-section at the point `t` of the axis is turned by the angle `θ t`, where `θ` vanishes for
`t ≤ -2` and is `2πk` for `2 ≤ t`.  Then `[L'] = (-A³)^k [L]` in the Kauffman bracket skein
module. -/
theorem SkeinModule.mk_eq_zpow_smul_of_angleStrip [T2Space M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (A : Rˣ) {L L' : FramedLink I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b)
    (hstrip : IsCrossStrip b φ flatStrip)
    (hin : (L : Set M) ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (h0 : ∀ t, t ≤ -2 → θ t = 0)
    (h1 : ∀ t, 2 ≤ t → θ t = k * (2 * Real.pi))
    (hin' : (L' : Set M) ∩ φ '' standardBall =
      φ '' (angleStrip θ '' stripDomain ∩ standardBall))
    (hout : (L : Set M) \ φ '' standardBall = (L' : Set M) \ φ '' standardBall) :
    SkeinModule.mk o R A L' = (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  obtain ⟨b', i₀, t₀, c, e, hw, hset⟩ := exists_isWide hb hφ hstrip (hL ▸ hin)
  have e1 : L = surgeryLink hw (isStripOn_flat fun j : Fin 0 => j.elim0) :=
    FramedLink.ext (by rw [coe_surgeryLink_flat, hset, hL])
  have e2 : L' = surgeryLink hw (isStripOn_angleStrip hθ h0 h1 fun j : Fin 0 => j.elim0) := by
    refine FramedLink.ext ?_
    rw [coe_surgeryLink, stripSet, iUnion_of_empty, union_empty, ← angleStrip_image_inter,
      ← hin', hset, ← hL, hout]
    exact (sdiff_union_inter _ _).symm
  rw [e1, e2]
  exact mk_surgeryLink_angleStrip hw R A _ hθ h0 h1

end Skein
