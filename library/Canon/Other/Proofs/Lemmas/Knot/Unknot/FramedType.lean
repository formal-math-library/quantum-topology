import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal

/-!
# A framed unknot is determined by its framing number

Two framings of a round circle with the same framing number are homotopic, so two framed unknots
with the same framing number are isotopic up to direction.

## Main results

* `Canon.SpatialFramedLink.isIsotopicUnoriented_of_isUnknot`
-/

noncomputable section

open Set
open scoped ContDiff Real

namespace Canon

namespace IsShadowImmersed

variable {γ v w : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsShadowImmersed γ)

include hγ

/-- On a curve with an immersed shadow and a point of it covered once, framings with the same
linking number with the shifted curve are homotopic. -/
theorem areFramingsHomotopic_of_hasPushOffLinking_eq (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
    {t₀ : ℝ} (ht₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ k : ℤ, s = t₀ + k)
    (hv : IsFraming γ v) (hw : IsFraming γ w) {f : ℤ} (hlv : HasPushOffLinking γ v f)
    (hlw : HasPushOffLinking γ w f) : AreFramingsHomotopic γ v w := by
  obtain ⟨K, hK⟩ := hγ.exists_hasPushOffLinking_turned hinj ht₀
  have key : ∀ {u}, IsFraming γ u → HasPushOffLinking γ u f →
      AreFramingsHomotopic γ u (turnedField γ fun t => ((f - K : ℤ) : ℝ) * (2 * π) * t) := by
    intro u hu hlu
    obtain ⟨k, hk⟩ := hγ.exists_areFramingsHomotopic_turnedField hu
    have hhom := hk (fun t => k * (2 * π) * t) (contDiff_const.mul contDiff_id) fun t => by ring
    obtain ⟨V, hVs, hVf, hV0, hV1⟩ := id hhom
    have h := HasPushOffLinking.of_family (Γ := fun _ => γ) (W := V)
      (hγ.smooth.comp contDiff_snd) hVs (fun _ => hγ.periodic) (fun _ => hinj)
      (fun _ t h0 => by
        have h2 := hγ.sq_pos t
        rw [h0] at h2
        simp at h2) hVf (k := f) (by rw [hV0]; exact hlu)
    rw [hV1] at h
    obtain ⟨ε, h1, h2⟩ := ((hK k).and h).exists
    obtain rfl : k = f - K := by
      have : ((K + k : ℤ) : ℝ) = (f : ℝ) := h1.symm.trans h2
      have : K + k = f := by exact_mod_cast this
      omega
    exact hhom
  exact (key hv hlv).trans (key hw hlw).symm

end IsShadowImmersed

namespace SpatialFramedLink

/-- Framed links isotopic as links to one round circle, with one framing number, are isotopic. -/
theorem isIsotopic_of_isIsotopic_unlink_one {F G : SpatialFramedLink}
    (hF : F.toLink.IsIsotopic (Link.unlink 1)) (hG : G.toLink.IsIsotopic (Link.unlink 1)) {f : ℤ}
    (hf : ∀ i, F.framingNumber i = f) (hg : ∀ i, G.framingNumber i = f) : F.IsIsotopic G := by
  obtain ⟨⟨L, v, hv⟩, hL, hFv⟩ := F.exists_isIsotopic_toLink_eq hF
  obtain ⟨⟨L', w, hw⟩, hL', hGw⟩ := G.exists_isIsotopic_toLink_eq hG
  obtain rfl : L = Link.unlink 1 := hL
  obtain rfl : L' = Link.unlink 1 := hL'
  refine hFv.trans (IsIsotopic.trans ?_ hGw.symm)
  refine ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl, fun i => ?_⟩
  simp only [AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id,
    ContinuousLinearMap.id_apply]
  have hγ : IsShadowImmersed ((Link.unlink 1).curve i) :=
    ⟨(Link.unlink 1).smooth i, (Link.unlink 1).periodic i, fun t => by
      rw [CircleFraming.curve_unlink_one, HopfPair.deriv_horizontalCircle]
      simp only [Matrix.cons_val]
      rw [show (-(2 * π * Real.sin (2 * π * t))) ^ 2 +
          (2 * π * Real.cos (2 * π * t)) ^ 2 = (2 * π) ^ 2 by
        linear_combination (2 * π) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * t)]
      positivity⟩
  have hz : ∀ t, (Link.unlink 1).curve i t 2 = 0 := fun t => by
    rw [CircleFraming.curve_unlink_one]; simp [HopfPair.horizontalCircle]
  refine hγ.areFramingsHomotopic_of_hasPushOffLinking_eq
    (fun s t e => ((Link.unlink 1).eq_imp i i s t e).2) (t₀ := 0) (fun s h₀ h₁ => ?_) (hv i) (hw i)
    (f := f) ?_ ?_
  · obtain ⟨k, hk⟩ := ((Link.unlink 1).eq_imp i i 0 s
      (PiLp.ext fun j => by
        fin_cases j
        exacts [h₀.symm, h₁.symm, (hz _).trans (hz _).symm])).2
    exact ⟨k, hk⟩
  · obtain ⟨e, he⟩ := hFv.exists_framingNumber_eq
    obtain ⟨i', rfl⟩ := e.surjective i
    have h := hasPushOffLinking_framingNumber ⟨Link.unlink 1, v, hv⟩ (e i')
    rwa [he i', hf] at h
  · obtain ⟨e, he⟩ := hGw.exists_framingNumber_eq
    obtain ⟨i', rfl⟩ := e.surjective i
    have h := hasPushOffLinking_framingNumber ⟨Link.unlink 1, w, hw⟩ (e i')
    rwa [he i', hg] at h

/-- Framed unknots with one framing number are isotopic up to direction. -/
theorem isIsotopicUnoriented_of_isUnknot {F G : SpatialFramedLink} (hF : F.toLink.IsUnknot)
    (hG : G.toLink.IsUnknot) {f : ℤ} (hf : ∀ i, F.framingNumber i = f)
    (hg : ∀ i, G.framingNumber i = f) : F.IsIsotopicUnoriented G := by
  obtain ⟨r, hr⟩ := hF
  obtain ⟨s, hs⟩ := hG
  refine (isIsotopicUnoriented_reverseComponents F r).trans (IsIsotopicUnoriented.trans ?_
    (isIsotopicUnoriented_reverseComponents G s).symm)
  exact (isIsotopic_of_isIsotopic_unlink_one (F := F.reverseComponents r)
    (G := G.reverseComponents s) hr hs
    (fun i => (F.framingNumber_reverseComponents r i).trans (hf i))
    fun i => (G.framingNumber_reverseComponents s i).trans (hg i)).isIsotopicUnoriented

end SpatialFramedLink

end Canon
