/-
Strip surgery in a chart inside a coordinate ball.
-/
import Canon.Lemmas.Skein.TwistSurgery

/-!
# Strip surgery in a chart inside a coordinate ball

A family of bands `b` meets an oriented coordinate ball `φ` in a picture `T ⊆ ℝ³`, for instance
the standard crossing.  A one-strand move of the picture is a strip surgery
(`Skein.StripSurgery.surgery`) in a smaller chart `φ ∘ α`, where `α` is an oriented coordinate
ball of `ℝ³` inside the standard ball which meets the picture in the flat strip only.  This file
carries the hypotheses and the conclusions of strip surgery between the chart `φ ∘ α` and the
ball `φ`, so that several such moves can be made one after the other.

## Main results

* `Skein.IsCrossStrip.comp_chart`: lengthwise pieces of bands through a chart of `ℝ³`.
* `Skein.StripSurgery.exists_isWide_comp`: the band runs through the chart `φ ∘ α` as a wide
  flat strip, after a change of the bands off the closed strips.
* `Skein.StripSurgery.coe_surgeryLink_inter_comp`, `Skein.StripSurgery.coe_surgeryLink_diff_comp`:
  the picture of the surgery in the ball `φ`, and its part outside the ball.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Pieces

variable {M : Type*} {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- Two families of maps which agree on the closed strips sweep out the same subset. -/
theorem bandSet_congr_of_eqOn_strip (hbb : ∀ i τ s, |s| ≤ 1 → b' i (τ, s) = b i (τ, s)) :
    bandSet b' = bandSet b := by
  ext x
  constructor
  · rintro ⟨i, τ, s, hs, rfl⟩
    exact ⟨i, τ, s, hs, (hbb i τ s hs).symm⟩
  · rintro ⟨i, τ, s, hs, rfl⟩
    exact ⟨i, τ, s, hs, hbb i τ s hs⟩

/-- A lengthwise piece of a band, seen through a chart `α` of `ℝ³` in which a piece of it,
run through at the speed `k`, is the strip `σ'`. -/
theorem IsCrossStrip.comp_chart {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsCrossStrip b φ σ)
    {a k e' : ℝ} (hk : k ≠ 0) (he' : |e'| = 1)
    (hmem : ∀ t ∈ Icc (-3 : ℝ) 3, a + k * t ∈ Icc (-3 : ℝ) 3)
    (heq : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, α (σ' (t, s)) = σ (a + k * t, e' * s)) :
    IsCrossStrip b (fun p => φ (α p)) σ' := by
  obtain ⟨i, t₀, c, e, hc, he, hs⟩ := h
  refine ⟨i, t₀ + c * a, c * k, e * e', mul_ne_zero hc hk, by rw [abs_mul, he, he', one_mul],
    fun t ht s hs' => ?_⟩
  have hes : e' * s ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.1
    rw [abs_mul, he', one_mul]
    exact abs_le.2 hs'
  show b i _ = φ (α (σ' (t, s)))
  rw [heq t ht s hs', ← hs (a + k * t) (hmem t ht) (e' * s) hes]
  congr 2 <;> ring

/-- The part of a family of bands in a chart inside a coordinate ball, from its picture `T` in
the ball and the part `P` of the picture in the chart. -/
theorem bandSet_inter_image_comp (hφ : InjOn φ standardBall)
    {T P : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : bandSet b ∩ φ '' standardBall = φ '' (T ∩ standardBall))
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hsub : α '' standardBall ⊆ standardBall) (hP : T ∩ α '' standardBall = α '' P) :
    bandSet b ∩ (fun p => φ (α p)) '' standardBall = (fun p => φ (α p)) '' P := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    have hαp : α p ∈ standardBall := hsub ⟨p, hp, rfl⟩
    have h1 : φ (α p) ∈ φ '' (T ∩ standardBall) := hT ▸ ⟨hx, α p, hαp, rfl⟩
    obtain ⟨y, ⟨hyT, hyB⟩, hy⟩ := h1
    have hyp : y = α p := hφ hyB hαp hy
    have h2 : α p ∈ α '' P := hP ▸ ⟨hyp ▸ hyT, p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := h2
    exact ⟨q, hq, congrArg φ hqp⟩
  · rintro ⟨q, hq, rfl⟩
    have h1 : α q ∈ T ∩ α '' standardBall := hP ▸ ⟨q, hq, rfl⟩
    obtain ⟨hqT, p, hp, hpq⟩ := h1
    have hαq : α q ∈ standardBall := hpq ▸ hsub ⟨p, hp, rfl⟩
    have h2 : φ (α q) ∈ bandSet b ∩ φ '' standardBall := hT ▸ ⟨α q, ⟨hqT, hαq⟩, rfl⟩
    exact ⟨h2.1, p, hp, congrArg φ hpq⟩

end Pieces

namespace StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m : ℕ} {b : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {o : Manifold.Orientation I M}

/-- **A wide chart inside a picture.**  Let the family of bands `b` meet the oriented coordinate
ball `φ` in the picture `T`, and let `α` be an oriented coordinate ball of `ℝ³` inside the
standard ball which meets the picture in the flat strip only, the flat strip being, through
`φ ∘ α`, a lengthwise piece of the band `b i₀`.  Then the bands can be changed off the closed
strips so that the band `b i₀` runs through the chart `φ ∘ α` as a wide flat strip. -/
theorem exists_isWide_comp [T2Space M] (hb : IsBandFamily I b) (hφ : IsOrientedBall o φ)
    {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : bandSet b ∩ φ '' standardBall = φ '' (T ∩ standardBall))
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : IsOrientedBall (Manifold.Orientation.euclidean 3) α)
    (hsub : α '' standardBall ⊆ standardBall) {i₀ : Fin n} {t₀ c e : ℝ} (hc : c ≠ 0)
    (he : |e| = 1)
    (hs : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (t₀ + c * t, e * s) = φ (α (flatStrip (t, s))))
    (hinter : T ∩ α '' standardBall = α '' (flatStrip '' stripDomain ∩ standardBall)) :
    ∃ b' : Fin n → ℝ × ℝ → M, (∀ i τ s, |s| ≤ 1 → b' i (τ, s) = b i (τ, s)) ∧
      IsWide I o b' (fun p => φ (α p)) i₀ t₀ c e := by
  have hball := hφ.comp_euclidean hα hsub
  obtain ⟨b', hb', hbb, hwide⟩ := hb.exists_wide_strip hball hc he hs
  refine ⟨b', hbb, hb', hball, hc, he, fun t ht s hs' => ?_, fun t ht s hs' => ?_, ?_⟩
  · exact hwide t (by rwa [neg_div]) s hs'
  · rw [hbb i₀ _ _ (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs')]
    exact hs t ht s hs'
  · rw [bandSet_congr_of_eqOn_strip hbb, bandSet_inter_image_comp hφ.2.2 hT hsub hinter,
      flatStrip_image_inter]
    rfl

variable {i₀ : Fin n} {t₀ c e : ℝ} {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The picture of a surgery in a chart inside a coordinate ball.**  If the family of bands
meets the ball `φ` in the picture `T`, then the surgery in the chart `φ ∘ α` meets it in the
picture `T` with its part in the chart replaced by the strip and the loops. -/
theorem coe_surgeryLink_inter_comp [T2Space M] (h : IsWide I o b (fun p => φ (α p)) i₀ t₀ c e)
    (hS : IsStripOn 1 S ℓ) (hφ : InjOn φ standardBall) (hsub : α '' standardBall ⊆ standardBall)
    {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : bandSet b ∩ φ '' standardBall = φ '' (T ∩ standardBall)) :
    (surgeryLink h hS : Set M) ∩ φ '' standardBall =
      φ '' (((T \ α '' standardBall) ∪ α '' stripSet S ℓ) ∩ standardBall) := by
  rw [coe_surgeryLink]
  ext x
  constructor
  · rintro ⟨⟨hx, hnot⟩ | ⟨q, hq, rfl⟩, hxB⟩
    · have h1 : x ∈ φ '' (T ∩ standardBall) := hT ▸ ⟨hx, hxB⟩
      obtain ⟨y, ⟨hyT, hyB⟩, rfl⟩ := h1
      refine ⟨y, ⟨Or.inl ⟨hyT, ?_⟩, hyB⟩, rfl⟩
      rintro ⟨p, hp, rfl⟩
      exact hnot ⟨p, hp, rfl⟩
    · exact ⟨α q, ⟨Or.inr ⟨q, hq, rfl⟩, hsub ⟨q, hS.stripSet_subset hq, rfl⟩⟩, rfl⟩
  · rintro ⟨y, ⟨⟨hyT, hynot⟩ | ⟨q, hq, rfl⟩, hyB⟩, rfl⟩
    · have h1 : φ y ∈ bandSet b ∩ φ '' standardBall := hT ▸ ⟨y, ⟨hyT, hyB⟩, rfl⟩
      refine ⟨Or.inl ⟨h1.1, ?_⟩, h1.2⟩
      rintro ⟨p, hp, hpy⟩
      exact hynot ⟨p, hp, hφ (hsub ⟨p, hp, rfl⟩) hyB hpy⟩
    · exact ⟨Or.inr ⟨q, hq, rfl⟩, α q, hyB, rfl⟩

/-- A surgery in a chart inside a coordinate ball does not change the bands outside the
ball. -/
theorem coe_surgeryLink_diff_comp [T2Space M] (h : IsWide I o b (fun p => φ (α p)) i₀ t₀ c e)
    (hS : IsStripOn 1 S ℓ) (hsub : α '' standardBall ⊆ standardBall) :
    (surgeryLink h hS : Set M) \ φ '' standardBall = bandSet b \ φ '' standardBall := by
  rw [coe_surgeryLink]
  ext x
  constructor
  · rintro ⟨⟨hx, -⟩ | ⟨q, hq, rfl⟩, hxB⟩
    · exact ⟨hx, hxB⟩
    · exact absurd ⟨α q, hsub ⟨q, hS.stripSet_subset hq, rfl⟩, rfl⟩ hxB
  · rintro ⟨hx, hxB⟩
    refine ⟨Or.inl ⟨hx, ?_⟩, hxB⟩
    rintro ⟨p, hp, rfl⟩
    exact hxB ⟨α p, hsub ⟨p, hp, rfl⟩, rfl⟩

end StripSurgery

end Skein
