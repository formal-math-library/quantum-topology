/-
The two smoothings of a crossing of a family of bands are framed links.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SkeinTripleAt
import Canon.Lemmas.Skein.SmoothingTransfer
import Canon.Lemmas.Skein.StripSurgery

/-!
# The skein triple of a crossing

A crossing of a family of bands in an oriented ball (`Skein.KCF.IsCrossing`) whose two strands
lie on different bands, or on the same band with the same side up, is the crossing of a skein
triple with named data (`Skein.KCF.IsSkeinTripleAt`): by `Skein.exists_bands_of_smoothing` its
two smoothings are swept out by families of bands.

## Main statements

* `Skein.KCF.IsCrossing.exists_isSkeinTripleAt`: the skein triple of a crossing.
* `Skein.KCF.smoothingSet_comp_eq`: the smoothing set of a crossing in a smaller ball, as the
  image of a picture of the larger ball.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The skein triple of a crossing.**  A crossing of a family of bands in an oriented ball,
the two strands of which lie on the same band only with the same side up, is the crossing of a
skein triple: the two smoothings are framed links. -/
theorem IsCrossing.exists_isSkeinTripleAt [T2Space M] [FiniteDimensional ℝ E]
    {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0) :
    ∃ L0 Li : FramedLink I M,
      IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ ⟨bandSet b, n, b, h.bands, rfl⟩ L0 Li := by
  have hder : ∀ p ∈ standardBall,
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p) := fun p _ =>
    (StripSurgery.bijective_mfderiv_of_isOrientedBall h.ball p).1
  have hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p) := fun p _ =>
    StripSurgery.isInteriorPoint_of_isOrientedBall h.ball p
  obtain ⟨n0, b0, hb0, hset0, -, -⟩ := exists_bands_of_smoothing h.bands h.ball.1 h.ball.2.2 hder
    hint h.speed₁ h.speed₂ h.sign₁ h.sign₂ h.upper h.lower h.inter hside
    (T := zeroSmoothing) (C := KauffmanSphere.zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n1, b1, hb1, hset1, -, -⟩ := exists_bands_of_smoothing h.bands h.ball.1 h.ball.2.2 hder
    hint h.speed₁ h.speed₂ h.sign₁ h.sign₂ h.upper h.lower h.inter hside
    (T := inftySmoothing) (C := KauffmanSphere.inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  have hin : ∀ (A : Set M) (T : Set (EuclideanSpace ℝ (Fin 3))),
      (A \ φ '' standardBall ∪ φ '' (T ∩ standardBall)) ∩ φ '' standardBall =
        φ '' (T ∩ standardBall) := by
    intro A T
    ext x
    constructor
    · rintro ⟨⟨-, hx⟩ | hx, hx'⟩
      · exact absurd hx' hx
      · exact hx
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Or.inr ⟨p, hp, rfl⟩, p, hp.2, rfl⟩
  have hout : ∀ (A : Set M) (T : Set (EuclideanSpace ℝ (Fin 3))),
      A \ φ '' standardBall =
        (A \ φ '' standardBall ∪ φ '' (T ∩ standardBall)) \ φ '' standardBall := by
    intro A T
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨Or.inl ⟨hx, hx'⟩, hx'⟩
    · rintro ⟨⟨hx, -⟩ | ⟨p, hp, rfl⟩, hx'⟩
      · exact ⟨hx, hx'⟩
      · exact absurd ⟨p, hp.2, rfl⟩ hx'
  refine ⟨⟨bandSet b0, n0, b0, hb0, rfl⟩, ⟨bandSet b1, n1, b1, hb1, rfl⟩, ?_⟩
  refine ⟨h.ball, h.bands, rfl, h.speed₁, h.sign₁, h.upper, h.speed₂, h.sign₂, h.lower, h.inter,
    ?_, ?_, ?_, ?_⟩
  · change bandSet b0 ∩ _ = _
    rw [hset0]
    exact hin _ _
  · change bandSet b1 ∩ _ = _
    rw [hset1]
    exact hin _ _
  · change bandSet b \ _ = bandSet b0 \ _
    rw [hset0]
    exact hout _ _
  · change bandSet b \ _ = bandSet b1 \ _
    rw [hset1]
    exact hout _ _

section Picture

variable {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The smoothing set of a crossing in a ball `φ ∘ α` inside a ball `φ`, for a family of bands
which is the image of a picture `T` in the ball `φ`: it is the image of the picture `T` with its
part in the ball `α` replaced by the image of the picture of the smoothing. -/
theorem smoothingSet_comp_eq (hinj : InjOn φ standardBall)
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : α '' standardBall ⊆ standardBall) {m : ℕ} {b' : Fin m → ℝ × ℝ → M} {A : Set M}
    {T Z : Set (EuclideanSpace ℝ (Fin 3))}
    (hb' : bandSet b' = A \ φ '' standardBall ∪ φ '' (T ∩ standardBall)) :
    smoothingSet (fun p => φ (α p)) b' Z =
      A \ φ '' standardBall ∪
        φ '' ((T \ α '' standardBall ∪ α '' (Z ∩ standardBall)) ∩ standardBall) := by
  rw [smoothingSet, hb', ← image_image φ α, ← image_image φ α]
  ext x
  constructor
  · rintro (⟨hx | ⟨t, ht, rfl⟩, hnot⟩ | ⟨y, hy, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨t, ⟨Or.inl ⟨ht.1, fun hc => hnot ⟨t, hc, rfl⟩⟩, ht.2⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨Or.inr hy, hα (image_mono inter_subset_right hy)⟩, rfl⟩
  · rintro (hx | ⟨y, ⟨hy | hy, hyB⟩, rfl⟩)
    · exact Or.inl ⟨Or.inl hx, fun ⟨c, hc, hcx⟩ => hx.2 ⟨c, hα hc, hcx⟩⟩
    · refine Or.inl ⟨Or.inr ⟨y, ⟨hy.1, hyB⟩, rfl⟩, ?_⟩
      rintro ⟨c, hc, hcy⟩
      have : c = y := hinj (hα hc) hyB hcy
      exact hy.2 (this ▸ hc)
    · exact Or.inr ⟨y, hy, rfl⟩

end Picture

end Skein.KCF
