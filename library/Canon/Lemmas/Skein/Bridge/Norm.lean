/-
A skein triple read on bands of its first member whose two strips have the same side up.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.SameSideManifold

/-!
# A skein triple on bands with the same side up

The definition of a skein triple gives a family of bands of the first member `L₊` of which the
two bands of the standard crossing are lengthwise pieces, run through with some speeds `c₁`, `c₂`
and transverse signs `e₁`, `e₂`.  Here the family is chosen so that `c₁ e₁ c₂ e₂ < 0`: the same
side of the link is up on both strands of the crossing.

When the two strands lie on different bands this is arranged by running the two bands backwards
and turning them over (`Skein.exists_bandFamily_crossing_of_ne`).  When they lie on the same band
there is nothing to choose, and the inequality holds because the two smoothings are framed links
(`Skein.mul_mul_mul_neg_of_crossing_of_eq`).

## Main result

* `Skein.IsSkeinTriple.exists_bands_same_side`: a skein triple, read on a family of bands of its
  first member whose two strips have the same side up.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- A flat skein triple, read on a family of bands of its first member whose two strips have the
same side up: the two smoothings are the first member with the standard smoothings put in the
ball, and the speeds `c₁`, `c₂` and transverse signs `e₁`, `e₂` with which the bands of the first
member run through the two strips of the crossing satisfy `c₁ e₁ c₂ e₂ < 0`. -/
theorem IsSkeinTriple.exists_bands_same_side [T2Space M] {o : Manifold.Orientation J M}
    {Lp L0 Li : FramedLink J M} (h : IsSkeinTriple o Lp L0 Li) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
      (L0 : Set M) = ((Lp : Set M) \ φ '' standardBall) ∪ φ '' (zeroSmoothing ∩ standardBall) ∧
      (Li : Set M) = ((Lp : Set M) \ φ '' standardBall) ∪ φ '' (inftySmoothing ∩ standardBall) ∧
      ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (i₁ i₂ : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ),
        IsBandFamily J b ∧ (Lp : Set M) = bandSet b ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ |e₁| = 1 ∧ |e₂| = 1 ∧
        (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s))) ∧
        (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) ∧
        bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
        c₁ * e₁ * (c₂ * e₂) < 0 := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLp, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hover⟩,
    ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hunder⟩⟩, hP, h0, h1, hout0, hout1⟩ := h
  have hL0 : (L0 : Set M) =
      ((Lp : Set M) \ φ '' standardBall) ∪ φ '' (zeroSmoothing ∩ standardBall) := by
    rw [hout0, ← h0, sdiff_union_inter]
  have hLi : (Li : Set M) =
      ((Lp : Set M) \ φ '' standardBall) ∪ φ '' (inftySmoothing ∩ standardBall) := by
    rw [hout1, ← h1, sdiff_union_inter]
  refine ⟨φ, hφ, hL0, hLi, ?_⟩
  by_cases hi : i₁ = i₂
  · subst hi
    obtain ⟨n₀, b₀, hb₀, hcar₀⟩ := L0.exists_bands
    obtain ⟨n₁, b₁, hb₁, hcar₁⟩ := Li.exists_bands
    have hcar₀' : (L0 : Set M) = bandSet b₀ := hcar₀
    have hcar₁' : (Li : Set M) = bandSet b₁ := hcar₁
    rw [hLp] at hP hout0 hout1
    rw [hcar₀'] at h0 hout0
    rw [hcar₁'] at h1 hout1
    exact ⟨n, b, i₁, i₁, t₁, c₁, e₁, t₂, c₂, e₂, hb, hLp, hc₁, hc₂, he₁, he₂, hover, hunder, hP,
      mul_mul_mul_neg_of_crossing_of_eq hb hφ.1 hφ.2.2 hc₁ hc₂ he₁ he₂ hover hunder hP hb₀ hb₁ h0
        h1 hout0 hout1⟩
  · obtain ⟨b', t₁', c₁', t₂', c₂', hb', hset, hc₁', hc₂', hover', hunder'⟩ :=
      exists_bandFamily_crossing_of_ne hb hi hc₁ hc₂ he₁ he₂ hover hunder
    refine ⟨n, b', i₁, i₂, t₁', c₁', 1, t₂', c₂', -1, hb', by rw [hset, hLp], hc₁'.ne', hc₂'.ne',
      abs_one, by rw [abs_neg, abs_one], fun x hx s hs => ?_, hunder', ?_, ?_⟩
    · rw [one_mul]
      exact hover' x hx s hs
    · rw [hset, ← hLp]
      exact hP
    · nlinarith [mul_pos hc₁' hc₂']

end Skein
