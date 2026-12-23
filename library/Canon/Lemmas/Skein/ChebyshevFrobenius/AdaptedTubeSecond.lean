/-
A tube adapted to a ball along a strip which runs along the second axis.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.AdaptedTubeExists
import Canon.Lemmas.Skein.ChebyshevFrobenius.AdaptedTubeBasic

/-!
# A tube adapted to a ball along the second axis

A band which passes a ball along a strip running along the second axis has a tube adapted to the
ball: the ball turned by a quarter turn about the third axis sees the strip along its first axis,
and the tube adapted to the turned ball is adapted to the ball along the second axis.

## Main results

* `Skein.KCF.exists_isAdaptedTube_alongSecond`: the adapted tube along the second axis.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A band `c` which passes the ball `φ` along the strip `(t, s) ↦ (s / 4, t, h t)`, which runs
along the second axis, and meets the ball only there, has a tube adapted to the ball inside any
neighbourhood `V` of its core; the reparametrisation `S` is the affine one on the window. -/
theorem exists_isAdaptedTube_alongSecond [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    {c : ℝ × ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ c) (hper : ∀ s t, c (s + 1, t) = c (s, t))
    (hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (s, 0)))
    (hcore : ∀ s s', c (s, 0) = c (s', 0) → ∃ k : ℤ, s' = s + k)
    (hint : ∀ s, I.IsInteriorPoint (c (s, 0))) {t₀ c₀ e : ℝ} (hc₀ : c₀ ≠ 0) (he : |e| = 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh1 : ∀ t, |h t| ≤ 1)
    (hstrip : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c (t₀ + c₀ * t, e * s) = φ !₂[s / 4, t, h t])
    (hout : ∀ s, c (s, 0) ∈ φ '' standardBall → ∃ k : ℤ, |s - t₀ - k| ≤ 3 * |c₀|)
    {V : Set M} (hV : IsOpen V) (hcV : ∀ s, c (s, 0) ∈ V) :
    ∃ (S : ℝ → ℝ) (r : ℝ) (π : EuclideanSpace ℝ (Fin 3) → M),
      IsAdaptedTube o φ (alongSecond h) c S (-(32 * e)) r π ∧ range π ⊆ V ∧
        ∀ y, |y - 1 / 2| ≤ 5 / 16 → S y = t₀ + c₀ * (8 * (y - 1 / 2)) := by
  have hstrip' : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c (t₀ + c₀ * t, -e * s) = (φ ∘ quarterTurn) !₂[t, s / 4, h t] := by
    intro t ht s hs
    have h1 := hstrip t ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [Function.comp_apply, quarterTurn_apply, show -e * s = e * -s by ring, h1]
    congr 1
    ext k
    fin_cases k <;> simp [neg_div]
  obtain ⟨S, r, π, hT, hπ, hS⟩ := exists_isAdaptedTube_alongFirst o hE hφ.comp_quarterTurn hc
    hper hinj hcore hint hc₀ (e := -e) (by rwa [abs_neg]) hh hh1 hstrip'
    (fun s hs => hout s (by rwa [image_comp_quarterTurn_standardBall] at hs)) hV hcV
  exact ⟨S, r, π, hT.alongSecond_of_comp_quarterTurn, hπ, hS⟩

end Skein.KCF
