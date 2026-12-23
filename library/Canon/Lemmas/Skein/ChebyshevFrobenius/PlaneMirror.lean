/-
The mirror image of the plane model of a crossing: the `∞`-smoothing is the `0`-smoothing of the
reflected crossing.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneData
import Canon.Lemmas.Skein.ChebyshevFrobenius.Staircase
import Canon.Lemmas.Skein.Mirror

/-!
# The mirror image of the plane model of a crossing

The reflection `Skein.crossingMirror`, `(x, y, z) ↦ (-x, y, z)`, of `ℝ³` maps the standard
crossing onto itself, reverses the direction of its upper band, turns its lower band over, and
exchanges the two smoothings.  So the data of the plane model of a crossing in a ball `φ`
(`Skein.KCF.IsPlaneData`) give, for the reflected ball and the reversed orientation, data of the
same kind; the plane model of the reflected data is the plane model after the reflection
`Skein.KCF.flip` of the plane; and the `0`-smoothing of the reflected crossing is the
`∞`-smoothing of the crossing.  Statements on the `0`-smoothing which do not mention the
orientation therefore give the statements on the `∞`-smoothing.

## Main results

* `Skein.KCF.IsCrossing.mirror`, `Skein.KCF.IsPlaneData.mirror`: the reflected data.
* `Skein.KCF.planeModel_comp_crossingMirror`: the plane model of the reflected data.
* `Skein.KCF.smoothingSet_comp_crossingMirror`: the `0`-smoothing of the reflected crossing.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

/-- The `0`-smoothing of a crossing in the reflected ball is the `∞`-smoothing of the crossing. -/
theorem smoothingSet_comp_crossingMirror {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) :
    smoothingSet (φ ∘ crossingMirror) b zeroSmoothing = smoothingSet φ b inftySmoothing := by
  rw [smoothingSet, smoothingSet, image_comp_crossingMirror_standardBall,
    image_comp_crossingMirror, image_crossingMirror_zeroSmoothing]

/-- **The plane model of the reflected data** is the plane model after the reflection of the
plane in the line `x = 1/2`, at every point which is not a point of the lattice. -/
theorem planeModel_comp_crossingMirror {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M)
    (b₁ b₂ : ℝ × ℝ → M) (S₁ S₂ : ℝ → ℝ) (e₁ e₂ : ℝ) {q : ℝ × ℝ}
    (hq : |offHalf q.1| < 1 / 2 ∨ |offHalf q.2| < 1 / 2) :
    planeModel (φ ∘ crossingMirror) b₁ b₂ (fun x => S₁ (1 - x)) S₂ e₁ (-e₂) q =
      planeModel φ b₁ b₂ S₁ S₂ e₁ e₂ (flip q) := by
  have habs : |offHalf (1 - q.1)| = |offHalf q.1| := abs_offHalf_one_sub q.1
  unfold planeModel
  simp only [flip, habs]
  by_cases hw : |offHalf q.1| ≤ 5 / 16 ∧ |offHalf q.2| ≤ 5 / 16
  · rw [if_pos hw, if_pos hw, Function.comp_apply, crossingMirror_apply,
      offHalf_one_sub (hw.1.trans_lt (by norm_num))]
    congr 1
    ext k
    fin_cases k <;> simp
  · rw [if_neg hw, if_neg hw]
    by_cases hlt : |offHalf q.2| < |offHalf q.1|
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt]
      have hx : |offHalf q.1| < 1 / 2 := by
        rcases hq with hq | hq
        · exact hq
        · exact (not_lt.1 hlt).trans_lt hq
      rw [offHalf_one_sub hx]
      congr 2
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The reflected crossing.**  A crossing of two bands in the ball `φ` is, for the reversed
orientation, a crossing in the reflected ball, with the speed of the upper piece and the
transverse sign of the lower piece reversed. -/
theorem IsCrossing.mirror {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) :
    IsCrossing (-o) (φ ∘ crossingMirror) b i₁ i₂ t₁ (-c₁) e₁ t₂ c₂ (-e₂) where
  ball := by
    have h1 : IsOrientedBall (-(-o)) φ := by
      rw [Manifold.Orientation.neg_neg]
      exact h.ball
    exact h1.comp_crossingMirror
  bands := h.bands
  speed₁ := neg_ne_zero.2 h.speed₁
  speed₂ := h.speed₂
  sign₁ := h.sign₁
  sign₂ := by rw [abs_neg]; exact h.sign₂
  upper x hx s hs := by
    rw [Function.comp_apply, crossingMirror_overStrip, ← h.upper (-x) ⟨by linarith [hx.2],
      by linarith [hx.1]⟩ s hs, neg_mul, mul_neg]
  lower y hy s hs := by
    rw [Function.comp_apply, crossingMirror_underStrip, ← h.lower y hy (-s) ⟨by linarith [hs.2],
      by linarith [hs.1]⟩, neg_mul, mul_neg]
  inter := by
    rw [image_comp_crossingMirror_standardBall, image_comp_crossingMirror,
      image_crossingMirror_crossingTangle]
    exact h.inter

/-- **The reflected data of the plane model.**  The data of the plane model of a crossing in the
ball `φ` give data, for the reversed orientation, in the reflected ball: the speed of the first
band and the transverse sign of the second are reversed, and the first reparametrisation is
composed with `x ↦ 1 - x`. -/
theorem IsPlaneData.mirror {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {S₁ S₂ : ℝ → ℝ}
    (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) :
    IsPlaneData (-o) (φ ∘ crossingMirror) b i₁ i₂ t₁ (-c₁) e₁ t₂ c₂ (-e₂) (fun x => S₁ (1 - x))
      S₂ where
  crossing := h.crossing.mirror
  ne := h.ne
  contDiff₁ := h.contDiff₁.comp (contDiff_const.sub contDiff_id)
  deriv_ne₁ x := by
    have hd : HasDerivAt (fun x : ℝ => S₁ (1 - x)) (deriv S₁ (1 - x) * -1) x :=
      ((h.contDiff₁.differentiable (by simp) (1 - x)).hasDerivAt).comp x
        ((hasDerivAt_id x).const_sub 1)
    rw [hd.deriv]
    exact mul_ne_zero (h.deriv_ne₁ _) (by norm_num)
  shift₁ := by
    obtain ⟨m, hm, hS⟩ := h.shift₁
    refine ⟨-m, by rwa [abs_neg], fun x => ?_⟩
    have := hS (1 - (x + 1))
    rw [show (1 : ℝ) - (x + 1) + 1 = 1 - x by ring] at this
    push_cast
    linarith
  window₁ x hx := by
    rw [h.window₁ (1 - x) (by rwa [show (1 : ℝ) - x - 1 / 2 = -(x - 1 / 2) by ring, abs_neg])]
    ring
  contDiff₂ := h.contDiff₂
  deriv_ne₂ := h.deriv_ne₂
  shift₂ := h.shift₂
  window₂ := h.window₂

end Skein.KCF
