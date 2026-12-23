/-
A product of a torus and the line in coordinates which agree with its two ends far out.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CylinderGluing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightened coordinates of a product of a torus and the line

The heights of the two ends are joined by an increasing change of the line, so that the ends are
the two halves of one product of a torus and the line.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.CylinderCoordinates.exists_straight`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.CylinderCoordinates

/-- An increasing bijection of the line equal to `h₀` far up and to `h₁`, read backwards, far
down. -/
private theorem exists_joinedHeight {h₀ h₁ : ℝ → ℝ} (hs₀ : ContDiff ℝ ∞ h₀)
    (hs₁ : ContDiff ℝ ∞ h₁) (hd₀ : ∀ t, 0 < deriv h₀ t) (hd₁ : ∀ t, deriv h₁ t < 0)
    {l u : ℝ} (hlu : l < u) (hr₀ : range h₀ = Ioi u) (hr₁ : range h₁ = Iio l) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧ Function.Surjective φ ∧
      (∀ t, 0 ≤ t → φ (t + 1 / 2) = h₀ t) ∧ ∀ t, 0 ≤ t → φ (-t - 1 / 2) = h₁ t := by
  set A : ℝ → ℝ := fun σ => h₁ (-σ - 1 / 2) with hA
  set B : ℝ → ℝ := fun σ => h₀ (σ - 1 / 2) with hB
  set s : ℝ → ℝ := fun σ => Real.smoothTransition (σ + 1 / 2) with hs
  set φ : ℝ → ℝ := fun σ => A σ + s σ * (B σ - A σ)
  have hAB : ∀ σ, A σ < B σ := fun σ => by
    have h0 : A σ ∈ Iio l := hr₁ ▸ mem_range_self _
    have h1 : B σ ∈ Ioi u := hr₀ ▸ mem_range_self _
    exact (lt_trans h0 hlu).trans h1
  have hAd : ∀ σ, HasDerivAt A (-deriv h₁ (-σ - 1 / 2)) σ := fun σ =>
    (((hs₁.differentiable (by simp) _).hasDerivAt).comp σ
      ((hasDerivAt_id σ).neg.sub_const (1 / 2))).congr_deriv (mul_neg_one _)
  have hBd : ∀ σ, HasDerivAt B (deriv h₀ (σ - 1 / 2)) σ := fun σ =>
    (((hs₀.differentiable (by simp) _).hasDerivAt).comp σ
      ((hasDerivAt_id σ).sub_const (1 / 2))).congr_deriv (mul_one _)
  have hss : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hsmono : Monotone s := fun a b h =>
    Real.smoothTransition.monotone (by linarith)
  have hAs : ContDiff ℝ ∞ A := hs₁.comp ((contDiff_id.neg).sub contDiff_const)
  have hBs : ContDiff ℝ ∞ B := hs₀.comp (contDiff_id.sub contDiff_const)
  have hφ : ContDiff ℝ ∞ φ := hAs.add (hss.mul (hBs.sub hAs))
  have htop : ∀ t, 0 ≤ t → φ (t + 1 / 2) = h₀ t := fun t ht => by
    show A (t + 1 / 2) + Real.smoothTransition (t + 1 / 2 + 1 / 2) *
      (B (t + 1 / 2) - A (t + 1 / 2)) = h₀ t
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]
    simp [hB]
  have hbot : ∀ t, 0 ≤ t → φ (-t - 1 / 2) = h₁ t := fun t ht => by
    show A (-t - 1 / 2) + Real.smoothTransition (-t - 1 / 2 + 1 / 2) *
      (B (-t - 1 / 2) - A (-t - 1 / 2)) = h₁ t
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    show h₁ (-(-t - 1 / 2) - 1 / 2) = h₁ t
    ring_nf
  refine ⟨φ, hφ, fun σ => ?_, fun y => ?_, htop, hbot⟩
  · have hd := (hAd σ).add (((hss.differentiable (by simp) σ).hasDerivAt).mul
      ((hBd σ).sub (hAd σ)))
    rw [show deriv φ σ = _ from hd.deriv]
    have h1 := hd₁ (-σ - 1 / 2)
    have h2 := hd₀ (σ - 1 / 2)
    have h3 : 0 ≤ s σ := Real.smoothTransition.nonneg _
    have h4 : s σ ≤ 1 := Real.smoothTransition.le_one _
    have h5 : 0 ≤ deriv s σ := hsmono.deriv_nonneg
    have h6 : 0 < (1 - s σ) * -deriv h₁ (-σ - 1 / 2) + s σ * deriv h₀ (σ - 1 / 2) := by
      rcases h3.eq_or_lt with h | h
      · rw [← h]
        linarith
      · have := mul_pos h h2
        have := mul_nonneg (show 0 ≤ 1 - s σ by linarith)
          (show 0 ≤ -deriv h₁ (-σ - 1 / 2) by linarith)
        linarith
    have h7 := mul_nonneg h5 (show 0 ≤ B σ - A σ by linarith [hAB σ])
    simp only [Pi.sub_apply] at *
    linarith
  · have hm₀ : StrictMono h₀ := strictMono_of_deriv_pos hd₀
    have hm₁ : StrictAnti h₁ := strictAnti_of_deriv_neg hd₁
    obtain ⟨t₀, ht₀⟩ : max y (h₀ 0) + 1 ∈ range h₀ := by
      rw [hr₀]
      have : h₀ 0 ∈ Ioi u := hr₀ ▸ mem_range_self _
      exact lt_of_lt_of_le (mem_Ioi.1 this) (by linarith [le_max_right y (h₀ 0)])
    obtain ⟨t₁, ht₁⟩ : min y (h₁ 0) - 1 ∈ range h₁ := by
      rw [hr₁]
      have : h₁ 0 ∈ Iio l := hr₁ ▸ mem_range_self _
      exact lt_of_le_of_lt (by linarith [min_le_right y (h₁ 0)]) (mem_Iio.1 this)
    have p₀ : 0 ≤ t₀ := (hm₀.lt_iff_lt.1 (by linarith [le_max_right y (h₀ 0)])).le
    have p₁ : 0 ≤ t₁ := (hm₁.lt_iff_gt.1 (by linarith [min_le_right y (h₁ 0)])).le
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -t₁ - 1 / 2 ≤ t₀ + 1 / 2 by linarith)
      hφ.continuous.continuousOn (show y ∈ Icc (φ (-t₁ - 1 / 2)) (φ (t₀ + 1 / 2)) by
        rw [hbot _ p₁, htop _ p₀]
        exact ⟨by linarith [min_le_left y (h₁ 0)], by linarith [le_max_left y (h₀ 0)]⟩)
    exact ⟨x, hx⟩

variable {W : TorusManifold} (C : W.CylinderCoordinates)

/-- **Straightened coordinates**: the two ends are the halves `σ ≥ 1/2` and `σ ≤ -1/2` of one
product of a torus and the line, the lower one with the two circles exchanged. -/
theorem exists_straight (h₀ : ∀ q, C.torusMap 0 q = q) (h₁ : ∀ q, C.torusMap 1 q = q.swap) :
    ∃ G : Diffeomorph endModel (𝓡 3) (Torus × ℝ) W.carrier ∞,
      (∀ (q : Torus) (t : ℝ), 0 ≤ t → W.torusEnd (C.ends 0) (q, t) = G (q, t + 1 / 2)) ∧
      ∀ (q : Torus) (t : ℝ), 0 ≤ t →
        W.torusEnd (C.ends 1) (q, t) = G (q.swap, -t - 1 / 2) := by
  obtain ⟨φ, hφ, hd, hsurj, ht, hb⟩ := exists_joinedHeight (C.contDiff_height 0)
    (C.contDiff_height 1) C.deriv_height_pos C.deriv_height_neg C.lower_lt_upper
    C.range_height_upper C.range_height_lower
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hφ.contMDiff) ?_
    rw [mfderiv_eq_fderiv, ((hφ.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
    exact show Function.Bijective fun u : ℝ => u * deriv φ t from
      ⟨fun u v h => mul_right_cancel₀ (hd t).ne' h,
        fun v => ⟨v / deriv φ t, div_mul_cancel₀ v (hd t).ne'⟩⟩
  set ψ := hl.diffeomorphOfBijective ⟨(strictMono_of_deriv_pos hd).injective, hsurj⟩
  refine ⟨((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞).prodCongr ψ).trans C.coord,
    fun q t ht' => ?_, fun q t ht' => ?_⟩
  · rw [C.torusEnd_ends, h₀]
    exact congrArg (fun z => C.coord (q, z)) (ht t ht').symm
  · rw [C.torusEnd_ends, h₁]
    exact congrArg (fun z => C.coord (q.swap, z)) (hb t ht').symm

end SeibergWitten.TorsionSide.TorusManifold.CylinderCoordinates

end
