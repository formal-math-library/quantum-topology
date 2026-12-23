/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Window
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# The plane curve of an end window is immersed at the end

Let the rectangle `j` of a parametrisation of a boundary tangle leave its end `e` along a
vertical ribbon over a plane curve `τ ↦ (X₀ τ, Y₀ τ)` of a chart `ψ` at the boundary.  The
differential of the rectangle is injective at the end, so the plane curve has nonzero velocity
there: otherwise the curve of constant height on the ribbon through the middle of the end would
have velocity zero.

## Main result

* `Skein.KRel.deriv_ne_zero_of_endWindow`: the velocity of the plane curve at the end.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The plane curve of an end window is immersed at the end.**  If the rectangle `j` of a
boundary tangle leaves its end `e` along the ribbon `(X₀, Y₀, Z₀)` of the chart `ψ × f`, then
the derivatives of `X₀` and `Y₀` at `0` do not both vanish. -/
theorem deriv_ne_zero_of_endWindow (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    {X : Set S} (hp : IsTangleParam I X c a) {j : Fin m} {e : Bool} {w : ℝ} {X₀ Y₀ Z₀ : ℝ → ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1)
    (hwin : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f (curveRibbon X₀ Y₀ Z₀ (τ, s)))
    (hX : ContDiff ℝ ∞ X₀) (hY : ContDiff ℝ ∞ Y₀) (hZ : ContDiff ℝ ∞ Z₀)
    (hXnn : ∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ X₀ τ) :
    deriv X₀ 0 ≠ 0 ∨ deriv Y₀ 0 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hx0, hy0⟩ := hcon
  -- an interval along which the curve of constant height stays in the window
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), |4 * (Z₀ τ - Z₀ 0)| ≤ 1 := by
    have h1 : ContinuousAt (fun τ => |4 * (Z₀ τ - Z₀ 0)|) 0 := by
      have := hZ.continuous
      fun_prop
    have h2 : |4 * (Z₀ 0 - Z₀ 0)| < 1 := by simp
    exact (h1.eventually_lt continuousAt_const h2).mono fun τ hτ => hτ.le
  obtain ⟨r₀, hr₀, hr₀Z⟩ := exists_pos_forall_Icc_of_eventually hev
  set r : ℝ := min w r₀ with hr
  have hrpos : 0 < r := lt_min hw hr₀
  set D : Set ℝ := Icc 0 r with hD
  have h0D : (0 : ℝ) ∈ D := ⟨le_rfl, hrpos.le⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) D (0 : ℝ) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hrpos 0 h0D)
  obtain ⟨σ, hσ, hder⟩ := exists_hasDerivAt_fromEnd e
  set γ : ℝ → ℝ × ℝ := fun τ => (fromEnd e τ, -4 * (Z₀ τ - Z₀ 0)) with hγ
  have hZd : HasDerivAt Z₀ (deriv Z₀ 0) 0 := (hZ.differentiable (by simp) 0).hasDerivAt
  have hγd : HasDerivAt γ (σ, -4 * deriv Z₀ 0) 0 :=
    (hder 0).prodMk ((hZd.sub_const (Z₀ 0)).const_mul (-4))
  have hγm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ D 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (σ, -4 * deriv Z₀ 0)) :=
    hγd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hmaps : D ⊆ γ ⁻¹' bandRect := by
    intro τ hτ
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans hw1)⟩
    have h4 := abs_le.1 (hr₀Z τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩)
    refine ⟨fromEnd_mem_Icc e hτ1, ?_, ?_⟩
    · show -1 ≤ -4 * (Z₀ τ - Z₀ 0)
      linarith
    · show -4 * (Z₀ τ - Z₀ 0) ≤ 1
      linarith
  have hmem0 : γ 0 ∈ bandRect := hmaps h0D
  set Dj := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (γ 0) with hDj
  have hDf : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (γ 0) Dj :=
    ((hp.1.2.1 j _ hmem0).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hcomp := HasMFDerivWithinAt.comp (0 : ℝ) hDf hγm hmaps
  -- the curve of constant height on the ribbon
  set Q : ℝ → EuclideanHalfSpace 2 × ℝ :=
    fun τ => (HalfPlaneBand.pt (X₀ τ) (Y₀ τ), Z₀ 0) with hQ
  have hzero : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → deriv g 0 = 0 →
      HasFDerivWithinAt g (0 : ℝ →L[ℝ] ℝ) D 0 := by
    intro g hg hg0
    have h := (hg.differentiable (by simp) 0).hasDerivAt
    rw [hg0] at h
    have h' := h.hasFDerivAt.hasFDerivWithinAt (s := D)
    simpa using h'
  have hq := HalfPlaneBand.hasMFDerivWithinAt_pt h0D (hzero hX hx0) (hzero hY hy0)
    fun τ hτ => hXnn τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hQd := hq.prodMk (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (Z₀ 0) D (0 : ℝ))
  have hG := ((contMDiff_prodMap hψ hf).mdifferentiableAt (by simp)
    (x := Q 0)).hasMFDerivAt.comp_hasMFDerivWithinAt (0 : ℝ) hQd
  have heq : ∀ τ ∈ D, (a j ∘ γ) τ = (Prod.map ψ f ∘ Q) τ := by
    intro τ hτ
    have hτw : τ ∈ Icc (0 : ℝ) w := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have hs := (hmaps hτ).2
    show a j (fromEnd e τ, -4 * (Z₀ τ - Z₀ 0)) = _
    rw [hwin τ hτw _ hs, halfChart_eq]
    simp only [curveRibbon, halfZonePt, hQ, comp_apply, halfPlanePt_eq_pt]
    congr 2
    ring
  have hG' := hG.congr_of_eventuallyEq (Filter.mem_inf_of_right heq) (heq 0 h0D)
  have e1 := hu.eq hcomp hG'
  have e2 := DFunLike.congr_fun e1 (1 : ℝ)
  have hR : ((HalfPlaneBand.planeMap (E' := ℝ) 0 0).prod (0 : ℝ →L[ℝ] ℝ)) 1 = 0 := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  set D' : ℝ × ℝ →L[ℝ] E × ℝ := Dj with hD'
  set M' : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] E × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f) (Q 0) with hM'
  have e3 : D' ((σ, -4 * deriv Z₀ 0) : ℝ × ℝ) = D' 0 := by
    have h1 : D' ((σ, -4 * deriv Z₀ 0) : ℝ × ℝ) =
        M' (((HalfPlaneBand.planeMap (E' := ℝ) 0 0).prod (0 : ℝ →L[ℝ] ℝ)) 1) := by
      have hs : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((σ, -4 * deriv Z₀ 0) : ℝ × ℝ)) 1 = (σ, -4 * deriv Z₀ 0) := by
        simp
      rw [← hs]
      exact e2
    rw [h1, hR, map_zero, map_zero]
  have e4 : ((σ, -4 * deriv Z₀ 0) : ℝ × ℝ) = 0 := hp.1.2.2.1 j _ hmem0 e3
  exact hσ (congrArg Prod.fst e4)

end Skein.KRel
