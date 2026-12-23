/-
Stokes' theorem for a product, and integrals supported on a part of the boundary.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Correction
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.Manifold.Integral.TransferEmbedding

/-!
# Integration by parts up to the boundary

Stokes' theorem for a product `a ∧ b` on a compact manifold with boundary, and the integral over
the boundary of a form which vanishes off the image of an open embedding of a closed manifold.

## Main results

* `Manifold.Orientation.IsBoundary.integral_wedge_pullback`: `∫_N a ∧ b = ∫ da ∧ b ± ∫ a ∧ db`.
* `Manifold.integral_eq_of_preserves_range`, `Manifold.integral_eq_neg_of_reverses_range`.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open LocalCohomology

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T2Space N] [CompactSpace N]
  {j : N → M} {oM : Orientation (𝓡∂ (k + 1)) M} {oN : Orientation (𝓡 k) N} {p q : ℕ}

/-- The integral of the differential of a product. -/
theorem integral_extDeriv_wedgeForms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [CompactSpace X] (o : Orientation I X)
    (hdim : p + q + 1 = finrank ℝ E)
    {α : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β) :
    integral I o (extDeriv I (wedgeForms α β)) = integral I o (wedgeForms (extDeriv I α) β) +
      (-1 : ℝ) ^ p * integral I o (wedgeForms α (extDeriv I β)) := by
  set Y : (x : X) → TangentSpace I x [⋀^Fin (p + (q + 1))]→L[ℝ] ℝ :=
    fun x => (-1 : ℝ) ^ p • wedgeForms α (extDeriv I β) x with hY
  have hYs : IsSmoothForm I Y :=
    (WedgeAlgebra.isSmoothForm_wedgeForms hα hβ.extDeriv).const_smul _
  have hs := WedgeAlgebra.isSmoothForm_wedgeForms hα hβ
  set Z : (x : X) → TangentSpace I x [⋀^Fin (p + (q + 1))]→L[ℝ] ℝ :=
    fun x => extDeriv I (wedgeForms α β) x + (-1 : ℝ) • Y x with hZ
  have hd : extDeriv I (wedgeForms α β) = fun x => Z x + Y x := funext fun x =>
    ContinuousAlternatingMap.ext fun v => by
      show extDeriv I (wedgeForms α β) x v =
        extDeriv I (wedgeForms α β) x v + (-1 : ℝ) • Y x v + Y x v
      rw [neg_one_smul, neg_add_cancel_right]
  have hZi : integral I o Z = integral I o (wedgeForms (extDeriv I α) β) :=
    integral_congr_finCongr o (Nat.add_right_comm p q 1) fun x v => by
      show extDeriv I (wedgeForms α β) x v + (-1 : ℝ) • Y x v = _
      rw [WedgeAlgebra.extDeriv_wedgeForms_apply hα hβ x v, neg_one_smul]
      exact add_neg_cancel_right _ _
  have hYi : integral I o Y = (-1 : ℝ) ^ p * integral I o (wedgeForms α (extDeriv I β)) :=
    (integral_smul_top o (show p + (q + 1) = finrank ℝ E from hdim) _ _).trans (smul_eq_mul ..)
  have hZc : ContinuousInCharts I Z :=
    (hs.extDeriv.add (hYs.const_smul (-1 : ℝ))).continuousInCharts
  rw [hd, integral_add_of_continuousInCharts I o hZc hYs.continuousInCharts hdim, hZi, hYi]

/-- **Stokes' theorem for a product.** -/
theorem Orientation.IsBoundary.integral_wedge_pullback (hb : oN.IsBoundary j oM)
    (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j) (hpq : p + q = k)
    {α : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡∂ (k + 1)) α) (hβ : IsSmoothForm (𝓡∂ (k + 1)) β) :
    integral (𝓡 k) oN
        (wedgeForms (pullback (𝓡 k) (𝓡∂ (k + 1)) j α) (pullback (𝓡 k) (𝓡∂ (k + 1)) j β)) =
      integral (𝓡∂ (k + 1)) oM (wedgeForms (extDeriv (𝓡∂ (k + 1)) α) β) +
        (-1 : ℝ) ^ p * integral (𝓡∂ (k + 1)) oM (wedgeForms α (extDeriv (𝓡∂ (k + 1)) β)) := by
  subst hpq
  rw [← WedgeAlgebra.pullback_wedgeForms,
    ← hb.integral_extDeriv_eq hj (WedgeAlgebra.isSmoothForm_wedgeForms hα hβ)]
  exact integral_extDeriv_wedgeForms oM finrank_euclideanSpace_fin.symm hα hβ

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] [T2Space S] [CompactSpace S] {f : S → N} {oS : Orientation (𝓡 k) S}

/-- A form which vanishes off the image of an orientation preserving embedding of a closed
manifold has the integral of its pull-back. -/
theorem integral_eq_of_preserves_range (hf : ContMDiff (𝓡 k) (𝓡 k) ∞ f) (hinj : Injective f)
    (ho : oS.Preserves oN f) {a : (y : N) → TangentSpace (𝓡 k) y [⋀^Fin q]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 k) a) (h0 : ∀ y ∉ range f, a y = 0) :
    integral (𝓡 k) oN a = integral (𝓡 k) oS (pullback (𝓡 k) (𝓡 k) f a) :=
  (integral_eq_integral_of_injOn oS oN isOpen_univ isCompact_univ Subset.rfl
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hf.contMDiffOn hinj.injOn (fun x _ => ho x)
    ha (fun _ _ => rfl) (fun x hx => absurd (mem_univ x) hx)
    fun y hy => h0 y (by rwa [image_univ] at hy)).symm

/-- For an orientation reversing embedding the sign changes. -/
theorem integral_eq_neg_of_reverses_range (hf : ContMDiff (𝓡 k) (𝓡 k) ∞ f) (hinj : Injective f)
    (ho : oS.Reverses oN f) {a : (y : N) → TangentSpace (𝓡 k) y [⋀^Fin q]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 k) a) (h0 : ∀ y ∉ range f, a y = 0) :
    integral (𝓡 k) oN a = -integral (𝓡 k) oS (pullback (𝓡 k) (𝓡 k) f a) := by
  rw [← integral_eq_of_preserves_range hf hinj ho ha h0, integral_orientation_neg, neg_neg]

end Manifold
