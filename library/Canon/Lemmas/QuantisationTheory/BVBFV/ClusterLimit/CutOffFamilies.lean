/-
Flat parts at a collapsed pair see a form only near the seam diagonal.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.MeanCharge

/-!
# Forms cut off near the diagonal

At small radii both points of a collapsed pair are near one point of the seam and the width is
near zero.  So a form which agrees near that point of the seam diagonal and width zero with one
with flat parts has flat parts, and a form smooth on two points equal to the mean charge near
the seam diagonal has a seam family.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_congr_collapsed`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_cutOffCharge`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m q N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s} {es : P.M → Coord N} {ν : Coord N}
  {z : ConfigurationVector (n + 1) k m} {a b : Fin k} (hW : IsSeamHeight P seam W t)
  (hz : z ∈ K.coords '' s)
  (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z)

/-- The seam point of a place in the configuration. -/
def SeamCentring.pointAt (K : SeamCentring P seam W t c e s) (p : Fin k ⊕ Fin m)
    (z : ConfigurationVector (n + 1) k m) : P.M :=
  (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ((K.patch p).symm (patchPosition p z))

include hW hz hab in
/-- The point of a collapsed pair is on the seam. -/
theorem SeamCentring.pointAt_mem_seam : K.pointAt (Sum.inl b) z ∈ seam := by
  obtain ⟨-, -, hsb, -, -⟩ := mem_collapsedPairs.1 hab
  obtain ⟨hbase, hzb⟩ := K.base_mem_of_mem_seamSet hW hz hsb
  obtain ⟨-, hψW, hℓ⟩ := K.mapsTo_patch_symm hbase
  refine (hW.eq_zero_iff _ (hψW hzb)).1 ((hℓ _ hzb).trans ?_)
  simpa [seamSet, patchPosition, configurationPosition] using hsb

include hW hz hab in
/-- **Flat parts at a collapsed pair see the form only near the seam diagonal and width zero.** -/
theorem SeamCentring.hasFlatParts_congr_collapsed
    {σ σ' : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (heq : ∀ᶠ x in 𝓝 ((K.pointAt (Sum.inl b) z, K.pointAt (Sum.inl b) z), (0 : ℝ)), σ' x = σ x)
    {ends : Fin k × Fin k} (h : ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n)
      (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations
      (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
      (K.pairReading σ (Sum.inl a) (Sum.inl b))) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations
      (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
      (K.pairReading σ' (Sum.inl a) (Sum.inl b)) := by
  obtain ⟨-, -, hsb, hc, -⟩ := mem_collapsedPairs.1 hab
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hc
  obtain ⟨hbase, hzb⟩ := K.base_mem_of_mem_seamSet hW hz hsb
  obtain ⟨hψt, -, -⟩ := K.mapsTo_patch_symm hbase
  obtain ⟨S₁, hS₁, h₁⟩ := h
  set θ := extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl b))
  set ψ := fun y => θ.symm ((K.patch (Sum.inl b)).symm y)
  have hψ : ContinuousAt ψ (z.1 b) := by
    refine ContinuousAt.comp (g := θ.symm) ?_ ((K.patch (Sum.inl b)).continuousAt_symm hzb)
    exact (continuousOn_extChartAt_symm _).continuousAt
      (mem_interior_iff_mem_nhds.1 (hψt hzb))
  have hev : ∀ᶠ x : (Coord (n + 2) × Coord (n + 2)) × ℝ in 𝓝 ((z.1 b, z.1 b), 0),
      σ' ((ψ x.1.1, ψ x.1.2), x.2) = σ ((ψ x.1.1, ψ x.1.2), x.2) := by
    have hc' : ContinuousAt (fun x : (Coord (n + 2) × Coord (n + 2)) × ℝ =>
        ((ψ x.1.1, ψ x.1.2), x.2)) ((z.1 b, z.1 b), 0) :=
      ((ContinuousAt.comp (g := ψ) (f := fun x : (Coord (n + 2) × Coord (n + 2)) × ℝ => x.1.1) hψ
        (continuous_fst.comp continuous_fst).continuousAt).prodMk
        (ContinuousAt.comp (g := ψ) (f := fun x : (Coord (n + 2) × Coord (n + 2)) × ℝ => x.1.2) hψ
        (continuous_snd.comp continuous_fst).continuousAt)).prodMk continuousAt_snd
    exact hc'.eventually heq
  obtain ⟨ρ, hρ, hρO⟩ := nhds_basis_closedBall.mem_iff.1 hev
  obtain ⟨S₂, hS₂, -, r₁, hr₁, hrad⟩ := SeamCentring.exists_collapsedMargin hab hρ
  refine ⟨S₁ ∩ S₂, inter_mem hS₁ hS₂, (h₁.mono (inter_subset_inter_left _
    inter_subset_left)).congr (lt_min hr₁ hρ) fun w hw hw1 τ hτ r hr => ?_⟩
  obtain ⟨hu, hv⟩ := hrad w hw.1.2 hw1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  simp only [SeamCentring.pairReading, hcentre, hpatch]
  refine congrArg (fun L => ContinuousAlternatingMap.compContinuousLinearMap L _) ?_
  have hsymm : ∀ (x y : Coord (n + 2)) (τ : ℝ),
      (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((K.centre (Sum.inl b), K.centre (Sum.inl b)), (0 : ℝ))).symm ((x, y), τ) =
          ((θ.symm x, θ.symm y), τ) := fun x y τ => by
    rw [extChartAt_prod, extChartAt_prod, PartialEquiv.prod_coe_symm, PartialEquiv.prod_coe_symm]
    simp [chartAt_self_eq, θ]
  unfold Manifold.formInChartB
  rw [hsymm]
  refine congrArg (fun L => ContinuousAlternatingMap.compContinuousLinearMap L _) ?_
  refine hρO (a := ((_, _), r * τ)) ?_
  rw [← closedBall_prod_same, ← closedBall_prod_same]
  refine ⟨⟨hu, hv⟩, ?_⟩
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (mul_pos hr.1 hτ.1)]
  exact (mul_le_of_le_one_right hr.1.le hτ.2).trans (hr.2.trans (min_le_right _ _))

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}

include hW in
/-- **A seam family of a form which is the mean charge near the seam diagonal**, smooth on two
points and taken zero on the diagonal. -/
theorem SeamCentring.hasSeamFamily_cutOffCharge (hfr : IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs₀ : ∀ x, A.s x = 0)
    (hgr : ∀ u v : Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v) (hs : IsCompact s)
    {η₀ : P.PairForm (n + 1)} (hη : IsSmoothOnTwoPoints P η₀)
    (hη₀ : ∀ x ∈ seam, ∀ᶠ y in 𝓝 (x, x), η₀ y = meanPullback A A.e A.e y)
    {p p' : Fin k ⊕ Fin m} (hne : p ≠ p') {f : ℝ → P.PairForm (n + 1)}
    (hf : ∀ᶠ h in 𝓝[>] 0, ∀ y, f h y =
      open Classical in if y.1 = y.2 then 0 else η₀ y)
    (v₀ : Fin k) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) f)
      (seamEnds v₀ (SeamFactor.pair p p' (n + 1) f : SeamFactor P k m)) := by
  classical
  set σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    fun x => if x.1.1 = x.1.2 then 0 else
      Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst η₀ x
  refine K.hasSeamFamily_offDiagonal hW hs hη (σ := σ) (fun x h => if_neg h)
    (fun x h => if_pos h) hne hf _ fun z hz a b ha hb hab => ?_
  subst ha hb
  refine K.hasFlatParts_congr_collapsed hW hz hab ?_
    (K.hasFlatParts_meanCharge hW hfr heW hs₀ hgr hz hab)
  filter_upwards [(continuousAt_fst
    (p := ((K.pointAt (Sum.inl b) z, K.pointAt (Sum.inl b) z), (0 : ℝ)))).eventually
      (hη₀ _ (SeamCentring.pointAt_mem_seam hW hz hab))] with x hx
  simp only [σ, meanChargeWidthForm]
  split_ifs with h
  · rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, Manifold.pullback_apply, hx]

end QuantisationTheory.BVBFV.ClusterLimit

end
