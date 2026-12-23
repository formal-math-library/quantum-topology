/-
The mean charge at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.DiagonalFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GraphFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.PairSwap
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.RadiusValue

/-!
# The mean charge at a seam

The mean of the angular form pulled back by the immersion and of its signed transpose, zero on the
diagonal, is at a collapsed pair half the sum of the charge and of the signed charge of the pair
in the other order.  So it has flat parts there, and a seam family if it is smooth on two points.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.meanChargeWidthForm`: the mean, not seeing the width.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_meanCharge`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_meanCharge`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation
open FieldTheoryResults.BVBFV (angularPullback transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {ν : Coord N}
  {z : ConfigurationVector (n + 1) k m}

open Classical in
/-- The mean charge, zero on the diagonal, not seeing the width. -/
def meanChargeWidthForm (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) :
    (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  fun x => if x.1.1 = x.1.2 then 0 else
    Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst (meanPullback A A.e A.e) x

section Chart

variable (z₀ : P.M) {x y : Coord (n + 2)} (τ : ℝ)
  (hx : x ∈ (extChartAt (𝓡∂ (n + 2)) z₀).target) (hy : y ∈ (extChartAt (𝓡∂ (n + 2)) z₀).target)

include hx hy in
/-- A form zero on the diagonal and not seeing the width, read in a chart. -/
theorem formInChartB_offDiagonal {q : ℕ} {η₀ : P.PairForm q}
    {σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : ∀ x, x.1.1 ≠ x.1.2 → σ x = Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst η₀ x)
    (hσ₀ : ∀ x, x.1.1 = x.1.2 → σ x = 0) :
    Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ)) σ
        ((x, y), τ) = if x = y then 0 else
      (Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (z₀, z₀) η₀ (x, y)
        ).compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ (Coord (n + 2) × Coord (n + 2)) ℝ) := by
  have hsymm : (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((z₀, z₀), (0 : ℝ))).symm ((x, y), τ) =
        (((extChartAt (𝓡∂ (n + 2)) z₀).symm x, (extChartAt (𝓡∂ (n + 2)) z₀).symm y), τ) := by
    rw [extChartAt_prod, extChartAt_prod, PartialEquiv.prod_coe_symm, PartialEquiv.prod_coe_symm]
    simp [chartAt_self_eq]
  split_ifs with h
  · unfold Manifold.formInChartB
    rw [hsymm, hσ₀ _ (by simp [h])]
    rfl
  · refine Eq.trans ?_ (formInChartB_pullback_fst η₀ (z₀, z₀) (0 : ℝ) (J := 𝓘(ℝ)) (z := (x, y))
      (by rw [extChartAt_prod]; exact ⟨hx, hy⟩) (y := τ) (by simp [chartAt_self_eq]))
    unfold Manifold.formInChartB
    rw [hsymm, hσ _ fun h' => h ((extChartAt (𝓡∂ (n + 2)) z₀).symm.injOn hx hy h')]

include hx hy in
/-- The mean charge read in a chart. -/
theorem formInChartB_meanChargeWidthForm (v : Fin (n + 1) → (Coord (n + 2) × Coord (n + 2)) × ℝ) :
    Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ))
        (meanChargeWidthForm A) ((x, y), τ) v =
      (2⁻¹ : ℝ) * (Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          ((z₀, z₀), (0 : ℝ)) (chargeWidthForm A) ((x, y), τ) v +
        (-1) ^ (n + 2) * Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          ((z₀, z₀), (0 : ℝ)) (chargeWidthForm A) ((y, x), τ)
            fun i => ((v i).1.swap, (v i).2)) := by
  classical
  have hm := formInChartB_offDiagonal z₀ τ hx hy (σ := meanChargeWidthForm A)
    (fun x h => if_neg h) fun x h => if_pos h
  have hc := formInChartB_offDiagonal z₀ τ hx hy (σ := chargeWidthForm A)
    (fun x h => if_neg h) fun x h => if_pos h
  have hc' := formInChartB_offDiagonal z₀ τ hy hx (σ := chargeWidthForm A)
    (fun x h => if_neg h) fun x h => if_pos h
  rw [hm, hc, hc']
  by_cases h : x = y
  · rw [if_pos h, if_pos h, if_pos h.symm]
    simp
  rw [if_neg h, if_neg h, if_neg (Ne.symm h)]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.coe_fst']
  rw [← formInChartB_transposeForm (angularPullback A A.e A.e) z₀ hx hy]
  rfl

end Chart

variable {a b : Fin k} (hW : IsSeamHeight P seam W t) (hfr : IsSeamFrame A es t ν W)
  (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs₀ : ∀ x, A.s x = 0)
  (hgr : ∀ u v : Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v)
  (hz : z ∈ K.coords '' s)
  (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z)

include hW hfr heW hs₀ hgr hz hab in
/-- **The mean charge has flat parts at a collapsed pair.** -/
theorem SeamCentring.hasFlatParts_meanCharge : ∃ S ∈ 𝓝 z,
    HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
      seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
      (K.seamShearing es ν z) (a, b)
      (K.pairReading (meanChargeWidthForm A) (Sum.inl a) (Sum.inl b)) := by
  classical
  obtain ⟨hne, hsa, hsb, hc, hp⟩ := mem_collapsedPairs.1 hab
  have hba : (b, a) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z :=
    mem_collapsedPairs.2 ⟨hne.symm, hsb, hsa, hc.symm, hp.symm⟩
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hc
  obtain ⟨hbase, hzb⟩ := K.base_mem_of_mem_seamSet hW hz hsb
  obtain ⟨S₁, hS₁, h₁⟩ := K.hasFlatParts_charge hW hfr heW hs₀ hgr hz hab
  obtain ⟨S₂, hS₂, h₂⟩ := K.hasFlatParts_charge hW hfr heW hs₀ hgr hz hba
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1
    ((K.patch (Sum.inl b)).open_target.mem_nhds hzb)
  obtain ⟨S₃, hS₃, -, r₁, hr₁, hrad⟩ := SeamCentring.exists_collapsedMargin hab hρ
  have hF := K.isSeamChart_seamGraph hfr heW hbase
  have hroot := SeamCentring.root_collapsed hab
  obtain ⟨hρt, -, -⟩ := K.mapsTo_patch_symm hbase
  have hU : ∀ᶠ x in 𝓝 z, patchPosition (Sum.inl b) x ∈ (K.patch (Sum.inl b)).target :=
    (patchPosition (Sum.inl b)).continuous.continuousAt.eventually
      ((K.patch (Sum.inl b)).open_target.mem_nhds hzb)
  refine ⟨S₁ ∩ (S₂ ∩ (S₃ ∩ {x | patchPosition (Sum.inl b) x ∈ (K.patch (Sum.inl b)).target})),
    inter_mem hS₁ (inter_mem hS₂ (inter_mem hS₃ hU)), ?_⟩
  have h₂' := HasFlatParts.swap (a := a) (b := b)
    (h₂.mono (S' := S₁ ∩ (S₂ ∩ (S₃ ∩ {x | patchPosition (Sum.inl b) x ∈
      (K.patch (Sum.inl b)).target})) ∩ K.coords '' s) fun x hx => ⟨hx.1.2.1, hx.2⟩)
    fun x hx hx0 _ d u => by
      rw [SeamCentring.seamShearing_eq hab hx0 hbase hx.1.2.2.2, baseShear]
      exact (hF.seamShear_apply hx.1.2.2.2 d _).1
  refine ((((h₁.mono (fun x hx => ⟨hx.1.1, hx.2⟩)).add (h₂'.smul ((-1) ^ (n + 2)))).smul
    (2⁻¹ : ℝ))).congr hr₁ fun w hw hw1 σ _ r hr => ?_
  obtain ⟨hu, hv⟩ := hrad w hw.1.2.2.1 hw1 r hr
  ext u
  simp only [Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, SeamCentring.pairReading,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hcentre, hpatch]
  exact formInChartB_meanChargeWidthForm (K.centre (Sum.inl b)) _
    (interior_subset (hρt (hρU hu))) (interior_subset (hρt (hρU hv))) _

variable {p p' : Fin k ⊕ Fin m}

include hW hfr heW hs₀ hgr in
/-- **A seam family of the mean charge**, zero on the diagonal. -/
theorem SeamCentring.hasSeamFamily_meanCharge (hs : IsCompact s)
    (hη : IsSmoothOnTwoPoints P (meanPullback A A.e A.e)) (hne : p ≠ p')
    {f : ℝ → P.PairForm (n + 1)} (hf : ∀ᶠ h in 𝓝[>] 0, ∀ y, f h y =
      open Classical in if y.1 = y.2 then 0 else meanPullback A A.e A.e y)
    (v₀ : Fin k) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) f)
      (seamEnds v₀ (SeamFactor.pair p p' (n + 1) f : SeamFactor P k m)) := by
  classical
  refine K.hasSeamFamily_offDiagonal hW hs hη (σ := meanChargeWidthForm A) (fun x h => if_neg h)
    (fun x h => if_pos h) hne hf _ fun z hz a b ha hb hab => ?_
  subst ha hb
  exact K.hasFlatParts_meanCharge hW hfr heW hs₀ hgr hz hab

end QuantisationTheory.BVBFV.ClusterLimit

end
