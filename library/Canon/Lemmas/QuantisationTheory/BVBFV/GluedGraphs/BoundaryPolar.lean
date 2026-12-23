/-
A propagator at a point and a seam point in polar coordinates around the seam point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamParametrisation
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.PolarIntegral

/-!
# A propagator with one point on the seam in polar coordinates

For a point `ι b + ρ θ` and the point `ι b` of the boundary hyperplane of a chart a form smooth on
the two-point space is `ρ ^ (-n)` times a form smooth up to `ρ = 0` and `θ 0 = 0`.  For the second
propagator of a gluing and seam points this form vanishes on the face on horizontal vectors.

## Main results

* `QuantisationTheory.BVBFV.exists_boundaryPolarForm`: the polar form.
* `QuantisationTheory.BVBFV.boundaryPolarForm_eq_zero`: it vanishes on the face.
* `QuantisationTheory.BVBFV.formInChartB_seam_eq_zero`: the second propagator at two seam points.
* `QuantisationTheory.BVBFV.legSnd_comp_parametrisation`: the propagator in the parametrisation.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology RealInnerProductSpace
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- The horizontal lift is the inclusion of the seam. -/
theorem horizontalLift_eq_seamInclusion (b : SeamVector n) :
    horizontalLift n b = seamInclusion b := by
  ext i
  exact Fin.cases rfl (fun j => rfl) i

/-- The velocities of polar coordinates, times the radius. -/
def polarVelocity (ρ : ℝ) (θ : PointVector n) :
    PointVector n × SeamVector n →L[ℝ] NearbyPair n :=
  let d := ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n) -
    seamInclusion.comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))
  let radial := (innerSL ℝ θ).comp d
  let rest := d - radial.smulRight θ
  (ρ • ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)).prod
    ((ρ • radial).prod (rest.prod ((0 : PointVector n × SeamVector n →L[ℝ] ℝ).prod (-rest))))

/-- The nearby pair of polar coordinates. -/
def polarNearbyPair (q : PolarArgument n (SeamVector n)) : NearbyPair n :=
  (q.1, q.2.1, ‖q.2.2‖⁻¹ • q.2.2, 1, -(‖q.2.2‖⁻¹ • q.2.2))

/-- Polar coordinates with both points in the chart at `x₀`. -/
def boundaryPolarDomain (Q : PolarisedManifold n) (x₀ : Q.M) :
    Set (PolarArgument n (SeamVector n)) :=
  {q | q ∈ polarFamilyDomain n univ ∧
    seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2) ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      seamInclusion q.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target}

/-- Inserting the velocity at a unit direction gives the radius times the velocity of the pair. -/
theorem fderiv_nearbyPairMap_polarVelocity (q : PolarArgument n (SeamVector n))
    (w : PointVector n × SeamVector n) :
    fderiv ℝ nearbyPairMap (polarNearbyPair q)
        (polarVelocity q.2.1 (‖q.2.2‖⁻¹ • q.2.2) w) =
      q.2.1 • (w.1, seamInclusion w.2) := by
  rw [fderiv_nearbyPairMap, horizontalLift_eq_seamInclusion]
  simp only [polarVelocity, polarNearbyPair, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_snd', sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, zero_apply,
    neg_apply, map_smul, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst]
    module
  · simp only [Prod.smul_snd]
    module

variable {Q : PolarisedManifold n} {η : Q.PairForm n}

/-- **The polar form of a form smooth on the two-point space.** -/
theorem exists_boundaryPolarForm (hη : IsSmoothOnTwoPoints Q η) (x₀ : Q.M) :
    ∃ A : PolarArgument n (SeamVector n) →
        (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ A (boundaryPolarDomain Q x₀) ∧
      (∀ q ∈ boundaryPolarDomain Q x₀, 0 < q.2.1 →
        (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
            (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2), seamInclusion q.1)
          ).compContinuousLinearMap
            ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap seamInclusion) =
          (q.2.1 ^ n)⁻¹ • A q) ∧
      ∀ q : PolarArgument n (SeamVector n), q.2.1 = 0 → ∀ w,
        A q w = A q fun i => ((w i).1 - seamInclusion (w i).2, 0) := by
  obtain ⟨F, hF, hFeq⟩ := hη.2 x₀
  have hmap : ∀ q : PolarArgument n (SeamVector n), nearbyPairMap (polarNearbyPair q) =
      (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2), seamInclusion q.1) := fun q => by
    show (seamInclusion q.1 + _, seamInclusion q.1 + _) = _
    simp [polarNearbyPair]
  have hdir : ContDiffOn ℝ ∞ (fun q : PolarArgument n (SeamVector n) => ‖q.2.2‖⁻¹ • q.2.2)
      (boundaryPolarDomain Q x₀) :=
    (((contDiff_snd.comp contDiff_snd).contDiffOn.norm ℝ fun q hq => hq.1.2.2.1).inv
      fun q hq => norm_ne_zero_iff.2 hq.1.2.2.1).smul (contDiff_snd.comp contDiff_snd).contDiffOn
  have hρ : ContDiff ℝ ∞ fun q : PolarArgument n (SeamVector n) => q.2.1 :=
    contDiff_fst.comp contDiff_snd
  have hpair : ContDiffOn ℝ ∞ polarNearbyPair (boundaryPolarDomain Q x₀) :=
    contDiffOn_fst.prodMk (hρ.contDiffOn.prodMk (hdir.prodMk
      (contDiffOn_const.prodMk hdir.neg)))
  have hvel : ContDiffOn ℝ ∞ (fun q : PolarArgument n (SeamVector n) =>
      polarVelocity q.2.1 (‖q.2.2‖⁻¹ • q.2.2)) (boundaryPolarDomain Q x₀) := by
    refine contDiffOn_clm_apply.2 fun w => ?_
    simp only [polarVelocity, ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, zero_apply, neg_apply]
    have hr : ContDiffOn ℝ ∞ (fun q : PolarArgument n (SeamVector n) =>
        innerSL ℝ (‖q.2.2‖⁻¹ • q.2.2) (ContinuousLinearMap.fst ℝ _ _ w -
          seamInclusion (ContinuousLinearMap.snd ℝ _ _ w))) (boundaryPolarDomain Q x₀) :=
      hdir.inner ℝ contDiffOn_const
    exact (hρ.contDiffOn.smul contDiffOn_const).prodMk ((hρ.contDiffOn.smul hr).prodMk
      ((contDiffOn_const.sub (hr.smul hdir)).prodMk (contDiffOn_const.prodMk
        (contDiffOn_const.sub (hr.smul hdir)).neg)))
  have hdom : ∀ q ∈ boundaryPolarDomain Q x₀, polarNearbyPair q ∈ nearbyPairDomain Q x₀ :=
    fun q hq => by
      obtain ⟨⟨-, hρ0, hθ, hθ0⟩, h1, h2⟩ := hq
      refine ⟨hρ0, zero_le_one, neg_ne_zero.2 (smul_ne_zero
        (inv_ne_zero (norm_ne_zero_iff.2 hθ)) hθ), ?_, ?_, Or.inr one_pos, ?_, ?_⟩
      · simpa [polarNearbyPair] using mul_nonneg (inv_nonneg.2 (norm_nonneg q.2.2)) hθ0
      · simp [polarNearbyPair]
      · rw [hmap]; exact h1
      · rw [hmap]; exact h2
  refine ⟨fun q => (F (polarNearbyPair q)).compContinuousLinearMap
    (polarVelocity q.2.1 (‖q.2.2‖⁻¹ • q.2.2)), ?_, fun q hq hpos => ?_, fun q h0 w => ?_⟩
  · exact (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hF.comp hpair hdom).prodMk hvel)).congr fun q _ => rfl
  · refine ContinuousAlternatingMap.ext fun v => ?_
    beta_reduce
    rw [hFeq _ (hdom q hq) hpos one_pos, hmap, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp only [comp_def, fderiv_nearbyPairMap_polarVelocity]
    have hsm := (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
      Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
        (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2), seamInclusion q.1)
      ).toContinuousMultilinearMap.map_smul_univ (fun _ => q.2.1)
        fun i => ((v i).1, seamInclusion (v i).2)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsm
    erw [hsm]
    simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hpos.ne'), one_mul]
    rfl
  · refine congrArg (F (polarNearbyPair q)) (funext fun i => ?_)
    simp [polarVelocity, h0, inner_sub_right, mul_sub]

/-- Horizontal vectors and vectors of the seam. -/
def horizontalPart : PointVector n × SeamVector n →L[ℝ] PointVector n × SeamVector n :=
  (seamInclusion.comp horizontal).prodMap (ContinuousLinearMap.id ℝ (SeamVector n))

/-- **The polar form vanishes on the face** where the form does at two boundary points. -/
theorem boundaryPolarForm_eq_zero {x₀ : Q.M}
    {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A (boundaryPolarDomain Q x₀))
    (heq : ∀ q ∈ boundaryPolarDomain Q x₀, 0 < q.2.1 →
        (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
            (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2), seamInclusion q.1)
          ).compContinuousLinearMap
            ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap seamInclusion) =
          (q.2.1 ^ n)⁻¹ • A q)
    {W : Set (SeamVector n)} (hW : IsOpen W)
    (hWt : ∀ a ∈ W, seamInclusion a ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hzero : ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
          (seamInclusion a, seamInclusion b)).compContinuousLinearMap
        (seamInclusion.prodMap seamInclusion) = 0)
    {q : PolarArgument n (SeamVector n)} (hρ : 0 ≤ q.2.1) (hθ : q.2.2 ≠ 0) (hθ0 : q.2.2 0 = 0)
    (hb : q.1 ∈ W) (ha : q.1 + q.2.1 • horizontal (‖q.2.2‖⁻¹ • q.2.2) ∈ W) :
    (A q).compContinuousLinearMap horizontalPart = 0 := by
  set e := horizontal (‖q.2.2‖⁻¹ • q.2.2) with he
  have hι : ‖q.2.2‖⁻¹ • q.2.2 = seamInclusion e := by
    rw [he, seamInclusion_horizontal]
    simp [hθ0]
  have he0 : e ≠ 0 := fun h0 => by
    rw [h0, map_zero, smul_eq_zero, inv_eq_zero, norm_eq_zero] at hι
    exact hθ (hι.elim id id)
  have hdom : ∀ s : ℝ, 0 ≤ s → q.1 + s • e ∈ W →
      ((q.1, s, q.2.2) : PolarArgument n (SeamVector n)) ∈ boundaryPolarDomain Q x₀ :=
    fun s hs hW' =>
    ⟨⟨mem_univ _, hs, hθ, hθ0.ge⟩, by
      rw [hι, ← map_smul, ← map_add]
      exact hWt _ hW', hWt _ hb⟩
  have hpos : ∀ s : ℝ, 0 < s → q.1 + s • e ∈ W →
      (A (q.1, s, q.2.2)).compContinuousLinearMap horizontalPart = 0 := fun s hs hW' => by
    have h := heq _ (hdom s hs.le hW') hs
    simp only [hι, ← map_smul, ← map_add] at h
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h2 := DFunLike.congr_fun (hzero _ hW' _ hb (by simpa using smul_ne_zero hs.ne' he0))
      fun i => (horizontal (v i).1, (v i).2)
    have h3 := DFunLike.congr_fun h (horizontalPart ∘ v)
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h3
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    refine (mul_eq_zero.1 (h3.symm.trans ?_)).resolve_left (inv_ne_zero (pow_ne_zero n hs.ne'))
    exact h2
  rcases hρ.eq_or_lt with h0 | hlt
  · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), q.1 + s • e ∈ W := by
      refine (hW.preimage (by fun_prop : Continuous fun s : ℝ => q.1 + s • e)).mem_nhds ?_
        |> mem_nhdsWithin_of_mem_nhds
      simpa using hb
    have hq : q = (q.1, 0, q.2.2) := Prod.ext rfl (Prod.ext h0.symm rfl)
    rw [hq]
    refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
      (f := fun s => (A (q.1, s, q.2.2)).compContinuousLinearMap horizontalPart) ?_
      (tendsto_const_nhds.congr' ((hev.and self_mem_nhdsWithin).mono
        fun s hs => (hpos s hs.2 hs.1).symm))
    refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM horizontalPart).continuous.tendsto
      _).comp ((hA.continuousOn _ (hdom 0 le_rfl (by simpa using hb))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, (hev.and self_mem_nhdsWithin).mono
          fun s hs => hdom s (le_of_lt hs.2) hs.1⟩))
    exact ((by fun_prop : Continuous fun s : ℝ =>
      ((q.1, s, q.2.2) : PolarArgument n (SeamVector n))).tendsto 0).mono_left nhdsWithin_le_nhds
  · exact hpos _ hlt ha

/-- **The second propagator pulled back to two seam points vanishes.** -/
theorem pullback_seam_eq_zero {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    (gf₂ : GaugeFixing P₂) {s s' : G.S} (hs : s ≠ s') :
    Manifold.pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (seamPointSnd G) (seamPointSnd G) : G.S × G.S → P₂.M × P₂.M)
      gf₂.propagator (s, s') = 0 := by
  have hne : seamPointSnd G s ≠ seamPointSnd G s' := fun h =>
    hs (G.seam₂_spec.2.1.injective (P₂.incl_spec.1.injective h))
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_prodMap (p := (s, s')) ((contMDiff_seamPointSnd G).mdifferentiableAt (by simp))
    ((contMDiff_seamPointSnd G).mdifferentiableAt (by simp))]
  have hd : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) s =
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (G.seam₂ s)).comp
        (mfderiv (𝓡 n) (𝓡 n) G.seam₂ s) :=
    mfderiv_comp s ((P₂.smooth_incl _).mdifferentiableAt (by simp))
      ((G.seam₂_spec.1 s).mdifferentiableAt (by simp))
  rw [hd]
  exact gf₂.isPropagator.2.1 (G.seam₂ s) (G.seam₂_spec.2.2.2.2 (mem_range_self s))
    (seamPointSnd G s') hne _ _

section Seam

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {s₀ : G.S}
  {ψ : SeamVector n → SeamVector n} {W : Set (SeamVector n)} (hWo : IsOpen W)
  (hψ : ContDiffOn ℝ ∞ ψ W) (hψt : MapsTo ψ W (extChartAt (𝓡 n) s₀).target)
  (hpar : ∀ a ∈ W, seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a)) ∈
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).source ∧
    extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
      (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a))) = seamInclusion a)
include hpar

/-- The parametrised seam points are in the chart. -/
theorem seamInclusion_mem_target {a : SeamVector n} (ha : a ∈ W) :
    seamInclusion a ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).target :=
  (hpar a ha).2 ▸ (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).map_source (hpar a ha).1

/-- The parametrised seam points in the manifold. -/
theorem symm_seamInclusion {a : SeamVector n} (ha : a ∈ W) :
    (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm (seamInclusion a) =
      seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a)) := by
  rw [← (hpar a ha).2, (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).left_inv (hpar a ha).1]

include hWo hψ hψt

/-- The seam read in the charts, after the parametrisation, is the inclusion. -/
theorem fderivWithin_seam_comp {a : SeamVector n} (ha : a ∈ W) :
    DifferentiableAt ℝ (fun z => extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
        (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm z))) (ψ a) ∧
      (fderiv ℝ (fun z => extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
        (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm z))) (ψ a)).comp (fderiv ℝ ψ a) =
          seamInclusion := by
  set T := (extChartAt (𝓡 n) s₀).target ∩ (extChartAt (𝓡 n) s₀).symm ⁻¹'
    (seamPointSnd G ⁻¹' (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).source)
  have hTo : IsOpen T := (continuousOn_extChartAt_symm s₀).isOpen_inter_preimage
    (isOpen_extChartAt_target s₀) ((isOpen_extChartAt_source _).preimage
      (contMDiff_seamPointSnd G).continuous)
  have hh : ContDiffOn ℝ ∞ (fun z => extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
      (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm z))) T :=
    (contMDiff_iff.1 (contMDiff_seamPointSnd G)).2 s₀ _
  have hd := (hh.contDiffAt (hTo.mem_nhds ⟨hψt ha, (hpar a ha).1⟩)).differentiableAt
    (n := ∞) (by simp)
  refine ⟨hd, ?_⟩
  have h1 := hd.hasFDerivAt.comp a
    (((hψ.contDiffAt (hWo.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt)
  exact h1.unique (seamInclusion.hasFDerivAt.congr_of_eventuallyEq
    (eventually_of_mem (hWo.mem_nhds ha) fun b hb => (hpar b hb).2))

/-- **The second propagator vanishes on horizontal vectors at two seam points.** -/
theorem formInChartB_seam_eq_zero (gf₂ : GaugeFixing P₂) (hψi : InjOn ψ W) {a b : SeamVector n}
    (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) :
    (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (seamPointSnd G s₀, seamPointSnd G s₀) gf₂.propagator
          (seamInclusion a, seamInclusion b)).compContinuousLinearMap
      (seamInclusion.prodMap seamInclusion) = 0 := by
  set s := (extChartAt (𝓡 n) s₀).symm (ψ a)
  set s' := (extChartAt (𝓡 n) s₀).symm (ψ b)
  have hs : s ≠ s' := fun h => hab (hψi ha hb
    ((extChartAt (𝓡 n) s₀).symm.injOn (hψt ha) (hψt hb) h))
  have hz : (ψ a, ψ b) ∈ (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, s₀)).target := by
    rw [extChartAt_prod]; exact ⟨hψt ha, hψt hb⟩
  have hsymm : (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, s₀)).symm (ψ a, ψ b) = (s, s') := by
    rw [extChartAt_prod]; rfl
  have hf := (contMDiff_seamPointSnd G).prodMap (contMDiff_seamPointSnd G)
  have hread := formInChartB_pullback_apply_eq (I' := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (f := (Prod.map (seamPointSnd G) (seamPointSnd G) : G.S × G.S → P₂.M × P₂.M))
    (y₀ := (seamPointSnd G s₀, seamPointSnd G s₀)) hz
    (by rw [hsymm, extChartAt_prod]; exact ⟨(hpar a ha).1, (hpar b hb).1⟩)
    (hf.mdifferentiableAt (by simp)) gf₂.propagator
  have hzero : Manifold.formInChartB ((𝓡 n).prod (𝓡 n)) (s₀, s₀) (Manifold.pullback
      ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (seamPointSnd G) (seamPointSnd G) : G.S × G.S → P₂.M × P₂.M)
      gf₂.propagator) (ψ a, ψ b) = 0 := by
    rw [Manifold.formInChartB, hsymm, pullback_seam_eq_zero G gf₂ hs]
    exact ContinuousAlternatingMap.ext fun v => rfl
  set h := fun z => extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
    (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm z))
  obtain ⟨hda, hca⟩ := fderivWithin_seam_comp G hWo hψ hψt hpar ha
  obtain ⟨hdb, hcb⟩ := fderivWithin_seam_comp G hWo hψ hψt hpar hb
  have hcomp : extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (seamPointSnd G s₀, seamPointSnd G s₀) ∘
      (Prod.map (seamPointSnd G) (seamPointSnd G) : G.S × G.S → P₂.M × P₂.M) ∘
        (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, s₀)).symm = Prod.map h h := by
    rw [extChartAt_prod, extChartAt_prod]; rfl
  have hval : Prod.map h h (ψ a, ψ b) = (seamInclusion a, seamInclusion b) :=
    Prod.ext (hpar a ha).2 (hpar b hb).2
  rw [hcomp, hzero, hval, ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
    univ_prod_univ, fderivWithin_univ, (hda.hasFDerivAt.prodMap _ hdb.hasFDerivAt).fderiv] at hread
  refine ContinuousAlternatingMap.ext fun v => ?_
  have := DFunLike.congr_fun hread.symm fun i => (fderiv ℝ ψ a (v i).1, fderiv ℝ ψ b (v i).2)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply]
    at this ⊢
  refine (congrArg _ (funext fun i => ?_)).trans this
  exact Prod.ext (DFunLike.congr_fun hca (v i).1).symm (DFunLike.congr_fun hcb (v i).2).symm

variable {gf₂ : GaugeFixing P₂} (c₂ : ResidualBases gf₂)

/-- **The propagator from a point to a seam point in the parametrisation.** -/
theorem legSnd_comp_parametrisation {a : SeamVector n} (ha : a ∈ W) {u : PointVector n}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).target) :
    (legSnd G c₂ (seamPointSnd G s₀) s₀ (u, ψ a)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap (fderiv ℝ ψ a)) =
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (seamPointSnd G s₀, seamPointSnd G s₀) c₂.gaugeData.eta
            (u, seamInclusion a)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap seamInclusion) := by
  set x₀ := seamPointSnd G s₀
  have hz : (u, ψ a) ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, s₀)).target := by
    rw [extChartAt_prod]; exact ⟨hu, hψt ha⟩
  have hsymm : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, s₀)).symm (u, ψ a) =
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm u, (extChartAt (𝓡 n) s₀).symm (ψ a)) := by
    rw [extChartAt_prod]; rfl
  have hread := formInChartB_pullback_apply_eq (I' := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (f := (Prod.map id (seamPointSnd G) : P₂.M × G.S → P₂.M × P₂.M))
    (y₀ := (x₀, x₀)) hz
    (by rw [hsymm, extChartAt_prod]
        exact ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target hu, (hpar a ha).1⟩)
    ((contMDiff_id.prodMap (contMDiff_seamPointSnd G)).mdifferentiableAt (by simp))
    c₂.gaugeData.eta
  obtain ⟨hd, hc⟩ := fderivWithin_seam_comp G hWo hψ hψt hpar ha
  set h := fun z => extChartAt (𝓡∂ (n + 1)) x₀ (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm z))
  have hcomp : extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) ∘
      (Prod.map id (seamPointSnd G) : P₂.M × G.S → P₂.M × P₂.M) ∘
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, s₀)).symm =ᶠ[
          𝓝[range ((𝓡∂ (n + 1)).prod (𝓡 n))] (u, ψ a)] Prod.map id h := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hz] with z hz'
    rw [extChartAt_prod] at hz'
    simp only [extChartAt_prod, comp_apply, PartialEquiv.prod_coe, PartialEquiv.prod_symm]
    exact Prod.ext ((extChartAt (𝓡∂ (n + 1)) x₀).right_inv hz'.1) rfl
  have hzr : (u, ψ a) ∈ range ((𝓡∂ (n + 1)).prod (𝓡 n)) := extChartAt_target_subset_range _ hz
  rw [hcomp.fderivWithin_eq_of_mem hzr, hcomp.self_of_nhdsWithin hzr,
    ((hasFDerivAt_id u).prodMap (u, ψ a) hd.hasFDerivAt).hasFDerivWithinAt.fderivWithin
      (((𝓡∂ (n + 1)).prod (𝓡 n)).uniqueDiffOn _ hzr)] at hread
  rw [legSnd, hread, show Prod.map id h (u, ψ a) = (u, seamInclusion a) from
    Prod.ext rfl (hpar a ha).2]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)
    c₂.gaugeData.eta (u, seamInclusion a)) (funext fun i => Prod.ext rfl ?_)
  exact DFunLike.congr_fun hc (v i).2

end Seam

end QuantisationTheory.BVBFV

end
