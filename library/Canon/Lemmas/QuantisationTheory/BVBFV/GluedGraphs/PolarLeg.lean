/-
A leg of a seam integral that is singular at one seam point, in polar coordinates around it.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.BoundaryPolar

/-!
# Legs polar at the seam

A family `L c (u, z)` of forms on a vector at a point with coordinates `u` in a half-space and one
at a seam point with coordinates `z` in the chart at `c` is a polar leg if it is smooth unless the
point is that seam point, vanishes there on horizontal vectors, and is `ρ ^ (-n)` times a form
smooth up to the face in polar coordinates around a seam point.

## Main definitions

* `QuantisationTheory.BVBFV.IsPolarLeg`: the hypotheses.

## Main results

* `QuantisationTheory.BVBFV.exists_isPolarLeg_legSnd`: the second propagator of a gluing is a polar
  leg near every seam point.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]

/-- The seam point with parameter `a`. -/
def seamParameterPoint (s₀ : S) (ψ : SeamVector n → SeamVector n) (a : SeamVector n) : S :=
  (extChartAt (𝓡 n) s₀).symm (ψ a)

/-- The coordinates of the pairs at which a leg is smooth. -/
def legRegularSet (s₀ : S) (ψ : SeamVector n → SeamVector n) (T : Set (PointVector n)) (c : S) :
    Set (PointVector n × SeamVector n) :=
  {p | p.1 ∈ T ∧ 0 ≤ p.1 0 ∧ p.2 ∈ (extChartAt (𝓡 n) c).target ∧
    (p.1 0 = 0 → (extChartAt (𝓡 n) c).symm p.2 ≠ seamParameterPoint s₀ ψ (horizontal p.1))}

/-- Polar coordinates around seam parameters in `W` with the point in `T`. -/
def polarLegDomain (W : Set (SeamVector n)) (T : Set (PointVector n)) :
    Set (PolarArgument n (SeamVector n)) :=
  {q | q ∈ polarFamilyDomain n univ ∧ q.1 ∈ W ∧
    seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2) ∈ T}

/-- **A leg polar at the seam**, with the polar form `A` in the parametrisation `ψ` of the seam
near `s₀`. -/
structure IsPolarLeg (s₀ : S) (ψ : SeamVector n → SeamVector n) (W : Set (SeamVector n))
    (T : Set (PointVector n))
    (L : S → PointVector n × SeamVector n → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ) :
    Prop where
  isOpen_parameters : IsOpen W
  isOpen_points : IsOpen T
  param_smooth : ContDiffOn ℝ ∞ ψ W
  param_mapsTo : MapsTo ψ W (extChartAt (𝓡 n) s₀).target
  param_injOn : InjOn ψ W
  param_injective : ∀ a ∈ W, Injective (fderiv ℝ ψ a)
  incl_mem : ∀ a ∈ W, seamInclusion a ∈ T
  horizontal_mem : ∀ u ∈ T, horizontal u ∈ W
  smooth : ∀ c, ContDiffOn ℝ ∞ (L c) (legRegularSet s₀ ψ T c)
  tangential : ∀ c, ∀ p ∈ legRegularSet s₀ ψ T c, p.1 0 = 0 →
    (L c p).compContinuousLinearMap horizontalPart = 0
  polar_smooth : ContDiffOn ℝ ∞ A (polarLegDomain W T)
  polar_eq : ∀ q ∈ polarLegDomain W T, 0 < q.2.1 →
    (L s₀ (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2), ψ q.1)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap (fderiv ℝ ψ q.1)) =
      (q.2.1 ^ n)⁻¹ • A q
  polar_face : ∀ q ∈ polarLegDomain W T, q.2.2 0 = 0 →
    (A q).compContinuousLinearMap horizontalPart = 0
  polar_diff : ∀ q ∈ polarLegDomain W T, q.2.1 = 0 → ∀ w,
    A q w = A q fun i => ((w i).1 - seamInclusion (w i).2, 0)

/-- The horizontal part of an included seam vector. -/
theorem horizontal_seamInclusion (a : SeamVector n) : horizontal (seamInclusion a) = a := by
  ext i
  simp

section Instance

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {gf₂ : GaugeFixing P₂}
  (c₂ : ResidualBases gf₂)

/-- A half-space chart target is an open set cut with the half-space. -/
theorem exists_open_inter_target {Q : PolarisedManifold n} (x₀ : Q.M) :
    ∃ T₀ : Set (PointVector n), IsOpen T₀ ∧
      ∀ u, u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ↔ u ∈ T₀ ∧ 0 ≤ u 0 := by
  refine ⟨(𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) x₀).target,
    (chartAt _ x₀).open_target.preimage (𝓡∂ (n + 1)).continuous_symm, fun u => ?_⟩
  rw [extChartAt_target, range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- Where the coordinates are regular the two points differ. -/
theorem symm_ne_seamPointSnd {s₀ c : G.S} {ψ : SeamVector n → SeamVector n}
    {W : Set (SeamVector n)}
    (hpar : ∀ a ∈ W, seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a)) ∈
        (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).source ∧
      extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
        (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a))) = seamInclusion a)
    {u : PointVector n} (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).target)
    (hW : horizontal u ∈ W) {z : SeamVector n}
    (hoff : u 0 = 0 → (extChartAt (𝓡 n) c).symm z ≠ seamParameterPoint s₀ ψ (horizontal u)) :
    (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm u ≠
      seamPointSnd G ((extChartAt (𝓡 n) c).symm z) := fun h => by
  set e := extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
  have h0 : u 0 = 0 := by
    have hs := e.map_target hu
    rw [h] at hs
    rw [← e.right_inv hu, h]
    exact extChartAt_incl_zero hs
  refine hoff h0 (G.seam₂_spec.2.1.injective (P₂.incl_spec.1.injective
    (show seamPointSnd G _ = seamPointSnd G _ from ?_)))
  rw [seamParameterPoint, ← symm_seamInclusion G hpar hW, seamInclusion_horizontal h0, h]

/-- **The second propagator is a polar leg near every seam point.** -/
theorem exists_isPolarLeg_legSnd (s₀ : G.S) :
    ∃ (ψ : SeamVector n → SeamVector n) (W : Set (SeamVector n)) (T : Set (PointVector n))
      (A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ),
      seamCoordinate G s₀ (extChartAt (𝓡 n) s₀ s₀) ∈ W ∧
        ψ (seamCoordinate G s₀ (extChartAt (𝓡 n) s₀ s₀)) = extChartAt (𝓡 n) s₀ s₀ ∧
        (∀ u ∈ T, 0 ≤ u 0 → u ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).target) ∧
        (∀ a ∈ W, seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a)) ∈
            (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).source ∧
          extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
            (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a))) = seamInclusion a) ∧
        IsPolarLeg s₀ ψ W T (legSnd G c₂ (seamPointSnd G s₀)) A := by
  obtain ⟨ψ, W, hWo, ha₀, hψ, hψt, hψi, -, hψ0, hpr⟩ := exists_seamParametrisation G s₀
  have hpar := fun a ha => (hpr a ha).2
  set x₀ := seamPointSnd G s₀
  obtain ⟨T₀, hT₀, hT₀eq⟩ := exists_open_inter_target x₀
  set T := horizontal ⁻¹' W ∩ T₀
  have hTt : ∀ u ∈ T, 0 ≤ u 0 → u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target := fun u hu h0 =>
    (hT₀eq u).2 ⟨hu.2, h0⟩
  have hη : IsSmoothOnTwoPoints P₂ c₂.gaugeData.eta := gf₂.isPropagator.1
  obtain ⟨A, hA, heq, hdiff⟩ := exists_boundaryPolarForm hη x₀
  have hdom : polarLegDomain W T ⊆ boundaryPolarDomain P₂ x₀ := fun q ⟨hq, hb, hu⟩ =>
    ⟨hq, hTt _ hu (by
      have := mul_nonneg hq.2.1 (mul_nonneg (inv_nonneg.2 (norm_nonneg q.2.2)) hq.2.2.2)
      simpa using this), seamInclusion_mem_target G hpar hb⟩
  refine ⟨ψ, W, T, A, ha₀, hψ0, hTt, hpar, ?_⟩
  refine ⟨hWo, (hWo.preimage horizontal.continuous).inter hT₀, hψ, hψt, hψi,
    fun a ha => (hpr a ha).1, fun a ha => ⟨?_, ((hT₀eq _).1
      (seamInclusion_mem_target G hpar ha)).1⟩, fun u hu => hu.1, fun c => ?_,
    fun c p hp h0 => ?_, hA.mono hdom, fun q hq hpos => ?_, fun q hq h0 => ?_,
    fun q _ h0 => hdiff q h0⟩
  · simpa [horizontal_seamInclusion] using ha
  · refine contDiffOn_formInChartB_pullback hη (contMDiff_id.prodMap (contMDiff_seamPointSnd G)) _
      (fun p hp => by rw [extChartAt_prod]; exact ⟨hTt _ hp.1 hp.2.1, hp.2.2.1⟩) fun p hp => ?_
    rw [extChartAt_prod]
    exact symm_ne_seamPointSnd G hpar (hTt _ hp.1 hp.2.1) hp.1.1 hp.2.2.2
  · obtain ⟨u, z⟩ := p
    obtain ⟨hu, hu0, hz, hoff⟩ := hp
    set a := horizontal u
    have ha : a ∈ W := hu.1
    have hua : seamInclusion a = u := seamInclusion_horizontal h0
    set s := (extChartAt (𝓡 n) s₀).symm (ψ a)
    set s' := (extChartAt (𝓡 n) c).symm z
    have hsne : s ≠ s' := fun h => hoff h0 h.symm
    set f : G.S × G.S → P₂.M × G.S := Prod.map (seamPointSnd G) id
    set g : P₂.M × G.S → P₂.M × P₂.M := Prod.map id (seamPointSnd G)
    have hf := (contMDiff_seamPointSnd G).prodMap
      (contMDiff_id (M := G.S) (I := 𝓡 n) (n := (∞ : ℕ∞ω)))
    have hzt : (ψ a, z) ∈ (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, c)).target := by
      rw [extChartAt_prod]; exact ⟨hψt ha, hz⟩
    have hsymm : (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, c)).symm (ψ a, z) = (s, s') := by
      rw [extChartAt_prod]; rfl
    have hread := formInChartB_pullback_apply_eq (I' := (𝓡∂ (n + 1)).prod (𝓡 n)) (f := f)
      (y₀ := (x₀, c)) hzt
      (by rw [hsymm, extChartAt_prod]
          exact ⟨(hpar a ha).1, (extChartAt (𝓡 n) c).map_target hz⟩)
      (hf.mdifferentiableAt (by simp))
      (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) g
        c₂.gaugeData.eta)
    have hzero : Manifold.formInChartB ((𝓡 n).prod (𝓡 n)) (s₀, c) (Manifold.pullback
        ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡 n)) f (Manifold.pullback
          ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) g
            c₂.gaugeData.eta)) (ψ a, z) = 0 := by
      rw [← Manifold.pullback_comp
        ((contMDiff_id.prodMap (contMDiff_seamPointSnd G)).mdifferentiable (by simp))
        (hf.mdifferentiable (by simp)), Manifold.formInChartB, hsymm]
      rw [show g ∘ f = Prod.map (seamPointSnd G) (seamPointSnd G) from rfl]
      rw [show Manifold.pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (seamPointSnd G) (seamPointSnd G) : G.S × G.S → P₂.M × P₂.M)
        c₂.gaugeData.eta (s, s') = 0 from pullback_seam_eq_zero G gf₂ hsne]
      exact ContinuousAlternatingMap.ext fun v => rfl
    obtain ⟨hd, hc⟩ := fderivWithin_seam_comp G hWo hψ hψt hpar ha
    set h := fun w => extChartAt (𝓡∂ (n + 1)) x₀ (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm w))
    have hcomp : extChartAt ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, c) ∘ f ∘
        (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, c)).symm =ᶠ[𝓝 (ψ a, z)] Prod.map h id := by
      filter_upwards [((isOpen_extChartAt_target (I := 𝓡 n) c).preimage
        continuous_snd).mem_nhds hz] with w hw
      simp only [extChartAt_prod, comp_apply, PartialEquiv.prod_coe, PartialEquiv.prod_symm]
      exact Prod.ext rfl ((extChartAt (𝓡 n) c).right_inv hw)
    rw [hzero, hcomp.self_of_nhds, ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
      univ_prod_univ, fderivWithin_univ, hcomp.fderiv_eq,
      (hd.hasFDerivAt.prodMap (ψ a, z) (hasFDerivAt_id z)).fderiv,
      show Prod.map h id (ψ a, z) = (u, z) from Prod.ext ((hpar a ha).2.trans hua) rfl] at hread
    refine ContinuousAlternatingMap.ext fun v => ?_
    have := DFunLike.congr_fun hread.symm fun i => (fderiv ℝ ψ a (horizontal (v i).1), (v i).2)
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply] at this ⊢
    refine (congrArg _ (funext fun i => ?_)).trans this
    exact Prod.ext (DFunLike.congr_fun hc (horizontal (v i).1)).symm rfl
  · have h1 := heq q (hdom hq) hpos
    rwa [← legSnd_comp_parametrisation G hWo hψ hψt hpar c₂ hq.2.1 (hdom hq).2.1] at h1
  · refine boundaryPolarForm_eq_zero hA heq hWo
      (fun a ha => seamInclusion_mem_target G hpar ha)
      (fun a ha b hb hab => formInChartB_seam_eq_zero G hWo hψ hψt hpar gf₂ hψi ha hb hab)
      hq.1.2.1 hq.1.2.2.1 h0 hq.2.1 ?_
    have := hq.2.2.1
    simpa [horizontal_seamInclusion] using this

end Instance

end QuantisationTheory.BVBFV

end
