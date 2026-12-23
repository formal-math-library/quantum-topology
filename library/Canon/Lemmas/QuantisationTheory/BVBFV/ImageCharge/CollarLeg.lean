/-
A form smooth on two points, with one point on a seam and one in collar coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.PolarChange
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossSmooth

/-!
# Legs in collar coordinates

For a map `j` of a seam into the boundary of a piece and coordinates `Φ` of the piece in which
`j` is the chart of the seam, a form smooth on the two-point space which pulls back to zero at two
distinct seam points is, read at a point in these coordinates and a seam point, a polar leg whose
seam parameter is the chart.

## Main definitions

* `QuantisationTheory.BVBFV.collarLeg`: the form in these coordinates.

## Main results

* `QuantisationTheory.BVBFV.exists_isPolarLeg_collarLeg`: it is a polar leg.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {Q : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S]

/-- The form at a point with coordinates `u` and the seam point with coordinates `z` at `c`. -/
def collarLeg (η : Q.PairForm n) (j : S → Q.M) (x₀ : Q.M) (Φ : PointVector n → PointVector n)
    (c : S) (p : PointVector n × SeamVector n) :
    (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ :=
  (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, c)
      (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map id j : Q.M × S → Q.M × Q.M) η) (Φ p.1, p.2)).compContinuousLinearMap
    ((fderiv ℝ Φ p.1).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))

/-- **It is a polar leg.** -/
theorem exists_isPolarLeg_collarLeg {η : Q.PairForm n} (hη : IsSmoothOnTwoPoints Q η) {j : S → Q.M}
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) (hji : Injective j)
    (hvan : ∀ s s', s ≠ s' → Manifold.pullback ((𝓡 n).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j j : S × S → Q.M × Q.M) η (s, s') = 0)
    {s₀ : S} {Φ : PointVector n → PointVector n} {O : Set (PointVector n)} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ ∞ Φ O) (h₀ : seamInclusion (extChartAt (𝓡 n) s₀ s₀) ∈ O)
    (hΦi : Injective (fderiv ℝ Φ (seamInclusion (extChartAt (𝓡 n) s₀ s₀))))
    (hmem : ∀ z ∈ O, 0 ≤ z 0 → Φ z ∈ (extChartAt (𝓡∂ (n + 1)) (j s₀)).target ∧
      horizontal z ∈ (extChartAt (𝓡 n) s₀).target ∧ 0 ≤ Φ z 0 ∧ (Φ z 0 = 0 ↔ z 0 = 0) ∧
        (z 0 = 0 → (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ z) =
          j ((extChartAt (𝓡 n) s₀).symm (horizontal z))))
    (hbd : ∀ s, (𝓡∂ (n + 1)).IsBoundaryPoint (j s)) :
    ∃ (W : Set (SeamVector n)) (T : Set (PointVector n))
      (A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ),
      extChartAt (𝓡 n) s₀ s₀ ∈ W ∧ T ⊆ O ∧
        IsPolarLeg s₀ id W T (collarLeg η j (j s₀) Φ) A := by
  set I := 𝓡∂ (n + 1)
  set x₀ := j s₀
  set e := extChartAt I x₀
  set e₀ := extChartAt (𝓡 n) s₀
  set b₀ := e₀ s₀
  have hrange : range I = {y : PointVector n | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  obtain ⟨A, hA, heqA, hdiffA⟩ := exists_boundaryPolarForm hη x₀
  set K : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ :=
    Manifold.formInChartB (I.prod I) (x₀, x₀) η
  obtain ⟨W₁, ε, A', hW₁, hb₁, hε, hA', -, heq, hdiff⟩ := exists_polarForm_comp
    (T := e.target) (K := K) (S := boundaryPolarDomain Q x₀)
    (fun q hq hu hb => ⟨hq, hu, hb⟩) hA heqA hO hΦ h₀ hΦi
    (fun z hz h0 => ⟨(hmem z hz h0).1, (hmem z hz h0).2.2.1⟩)
    fun z hz h0 => (hmem z hz h0.ge).2.2.2.1.2 h0
  set W := W₁ ∩ Metric.ball b₀ (ε / 2) ∩ seamInclusion ⁻¹' O with hWdef
  set T := O ∩ horizontal ⁻¹' W ∩ Metric.ball (seamInclusion b₀) (ε / 2)
  have hW : IsOpen W :=
    (hW₁.inter Metric.isOpen_ball).inter (hO.preimage seamInclusion.continuous)
  have hnorm : ∀ a : SeamVector n, ‖(seamInclusion a : PointVector n)‖ = ‖a‖ := fun a => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  have hincl : ∀ a ∈ W, seamInclusion a ∈ T := fun a ha => by
    refine ⟨⟨ha.2, ?_⟩, ?_⟩
    · simpa [horizontal_seamInclusion] using ha
    · rw [Metric.mem_ball, dist_eq_norm, ← map_sub, hnorm, ← dist_eq_norm]
      exact ha.1.2
  have hdom : ∀ q ∈ polarLegDomain W T, q ∈ polarFamilyDomain n W₁ ∧ q.2.1 < ε := by
    rintro ⟨b, ρ, θ⟩ ⟨⟨-, hρ, hθ, hθ0⟩, hb, hu⟩
    replace hρ : 0 ≤ ρ := hρ
    replace hθ : θ ≠ 0 := hθ
    refine ⟨⟨hb.1.1, hρ, hθ, hθ0⟩, ?_⟩
    have h1 := dist_triangle_right (seamInclusion b + ρ • (‖θ‖⁻¹ • θ)) (seamInclusion b)
      (seamInclusion b₀)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      show ‖‖θ‖⁻¹ • θ‖ = 1 from norm_smul_inv_norm hθ, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hρ] at h1
    have h2 := Metric.mem_ball.1 hu.2
    have h3 := Metric.mem_ball.1 (hincl b hb).2
    show ρ < ε
    linarith
  -- the seam in the coordinates
  have hseam : ∀ a ∈ W, a ∈ e₀.target ∧ Φ (seamInclusion a) ∈ e.target ∧
      e.symm (Φ (seamInclusion a)) = j (e₀.symm a) := fun a ha => by
    obtain ⟨h1, h2, -, -, h3⟩ := hmem _ ha.2 (le_of_eq (seamInclusion_zero a).symm)
    rw [horizontal_seamInclusion] at h2 h3
    exact ⟨h2, h1, h3 (seamInclusion_zero a)⟩
  have hjd : ∀ a ∈ W, (e ∘ j ∘ e₀.symm =ᶠ[𝓝 a] fun a => Φ (seamInclusion a)) ∧
      HasFDerivAt (fun a => Φ (seamInclusion a))
        ((fderiv ℝ Φ (seamInclusion a)).comp seamInclusion) a := fun a ha =>
    ⟨eventually_of_mem (hW.mem_nhds ha) fun b hb => by
      obtain ⟨-, h1, h2⟩ := hseam b hb
      rw [comp_apply, comp_apply, ← h2, e.right_inv h1],
      ((hΦ.contDiffAt (hO.mem_nhds ha.2)).differentiableAt (by simp)).hasFDerivAt.comp a
        seamInclusion.hasFDerivAt⟩
  have hreg : ∀ c, ∀ p ∈ legRegularSet s₀ id T c,
      (Φ p.1, p.2) ∈ (extChartAt (I.prod (𝓡 n)) (x₀, c)).target ∧
        e.symm (Φ p.1) ≠ j ((extChartAt (𝓡 n) c).symm p.2) := fun c p ⟨hu, hu0, hz, hoff⟩ => by
    obtain ⟨h1, -, -, h3, h4⟩ := hmem _ hu.1.1 hu0
    refine ⟨by rw [extChartAt_prod]; exact ⟨h1, hz⟩, fun h => ?_⟩
    have h0 : p.1 0 = 0 := h3.1 (by
      have := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
        (e.map_target h1)).1 (h ▸ hbd _)
      rwa [e.right_inv h1] at this)
    exact hoff h0 (hji ((h4 h0).symm.trans h)).symm
  have hsmooth : ∀ c, ContDiffOn ℝ ∞ (collarLeg η j x₀ Φ c) (legRegularSet s₀ id T c) :=
    fun c => by
    have h1 := contDiffOn_formInChartB_pullback hη (contMDiff_id.prodMap hj) (x₀, c)
      (s := (fun p : PointVector n × SeamVector n => (Φ p.1, p.2)) '' legRegularSet s₀ id T c)
      (by rintro _ ⟨p, hp, rfl⟩; exact (hreg c p hp).1)
      (by rintro _ ⟨p, hp, rfl⟩; rw [extChartAt_prod]; exact (hreg c p hp).2)
    exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((h1.comp ((hΦ.comp contDiffOn_fst fun p hp => hp.1.1.1).prodMk contDiffOn_snd)
        fun p hp => mem_image_of_mem _ hp).prodMk (contDiffOn_clm_apply.2 fun w =>
          ((((hΦ.fderiv_of_isOpen hO le_rfl).comp contDiffOn_fst fun p hp => hp.1.1.1).clm_apply
            contDiffOn_const).prodMk contDiffOn_const)))
  have htang : ∀ c, ∀ p ∈ legRegularSet s₀ id T c, p.1 0 = 0 →
      (collarLeg η j x₀ Φ c p).compContinuousLinearMap horizontalPart = 0 := by
    rintro c ⟨u, z⟩ hp (h0 : u 0 = 0)
    obtain ⟨⟨⟨hu, ha⟩, -⟩, hu0, hz, hoff⟩ := hp
    set a := horizontal u
    have hua : seamInclusion a = u := seamInclusion_horizontal h0
    obtain ⟨ha₀, hat, hsymm⟩ := hseam a ha
    obtain ⟨hev, hd⟩ := hjd a ha
    set s := e₀.symm a
    set s' := (extChartAt (𝓡 n) c).symm z
    have hzt : (a, z) ∈ (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, c)).target := by
      rw [extChartAt_prod]; exact ⟨ha₀, hz⟩
    have hsym2 : (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, c)).symm (a, z) = (s, s') := by
      rw [extChartAt_prod]; rfl
    set f : S × S → Q.M × S := Prod.map j id
    have hf := hj.prodMap (contMDiff_id (M := S) (I := 𝓡 n) (n := (∞ : ℕ∞ω)))
    have hread := formInChartB_pullback_apply_eq (I' := I.prod (𝓡 n)) (f := f) (y₀ := (x₀, c))
      hzt (by
        rw [hsym2, extChartAt_prod]
        exact ⟨(show j s ∈ e.source from hsymm ▸ e.map_target hat),
          (extChartAt (𝓡 n) c).map_target hz⟩)
      (hf.mdifferentiableAt (by simp))
      (Manifold.pullback (I.prod (𝓡 n)) (I.prod I) (Prod.map id j : Q.M × S → Q.M × Q.M) η)
    have hzero : Manifold.formInChartB ((𝓡 n).prod (𝓡 n)) (s₀, c) (Manifold.pullback
        ((𝓡 n).prod (𝓡 n)) (I.prod (𝓡 n)) f (Manifold.pullback (I.prod (𝓡 n)) (I.prod I)
          (Prod.map id j : Q.M × S → Q.M × Q.M) η)) (a, z) = 0 := by
      rw [← Manifold.pullback_comp ((contMDiff_id.prodMap hj).mdifferentiable (by simp))
        (hf.mdifferentiable (by simp)), Manifold.formInChartB, hsym2]
      rw [show (Prod.map id j : Q.M × S → Q.M × Q.M) ∘ f = Prod.map j j from rfl,
        hvan s s' fun h => hoff h0 h.symm]
      exact ContinuousAlternatingMap.ext fun v => rfl
    have hcomp : extChartAt (I.prod (𝓡 n)) (x₀, c) ∘ f ∘
        (extChartAt ((𝓡 n).prod (𝓡 n)) (s₀, c)).symm =ᶠ[𝓝 (a, z)]
          Prod.map (fun a => Φ (seamInclusion a)) id := by
      filter_upwards [(continuous_fst.tendsto _).eventually hev,
        ((isOpen_extChartAt_target (I := 𝓡 n) c).preimage continuous_snd).mem_nhds hz] with w h1 h2
      simp only [extChartAt_prod, comp_apply, PartialEquiv.prod_coe, PartialEquiv.prod_symm]
      exact Prod.ext h1 ((extChartAt (𝓡 n) c).right_inv h2)
    rw [hzero, hcomp.self_of_nhds, ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
      univ_prod_univ, fderivWithin_univ, hcomp.fderiv_eq,
      (hd.prodMap (a, z) (hasFDerivAt_id z)).fderiv,
      show Prod.map (fun a => Φ (seamInclusion a)) id (a, z) = (Φ u, z) by simp [hua]] at hread
    refine ContinuousAlternatingMap.ext fun v => ?_
    have := DFunLike.congr_fun hread.symm fun i => (horizontal (v i).1, (v i).2)
    simp only [collarLeg, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at this ⊢
    refine (congrArg _ (funext fun i => ?_)).trans this
    exact Prod.ext (by simp [horizontalPart, ← hua]) rfl
  have hpolar : ∀ q ∈ polarLegDomain W T, 0 < q.2.1 →
      (collarLeg η j x₀ Φ s₀ (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2), q.1)
        ).compContinuousLinearMap ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap
          (ContinuousLinearMap.id ℝ (SeamVector n))) = (q.2.1 ^ n)⁻¹ • A' q := by
    intro q hq hpos
    have h1 := heq q (hdom q hq).1 (hdom q hq).2 hpos
    obtain ⟨⟨-, hρ, hθ, hθ0⟩, hb, hu⟩ := hq
    set u := seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2) with hudef
    have hu0 : 0 ≤ u 0 := by
      simpa [hudef] using mul_nonneg (mem_Ici.1 hρ)
        (mul_nonneg (inv_nonneg.2 (norm_nonneg q.2.2)) hθ0)
    have hut := (hmem u hu.1.1 hu0).1
    obtain ⟨hb₀, hbt, hsymm⟩ := hseam _ hb
    obtain ⟨hev, hd⟩ := hjd _ hb
    have hz : (Φ u, q.1) ∈ (extChartAt (I.prod (𝓡 n)) (x₀, s₀)).target := by
      rw [extChartAt_prod]; exact ⟨hut, hb₀⟩
    have hread := formInChartB_pullback_apply_eq (I' := I.prod I)
      (f := (Prod.map id j : Q.M × S → Q.M × Q.M)) (y₀ := (x₀, x₀)) hz
      (by
        rw [extChartAt_prod, extChartAt_prod]
        exact ⟨e.map_target hut, (show j (e₀.symm q.1) ∈ e.source from hsymm ▸ e.map_target hbt)⟩)
      ((contMDiff_id.prodMap hj).mdifferentiableAt (by simp)) η
    have hcomp : extChartAt (I.prod I) (x₀, x₀) ∘ (Prod.map id j : Q.M × S → Q.M × Q.M) ∘
        (extChartAt (I.prod (𝓡 n)) (x₀, s₀)).symm =ᶠ[𝓝[range (I.prod (𝓡 n))] (Φ u, q.1)]
          Prod.map id (fun a => Φ (seamInclusion a)) := by
      filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hz, mem_nhdsWithin_of_mem_nhds
        ((continuous_snd.tendsto (Φ u, q.1)).eventually hev)] with w hw h2
      rw [extChartAt_prod] at hw
      simp only [extChartAt_prod, comp_apply, PartialEquiv.prod_coe, PartialEquiv.prod_symm]
      exact Prod.ext (e.right_inv hw.1) h2
    have hzr : (Φ u, q.1) ∈ range (I.prod (𝓡 n)) := extChartAt_target_subset_range _ hz
    rw [hcomp.fderivWithin_eq_of_mem hzr, hcomp.self_of_nhdsWithin hzr,
      ((hasFDerivAt_id (Φ u)).prodMap (Φ u, q.1) hd).hasFDerivWithinAt.fderivWithin
        ((I.prod (𝓡 n)).uniqueDiffOn _ hzr)] at hread
    rw [← h1, collarLeg, hread]
    exact ContinuousAlternatingMap.ext fun v => rfl
  refine ⟨W, T, A', ⟨⟨hb₁, Metric.mem_ball_self (half_pos hε)⟩, h₀⟩, fun u hu => hu.1.1, hW,
    (hO.inter (hW.preimage horizontal.continuous)).inter Metric.isOpen_ball, contDiffOn_id,
    fun a ha => (hseam a ha).1, injOn_id _, fun a _ => by simpa using injective_id, hincl,
    fun u hu => hu.1.2, hsmooth, htang, hA'.mono hdom, by simpa using hpolar,
    fun q hq h0 => ?_, fun q hq h0 =>
      hdiff (fun q _ h => hdiffA q h) q (hdom q hq).1 (hdom q hq).2 h0⟩
  -- the face, by continuity from positive radii
  obtain ⟨⟨-, hρ, hθ, hθ0⟩, hb, hu⟩ := hq
  set d := ‖q.2.2‖⁻¹ • q.2.2
  have hd0 : d 0 = 0 := by simp [d, h0]
  have hdne : d ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hθ)) hθ
  have hpos : ∀ r : ℝ, 0 < r → seamInclusion q.1 + r • d ∈ T →
      (A' (q.1, r, q.2.2)).compContinuousLinearMap horizontalPart = 0 := fun r hr hT => by
    have h1 := hpolar (q.1, r, q.2.2) ⟨⟨mem_univ _, hr.le, hθ, hθ0⟩, hb, hT⟩ hr
    have h2 := htang s₀ (seamInclusion q.1 + r • d, q.1) ⟨hT, by simp [hd0],
      (hseam _ hb).1, fun _ h => ?_⟩ (by simp [hd0])
    · refine ContinuousAlternatingMap.ext fun v => ?_
      have h3 := DFunLike.congr_fun h1 (horizontalPart ∘ v)
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h3
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
      exact (mul_eq_zero.1 (h3.symm.trans (DFunLike.congr_fun h2 v))).resolve_left
        (inv_ne_zero (pow_ne_zero n hr.ne'))
    · have h4 : q.1 = horizontal (seamInclusion q.1 + r • d) :=
        e₀.symm.injOn (hseam _ hb).1 (hseam _ hT.1.2).1 h
      simp only [map_add, map_smul, horizontal_seamInclusion, left_eq_add, smul_eq_zero,
        hr.ne', false_or] at h4
      exact hdne (by rw [← seamInclusion_horizontal hd0, h4, map_zero])
  rcases (show 0 ≤ q.2.1 from hρ).eq_or_lt with hq0 | hlt
  · have hTo : IsOpen T := (hO.inter (hW.preimage horizontal.continuous)).inter Metric.isOpen_ball
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ seamInclusion q.1 + r • d ∈ T := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hTo.preimage (by fun_prop : Continuous fun r : ℝ => seamInclusion q.1 + r • d)).mem_nhds
          (show (0 : ℝ) ∈ _ by simpa using hincl _ hb))] with r hr hr'
      exact ⟨hr, hr'⟩
    rw [show q = (q.1, 0, q.2.2) from Prod.ext rfl (Prod.ext hq0.symm rfl)]
    refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
      (f := fun r => (A' (q.1, r, q.2.2)).compContinuousLinearMap horizontalPart) ?_
      (tendsto_const_nhds.congr' (hev.mono fun r hr => (hpos r hr.1 hr.2).symm))
    refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM horizontalPart).continuous.tendsto
      _).comp (((hA'.mono hdom).continuousOn (q.1, 0, q.2.2)
        ⟨⟨mem_univ _, mem_Ici.2 le_rfl, hθ, hθ0⟩, hb,
        by simpa using hincl _ hb⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono
          fun r hr => ⟨⟨mem_univ _, hr.1.le, hθ, hθ0⟩, hb, hr.2⟩⟩))
    exact ((by fun_prop : Continuous fun r : ℝ =>
      ((q.1, r, q.2.2) : PolarArgument n (SeamVector n))).tendsto 0).mono_left nhdsWithin_le_nhds
  · exact hpos _ hlt hu

end QuantisationTheory.BVBFV

end
