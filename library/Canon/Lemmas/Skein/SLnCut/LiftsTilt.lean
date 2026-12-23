/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.Crossings
import Canon.Lemmas.Skein.SLnCut.LiftsCrossings
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Skein.Cut.Glue
import Canon.Lemmas.Skein.Wall.TangentShear

/-!
# Crossings are made transverse

A curve which crosses a wall from side to side with horizontal velocity is made transverse to
the wall by a diffeotopy supported near the crossing.  It fixes the vertical line over the
crossing and, on a given set which near the crossing consists of the curve, creates and destroys
no point over the wall.  Hence a web with lifts along a cut at a wall is isotopic to a web with
a drawing transverse to the wall, with the same sums over lifts.

## Main statements

* `Skein.exists_diffeotopy_isTransverseAtB`: the diffeotopy at one crossing.
* `Skein.IsCrossingDrawing.exists_tilt`: one tilt of a drawing with crossings.
* `Skein.IsWallCut.exists_isotopic_isTransverseDrawing`: transverse position of a web with
  lifts.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {A : Set S}

/-- **The tilt at one crossing.**  Let the curve `γ` cross the wall `A` at the time `t₀` with
horizontal velocity, and let the set `B` consist near the point `γ t₀` of points of `γ` near
`t₀`.  Then a diffeotopy fixed over the boundary and on the vertical line over `γ t₀` keeps the
points of `B` over `A` and those off `A`, is the identity near every other point of `B` over
`A`, keeps the crossing at all times and makes it transverse at the time `1`. -/
theorem exists_diffeotopy_isTransverseAtB [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hA : IsWallCurve (𝓡∂ 2) A) {B : Set (S × ℝ)} {γ : ℝ → S × ℝ} {t₀ : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ γ t₀) (hA₀ : (γ t₀).1 ∈ A)
    (hcr : IsCrossingAtB A (fun r => (γ r).1) t₀)
    (hne : (show EuclideanSpace ℝ (Fin 2) × ℝ from
      mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) γ t₀ (1 : ℝ)).1 ≠ 0)
    (hB : ∀ δ > 0, ∀ᶠ q in 𝓝 (γ t₀), q ∈ B → ∃ r, |r - t₀| < δ ∧ γ r = q) :
    ∃ Φ : ℝ → (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ v x, x.1 ∈ (𝓡∂ 2).boundary S → Φ v x = x) ∧
      (∀ v, ∀ p ∈ B, ((Φ v p).1 ∈ A ↔ p.1 ∈ A)) ∧
      (∀ v h, Φ v ((γ t₀).1, h) = ((γ t₀).1, h)) ∧
      (∀ v, ∀ p ∈ B, p.1 ∈ A → p ≠ γ t₀ → ∀ᶠ q in 𝓝 p, Φ v q = q) ∧
      (∀ v, IsCrossingAtB A (fun r => (Φ v (γ r)).1) t₀) ∧
      IsTransverseAtB (𝓡∂ 2) A (fun r => (Φ 1 (γ r)).1) t₀ := by
  obtain ⟨ec, ψ, hψ, hsrc, he0, -⟩ :=
    KRel.exists_isWallChart (by simp) o hA hA₀ Filter.univ_mem
  have hF := hψ.isFibreChart
  have hct : ContinuousAt (fun r => (γ r).1) t₀ := continuous_fst.continuousAt.comp hγ.continuousAt
  have hd := SLnCut.differentiableAt_chart hψ hγ hsrc
  have hcoord : ∀ i : Fin 2,
      HasDerivAt (fun r => ec (γ r).1 i) (deriv (fun r => ec (γ r).1) t₀ i) t₀ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t₀ hd.hasDerivAt
  set w := deriv (fun r => ec (γ r).1) t₀ with hw
  set X := fun r => ec (γ r).1 0 with hXdef
  set Y := fun r => ec (γ r).1 1 with hYdef
  have hX0 : X t₀ = 0 := by simp [hXdef, he0]
  have hY0 : Y t₀ = 0 := by simp [hYdef, he0]
  -- the velocity in the chart
  have hw0 : w ≠ 0 := by
    intro h0
    refine hne ?_
    set g : EuclideanSpace ℝ (Fin 2) → S := fun x => (ψ !₂[x 0, x 1, 0]).1
    have hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g (ec (γ t₀).1) := by
      refine (mdifferentiableAt_fst.comp _ (hF.contMDiff.mdifferentiable (by simp) _)).comp _ ?_
      exact (KRel.contDiff_vec3 (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2)))
        (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))) (contDiff_const (c := (0 : ℝ)))
        ).contMDiff.mdifferentiable (n := ∞) (by simp) _
    have hf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun r => ec (γ r).1) t₀
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      have h1 := hd.hasDerivAt
      rw [← hw, h0] at h1
      simpa using h1.hasFDerivAt.hasMFDerivAt
    have hev : (fun r => (γ r).1) =ᶠ[𝓝 t₀] g ∘ fun r => ec (γ r).1 := by
      filter_upwards [hct.preimage_mem_nhds (ec.open_source.mem_nhds hsrc)] with r hr
      show (γ r).1 = (ψ _).1
      rw [hψ.apply_eq]
      show (γ r).1 = ec.symm _
      conv_lhs => rw [← ec.left_inv (show (γ r).1 ∈ ec.source from hr)]
      congr 1
      ext i
      fin_cases i <;> simp
    have h2 := (hg.hasMFDerivAt.comp t₀ hf).congr_of_eventuallyEq hev
    have h3 := (hasMFDerivAt_fst (γ t₀)).comp t₀
      (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
      (hasMFDerivAt_unique h3 h2)
    have key : ∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        L.comp (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1 : ℝ) = 0 := fun L => by simp
    exact h4.trans (key _)
  -- the sign across the wall
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ∀ᶠ r in 𝓝[≠] t₀, 0 < (r - t₀) * (σ * X r) := by
    rcases hψ.eventually_chart_zero_of_isCrossingAtB hct hsrc hcr with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · refine ⟨1, by norm_num, ?_⟩
      rw [← nhdsLT_sup_nhdsGT, Filter.eventually_sup]
      constructor
      · filter_upwards [hl, self_mem_nhdsWithin] with r h1 (h2 : r < t₀)
        exact mul_pos_of_neg_of_neg (sub_neg.2 h2) (by simpa [hXdef] using h1)
      · filter_upwards [hr, self_mem_nhdsWithin] with r h1 (h2 : t₀ < r)
        exact mul_pos (sub_pos.2 h2) (by simpa [hXdef] using h1)
    · refine ⟨-1, by norm_num, ?_⟩
      rw [← nhdsLT_sup_nhdsGT, Filter.eventually_sup]
      constructor
      · filter_upwards [hl, self_mem_nhdsWithin] with r h1 (h2 : r < t₀)
        exact mul_pos_of_neg_of_neg (sub_neg.2 h2) (by simpa [hXdef] using h1)
      · filter_upwards [hr, self_mem_nhdsWithin] with r h1 (h2 : t₀ < r)
        exact mul_pos (sub_pos.2 h2) (by simpa [hXdef] using h1)
  -- the sign along the wall
  have hYs : ∀ᶠ r in 𝓝[≠] t₀, 0 ≤ (r - t₀) * (w 1 * Y r) := by
    rcases eq_or_ne (w 1) 0 with h1 | h1
    · exact Eventually.of_forall fun r => by simp [h1]
    have hslope := hasDerivAt_iff_tendsto_slope.1 ((hcoord 1).const_mul (w 1))
    filter_upwards [hslope.eventually_const_lt (mul_self_pos.2 h1), self_mem_nhdsWithin]
      with r hr hrt
    rw [slope_def_field, show ec (γ t₀).1 1 = 0 from hY0, mul_zero, sub_zero] at hr
    have h5 : (r - t₀) * (w 1 * Y r) =
        (r - t₀) * (r - t₀) * (w 1 * Y r / (r - t₀)) := by
      field_simp [sub_ne_zero.2 hrt]
    rw [h5]
    exact mul_nonneg (mul_self_nonneg _) hr.le
  -- near the time the sheared curve keeps its side
  set τ : ℝ := σ * w 1
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ r, |r - t₀| < δ → (γ r).1 ∈ ec.source ∧
      (r ≠ t₀ → ∀ l ∈ Icc (0 : ℝ) 1, 0 < (r - t₀) * (σ * (X r + l * (τ * Y r)))) := by
    have hev : ∀ᶠ r in 𝓝 t₀, (γ r).1 ∈ ec.source ∧
        (r ≠ t₀ → 0 < (r - t₀) * (σ * X r) ∧ 0 ≤ (r - t₀) * (w 1 * Y r)) :=
      (hct.eventually (ec.open_source.mem_nhds hsrc)).and
        (eventually_nhdsWithin_iff.1 (hσs.and hYs))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun r hr => ?_⟩
    obtain ⟨h1, h2⟩ := h (y := r) (by rwa [Real.dist_eq])
    refine ⟨h1, fun hrt l hl => ?_⟩
    obtain ⟨h3, h4⟩ := h2 hrt
    have h6 : (r - t₀) * (σ * (X r + l * (τ * Y r))) =
        (r - t₀) * (σ * X r) + σ * σ * l * ((r - t₀) * (w 1 * Y r)) := by ring
    rw [h6, hσ, one_mul]
    exact add_pos_of_pos_of_nonneg h3 (mul_nonneg hl.1 h4)
  -- the support and the family of shears
  obtain ⟨V, hVsub, hVo, hV₀⟩ := mem_nhds_iff.1 (hB δ hδ)
  set z₀ : ℝ := (γ t₀).2
  have hline : ∀ h, ψ !₂[0, 0, h] = ((γ t₀).1, h) := fun h => by
    rw [hψ.apply_eq]
    refine Prod.ext ?_ (by simp)
    show ec.symm _ = (γ t₀).1
    conv_rhs => rw [← ec.left_inv hsrc, he0]
    congr 1
    ext i
    fin_cases i <;> simp
  obtain ⟨g, K, l, hg, hKN, hgl, hl01, hl0, hl1⟩ :=
    exists_isXShearFamily_mul_sub (c := fun _ => τ) contDiff_const 0 (le_refl z₀)
      (hVo.preimage hF.contMDiff.continuous) (fun z hz => by
        obtain rfl : z = z₀ := le_antisymm hz.2 hz.1
        show ψ _ ∈ V
        rw [hline]
        exact hV₀)
  obtain ⟨Ξ, hΞs, hΞψ, hΞout, hΞbd⟩ := hψ.exists_diffeomorph_family_xShear hg
  -- the curve in the coordinates
  set P : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => Fibred.fibreInv ψ (γ r) with hPdef
  have hP : ∀ r, (γ r).1 ∈ ec.source → ψ (P r) = γ r ∧ P r 0 = X r ∧ P r 1 = Y r :=
    fun r hr => ⟨hF.apply_fibreInv (hψ.mem_range_iff.2 hr), hψ.fibreInv_apply_zero hr,
      hψ.fibreInv_apply_one hr⟩
  have hshear : ∀ v r, (γ r).1 ∈ ec.source →
      Ξ v (γ r) = ψ (KRel.xShear (fun q => g (v, q)) (P r)) ∧
      g (v, P r) = X r + l (v, P r) * (τ * Y r) := fun v r hr => by
    obtain ⟨h1, h2, h3⟩ := hP r hr
    exact ⟨by rw [← hΞψ, h1], by rw [hgl, h2, h3, sub_zero]⟩
  have hfix : ∀ v h, Ξ v ((γ t₀).1, h) = ((γ t₀).1, h) := fun v h => by
    rw [← hline, hΞψ, KRel.xShear_of_eq (by simp [hgl])]
  have hmoved : ∀ p ∈ B, p ∈ ψ '' K → ∃ r, |r - t₀| < δ ∧ γ r = p := by
    rintro p hp ⟨q, hq, rfl⟩
    exact hVsub (hKN hq) hp
  have hover : ∀ v r, |r - t₀| < δ → ((Ξ v (γ r)).1 ∈ A ↔ r = t₀) := fun v r hr => by
    refine ⟨fun h => by_contra fun hrt => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hδs r hr
      obtain ⟨h3, h4⟩ := hshear v r h1
      rw [h3, hψ.fst_mem_wall_iff, KRel.xShear_apply_zero, h4] at h
      have h5 := h2 hrt _ (hl01 v (P r))
      rw [h, mul_zero, mul_zero] at h5
      exact lt_irrefl _ h5
    · rintro rfl
      rw [hfix v z₀]
      exact hA₀
  have hid : ∀ x, Ξ 0 x = x := fun x => by
    by_cases hx : x ∈ ψ '' K
    · obtain ⟨q, -, rfl⟩ := hx
      rw [hΞψ, KRel.xShear_of_eq (by simp [hgl, hl0])]
    · exact hΞout 0 x hx
  refine ⟨Ξ, hΞs, hid, hΞbd, fun v p hp => ?_, hfix, fun v p hp hpA hne' => ?_, fun v => ?_, ?_⟩
  · -- the points over the wall
    by_cases hK : p ∈ ψ '' K
    · obtain ⟨r, hr, rfl⟩ := hmoved p hp hK
      rw [hover v r hr, ← hover 0 r hr, hid]
    · rw [hΞout v p hK]
  · -- the other crossings
    have hK : p ∉ ψ '' K := fun hK => by
      obtain ⟨r, hr, rfl⟩ := hmoved p hp hK
      exact hne' (by rw [((hover 0 r hr).1 (by rw [hid]; exact hpA))])
    filter_upwards [(hg.isCompact.image hF.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hK]
      with q hq
    exact hΞout v q hq
  · -- the crossing
    have h0 : (Ξ v (γ t₀)).1 = (γ t₀).1 := by rw [hfix v z₀]
    refine ⟨ec.source, ec.open_source.mem_nhds (by
      show (Ξ v (γ t₀)).1 ∈ ec.source; rw [h0]; exact hsrc), fun z => ec z 0,
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn ec.continuousOn, ?_, ?_⟩
    · ext z
      exact ⟨fun hz => ⟨hz.2, (hψ.mem_wall_iff z hz.2).1 hz.1⟩,
        fun hz => ⟨(hψ.mem_wall_iff z hz.1).2 hz.2, hz.1⟩⟩
    have hev : ∀ᶠ r in 𝓝[≠] t₀, 0 < (r - t₀) * (σ * ec (Ξ v (γ r)).1 0) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with r hr hrt
      rw [Metric.mem_ball, Real.dist_eq] at hr
      obtain ⟨h1, h2⟩ := hδs r hr
      obtain ⟨h3, h4⟩ := hshear v r h1
      rw [h3, hF.chart_proj, Reidemeister.shadowL_apply_zero, KRel.xShear_apply_zero, h4]
      exact h2 hrt _ (hl01 v (P r))
    rw [← nhdsLT_sup_nhdsGT, Filter.eventually_sup] at hev
    obtain ⟨hl', hr'⟩ := hev
    have hσ1 : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.1 hσ
    rcases hσ1 with rfl | rfl
    · refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [hl', self_mem_nhdsWithin] with r h1 (h2 : r < t₀)
        rw [one_mul] at h1
        exact neg_of_mul_pos_right h1 (sub_neg.2 h2).le
      · filter_upwards [hr', self_mem_nhdsWithin] with r h1 (h2 : t₀ < r)
        rw [one_mul] at h1
        exact pos_of_mul_pos_right h1 (sub_pos.2 h2).le
    · refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [hl', self_mem_nhdsWithin] with r h1 (h2 : r < t₀)
        have h3 := neg_of_mul_pos_right h1 (sub_neg.2 h2).le
        linarith
      · filter_upwards [hr', self_mem_nhdsWithin] with r h1 (h2 : t₀ < r)
        have h3 := pos_of_mul_pos_right h1 (sub_pos.2 h2).le
        linarith
  · -- transversality at the time `1`
    have h0 : (Ξ 1 (γ t₀)).1 = (γ t₀).1 := by rw [hfix 1 z₀]
    have hPct : ContinuousAt P t₀ :=
      (hF.contMDiffAt_fibreInv (hψ.mem_range_iff.2 hsrc)).continuousAt.comp hγ.continuousAt
    have hP₀ : P t₀ = !₂[0, 0, z₀] := by
      rw [hPdef]
      show Fibred.fibreInv ψ (γ t₀) = _
      conv_lhs => rw [show γ t₀ = ψ !₂[0, 0, z₀] from (hline z₀).symm]
      exact hF.fibreInv_apply _
    have hev : (fun r => ec (Ξ 1 (γ r)).1 0) =ᶠ[𝓝 t₀] fun r => X r + τ * Y r := by
      have h1 := hl1 z₀ ⟨le_rfl, le_rfl⟩
      rw [← hP₀] at h1
      filter_upwards [hPct.eventually h1, hct.eventually (ec.open_source.mem_nhds hsrc)]
        with r hr hrs
      obtain ⟨h3, h4⟩ := hshear 1 r hrs
      rw [h3, hF.chart_proj, Reidemeister.shadowL_apply_zero, KRel.xShear_apply_zero, h4, hr,
        one_mul]
    have hder := ((hcoord 0).add ((hcoord 1).const_mul τ)).congr_of_eventuallyEq hev
    refine SLnCut.isTransverseAtB_of_deriv_ne_zero hψ (by rw [h0]; exact hsrc) ?_
    rw [hder.deriv]
    have hnonneg : 0 ≤ σ * w 0 := by
      refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 ((hcoord 0).const_mul σ)) ?_
      filter_upwards [hσs, self_mem_nhdsWithin] with r hr hrt
      rw [slope_def_field, show ec (γ t₀).1 0 = 0 from hX0, mul_zero, sub_zero]
      rw [show σ * ec (γ r).1 0 / (r - t₀) =
        ((r - t₀) * (σ * X r)) / ((r - t₀) * (r - t₀)) from
          (mul_div_mul_left _ _ (sub_ne_zero.2 hrt)).symm]
      exact div_nonneg hr.le (mul_self_nonneg _)
    intro h1
    have h2 : σ * w 0 + σ * σ * (w 1 * w 1) = 0 := by
      linear_combination σ * h1
    rw [hσ, one_mul] at h2
    have h3 := mul_self_nonneg (w 1)
    have h4 : w 1 = 0 := mul_self_eq_zero.1 (by linarith)
    have h5 : w 0 = 0 := by
      have : σ * w 0 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left fun h => by
        rw [h, mul_zero] at hσ
        exact zero_ne_one hσ
    exact hw0 (by ext i; fin_cases i <;> assumption)

/-- A map which fixes the vertical line through a point near it keeps the vertical vectors
there. -/
theorem mfderiv_vertical_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {Φ : M × ℝ → M × ℝ} {p : M × ℝ}
    (hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ p)
    (h : ∀ᶠ z in 𝓝 p.2, Φ (p.1, z) = (p.1, z)) (r : ℝ) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ p ((0 : E), r) = ((0 : E), r) := by
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun z : ℝ => (p.1, z)) p.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) p.2 hΦ hj
  rw [EventuallyEq.mfderiv_eq
    (show Φ ∘ (fun z : ℝ => (p.1, z)) =ᶠ[𝓝 p.2] fun z => (p.1, z) from h),
    mfderiv_prod_right] at h1
  have h2 := congr($h1 r)
  exact h2.symm

/-- A finite set of times of the open interval is the range of increasing times. -/
theorem exists_strictMono_of_finite {T : Set ℝ} (hT : T.Finite) :
    ∃ (r : ℕ) (τ : Fin r → ℝ), StrictMono τ ∧ ∀ t, t ∈ T ↔ ∃ k, t = τ k := by
  refine ⟨hT.toFinset.card, hT.toFinset.orderEmbOfFin rfl, OrderEmbedding.strictMono _,
    fun t => ?_⟩
  have h := Finset.range_orderEmbOfFin hT.toFinset (k := hT.toFinset.card) rfl
  rw [← hT.mem_toFinset, ← Finset.mem_coe, ← h, mem_range]
  exact exists_congr fun k => eq_comm

variable {n nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The curves of a web are smooth inside their domains. -/
theorem IsWebParam.contMDiffAt_drawnCurve (hp : IsWebParam n c e) {k : Fin nC ⊕ Fin nE} {t : ℝ}
    (ht : drawnDomain k ∈ 𝓝 t) :
    ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (drawnCurve c e k) t := by
  rcases k with i | j
  · exact (hp.1 i).1.1.contMDiffAt ht
  · exact (hp.2.1 j).1.1.contMDiffAt ht

namespace IsCrossingDrawing

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- At a time over `A` a curve of a drawing with crossings is inside its domain and crosses. -/
theorem isCrossingAtB_drawnCurve (h : IsCrossingDrawing A c e) {k : Fin nC ⊕ Fin nE} {t : ℝ}
    (ht : t ∈ drawnDomain k) (hA : (drawnCurve c e k t).1 ∈ A) :
    drawnDomain k ∈ 𝓝 t ∧ IsCrossingAtB A (fun r => (drawnCurve c e k r).1) t := by
  rcases k with i | j
  · exact ⟨univ_mem, (h.circle i t hA).1⟩
  · have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 fun h0 => h.end_notMem (j, false) (by subst h0; exact hA),
        lt_of_le_of_ne ht.2 fun h1 => h.end_notMem (j, true) (by subst h1; exact hA)⟩
    exact ⟨Icc_mem_nhds ht'.1 ht'.2, (h.edge j t ht' hA).1⟩

/-- A drawing with crossings of a web meets a closed set at finitely many times in each period:
they are listed increasingly. -/
theorem exists_crossingTimes (h : IsCrossingDrawing A c e) (hp : IsWebParam n c e)
    (hA : _root_.IsClosed A) :
    ∃ (rE : Fin nE → ℕ) (τE : ∀ j, Fin (rE j) → ℝ) (s₀ : Fin nC → ℝ) (rC : Fin nC → ℕ)
      (τC : ∀ i, Fin (rC i) → ℝ),
      (∀ j, StrictMono (τE j) ∧ (∀ k, τE j k ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((e j t).proj.1 ∈ A ↔ ∃ k, t = τE j k)) ∧
      ∀ i, StrictMono (τC i) ∧ (∀ k, τC i k ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((c i (s₀ i + t)).proj.1 ∈ A ↔ ∃ k, t = τC i k) := by
  have key : ∀ γ : ℝ → S, ContinuousOn γ (Icc 0 1) → γ 0 ∉ A → γ 1 ∉ A →
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ A → IsCrossingAtB A γ t) →
      ∃ (r : ℕ) (τ : Fin r → ℝ), StrictMono τ ∧ (∀ k, τ k ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ A ↔ ∃ k, t = τ k) := by
    intro γ hγ h0 h1 hcr
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A → t ∈ Ioo (0 : ℝ) 1 := fun t ht htA =>
      ⟨lt_of_le_of_ne ht.1 fun h' => h0 (by subst h'; exact htA),
        lt_of_le_of_ne ht.2 fun h' => h1 (by subst h'; exact htA)⟩
    obtain ⟨r, τ, hτ, hmem⟩ := exists_strictMono_of_finite
      (finite_setOf_mem_Icc_of_forall_eventually_notMem hA hγ fun t ht htA =>
        (hcr t (hin t ht htA) htA).eventually_notMem
          (hγ.continuousAt (Icc_mem_nhds (hin t ht htA).1 (hin t ht htA).2)))
    refine ⟨r, τ, hτ, fun k => ?_, fun t ht => ⟨fun htA => (hmem t).1 ⟨ht, htA⟩,
      fun hk => ((hmem t).2 hk).2⟩⟩
    obtain ⟨h2, h3⟩ := (hmem (τ k)).2 ⟨k, rfl⟩
    exact hin _ h2 h3
  choose rE τE hτE using fun j => key (fun t => (e j t).proj.1)
    (continuous_fst.comp_continuousOn (hp.2.1 j).1.1.continuousOn)
    (h.end_notMem (j, false)) (h.end_notMem (j, true)) fun t ht htA => (h.edge j t ht htA).1
  have hcont : ∀ i, Continuous fun t => (c i t).proj.1 := fun i =>
    continuous_fst.comp (contMDiffOn_univ.1 (hp.1 i).1.1).continuous
  have hs : ∀ i, ∃ s₀, (c i s₀).proj.1 ∉ A := fun i => by
    by_cases h0 : (c i 0).proj.1 ∈ A
    · exact ((h.circle i 0 h0).1.eventually_notMem (hcont i).continuousAt).exists
    · exact ⟨0, h0⟩
  choose s₀ hs₀ using hs
  choose rC τC hτC using fun i => key (fun t => (c i (s₀ i + t)).proj.1)
    ((hcont i).comp (continuous_const.add continuous_id)).continuousOn
    (by simpa using hs₀ i) (by rw [(hp.1 i).2.1]; exact hs₀ i) fun t _ htA =>
      ((h.circle i (s₀ i + t) htA).1).comp_affine one_ne_zero
        (Eventually.of_forall fun r => by ring_nf)
  exact ⟨rE, τE, s₀, rC, τC, hτE, hτC⟩

/-- A drawing with crossings of a web has finitely many points over a closed set. -/
theorem finite_points (h : IsCrossingDrawing A c e) (hp : IsWebParam n c e)
    (hA : _root_.IsClosed A) : {p | p ∈ Sigma.fst '' webFrames c e ∧ p.1 ∈ A}.Finite := by
  obtain ⟨rE, τE, s₀, rC, τC, hE, hC⟩ := h.exists_crossingTimes hp hA
  refine ((finite_range fun z : (j : Fin nE) × Fin (rE j) => (e z.1 (τE z.1 z.2)).proj).union
    (finite_range fun z : (i : Fin nC) × Fin (rC i) =>
      (c z.1 (s₀ z.1 + τC z.1 z.2)).proj)).subset ?_
  rintro p ⟨hpm, hpA⟩
  rcases SLnCut.mem_fst_webFrames_iff.1 hpm with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
  · have hper : Function.Periodic (fun t => (c i t).proj) 1 := fun t =>
      congrArg Bundle.TotalSpace.proj ((hp.1 i).2.1 t)
    obtain ⟨u, hu, hut⟩ := hper.exists_mem_Ico one_pos t (s₀ i)
    have hu' : u - s₀ i ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨k, hk⟩ := ((hC i).2.2 _ hu').1 (by rw [add_sub_cancel, ← hut]; exact hpA)
    exact Or.inr ⟨⟨i, k⟩, by simp only [← hk, add_sub_cancel]; exact hut.symm⟩
  · obtain ⟨k, rfl⟩ := ((hE j).2.2 t ht).1 hpA
    exact Or.inl ⟨⟨j, k⟩, rfl⟩

end IsCrossingDrawing

/-- The points over `A` at which the drawing `c`, `e` is not transverse to `A`. -/
def nonTransversePoints (A : Set S)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Set (S × ℝ) :=
  {p | p.1 ∈ A ∧ ∃ k : Fin nC ⊕ Fin nE, ∃ t ∈ drawnDomain k, drawnCurve c e k t = p ∧
    ¬IsTransverseAtB (𝓡∂ 2) A (fun r => (drawnCurve c e k r).1) t}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A drawing with crossings and without such points is transverse. -/
theorem IsCrossingDrawing.isTransverseDrawing (h : IsCrossingDrawing A c e)
    (he : nonTransversePoints A c e = ∅) : IsTransverseDrawing A c e := by
  refine ⟨h.end_notMem, fun i t ht => ⟨by_contra fun hn => ?_, (h.circle i t ht).2⟩,
    fun j t ht hA => ⟨by_contra fun hn => ?_, (h.edge j t ht hA).2⟩, h.heights⟩
  · exact (eq_empty_iff_forall_notMem.1 he _) ⟨ht, Sum.inl i, t, trivial, rfl, hn⟩
  · exact (eq_empty_iff_forall_notMem.1 he _)
      ⟨hA, Sum.inr j, t, Ioo_subset_Icc_self ht, rfl, hn⟩

/-- Two times of the curves of a web at one point over `A` differ by a period. -/
theorem IsWebParam.drawnCurve_shift (hp : IsWebParam n c e)
    (hend : ∀ x, (endFrame e x).proj.1 ∉ A) {k k₀ : Fin nC ⊕ Fin nE} {t t₀ : ℝ}
    (ht : t ∈ drawnDomain k) (ht₀ : t₀ ∈ drawnDomain k₀) (hA : (drawnCurve c e k₀ t₀).1 ∈ A)
    (h : drawnCurve c e k t = drawnCurve c e k₀ t₀) :
    k = k₀ ∧ ∀ r, drawnCurve c e k r = drawnCurve c e k₀ (t₀ + 1 * (r - t)) := by
  rcases k₀ with i₀ | j₀ <;> rcases k with i | j
  · obtain ⟨rfl, m, hm⟩ := hp.2.2.1 i₀ i t₀ t h.symm
    refine ⟨rfl, fun r => ?_⟩
    have hper : Function.Periodic (fun r => (c i₀ r).proj) 1 := fun r =>
      congrArg Bundle.TotalSpace.proj ((hp.1 i₀).2.1 r)
    show (c i₀ r).proj = (c i₀ (t₀ + 1 * (r - t))).proj
    have h1 : t₀ + 1 * (r - t) = r - m * 1 := by rw [hm]; ring
    rw [h1]
    exact (hper.sub_int_mul_eq m).symm
  · exact absurd h.symm (hp.2.2.2.1 i₀ j t₀ t ht)
  · exact absurd h (hp.2.2.2.1 i j₀ t t₀ ht₀)
  · rcases hp.2.2.2.2.1 j j₀ t ht t₀ ht₀ h with ⟨rfl, rfl⟩ | ⟨-, h0, -⟩
    · exact ⟨rfl, fun r => by ring_nf⟩
    · rcases h0 with rfl | rfl
      · exact absurd hA (hend (j₀, false))
      · exact absurd hA (hend (j₀, true))

/-- **One tilt of a drawing.**  At a point where a drawing with crossings of a web is not
transverse to a wall, a diffeotopy fixed over the boundary makes it transverse: at all its times
the images of the circles and edges cross `A` at the same times, and at the time `1` the points
at which they are not transverse are among the other such points of the drawing. -/
theorem IsCrossingDrawing.exists_tilt [T2Space S] (hT : IsCrossingDrawing A c e)
    (o : Manifold.Orientation (𝓡∂ 2) S) (hA : IsWallCurve (𝓡∂ 2) A) (hp : IsWebParam n c e)
    {W : FramedWeb (𝓡∂ 2) S n} (hf : W.frames = webFrames c e) {p₀ : S × ℝ}
    (hp₀ : p₀ ∈ nonTransversePoints A c e) :
    ∃ Φ : ℝ → (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ v x, x.1 ∈ (𝓡∂ 2).boundary S → Φ v x = x) ∧
      (∀ v k, ∀ t ∈ drawnDomain k,
        ((Φ v (drawnCurve c e k t)).1 ∈ A ↔ (drawnCurve c e k t).1 ∈ A)) ∧
      (∀ v, IsCrossingDrawing A
        (fun i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (c i t))
        (fun j t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (e j t))) ∧
      nonTransversePoints A
        (fun i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ 1) (c i t))
        (fun j t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ 1) (e j t)) ⊆
        nonTransversePoints A c e \ {p₀} := by
  obtain ⟨hA₀, k₀, t₀, ht₀, rfl, -⟩ := hp₀
  obtain ⟨hD₀, hcr₀⟩ := hT.isCrossingAtB_drawnCurve ht₀ hA₀
  have hmem : ∀ k, ∀ t ∈ drawnDomain k, drawnCurve c e k t ∈ W.carrier := by
    rintro (i | j) t ht
    · exact (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 (Or.inl ⟨i, t, rfl⟩)
    · exact (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 (Or.inr ⟨j, t, ht, rfl⟩)
  have hne : (show EuclideanSpace ℝ (Fin 2) × ℝ from mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (drawnCurve c e k₀) t₀ (1 : ℝ)).1 ≠ 0 := by
    have key : ∀ (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (D : Set ℝ),
        D ∈ 𝓝 t₀ → IsFramedCurve F D →
        (∃ a r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (F t₀).2
          (a • (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F D t₀) + (0, r))) →
        (show EuclideanSpace ℝ (Fin 2) × ℝ from mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (fun t => (F t).proj) t₀ (1 : ℝ)).1 ≠ 0 := by
      rintro F D hD hF ⟨a, r, -, he⟩
      have h1 := fst_ne_zero_of_linearIndependent
        (v := (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F D t₀))
        (f := (show EuclideanSpace ℝ (Fin 2) × ℝ from (F t₀).2))
        (hF.2.2 t₀ (mem_of_mem_nhds hD)) he
      rw [show (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F D t₀) =
        mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) t₀ (1 : ℝ) from
        congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1)
          (mfderivWithin_of_mem_nhds hD : mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
            (fun t => (F t).proj) D t₀ = _)] at h1
      exact h1
    rcases k₀ with i | j
    · exact key (c i) univ hD₀ (hp.1 i).1 (hT.circle i t₀ hA₀).2
    · exact key (e j) (Icc 0 1) hD₀ (hp.2.1 j).1 (hT.edge j t₀
        ⟨lt_of_le_of_ne ht₀.1 fun h => hT.end_notMem (j, false) (by subst h; exact hA₀),
          lt_of_le_of_ne ht₀.2 fun h => hT.end_notMem (j, true) (by subst h; exact hA₀)⟩ hA₀).2
  have hnend : ∀ x, (endFrame e x).proj ≠ drawnCurve c e k₀ t₀ := fun x hx =>
    hT.end_notMem x (by rw [hx]; exact hA₀)
  obtain ⟨Φ, hΦs, hΦ0, hΦb, hΦA, hΦl, hΦn, hΦc, hΦt⟩ := exists_diffeotopy_isTransverseAtB o hA
    (hp.contMDiffAt_drawnCurve hD₀) hA₀ hcr₀ hne
    fun δ hδ => hp.eventually_exists_time hf ht₀ hnend hδ
  set p₀ := drawnCurve c e k₀ t₀ with hp₀def
  have hkeep : ∀ v k, ∀ t ∈ drawnDomain k,
      ((Φ v (drawnCurve c e k t)).1 ∈ A ↔ (drawnCurve c e k t).1 ∈ A) := fun v k t ht =>
    hΦA v _ (hmem k t ht)
  have hfix : ∀ v, ∀ p ∈ W.carrier, p.1 ∈ A →
      Φ v p = p ∧ ∀ᶠ z in 𝓝 p.2, Φ v (p.1, z) = (p.1, z) := fun v p hpm hpA => by
    rcases eq_or_ne p p₀ with rfl | hne'
    · exact ⟨hΦl v _, Eventually.of_forall fun z => hΦl v z⟩
    · have h := hΦn v p hpm hpA hne'
      exact ⟨h.self_of_nhds, ((continuous_const.prodMk continuous_id).tendsto' p.2 p rfl).eventually
        h⟩
  have hevk : ∀ v k, ∀ t ∈ drawnDomain k, (drawnCurve c e k t).1 ∈ A →
      drawnCurve c e k t ≠ p₀ →
      (fun r => (Φ v (drawnCurve c e k r)).1) =ᶠ[𝓝 t] fun r => (drawnCurve c e k r).1 :=
    fun v k t ht htA hne' => by
    obtain ⟨hD, -⟩ := hT.isCrossingAtB_drawnCurve ht htA
    filter_upwards [(hp.contMDiffAt_drawnCurve hD).continuousAt.eventually
      (hΦn v _ (hmem k t ht) htA hne')] with r hr
    rw [hr]
  have hcross : ∀ v k, ∀ t ∈ drawnDomain k, (drawnCurve c e k t).1 ∈ A →
      IsCrossingAtB A (fun r => (Φ v (drawnCurve c e k r)).1) t := fun v k t ht htA => by
    by_cases he : drawnCurve c e k t = p₀
    · obtain ⟨rfl, hsh⟩ := hp.drawnCurve_shift hT.end_notMem ht ht₀ hA₀ he
      exact (hΦc v).comp_affine one_ne_zero (Eventually.of_forall fun r => by rw [hsh r])
    · refine (hT.isCrossingAtB_drawnCurve ht htA).2.comp_affine one_ne_zero ?_
      filter_upwards [hevk v k t ht htA he] with r hr
      rw [hr, one_mul, add_sub_cancel]
  have hΦd : ∀ v, MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) := fun v =>
    (Φ v).mdifferentiable (by simp)
  have hframe : ∀ v (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (D : Set ℝ) (t : ℝ),
      IsFramedCurve F D → D ∈ 𝓝 t → (F t).proj ∈ W.carrier → (F t).proj.1 ∈ A →
      (∃ a r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (F t).2
        (a • (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F D t) + (0, r))) →
      ∃ a r : ℝ, 0 < r ∧ @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
        (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (F t)).2
        (a • (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity
          (fun r => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (F r)) D t) +
          (0, r)) := by
    rintro v F D t hF hD hFm hFA ⟨a, r, hr, he⟩
    refine ⟨a, r, hr, ?_⟩
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) D t :=
      (uniqueDiffWithinAt_of_mem_nhds hD).uniqueMDiffWithinAt
    have hvel : curveVelocity
        (fun r => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (F r)) D t = _ :=
      curveVelocity_tangentMap (hΦd v _)
        ((hF.1 t (mem_of_mem_nhds hD)).mdifferentiableWithinAt (by simp)) hu
    set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (F t).proj
    have h2 := congrArg L he
    rw [map_add, map_smul] at h2
    have h3 : L (0, r) = (0, r) :=
      mfderiv_vertical_of_eventually (hΦd v _) (hfix v _ hFm hFA).2 r
    rw [h3] at h2
    exact h2.trans (congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => a • w + ((0, r) : _ × ℝ))
      hvel.symm)
  refine ⟨Φ, hΦs, hΦ0, hΦb, hkeep, fun v => ⟨fun x hx => ?_, fun i t htA => ?_,
    fun j t ht htA => ?_, fun p hpm q hqm hpA hqA => ?_⟩, ?_⟩
  · exact hT.end_notMem x ((hkeep v (Sum.inr x.1) (endTime x.2) (endTime_mem_Icc x.2)).1 hx)
  · have htA' : (c i t).proj.1 ∈ A := (hkeep v (Sum.inl i) t trivial).1 htA
    exact ⟨hcross v (Sum.inl i) t trivial htA',
      hframe v (c i) univ t (hp.1 i).1 univ_mem (hmem (Sum.inl i) t trivial) htA'
        (hT.circle i t htA').2⟩
  · have htA' : (e j t).proj.1 ∈ A := (hkeep v (Sum.inr j) t (Ioo_subset_Icc_self ht)).1 htA
    exact ⟨hcross v (Sum.inr j) t (Ioo_subset_Icc_self ht) htA',
      hframe v (e j) (Icc 0 1) t (hp.2.1 j).1 (Icc_mem_nhds ht.1 ht.2)
        (hmem (Sum.inr j) t (Ioo_subset_Icc_self ht)) htA' (hT.edge j t ht htA').2⟩
  · have hold : ∀ p, p ∈ Sigma.fst '' webFrames
        (fun i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (c i t))
        (fun j t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ v) (e j t)) →
        p.1 ∈ A → p ∈ Sigma.fst '' webFrames c e := by
      intro p hpm hpA
      rw [← hf]
      show p ∈ W.carrier
      rcases SLnCut.mem_fst_webFrames_iff.1 hpm with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
      · have h1 := hmem (Sum.inl i) t trivial
        show Φ v (c i t).proj ∈ W.carrier
        exact (hfix v _ h1 ((hkeep v (Sum.inl i) t trivial).1 hpA)).1.symm ▸ h1
      · have h1 := hmem (Sum.inr j) t ht
        show Φ v (e j t).proj ∈ W.carrier
        exact (hfix v _ h1 ((hkeep v (Sum.inr j) t ht).1 hpA)).1.symm ▸ h1
    exact hT.heights p (hold p hpm hpA) q (hold q hqm hqA) hpA hqA
  · rintro q ⟨hqA, k, t, ht, hqe, hnt⟩
    have hcurve : drawnCurve
        (fun i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ 1) (c i t))
        (fun j t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ 1) (e j t)) k =
        fun r => Φ 1 (drawnCurve c e k r) := by
      rcases k with i | j <;> rfl
    rw [hcurve] at hqe hnt
    subst hqe
    have htA : (drawnCurve c e k t).1 ∈ A := (hkeep 1 k t ht).1 hqA
    show Φ 1 (drawnCurve c e k t) ∈ _
    rw [(hfix 1 _ (hmem k t ht) htA).1]
    have hne' : drawnCurve c e k t ≠ p₀ := fun he => by
      obtain ⟨rfl, hsh⟩ := hp.drawnCurve_shift hT.end_notMem ht ht₀ hA₀ he
      refine hnt ?_
      rw [show (fun r => (Φ 1 (drawnCurve c e k r)).1) =
        fun r => (fun s => (Φ 1 (drawnCurve c e k s)).1) ((t₀ - t) + 1 * r) from
        funext fun r => congrArg (fun q => (Φ 1 q).1)
          ((hsh r).trans (congrArg (drawnCurve c e k) (by ring)))]
      refine IsTransverseAtB.comp_affine (γ := fun s => (Φ 1 (drawnCurve c e k s)).1)
        (t₀ := t₀ - t) (w := 1) ?_ one_ne_zero
      rw [one_mul, sub_add_cancel]
      exact hΦt
    exact ⟨⟨htA, k, t, ht, rfl, fun htr => hnt (htr.congr_of_eventuallyEq
      (hevk 1 k t ht htA hne'))⟩, hne'⟩

namespace IsWallCut

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S}

/-- A drawing with crossings of a web is isotopic to a transverse one with the same sums over
lifts. -/
theorem exists_isotopic_of_isCrossingDrawing [T2Space S₀] [T2Space S]
    (h : IsWallCut o₀ o pr A) (hn : 0 < n) {W : FramedWeb (𝓡∂ 2) S n}
    (hp : IsWebParam n c e) (hT : IsCrossingDrawing A c e) {s : Fin nE → Bool → Fin n}
    (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hs : W.states = webStates e s) {M : Type*} [AddCommMonoid M] :
    ∃ (c' : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (W' : FramedWeb (𝓡∂ 2) S n), W.Isotopic W' ∧ IsWebParam n c' e' ∧
      IsTransverseDrawing A c' e' ∧ W'.frames = webFrames c' e' ∧
      W'.vertices = webVertices e' ∧ W'.states = webStates e' s ∧
      ∀ f : FramedWeb (𝓡∂ 2) S₀ n → M, (∀ V V', V.Deformation V' → f V = f V') →
        ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V := by
  classical
  have hj := h.isCutMap
  suffices key : ∀ (F : Finset (S × ℝ))
      (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (W : FramedWeb (𝓡∂ 2) S n), IsWebParam n c e → IsCrossingDrawing A c e →
      W.frames = webFrames c e → W.vertices = webVertices e → W.states = webStates e s →
      nonTransversePoints A c e ⊆ ↑F →
      ∃ (c' : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (W' : FramedWeb (𝓡∂ 2) S n), W.Isotopic W' ∧ IsWebParam n c' e' ∧
        IsTransverseDrawing A c' e' ∧ W'.frames = webFrames c' e' ∧
        W'.vertices = webVertices e' ∧ W'.states = webStates e' s ∧
        ∀ f : FramedWeb (𝓡∂ 2) S₀ n → M, (∀ V V', V.Deformation V' → f V = f V') →
          ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V by
    refine key (hT.finite_points hp hj.isClosed_wall).toFinset c e W hp hT hf hv hs ?_
    rintro p ⟨hpA, k, t, ht, rfl, -⟩
    rw [Finite.coe_toFinset]
    refine ⟨SLnCut.mem_fst_webFrames_iff.2 ?_, hpA⟩
    rcases k with i | j
    exacts [Or.inl ⟨i, t, rfl⟩, Or.inr ⟨j, t, ht, rfl⟩]
  intro F
  induction F using Finset.induction with
  | empty =>
    intro c e W hp hT hf hv hs hsub
    exact ⟨c, e, W, .refl _, hp, hT.isTransverseDrawing
      (subset_empty_iff.1 (by simpa using hsub)), hf, hv, hs, fun f _ => rfl⟩
  | insert p₀ F _ ih =>
    intro c e W hp hT hf hv hs hsub
    by_cases hp₀ : p₀ ∈ nonTransversePoints A c e
    swap
    · exact ih c e W hp hT hf hv hs fun q hq => by
        rcases Finset.mem_insert.1 (hsub hq) with rfl | hq'
        exacts [absurd hq hp₀, hq']
    obtain ⟨Φ, hΦs, hΦ0, hΦb, hkeep, hTv, hbad⟩ := hT.exists_tilt o h.isWallCurve hp hf hp₀
    obtain ⟨W₁, hd₁, hf₁, hv₁, hs₁⟩ :=
      FramedWeb.exists_isotopic_tangentMap hp hf hv hs hΦs hΦ0 hΦb
    obtain ⟨c', e', W', hiso, hp', hT', hf', hv', hs', hsum⟩ := ih _ _ W₁
      (hp.tangentMap_diffeomorph (Φ 1) (hΦb 1)) (hTv 1) hf₁ hv₁ hs₁ fun q hq => by
        obtain ⟨h1, h2⟩ := hbad hq
        exact (Finset.mem_insert.1 (hsub h1)).resolve_left h2
    refine ⟨c', e', W', .trans _ _ _ (.rel _ _ hd₁) hiso, hp', hT', hf', hv', hs',
      fun f hfun => Eq.trans ?_ (hsum f hfun)⟩
    obtain ⟨rE, τE, s₀, rC, τC, hE, hC⟩ := hT.exists_crossingTimes hp hj.isClosed_wall
    have hid : (Φ 0 : S × ℝ → S × ℝ) = id := funext hΦ0
    refine hj.finsum_lifts_eq_of_crossingTimes hn
      (c := fun u i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ u) (c i t))
      (e := fun u j t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ u) (e j t))
      (fun i => ⟨?_, ?_⟩) (fun j => ⟨?_, ?_⟩) (fun u => hp.tangentMap_diffeomorph (Φ u) (hΦb u))
      hTv (τE := fun j k _ => τE j k) (fun _ _ => contDiff_const)
      (fun u j => ⟨(hE j).1, (hE j).2.1, fun t ht =>
        (hkeep u (Sum.inr j) t ht).trans ((hE j).2.2 t ht)⟩)
      s₀ (τC := fun i k _ => τC i k) (fun _ _ => contDiff_const)
      (fun u i => ⟨(hC i).1, (hC i).2.1, fun t ht =>
        (hkeep u (Sum.inl i) (s₀ i + t) trivial).trans ((hC i).2.2 t ht)⟩)
      (fun x => ?_) ?_ ?_ ?_ hf₁ hv₁ hs₁ f hfun
    · refine hΦs.comp (f := fun p : ℝ × ℝ => (p.1, (c i p.2).proj)) ?_
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiff_fst.prodMk ((contMDiffOn_univ.1 (hp.1 i).1.1).comp contMDiff_snd)
    · exact (continuous_tangentMap_family (Ψ := fun u x => Φ u x) hΦs).comp
        (continuous_fst.prodMk ((continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd))
    · refine hΦs.comp_contMDiffOn (f := fun p : ℝ × ℝ => (p.1, (e j p.2).proj)) ?_
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiffOn_fst.prodMk ((hp.2.1 j).1.1.comp contMDiffOn_snd fun q hq => hq.2)
    · exact (continuous_tangentMap_family (Ψ := fun u x => Φ u x) hΦs).comp_continuousOn
        (continuousOn_fst.prodMk ((hp.2.1 j).1.2.1.comp continuousOn_snd fun q hq => hq.2))
    · show (Φ 1 (endFrame e x).proj).1 ∈ _ ↔ (Φ 0 (endFrame e x).proj).1 ∈ _
      rw [hΦ0]
      refine ⟨fun hb => ?_, fun hb => by rwa [hΦb 1 _ hb]⟩
      rwa [show Φ 1 (endFrame e x).proj = (endFrame e x).proj from
        (Φ 1).injective (hΦb 1 _ hb)] at hb
    all_goals
      simp only [hid, tangentMap_id, id_eq]
      first | exact hf | exact hv | exact hs

/-- **Transverse position of a web with lifts.**  A web with lifts along a cut at a wall is
isotopic to a web with a drawing transverse to the wall, and every function constant on
deformations has the same sum over the lifts of both. -/
theorem exists_isotopic_isTransverseDrawing [T2Space S₀] [T2Space S] (h : IsWallCut o₀ o pr A)
    (hn : 0 < n) {W : FramedWeb (𝓡∂ 2) S n} (hne : (W.lifts pr).Nonempty)
    {M : Type*} [AddCommMonoid M] :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (s : Fin nE → Bool → Fin n) (W' : FramedWeb (𝓡∂ 2) S n),
      W.Isotopic W' ∧ IsWebParam n c e ∧ IsTransverseDrawing A c e ∧
      W'.frames = webFrames c e ∧ W'.vertices = webVertices e ∧ W'.states = webStates e s ∧
      ∀ f : FramedWeb (𝓡∂ 2) S₀ n → M, (∀ V V', V.Deformation V' → f V = f V') →
        ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  obtain ⟨c', e', W', h1⟩ := h.exists_isotopic_of_isCrossingDrawing hn hp
    (h.isCrossingDrawing_of_lifts_nonempty hp hf hv hne) hf hv hs (M := M)
  exact ⟨nC, nE, c', e', s, W', h1⟩

end IsWallCut

end Skein
