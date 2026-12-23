/-
Bounds on forms of pairs of seam points, heights and width, read in charts and on a tube.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerLift

/-!
# Bounds in charts and on the tube

The bounds near each pair of seam points are stated in charts of the seam.  They pass to the lift
of the form on a tube with a constant for each small set, and to the integral along a family of
segments of heights with the velocities of the segments.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.chartReading`: a form read in two charts.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_nhds_norm_liftedForm_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.norm_liftedForm_stageIntegral_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_uniform_power_bound`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- A smaller exponent costs a constant on bounded widths. -/
theorem rpow_le_const_mul_rpow {b a a' w : ℝ} (hw : w ∈ Ioo 0 b) (ha : a' ≤ a) :
    w ^ a ≤ (1 + b) ^ (a - a') * w ^ a' := by
  have hb : 0 < b := hw.1.trans hw.2
  rw [show w ^ a = w ^ (a - a') * w ^ a' by rw [← Real.rpow_add hw.1, sub_add_cancel]]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hw.1.le (by linarith [hw.2]) (sub_nonneg.2 ha)) (Real.rpow_nonneg hw.1.le _)

/-- **Bounds by powers near each point of a compact set are uniform.** -/
theorem exists_uniform_power_bound {Y α : Type*} [TopologicalSpace Y] {A : Set Y}
    (hA : IsCompact A) {P : α → Prop} {wd : α → ℝ} {b : ℝ} (hwd : ∀ a, P a → wd a ∈ Ioo 0 b)
    {f g : Y → α → ℝ} (hg : ∀ y a, P a → 0 ≤ g y a)
    (h : ∀ y₀ ∈ A, ∃ W ∈ 𝓝 y₀, ∃ C θ : ℝ, θ < 1 ∧
      ∀ y ∈ W ∩ A, ∀ a, P a → f y a ≤ C * (wd a ^ (1 - θ) + g y a)) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ y ∈ A, ∀ a, P a → f y a ≤ C * (wd a ^ (1 - θ) + g y a) := by
  have hpow : ∀ a, P a → ∀ x : ℝ, 0 ≤ wd a ^ x := fun a ha x =>
    Real.rpow_nonneg (hwd a ha).1.le x
  have hnorm : ∀ {C θ θ' : ℝ}, θ ≤ θ' → 0 ≤ C → ∀ y a, P a →
      C * (wd a ^ (1 - θ) + g y a) ≤
        C * max 1 ((1 + b) ^ ((1 - θ) - (1 - θ'))) * (wd a ^ (1 - θ') + g y a) := by
    intro C θ θ' hθ hC y a ha
    rw [mul_assoc, mul_add (max 1 _)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
    · exact (rpow_le_const_mul_rpow (hwd a ha) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpow a ha _))
    · exact le_mul_of_one_le_left (hg y a ha) (le_max_left _ _)
  refine hA.induction_on
    (p := fun s => ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ y ∈ s, ∀ a, P a → f y a ≤ C * (wd a ^ (1 - θ) + g y a)) ?_ ?_ ?_ ?_
  · exact ⟨0, 0, le_rfl, le_rfl, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  · rintro s t hst ⟨C, θ, h0, h1, h2, h3⟩
    exact ⟨C, θ, h0, h1, h2, fun y hy => h3 y (hst hy)⟩
  · rintro s t ⟨C, θ, h0, h1, h2, h3⟩ ⟨C', θ', h0', h1', h2', h3'⟩
    refine ⟨C * max 1 ((1 + b) ^ ((1 - θ) - (1 - max θ θ'))) +
        C' * max 1 ((1 + b) ^ ((1 - θ') - (1 - max θ θ'))), max θ θ', by positivity,
      h1.trans (le_max_left _ _), max_lt h2 h2', fun y hy a ha => ?_⟩
    have hs : 0 ≤ wd a ^ (1 - max θ θ') + g y a := add_nonneg (hpow a ha _) (hg y a ha)
    rw [add_mul]
    rcases hy with hy | hy
    · exact ((h3 y hy a ha).trans (hnorm (le_max_left _ _) h0 y a ha)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg h0' (by positivity)) hs))
    · exact ((h3' y hy a ha).trans (hnorm (le_max_right _ _) h0' y a ha)).trans
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg h0 (by positivity)) hs))
  · intro y₀ hy₀
    obtain ⟨W, hW, C, θ, hθ, hb⟩ := h y₀ hy₀
    refine ⟨W ∩ A, inter_mem (mem_nhdsWithin_of_mem_nhds hW) self_mem_nhdsWithin,
      |C| * max 1 ((1 + b) ^ ((1 - θ) - (1 - max θ 0))), max θ 0, by positivity,
      le_max_right _ _, max_lt hθ one_pos, fun y hy a ha => ?_⟩
    exact ((hb y hy a ha).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (add_nonneg (hpow a ha _) (hg y a ha)))).trans (hnorm (le_max_left _ _) (abs_nonneg C) y a ha)

variable {k q N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {r : EuclideanSpace ℝ (Fin N) → S}
  {U₀ : Set (EuclideanSpace ℝ (Fin N))}

/-- A form on pairs of seam points, heights and width read in the charts at two points. -/
def chartReading (s s' : S) (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ) →
      ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ))
    (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    (Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id) Φ

/-- The pull-back of a form between normed spaces is bounded by that of the differential. -/
theorem norm_pullback_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} (f : E → F) (η : F → F [⋀^Fin m]→L[ℝ] ℝ)
    (x : E) :
    ‖(show E [⋀^Fin m]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, F) f η x)‖ ≤
      ‖η (f x)‖ * ‖fderiv ℝ f x‖ ^ m := by
  have e : (show E [⋀^Fin m]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, F) f η x) =
      (η (f x)).compContinuousLinearMap (fderiv ℝ f x) :=
    ContinuousAlternatingMap.ext fun v => by
      refine (Manifold.pullback_apply _ _ _ _).trans ?_
      rw [mfderiv_eq_fderiv]
      rfl
  rw [e]
  refine ((η (f x)).norm_compContinuousLinearMap_le _).trans_eq ?_
  rw [Fintype.card_fin]

/-- **On a small set of the tube** the lifted form is bounded by its reading in charts. -/
theorem exists_nhds_norm_liftedForm_le (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀)
    {y₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ U₀ ×ˢ U₀) {s s' : S}
    (h₁ : r y₀.1 ∈ (extChartAt (𝓡 k) s).source) (h₂ : r y₀.2 ∈ (extChartAt (𝓡 k) s').source)
    {O O' : Set (EuclideanSpace ℝ (Fin k))} (hO : O ∈ 𝓝 (extChartAt (𝓡 k) s (r y₀.1)))
    (hO' : O' ∈ 𝓝 (extChartAt (𝓡 k) s' (r y₀.2)))
    (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    ∃ W ∈ 𝓝 y₀, ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ W,
      (y ∈ U₀ ×ˢ U₀ ∧ r y.1 ∈ (extChartAt (𝓡 k) s).source ∧
        r y.2 ∈ (extChartAt (𝓡 k) s').source ∧ extChartAt (𝓡 k) s (r y.1) ∈ O ∧
        extChartAt (𝓡 k) s' (r y.2) ∈ O') ∧
      ∀ h, ‖liftedForm r Φ (y, h)‖ ≤ K * ‖chartReading s s' Φ
        ((extChartAt (𝓡 k) s (r y.1), extChartAt (𝓡 k) s' (r y.2)), h)‖ := by
  set e := extChartAt (𝓡 k) s
  set e' := extChartAt (𝓡 k) s'
  set g : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) := fun y => (e (r y.1), e' (r y.2))
  have hr₁ : ∀ y ∈ U₀ ×ˢ U₀, ContinuousAt (fun y => r y.1) y := fun y hy =>
    (hr.contMDiffAt (hU₀.mem_nhds hy.1)).continuousAt.comp (f := Prod.fst) continuousAt_fst
  have hr₂ : ∀ y ∈ U₀ ×ˢ U₀, ContinuousAt (fun y => r y.2) y := fun y hy =>
    (hr.contMDiffAt (hU₀.mem_nhds hy.2)).continuousAt.comp (f := Prod.snd) continuousAt_snd
  have hW₁ : ∀ᶠ y in 𝓝 y₀, y ∈ U₀ ×ˢ U₀ ∧ r y.1 ∈ e.source ∧ r y.2 ∈ e'.source :=
    ((hU₀.prod hU₀).mem_nhds hy₀ |> eventually_mem_set.2).and
      (((hr₁ y₀ hy₀).eventually_mem ((isOpen_extChartAt_source s).mem_nhds h₁)).and
        ((hr₂ y₀ hy₀).eventually_mem ((isOpen_extChartAt_source s').mem_nhds h₂)))
  have her : ∀ y, y ∈ U₀ ×ˢ U₀ ∧ r y.1 ∈ e.source ∧ r y.2 ∈ e'.source → ContDiffAt ℝ ∞ g y := by
    rintro y ⟨hy, ha, hb⟩
    rw [extChartAt_source] at ha hb
    exact ((contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' ha).comp _
        (hr.contMDiffAt (hU₀.mem_nhds hy.1)))).comp y contDiffAt_fst).prodMk
      ((contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' hb).comp _
        (hr.contMDiffAt (hU₀.mem_nhds hy.2)))).comp y contDiffAt_snd)
  have hgc := (her y₀ ⟨hy₀, h₁, h₂⟩).continuousAt
  have hd := ((her y₀ ⟨hy₀, h₁, h₂⟩).continuousAt_fderiv (by simp)).norm.eventually
    (gt_mem_nhds (lt_add_one ‖fderiv ℝ g y₀‖))
  refine ⟨_, hW₁.and ((hgc.eventually_mem (prod_mem_nhds hO hO')).and hd),
    (‖fderiv ℝ g y₀‖ + 2) ^ (q + 1), by positivity, fun y hy => ⟨?_, fun h => ?_⟩⟩
  · exact ⟨hy.1.1, hy.1.2.1, hy.1.2.2, hy.2.1.1, hy.2.1.2⟩
  · set G := Prod.map g (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    have hgd : DifferentiableAt ℝ g y := (her y hy.1).differentiableAt (by simp)
    have hGd : HasFDerivAt G ((fderiv ℝ g y).prodMap (ContinuousLinearMap.id ℝ _)) (y, h) :=
      hgd.hasFDerivAt.prodMap (y, h) (hasFDerivAt_id h)
    have hsy : ∀ {t : S} {x : S}, x ∈ (extChartAt (𝓡 k) t).source →
        MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) (extChartAt (𝓡 k) t).symm
          (extChartAt (𝓡 k) t x) := fun {t x} hx =>
      ((contMDiffOn_extChartAt_symm (n := ∞) t).contMDiffAt ((isOpen_extChartAt_target t).mem_nhds
        ((extChartAt (𝓡 k) t).map_source hx))).mdifferentiableAt (by simp)
    have hpair : MDifferentiableAt
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ))
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        (Prod.map (Prod.map e.symm e'.symm) id) (G (y, h)) :=
      ((MDifferentiableAt.comp (f := fun z : (EuclideanSpace ℝ (Fin k) ×
            EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ) => z.1.1) (G (y, h)) (hsy hy.1.2.1)
          (differentiableAt_fst.fst).mdifferentiableAt).prodMk
        (MDifferentiableAt.comp (f := fun z : (EuclideanSpace ℝ (Fin k) ×
            EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ) => z.1.2) (G (y, h)) (hsy hy.1.2.2)
          (differentiableAt_fst.snd).mdifferentiableAt)).prodMk
        differentiableAt_snd.mdifferentiableAt
    have heq : (fun z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ) =>
        Prod.map (Prod.map e.symm e'.symm) id (G z)) =ᶠ[𝓝 (y, h)] tubeLift r := by
      filter_upwards [continuousAt_fst.eventually
        ((((hr₁ y hy.1.1).eventually_mem ((isOpen_extChartAt_source s).mem_nhds hy.1.2.1))).and
          ((hr₂ y hy.1.1).eventually_mem ((isOpen_extChartAt_source s').mem_nhds hy.1.2.2)))]
        with z hz
      exact Prod.ext (Prod.ext (e.left_inv hz.1) (e'.left_inv hz.2)) rfl
    have hkey : liftedForm r Φ (y, h) =
        (show ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
            [⋀^Fin (q + 1)]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, _) 𝓘(ℝ, _) G
          (chartReading s s' Φ) (y, h)) :=
      ((pullback_pullback_at (g := G)
        (h := Prod.map (Prod.map e.symm e'.symm) id) hpair
        hGd.differentiableAt.mdifferentiableAt Φ).trans
          (Manifold.pullback_eq_of_eventuallyEq Φ heq)).symm
    rw [hkey]
    refine (norm_pullback_le G _ (y, h)).trans ?_
    rw [mul_comm, hGd.fderiv]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact ((fderiv ℝ g y).le_opNorm v.1).trans (mul_le_mul
        (by linarith [show ‖fderiv ℝ g y‖ < ‖fderiv ℝ g y₀‖ + 1 from hy.2.2]) (norm_fst_le v)
        (norm_nonneg _) (by positivity))
    · exact (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg _)
        (by linarith [norm_nonneg (fderiv ℝ g y₀)]))

/-- **The integral along segments**, lifted, is bounded by the lifted form on them and their
velocities. -/
theorem norm_liftedForm_stageIntegral_le (hU₀ : IsOpen U₀) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀)
    {D : Set (ℝ × ℝ × ℝ)} (hD : IsOpen D)
    {Θ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
    (hΘ : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ D} Θ)
    {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hfD : ∀ h ∈ D, ∀ τ, f (h, τ) ∈ D)
    {y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)} (hy : y ∈ U₀ ×ˢ U₀)
    {h : ℝ × ℝ × ℝ} (hh : h ∈ D) {m G : ℝ} (hm : 0 ≤ m)
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖liftedForm r Θ (y, f (h, τ))‖ ≤ m)
    (hG : ∀ τ ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (h, τ)‖ ≤ G) :
    ‖liftedForm r (stageIntegral Θ f) (y, h)‖ ≤ m * (1 + G) ^ (q + 1 + 1) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, zero_le_one⟩)
  set σ := Manifold.pullback ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
    (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (liftHeights f) Θ with hσ
  have hopen : IsOpen {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ D} := hD.preimage continuous_snd
  have hσs : IsSmoothFormOn ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ))
      ({z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ D} ×ˢ (univ : Set ℝ)) σ :=
    hΘ.pullback (hopen.prod isOpen_univ)
      (fun z _ => contMDiffAt_liftHeights hf.contDiffAt) fun z hz => hfD _ hz.1 z.2
  have hlift : ∀ x, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
      (ℝ × ℝ × ℝ)) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (tubeLift r) (y, x) :=
    (contMDiffAt_tubeLift hU₀ hr hy).1
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set T : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ)) × ℝ →
      ((S × S) × (ℝ × ℝ × ℝ)) × ℝ := fun z => (tubeLift r z.1, z.2)
  set F : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ)) × ℝ →
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ) :=
    fun z => (z.1.1, f (z.1.2, z.2))
  set L := mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
    (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (tubeLift r) (y, h)
  set w : Fin (q + 1 + 1) → ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
      (ℝ × ℝ × ℝ)) × ℝ := Fin.cons (0, 1) fun i => (v i, 0) with hw
  have hFd : ∀ τ, HasFDerivAt F (((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
        (ℝ × ℝ × ℝ)) ℝ)).prod ((fderiv ℝ f (h, τ)).comp (((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).prod (ContinuousLinearMap.snd ℝ _ ℝ)))) ((y, h), τ) := by
    intro τ
    refine HasFDerivAt.prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_fst) ?_
    exact HasFDerivAt.comp (g := f)
      (f := fun z : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ)) × ℝ =>
        (z.1.2, z.2)) _ ((hf.differentiable (by simp)) (h, τ)).hasFDerivAt
      ((hasFDerivAt_snd.comp _ hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hint : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖σ (tubeLift r (y, h), τ) (Fin.cons (0, 1) fun i => ((L (v i), 0) :
        ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) × ℝ))‖ ≤
        m * (1 + G) ^ (q + 1 + 1) * ∏ i, ‖v i‖ := by
    intro τ hτ
    have hTd : MDifferentiableAt 𝓘(ℝ, ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
        (ℝ × ℝ × ℝ)) × ℝ) ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) T ((y, h), τ) :=
      (MDifferentiableAt.comp (g := tubeLift r) (f := Prod.fst) ((y, h), τ)
        ((hlift h).mdifferentiableAt (by simp))
        differentiableAt_fst.mdifferentiableAt).prodMk differentiableAt_snd.mdifferentiableAt
    have hLd : ∀ u, mfderiv 𝓘(ℝ, ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
        (ℝ × ℝ × ℝ)) × ℝ) ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) T ((y, h), τ) u =
          ((L u.1, u.2) :
            ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) × ℝ) := by
      intro u
      have d : HasMFDerivAt 𝓘(ℝ, ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
          (ℝ × ℝ × ℝ)) × ℝ) ((((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)).prod 𝓘(ℝ)) T ((y, h), τ)
          ((L.comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod (ContinuousLinearMap.snd ℝ _ ℝ)) :=
        (HasMFDerivAt.comp (g := tubeLift r) (f := Prod.fst) ((y, h), τ)
          ((hlift h).mdifferentiableAt (by simp)).hasMFDerivAt
          hasFDerivAt_fst.hasMFDerivAt).prodMk hasFDerivAt_snd.hasMFDerivAt
      rw [d.mfderiv]
      rfl
    have h1 : σ (tubeLift r (y, h), τ) (Fin.cons (0, 1) fun i => ((L (v i), 0) :
        ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) × ℝ)) =
        Manifold.pullback 𝓘(ℝ, ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
          (ℝ × ℝ × ℝ)) × ℝ) _ T σ ((y, h), τ) w := by
      refine ((Manifold.pullback_apply _ _ _ _).trans ?_).symm
      refine congrArg _ (funext (Fin.cases ?_ fun i => ?_))
      · exact (hLd (0, 1)).trans (Prod.ext (map_zero L) rfl)
      · exact hLd (v i, 0)
    have h2 : Manifold.pullback 𝓘(ℝ, ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
          (ℝ × ℝ × ℝ)) × ℝ) _ T σ ((y, h), τ) =
        Manifold.pullback 𝓘(ℝ, ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
          (ℝ × ℝ × ℝ)) × ℝ) 𝓘(ℝ, _) F (liftedForm r Θ) ((y, h), τ) :=
      (pullback_pullback_at (g := T) (h := liftHeights f)
        ((contMDiffAt_liftHeights hf.contDiffAt).mdifferentiableAt (by simp)) hTd Θ).trans
      (pullback_pullback_at (g := F) (h := tubeLift r)
        ((hlift (f (h, τ))).mdifferentiableAt (by simp))
        (hFd τ).differentiableAt.mdifferentiableAt Θ).symm
    rw [h1, h2]
    refine ((ContinuousAlternatingMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_pullback_le F _ _).trans ?_) (Finset.prod_nonneg fun i _ => norm_nonneg _))).trans_eq
      (congrArg _ ?_)
    · refine mul_le_mul (hb τ hτ) (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity) hm
      rw [(hFd τ).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u =>
          norm_prod_le_iff.2 ⟨?_, ?_⟩
      · exact ((norm_fst_le u.1).trans (norm_fst_le u)).trans
          (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hG0))
      · refine ((fderiv ℝ f (h, τ)).le_opNorm (u.1.2, u.2)).trans ?_
        refine mul_le_mul ((hG τ hτ).trans (le_add_of_nonneg_left zero_le_one)) ?_
          (norm_nonneg _) (by positivity)
        exact norm_prod_le_iff.2 ⟨(norm_snd_le u.1).trans (norm_fst_le u), norm_snd_le u⟩
    · rw [Fin.prod_univ_succ, hw, Fin.cons_zero]
      simp [Prod.norm_def]
  refine le_trans (le_of_eq ?_) ((intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 1) fun τ hτ => hint τ (by rw [uIoc_of_le zero_le_one] at hτ; exact ⟨hτ.1.le, hτ.2⟩)
    ).trans_eq (by rw [sub_zero, abs_one, mul_one]))
  refine congrArg norm ?_
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  exact timeIntegral_apply hσs (show tubeLift r (y, h) ∈ _ from hh)
    BoundarylessManifold.isInteriorPoint _

end QuantisationTheory.BVBFV.SeamRegularisation

end
