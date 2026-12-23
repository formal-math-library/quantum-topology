import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Bent

/-!
# Surfaces without the excluded systems are nice

Read in parametrisations that cover the inner points, a failure of any condition of niceness is a
solution of one of the excluded systems of equations.

## Main results

* `LinkCobordism.isNice_of_forall_not_occursIn`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped ContDiff

namespace Canon

open SurfaceJet SurfaceDegeneration

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- The tangent vectors at a critical point are horizontal. -/
lemma time_fderiv_eq_zero (θ : SurfaceChart T.carrier) {u : ℝ × ℝ} (hu : u ∈ θ.dom)
    (hc : T.IsCriticalPoint (θ.toFun u)) (v : ℝ × ℝ) : (fderiv ℝ θ.toFun u v).2 = 0 :=
  hc.2 _ (by rw [θ.tangentSpan_eq hu]; exact ⟨v, rfl⟩)

/-- The vertical direction at a point, by its slope. -/
lemma exists_vertical_slope (θ : SurfaceChart T.carrier) {u : ℝ × ℝ} (hu : u ∈ θ.dom)
    (hv : ¬ T.HasNoVerticalTangent (θ.toFun u)) :
    ∃ b μ, (fderiv ℝ θ.toFun u (curveShape b μ 0 0 0)).2 = 0 ∧
      shadowPoint (fderiv ℝ θ.toFun u (curveShape b μ 0 0 0)) = 0 := by
  simp only [HasNoVerticalTangent, not_forall] at hv
  obtain ⟨v, hv, ht, hs, hne⟩ := hv
  rw [θ.tangentSpan_eq hu] at hv
  obtain ⟨z, rfl⟩ := hv
  obtain ⟨b, μ, r, hr, rfl⟩ := SurfaceChart.exists_slope (v := z) fun hz => hne (by simp [hz])
  refine ⟨b, μ, ?_⟩
  have hb : curveShape b μ 0 0 0 = if b then (1, μ) else (μ, 1) := by cases b <;> rfl
  rw [hb]
  simp only [ContinuousLinearMap.coe_coe, map_smul, Prod.smul_snd, smul_eq_mul, mul_eq_zero]
    at ht
  refine ⟨ht.resolve_left hr, ?_⟩
  rw [← shadowCLM_apply] at hs ⊢
  simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_zero] at hs
  exact hs.resolve_left hr

/-- A null direction of the Hessian at a degenerate critical point, by its slope. -/
lemma exists_null_slope (θ : SurfaceChart T.carrier) {u : ℝ × ℝ} (hu : u ∈ θ.dom)
    (hc : T.IsCriticalPoint (θ.toFun u))
    (hn : ¬ T.IsNondegenerateCriticalPoint (θ.toFun u)) :
    ∃ b μ, fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) u (curveShape b μ 0 0 0) = 0 := by
  rw [isNondegenerateCriticalPoint_iff θ hu hc, injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨z, hz, hne⟩ := hn
  obtain ⟨b, μ, r, hr, rfl⟩ := SurfaceChart.exists_slope hne
  refine ⟨b, μ, ?_⟩
  have hb : curveShape b μ 0 0 0 = if b then (1, μ) else (μ, 1) := by cases b <;> rfl
  rw [hb]
  simp only [map_smul, smul_eq_zero] at hz
  exact hz.resolve_left hr

/-- The Hessian of the time is symmetric. -/
lemma hessian_symm (θ : SurfaceChart T.carrier) {u : ℝ × ℝ} (hu : u ∈ θ.dom) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) u v w =
      fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) u w v :=
  ((θ.contDiffAt_toFun hu).snd.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)) v w

/-- At an end in general position there is no critical point, no vertical tangent, and strands
cross. -/
lemma end_regular (h₀ : T.IsGenericOver 0 univ) (h₁ : T.IsGenericOver 1 univ) {p : SpaceTime}
    (hp : p ∈ T.carrier) (hint : p.2 ∉ Ioo (0 : ℝ) 1) :
    ¬ T.IsCriticalPoint p ∧ T.HasNoVerticalTangent p ∧ ∀ q ∈ T.carrier, q.2 = p.2 →
      shadowPoint p = shadowPoint q → p ≠ q → T.CrossesAt p q := by
  have ht : p.2 = 0 ∨ p.2 = 1 := by
    obtain ⟨a, b⟩ := T.mem_slab p hp
    simp only [mem_Ioo, not_and_or, not_lt] at hint
    exact hint.imp (fun h => le_antisymm h a) (fun h => le_antisymm b h)
  rcases ht with e | e
  · exact ⟨(h₀.1 p ⟨hp, e, trivial⟩).1, (h₀.1 p ⟨hp, e, trivial⟩).2, fun q hq hqp hs hne =>
      h₀.2.1 p ⟨hp, e, trivial⟩ q ⟨hq, hqp.trans e, trivial⟩ hs hne⟩
  · exact ⟨(h₁.1 p ⟨hp, e, trivial⟩).1, (h₁.1 p ⟨hp, e, trivial⟩).2, fun q hq hqp hs hne =>
      h₁.2.1 p ⟨hp, e, trivial⟩ q ⟨hq, hqp.trans e, trivial⟩ hs hne⟩

variable {ι : Type*} {θ : ι → SurfaceChart T.carrier}
  (hθ : ∀ {k : ℕ} (D : SurfaceDegeneration k), D.IsExcludedInPaths → ¬ D.OccursIn θ)
  (hcover : ∀ p ∈ T.carrier, p.2 ∈ Ioo (0 : ℝ) 1 → ∃ i, p ∈ (θ i).source)

include hcover in
/-- A parametrisation at an inner point. -/
lemma exists_chart_at (p : SpaceTime) (hp : p ∈ T.carrier) (hi : p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ i, p ∈ (θ i).source ∧ (θ i).inv p ∈ (θ i).dom ∧ (θ i).toFun ((θ i).inv p) = p := by
  obtain ⟨i, hs⟩ := hcover p hp hi
  exact ⟨i, hs, (θ i).right_inv p hs hp⟩

include hθ

/-- A system at one point has no solution. -/
lemma not_solved_one {D : SurfaceDegeneration 1} (hD : D.IsExcludedInPaths) (i : ι) (u : ℝ × ℝ)
    (hu : u ∈ (θ i).dom) (z : Fin D.numUnknowns → ℝ) :
    ¬ ∀ r, D.eqs z r (fun l => surfaceJet (bent (θ i) u (D.shape z l))) = 0 := fun hz =>
  hθ D hD ⟨fun _ => i, fun _ => u, z, fun _ => hu, fun a b _ => Subsingleton.elim a b, hz⟩

/-- A system at two points has no solution. -/
lemma not_solved_two {D : SurfaceDegeneration 2} (hD : D.IsExcludedInPaths) (i : ι) (u : ℝ × ℝ)
    (hu : u ∈ (θ i).dom) (j : ι) (w : ℝ × ℝ) (hw : w ∈ (θ j).dom)
    (hne : (θ i).toFun u ≠ (θ j).toFun w) (z : Fin D.numUnknowns → ℝ) :
    ¬ ∀ r, D.eqs z r
      (fun l => surfaceJet (bent (θ (![i, j] l)) (![u, w] l) (D.shape z l))) = 0 := fun hz =>
  hθ D hD ⟨![i, j], ![u, w], z, fun l => by fin_cases l <;> assumption, fun a b hab => by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hne | exact absurd hab.symm hne,
    hz⟩

include hcover

/-- Degenerate critical points are cubic. -/
lemma critical_cubic_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {f : ℝ × ℝ → SpaceTime} (hf : T.IsParamAt p f) {v : ℝ × ℝ}
    (hv : v ≠ 0) (hH : timeHessian f v = 0) :
    timeHessian f ≠ 0 ∧ iteratedDeriv 3 (fun s : ℝ => (f (s • v)).2) 0 ≠ 0 := by
  obtain ⟨i, hs, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  have hc := (isCriticalPoint_toFun_iff (θ i) hu).1 (he ▸ hp)
  obtain ⟨D, hD, hDf, hDH⟩ := timeHessian_eq (θ i) hu hc (he ▸ hf)
  have t12 : ∀ d, (surfaceJet (bent (θ i) u d) 1).2 = 0 ∧
      (surfaceJet (bent (θ i) u d) 2).2 = 0 := fun d => by
    obtain ⟨-, e1, e2⟩ := surfaceJet_bent hu d
    rw [e1, e2]
    exact ⟨time_fderiv_eq_zero (θ i) hu (he ▸ hp) _, time_fderiv_eq_zero (θ i) hu (he ▸ hp) _⟩
  refine ⟨fun h0 => ?_, fun h3 => ?_⟩
  · obtain ⟨e3, e4, e5⟩ := time_surfaceJet_bent hu straightShape hc
    have hz : ∀ a b, fderiv ℝ (fderiv ℝ fun y => ((θ i).toFun y).2) u a b = 0 := fun a b => by
      obtain ⟨a, rfl⟩ := hD.2 a
      obtain ⟨b, rfl⟩ := hD.2 b
      simp [← hDH, h0]
    refine not_solved_one hθ .flatHessian i u hu ![] fun r => ?_
    simp only [flatHessian] at r ⊢
    fin_cases r <;> simp [t12, e3, e4, e5, hz]
  · let c : ℝ → SpaceTime := fun s => f (s • v)
    have hl : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hcs : ContDiffAt ℝ ∞ c 0 := ContDiffAt.comp (g := f) (0 : ℝ)
      (by rw [zero_smul]; exact hf.contDiffAt) (contDiffAt_id.smul contDiffAt_const)
    have hc1 : deriv c 0 = fderiv ℝ f 0 v :=
      ((hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
        (zero_smul ℝ v).symm).deriv
    have hc0 : c 0 = p := by simp [c, hf.apply_zero]
    obtain ⟨b, μ, α, β, ρ, hρ, hρ0, hρ', hag⟩ := SurfaceChart.exists_bent_agree hcs
      (by rw [hc1]; exact fun h => hv (hf.injective (h.trans (map_zero _).symm)))
      (hc0 ▸ hs) ((Continuous.tendsto' (f := fun s : ℝ => s • v) (by fun_prop) 0 0
        (zero_smul ℝ v)).eventually hf.eventually_mem)
    rw [hc0] at hag
    have hsl := contDiffAt_bent hu (curveShape b μ α β)
    have hd0 : curveShape b μ α β 0 = deriv ρ 0 • D v := by
      refine (θ i).injective_fderiv hu ?_
      obtain ⟨-, e1, -⟩ := surfaceJet_bent hu (curveShape b μ α β)
      have h := hag 1 (by norm_num)
      rw [iteratedDeriv_one, iteratedDeriv_one, (iteratedDeriv_slice hsl).1, e1] at h
      rw [← h, map_smul]
      refine ((hcs.differentiableAt (by simp)).hasDerivAt.scomp_of_eq (0 : ℝ)
        (hρ.differentiableAt (by simp)).hasDerivAt hρ0.symm).deriv.trans ?_
      rw [hc1, hDf]; rfl
    have hnull : fderiv ℝ (fderiv ℝ fun y => ((θ i).toFun y).2) u (curveShape b μ 0 0 0) = 0 := by
      refine ContinuousLinearMap.ext fun z => ?_
      obtain ⟨z, rfl⟩ := hD.2 z
      rw [show curveShape b μ 0 0 0 = curveShape b μ α β 0 by cases b <;> rfl, hd0, map_smul]
      simp [← hDH, hH]
    -- the time along the curve is flat to order three
    have hflat : AgreeToOrder 4 (fun s => timeCLM (c s)) (fun _ => p.2) := by
      refine AgreeToOrder.const_iff.2 ⟨by simp [hc0], fun j h1 h3' => ?_⟩
      have hF : ContDiffAt ℝ ∞ (fun y => (f y).2) 0 := hf.contDiffAt.snd
      obtain ⟨a1, a2⟩ := deriv_two_line hF v
      interval_cases j
      · rw [iteratedDeriv_one]
        refine a1.trans ?_
        have h := (timeCLM.hasFDerivAt.comp (0 : ℝ × ℝ)
          (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
        refine (DFunLike.congr_fun h v).trans ?_
        simpa [hDf] using time_fderiv_eq_zero (θ i) hu (he ▸ hp) (D v)
      · refine a2.trans ?_
        simpa [timeHessian] using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) hH
      · exact h3
    have hT := ((agree_clm hu _ timeCLM hcs hρ hρ0 hag le_rfl).symm.trans
      (hflat.comp_right hρ hρ0 (timeCLM.contDiff.contDiffAt.comp 0 hcs) contDiffAt_const))
    set d₀ := curveShape b μ 0 0
    obtain ⟨e3, e4, e5⟩ := time_surfaceJet_bent hu d₀ hc
    have hnull' : fderiv ℝ (fderiv ℝ fun y => ((θ i).toFun y).2) u (d₀ 0) = 0 := hnull
    have e4' : (surfaceJet (bent (θ i) u d₀) 4).2 = 0 := by
      rw [e4, hessian_symm (θ i) hu, hnull']; rfl
    let G : ℝ × ℝ → ℝ := fun y => timeCLM (bent (θ i) u d₀ y)
    have hG : ContDiffAt ℝ ∞ G 0 :=
      timeCLM.contDiff.contDiffAt.comp 0 (contDiffAt_bent hu d₀)
    have hj := surfaceJet_clm timeCLM (contDiffAt_bent hu d₀)
    let k : ℝ → ℝ := fun s => (1 / 2 : ℝ) * s ^ 2 * α + (1 / 6 : ℝ) * s ^ 3 * β
    have hk : ContDiff ℝ ∞ k := by fun_prop
    have hk1 : deriv k 0 = 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).mul_const α |>.add
        ((((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (1 / 6 : ℝ)).mul_const β)).deriv.trans ?_
      simp
    have e3g := iteratedDeriv_three_graph hk.contDiffAt (by simp [k]) hk1 hG
      ((congrFun hj 2).trans (t12 d₀).2) ((congrFun hj 4).trans e4')
    have hgraph : (fun s => G (k s, s)) =
        fun s => timeCLM (bent (θ i) u (curveShape b μ α β) (0, s)) := by
      funext s
      simp only [G, bent, d₀, k]
      congr 2
      ext <;> cases b <;> simp [bendPlane, curveShape] <;> ring
    rw [hgraph, hT 3 (by norm_num)] at e3g
    have e6 : (surfaceJet (bent (θ i) u d₀) 6).2 = 0 := by
      refine (congrFun hj 6).symm.trans ?_
      exact e3g.symm.trans (by simp [iteratedDeriv_const])
    refine not_solved_one hθ (.flatCritical b) i u hu ![μ] fun r => ?_
    simp only [flatCritical] at r ⊢
    fin_cases r <;> simp [t12, e3, hnull', e6, e4', d₀] at *

/-- At a critical point the time is not flat along a vertical vector. -/
lemma vertical_curve_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {c : ℝ → SpaceTime} (hc' : T.IsLevelCurveAt p 1 c)
    (hcs : shadowPoint (deriv c 0) = 0) : (iteratedDeriv 2 c 0).2 ≠ 0 := by
  intro h2
  obtain ⟨i', hs', hu', he'⟩ := exists_chart_at hcover p hp.1 hi
  obtain ⟨b', μ', α, β, ρ, hρ, hρ0, hρ', hag⟩ := SurfaceChart.exists_bent_agree hc'.contDiffAt
    hc'.deriv_ne (hc'.apply_zero.symm ▸ hs') hc'.eventually_mem
  rw [hc'.apply_zero] at hag
  have hcd := hc'.contDiffAt
  have hsl := contDiffAt_bent hu' (curveShape b' μ' α β)
  have hflat : AgreeToOrder 3 (fun s => timeCLM (c s)) (fun _ => p.2) := by
    refine AgreeToOrder.const_iff.2 ⟨by simp [hc'.apply_zero], fun j h1 h2' => ?_⟩
    rw [iteratedDeriv_clm timeCLM hcd]
    interval_cases j
    · exact hc'.time_eq 1 le_rfl le_rfl
    · exact h2
  have hT := ((agree_clm hu' _ timeCLM hcd hρ hρ0 hag (by norm_num)).symm.trans
    (hflat.comp_right hρ hρ0 (timeCLM.contDiff.contDiffAt.comp 0 hcd) contDiffAt_const)) 2
    (by norm_num)
  rw [iteratedDeriv_clm timeCLM (contDiffAt_slice hsl), (iteratedDeriv_slice hsl).2.1] at hT
  simp [iteratedDeriv_const] at hT
  have hflat' : AgreeToOrder 2 (fun s => shadowCLM (c s)) (fun _ => shadowPoint p) := by
    refine AgreeToOrder.const_iff.2 ⟨by simp [hc'.apply_zero], fun j h1 h2' => ?_⟩
    rw [iteratedDeriv_clm shadowCLM hcd]
    interval_cases j
    rw [iteratedDeriv_one]
    exact hcs
  have hW := ((agree_clm hu' _ shadowCLM hcd hρ hρ0 hag (by norm_num)).symm.trans
    (hflat'.comp_right hρ hρ0 (shadowCLM.contDiff.contDiffAt.comp 0 hcd) contDiffAt_const)) 1
    (by norm_num)
  rw [iteratedDeriv_clm shadowCLM (contDiffAt_slice hsl), iteratedDeriv_one,
    (iteratedDeriv_slice hsl).1] at hW
  simp [iteratedDeriv_one] at hW
  obtain ⟨hx', hy'⟩ := (shadowPoint_eq_zero_iff _).1 hW
  set g := curveShape b' μ' α β
  set g₀ := curveShape b' μ' 0 0
  have hg : g₀ 0 = g 0 ∧ g₀ 1 = g 1 := by cases b' <;> exact ⟨rfl, rfl⟩
  have hcr' : T.IsCriticalPoint ((θ i').toFun ((θ i').inv p)) := he'.symm ▸ hp
  have hcz := (isCriticalPoint_toFun_iff (θ i') hu').1 hcr'
  obtain ⟨f3, -, -⟩ := time_surfaceJet_bent hu' g₀ hcz
  obtain ⟨g3, -, -⟩ := time_surfaceJet_bent hu' g hcz
  obtain ⟨-, f1, f2⟩ := surfaceJet_bent hu' g₀
  obtain ⟨-, g1, -⟩ := surfaceJet_bent hu' g
  rw [g1, ← hg.1] at hx' hy'
  rw [g3, ← hg.1] at hT
  refine not_solved_one hθ (.flatVerticalCritical b') i' _ hu' ![μ'] fun r => ?_
  simp only [flatVerticalCritical] at r ⊢
  fin_cases r <;>
    simp [f1, f2, f3, time_fderiv_eq_zero (θ i') hu' hcr', hx', hy', hT, g₀] at *

/-- A critical point with a vertical tangent is non-degenerate, not blind, and alone. -/
lemma vertical_critical_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) (hvert : ¬ T.HasNoVerticalTangent p) :
    T.IsNondegenerateCriticalPoint p ∧ (∃ w ∈ tangentSpan T.carrier p, shadowPoint w ≠ 0) ∧
      T.IsAloneInFibre p := by
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  have hcr : T.IsCriticalPoint ((θ i).toFun u) := he.symm ▸ hp
  have hc := (isCriticalPoint_toFun_iff (θ i) hu).1 hcr
  obtain ⟨b, μ, -, hs0⟩ := exists_vertical_slope (θ i) hu (he.symm ▸ hvert)
  set d := curveShape b μ 0 0
  obtain ⟨e0, e1, e2⟩ := surfaceJet_bent hu d
  obtain ⟨e3, e4, e5⟩ := time_surfaceJet_bent hu d hc
  have t1 := time_fderiv_eq_zero (θ i) hu hcr
  obtain ⟨hx, hy⟩ := (shadowPoint_eq_zero_iff _).1 hs0
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    rw [← he] at hn
    rw [isNondegenerateCriticalPoint_iff (θ i) hu hcr, injective_iff_map_eq_zero] at hn
    push Not at hn
    obtain ⟨z, hz, hne⟩ := hn
    set H := fderiv ℝ (fderiv ℝ fun y => ((θ i).toFun y).2) u
    have h3 : H (d 0) (d 0) ≠ 0 := fun h0 => by
      refine not_solved_one hθ (.flatVerticalCritical b) i u hu ![μ] fun r => ?_
      simp only [flatVerticalCritical] at r ⊢
      fin_cases r <;> simp [e1, e2, e3, t1, hx, hy, h0, d] at *
    obtain ⟨a, a', hz'⟩ : ∃ a a' : ℝ, z = a • d 1 + a' • d 0 := by
      cases b
      · exact ⟨z.1 - μ * z.2, z.2, by ext <;> simp [d, curveShape, mul_comm]⟩
      · exact ⟨z.2 - μ * z.1, z.1, by ext <;> simp [d, curveShape, mul_comm]⟩
    have h0 : a * H (d 1) (d 0) + a' * H (d 0) (d 0) = 0 := by
      simpa [hz'] using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M (d 0)) hz
    have h1 : a * H (d 1) (d 1) + a' * H (d 0) (d 1) = 0 := by
      simpa [hz'] using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M (d 1)) hz
    rw [hessian_symm (θ i) hu (d 0) (d 1)] at h1
    have ha : a ≠ 0 := fun ha => hne (by
      have : a' = 0 := by simpa [ha, h3] using h0
      simp [hz', ha, this])
    refine not_solved_one hθ (.degenerateVerticalCritical b) i u hu ![μ, a' / a] fun r => ?_
    simp only [degenerateVerticalCritical] at r ⊢
    have h0' : H (d 1) (d 0) + a' / a * H (d 0) (d 0) = 0 := by field_simp; linarith
    have h1' : H (d 1) (d 1) + a' / a * H (d 1) (d 0) = 0 := by field_simp; linarith
    fin_cases r <;> simp [e1, e2, e3, e4, e5, t1, hx, hy, h0', h1', d, H] at *
  · by_contra hw
    push Not at hw
    have hall : ∀ v, (fderiv ℝ (θ i).toFun u v).1 0 = 0 ∧ (fderiv ℝ (θ i).toFun u v).1 1 = 0 :=
      fun v => (shadowPoint_eq_zero_iff _).1
        (hw _ (by rw [← he, (θ i).tangentSpan_eq hu]; exact ⟨v, rfl⟩))
    obtain ⟨-, g1, g2⟩ := surfaceJet_bent hu straightShape
    refine not_solved_one hθ .blindCritical i u hu ![] fun r => ?_
    simp only [blindCritical] at r ⊢
    fin_cases r <;> simp [g1, g2, t1, hall]
  · intro q hq hqt hqs
    by_contra hne
    obtain ⟨j, -, hw, he'⟩ := exists_chart_at hcover q hq (hqt ▸ hi)
    obtain ⟨g0, -, -⟩ := surfaceJet_bent hw straightShape
    refine not_solved_two hθ (.overVerticalCritical b) i u hu j _ hw
      (by rw [he, he']; exact Ne.symm hne)
      ![μ] fun r => ?_
    simp only [overVerticalCritical] at r ⊢
    simp only [shadowPoint, Prod.ext_iff] at hqs
    fin_cases r <;> simp [e0, e1, e2, g0, t1, hx, hy, he, he', hqt, hqs.1, hqs.2, d] at *

/-- A critical point with a vertical tangent is a cross-cap of the map to place and time. -/
lemma cross_cap_of_forall_not_occursIn {p : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) {f : ℝ × ℝ → SpaceTime} (hf : T.IsParamAt p f) {v w : ℝ × ℝ}
    (hv : v ≠ 0) (hv0 : shadowPoint (fderiv ℝ f 0 v) = 0)
    (hw : shadowPoint (fderiv ℝ f 0 w) ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (placeTime f) 0 w,
      fderiv ℝ (fderiv ℝ (placeTime f)) 0 v v, fderiv ℝ (fderiv ℝ (placeTime f)) 0 v w] := by
  by_contra hli
  -- a functional of place and time that vanishes on the three vectors
  obtain ⟨ℓ₀, hℓ₀, hker⟩ := Submodule.exists_le_ker_of_lt_top
    (Submodule.span ℝ (range ![fderiv ℝ (placeTime f) 0 w,
      fderiv ℝ (fderiv ℝ (placeTime f)) 0 v v, fderiv ℝ (fderiv ℝ (placeTime f)) 0 v w]))
    (lt_top_iff_ne_top.2 fun htop => hli (linearIndependent_iff_card_eq_finrank_span.2 (by
      rw [Set.finrank, htop, finrank_top]; simp)))
  have hz : ∀ k, ℓ₀ (![fderiv ℝ (placeTime f) 0 w, fderiv ℝ (fderiv ℝ (placeTime f)) 0 v v,
      fderiv ℝ (fderiv ℝ (placeTime f)) 0 v w] k) = 0 :=
    fun k => hker (Submodule.subset_span ⟨k, rfl⟩)
  set ℓ := LinearMap.toContinuousLinearMap ℓ₀
  let Q : SpaceTime →L[ℝ] (ℝ × ℝ) × ℝ := shadowCLM.prod timeCLM
  let L : SpaceTime →L[ℝ] ℝ := ℓ.comp Q
  have hQ : placeTime f = fun y => Q (f y) := rfl
  have hdf := hf.contDiffAt.differentiableAt (by simp)
  have hwL : L (fderiv ℝ f 0 w) = 0 := by
    show ℓ (Q (fderiv ℝ f 0 w)) = 0
    have h := hz 0
    simp only [Matrix.cons_val_zero, hQ,
      show (fun y => Q (f y)) = Q ∘ f from rfl, fderiv_comp (0 : ℝ × ℝ) Q.differentiableAt hdf,
      ContinuousLinearMap.fderiv] at h
    exact h
  have hQ2 : ∀ a b, fderiv ℝ (fderiv ℝ fun y => L (f y)) 0 a b =
      ℓ (fderiv ℝ (fderiv ℝ (placeTime f)) 0 a b) := fun a b => by
    rw [hQ]
    exact fderiv_fderiv_clm ℓ (g := fun y => Q (f y))
      (Q.contDiff.contDiffAt.comp 0 hf.contDiffAt) a b
  -- read it in a chart along the vertical vector
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  have hcr : T.IsCriticalPoint ((θ i).toFun u) := he.symm ▸ hp
  obtain ⟨D, hD, hDf, hH⟩ := exists_chartChange (θ i) hu (he.symm ▸ hf)
  have t1 := time_fderiv_eq_zero (θ i) hu hcr
  obtain ⟨b, μ, r, hr, hDv⟩ := SurfaceChart.exists_slope (v := D v) fun h0 =>
    hv (hD.1 (by simp [h0]))
  set d := curveShape b μ 0 0
  have hb : d 0 = if b then (1, μ) else (μ, 1) := by cases b <;> rfl
  rw [← hb] at hDv
  have hs0 : shadowPoint (fderiv ℝ (θ i).toFun u (d 0)) = 0 := by
    rw [hDf, ContinuousLinearMap.comp_apply, hDv, map_smul, ← shadowCLM_apply, map_smul,
      smul_eq_zero] at hv0
    exact hv0.resolve_left hr
  obtain ⟨hx, hy⟩ := (shadowPoint_eq_zero_iff _).1 hs0
  have split : ∀ z : ℝ × ℝ, ∃ a a' : ℝ, z = a • d 1 + a' • d 0 := fun z => by
    cases b
    · exact ⟨z.1 - μ * z.2, z.2, by ext <;> simp [d, curveShape, mul_comm]⟩
    · exact ⟨z.2 - μ * z.1, z.1, by ext <;> simp [d, curveShape, mul_comm]⟩
  obtain ⟨a, a', hDw⟩ := split (D w)
  have ha : a ≠ 0 := fun ha => hw (by
    rw [hDf, ContinuousLinearMap.comp_apply, hDw, ha, zero_smul, zero_add, map_smul,
      ← shadowCLM_apply, map_smul, shadowCLM_apply, hs0, smul_zero])
  have hL0 : L (fderiv ℝ (θ i).toFun u (d 0)) = 0 := by
    show ℓ (shadowCLM _, timeCLM _) = 0
    rw [shadowCLM_apply, hs0, timeCLM_apply, t1]
    exact map_zero ℓ
  have hL1 : L (fderiv ℝ (θ i).toFun u (d 1)) = 0 := by
    have hwL : L (fderiv ℝ (θ i).toFun u (D w)) = 0 := by
      rw [hDf] at hwL; exact hwL
    rw [hDw, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hL0, smul_zero, add_zero,
      smul_eq_zero] at hwL
    exact hwL.resolve_left ha
  have hLc : fderiv ℝ (fun y => L ((θ i).toFun y)) u = 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨c, c', rfl⟩ := split z
    have hd : HasFDerivAt (fun y => L ((θ i).toFun y)) (L.comp (fderiv ℝ (θ i).toFun u)) u :=
      L.hasFDerivAt.comp u (((θ i).contDiffAt_toFun hu).differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv]
    simp [hL0, hL1]
  obtain ⟨-, e1, e2⟩ := surfaceJet_bent hu d
  obtain ⟨l3, l4, -⟩ := clm_surfaceJet_bent hu d L hLc
  have hvv := (hQ2 v v).trans (hz 1)
  have hvw := (hQ2 v w).trans (hz 2)
  rw [hH L hLc, hDv] at hvv hvw
  rw [hDw] at hvw
  set H := fderiv ℝ (fderiv ℝ fun y => L ((θ i).toFun y)) u
  have h00 : H (d 0) (d 0) = 0 := by simpa [hr] using hvv
  have h01 : H (d 0) (d 1) = 0 := by simpa [hr, h00, ha] using hvw
  have hsymm : H (d 1) (d 0) = H (d 0) (d 1) :=
    ((L.contDiff.contDiffAt.comp u ((θ i).contDiffAt_toFun hu)).isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.2 le_top)) _ _
  rw [h00] at l3
  rw [hsymm, h01] at l4
  -- the functional in coordinates
  have hexp : ∀ z : SpaceTime,
      L z = z.1 0 * ℓ ((1, 0), 0) + z.1 1 * ℓ ((0, 1), 0) + z.2 * ℓ ((0, 0), 1) := fun z => by
    show ℓ (shadowPoint z, z.2) = _
    rw [← smul_eq_mul, ← smul_eq_mul (z.1 1), ← smul_eq_mul z.2, ← map_smul, ← map_smul,
      ← map_smul, ← map_add, ← map_add]
    congr 1
    simp [shadowPoint]
  set A := ℓ ((1, 0), 0)
  set B := ℓ ((0, 1), 0)
  set C := ℓ ((0, 0), 1)
  have l2 : L (surfaceJet (bent (θ i) u d) 2) = 0 := by rw [e2, hL1]
  have hne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hAB
    push Not at hAB
    have hC : C ≠ 0 := fun hC => hℓ₀ (LinearMap.ext fun z => by
      have h := hexp (!₂[z.1.1, z.1.2, 0], z.2)
      simp [hAB, hC] at h
      simpa [L, Q, ℓ, shadowPoint, timeCLM] using h)
    rw [hexp, hAB.1, hAB.2] at l3
    refine not_solved_one hθ (.flatVerticalCritical b) i u hu ![μ] fun r => ?_
    simp only [flatVerticalCritical] at r ⊢
    fin_cases r <;> simp [e1, e2, t1, hx, hy, hC, d] at *
    exact l3
  -- the three entries in the normalised form
  have hjet : ∀ (c : Bool) (η ρ K : ℝ), K ≠ 0 →
      (∀ z : SpaceTime,
        L z = K * ((if c then z.1 0 + η * z.1 1 else η * z.1 0 + z.1 1) + ρ * z.2)) →
      False := fun c η ρ K hK hform => by
    have key : ∀ j, L (surfaceJet (bent (θ i) u d) j) = 0 →
        obliqueEntry c η ρ j (fun _ => surfaceJet (bent (θ i) u d)) = 0 := fun j hj => by
      rw [hform] at hj
      have h := (mul_eq_zero.1 hj).resolve_left hK
      cases c <;> simpa [obliqueEntry] using h
    refine not_solved_one hθ (.flatCrossCap b c) i u hu ![μ, η, ρ] fun r => ?_
    have k2 := key 2 l2
    have k3 := key 3 l3
    have k4 := key 4 l4
    simp only [flatCrossCap] at r ⊢
    fin_cases r <;> first | exact k2 | exact k3 | exact k4 | simp [e1, e2, t1, hx, hy, d] at *
  by_cases hA : A = 0
  · have hB : B ≠ 0 := hne.resolve_left (not_not.2 hA)
    refine hjet false (A / B) (C / B) B hB fun z => ?_
    rw [hexp, hA]
    simp
    field_simp
  · refine hjet true (B / A) (C / A) A hA fun z => ?_
    rw [hexp]
    simp
    field_simp

/-- A degenerate critical point is alone over its place. -/
lemma degenerate_critical_of_forall_not_occursIn {p q : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) (hn : ¬ T.IsNondegenerateCriticalPoint p) (hq : q ∈ T.carrier)
    (hqt : q.2 = p.2) (hqs : shadowPoint q = shadowPoint p) : q = p := by
  by_contra hne
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  have hcr : T.IsCriticalPoint ((θ i).toFun u) := he.symm ▸ hp
  have hc := (isCriticalPoint_toFun_iff (θ i) hu).1 hcr
  obtain ⟨b, μ, hnull⟩ := exists_null_slope (θ i) hu hcr (he.symm ▸ hn)
  set d := curveShape b μ 0 0
  obtain ⟨e0, e1, e2⟩ := surfaceJet_bent hu d
  obtain ⟨e3, e4, -⟩ := time_surfaceJet_bent hu d hc
  have e4' : (surfaceJet (bent (θ i) u d) 4).2 = 0 := by rw [e4, hessian_symm (θ i) hu, hnull]; rfl
  have t1 := time_fderiv_eq_zero (θ i) hu hcr
  obtain ⟨j, -, hw, he'⟩ := exists_chart_at hcover q hq (hqt ▸ hi)
  obtain ⟨g0, -, -⟩ := surfaceJet_bent hw straightShape
  refine not_solved_two hθ (.overDegenerateCritical b) i u hu j _ hw
    (by rw [he, he']; exact Ne.symm hne)
    ![μ] fun r => ?_
  simp only [overDegenerateCritical] at r ⊢
  simp only [shadowPoint, Prod.ext_iff] at hqs
  fin_cases r <;> simp [e0, e1, e2, e3, e4', hnull, g0, t1, he, he', hqt, hqs.1, hqs.2, d] at *

/-- Over a critical point the other sheets are regular and nowhere vertical. -/
lemma over_critical_of_forall_not_occursIn {p q : SpaceTime} (hp : T.IsCriticalPoint p)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) (hq : q ∈ T.carrier) (hne : q ≠ p) (hqt : q.2 = p.2)
    (hqs : shadowPoint q = shadowPoint p) :
    ¬ T.IsCriticalPoint q ∧ T.HasNoVerticalTangent q := by
  obtain ⟨i, -, hu, he⟩ := exists_chart_at hcover p hp.1 hi
  set u := (θ i).inv p
  have hcr : T.IsCriticalPoint ((θ i).toFun u) := he.symm ▸ hp
  obtain ⟨e0, e1, e2⟩ := surfaceJet_bent hu straightShape
  have t1 := time_fderiv_eq_zero (θ i) hu hcr
  obtain ⟨j, -, hw, he'⟩ := exists_chart_at hcover q hq (hqt ▸ hi)
  simp only [shadowPoint, Prod.ext_iff] at hqs
  refine ⟨fun hq' => ?_, by_contra fun hq' => ?_⟩
  · obtain ⟨g0, g1, g2⟩ := surfaceJet_bent hw straightShape
    have t1' := time_fderiv_eq_zero (θ j) hw (he'.symm ▸ hq')
    refine not_solved_two hθ .criticalOverCritical i u hu j _ hw
      (by rw [he, he']; exact hne.symm) ![]
      fun r => ?_
    simp only [criticalOverCritical] at r ⊢
    fin_cases r <;> simp [e0, e1, e2, g0, g1, g2, t1, t1', he, he', hqt, hqs.1, hqs.2]
  · obtain ⟨b, μ, ht, hs0⟩ := exists_vertical_slope (θ j) hw (he'.symm ▸ hq')
    obtain ⟨hx, hy⟩ := (shadowPoint_eq_zero_iff _).1 hs0
    obtain ⟨g0, g1, -⟩ := surfaceJet_bent hw (curveShape b μ 0 0)
    refine not_solved_two hθ (.verticalOverCritical b) i u hu j _ hw
      (by rw [he, he']; exact hne.symm)
      ![μ] fun r => ?_
    simp only [verticalOverCritical] at r ⊢
    fin_cases r <;> simp [e0, e1, e2, g0, g1, t1, ht, hx, hy, he, he', hqt, hqs.1, hqs.2] at *

/-- A projected slice that stops at an inner point turns back. -/
lemma cusp_of_forall_not_occursIn {p : SpaceTime} {c : ℝ → SpaceTime}
    (hc : T.IsLevelCurveAt p 2 c) (hi : p.2 ∈ Ioo (0 : ℝ) 1)
    (hc1 : shadowPoint (deriv c 0) = 0) : shadowPoint (iteratedDeriv 2 c 0) ≠ 0 := by
  intro hc2
  have hp : p ∈ T.carrier := hc.apply_zero ▸ hc.eventually_mem.self_of_nhds
  obtain ⟨i, hs, hu, he⟩ := exists_chart_at hcover p hp hi
  obtain ⟨b, μ, α, β, ρ, hρ, hρ0, hρ', hag⟩ := SurfaceChart.exists_bent_agree hc.contDiffAt
    hc.deriv_ne (hc.apply_zero.symm ▸ hs) hc.eventually_mem
  rw [hc.apply_zero] at hag
  have hcd := hc.contDiffAt
  set g := curveShape b μ α β
  set g₀ := curveShape b μ α 0
  have hsl := contDiffAt_bent hu g
  have hft : AgreeToOrder 3 (fun s => timeCLM (c s)) (fun _ => p.2) :=
    AgreeToOrder.const_iff.2 ⟨by simp [hc.apply_zero], fun j h1 h2 => by
      rw [iteratedDeriv_clm timeCLM hcd]; exact hc.time_eq j h1 h2⟩
  have hfw : AgreeToOrder 3 (fun s => shadowCLM (c s)) (fun _ => shadowPoint p) :=
    AgreeToOrder.const_iff.2 ⟨by simp [hc.apply_zero], fun j h1 h2 => by
      rw [iteratedDeriv_clm shadowCLM hcd]
      interval_cases j
      · simpa [iteratedDeriv_one] using hc1
      · simpa using hc2⟩
  -- the second derivative of the middle line does not see the cubic bending
  have hsame : AgreeToOrder 3 (fun s => bent (θ i) ((θ i).inv p) g (0, s))
      (fun s => bent (θ i) ((θ i).inv p) g₀ (0, s)) := by
    have hθ' : ContDiffAt ℝ ∞ (θ i).toFun (bendPlane ((θ i).inv p) g (0, 0)) := by
      rw [Prod.mk_zero_zero, bendPlane_zero]; exact (θ i).contDiffAt_toFun hu
    have hb : ∀ d, ContDiffAt ℝ ∞ (fun s : ℝ => bendPlane ((θ i).inv p) d (0, s)) 0 := fun d =>
      (contDiff_bendPlane_line _ d).contDiffAt
    refine AgreeToOrder.comp_left (c := fun s => bendPlane ((θ i).inv p) g (0, s))
      (d := fun s => bendPlane ((θ i).inv p) g₀ (0, s)) (f := (θ i).toFun) hθ' ?_ (hb g) (hb g₀)
    set u := (θ i).inv p
    obtain ⟨k0, k1, k2⟩ : g 0 = g₀ 0 ∧ g 2 = g₀ 2 ∧ g₀ 3 = 0 := by
      cases b <;> exact ⟨rfl, rfl, rfl⟩
    have cube : AgreeToOrder 3 (fun s : ℝ => ((1 / 6 : ℝ) * s ^ 3) • g 3) fun _ => (0 : ℝ × ℝ) := by
      intro j hj
      rw [show (fun s : ℝ => ((1 / 6 : ℝ) * s ^ 3) • g 3) = fun s =>
        ((1 / 6 : ℝ) • (ContinuousLinearMap.id ℝ ℝ).smulRight (g 3)) (s ^ 3) from
          funext fun s => by simp [smul_smul],
        iteratedDeriv_clm (c := fun s : ℝ => s ^ 3) _ (contDiff_id.pow 3).contDiffAt]
      interval_cases j <;> simp
    have e₁ : (fun s => bendPlane u g (0, s)) = fun s =>
        (bendPlane u g₀ (0, s)) + ((1 / 6 : ℝ) * s ^ 3) • g 3 := funext fun s => by
      simp [bendPlane_slice, k0, k1, k2]
    rw [e₁]
    intro j hj
    have hc3 : ContDiff ℝ ∞ fun s : ℝ => ((1 / 6 : ℝ) * s ^ 3) • g 3 := by fun_prop
    rw [iteratedDeriv_fun_add ((hb g₀).of_le (mod_cast le_top))
      (hc3.contDiffAt.of_le (mod_cast le_top)), cube j hj]
    simp
  have hsl₀ := contDiffAt_bent hu g₀
  have hT := (((agree_clm hu _ timeCLM hcd hρ hρ0 hag (by norm_num)).trans (hsame.comp_left
    timeCLM.contDiff.contDiffAt (contDiffAt_slice hsl) (contDiffAt_slice hsl₀))).symm.trans
      (hft.comp_right hρ hρ0 (timeCLM.contDiff.contDiffAt.comp 0 hcd) contDiffAt_const))
  have hW := (((agree_clm hu _ shadowCLM hcd hρ hρ0 hag (by norm_num)).trans (hsame.comp_left
    shadowCLM.contDiff.contDiffAt (contDiffAt_slice hsl) (contDiffAt_slice hsl₀))).symm.trans
      (hfw.comp_right hρ hρ0 (shadowCLM.contDiff.contDiffAt.comp 0 hcd) contDiffAt_const))
  obtain ⟨s1, s2, -⟩ := iteratedDeriv_slice hsl₀
  have a1 := hT 1 (by norm_num)
  have a2 := hT 2 (by norm_num)
  have b1 := hW 1 (by norm_num)
  have b2 := hW 2 (by norm_num)
  rw [iteratedDeriv_clm timeCLM (contDiffAt_slice hsl₀)] at a1 a2
  rw [iteratedDeriv_clm shadowCLM (contDiffAt_slice hsl₀)] at b1 b2
  simp [iteratedDeriv_one, s1, s2, iteratedDeriv_const, shadowPoint] at a1 a2 b1 b2
  refine not_solved_one hθ (.stoppedSlice b) i _ hu ![μ, α] fun r => ?_
  simp only [stoppedSlice] at r ⊢
  fin_cases r <;> simp [a1, a2, b1.1, b1.2, b2.1, b2.2, g₀] at *

/-- Contact at inner points is of order at most two. -/
lemma contact_of_forall_not_occursIn {p q : SpaceTime} {c d : ℝ → SpaceTime}
    (hc : T.IsLevelCurveAt p 3 c) (hd : T.IsLevelCurveAt q 3 d) (hne : p ≠ q) (hpq : p.2 = q.2)
    (hi : p.2 ∈ Ioo (0 : ℝ) 1) (hs : shadowPoint p = shadowPoint q) :
    ∃ j, 1 ≤ j ∧ j ≤ 3 ∧
      shadowPoint (iteratedDeriv j c 0) ≠ shadowPoint (iteratedDeriv j d 0) := by
  by_contra hall
  push Not at hall
  have hp : p ∈ T.carrier := hc.apply_zero ▸ hc.eventually_mem.self_of_nhds
  have hq : q ∈ T.carrier := hd.apply_zero ▸ hd.eventually_mem.self_of_nhds
  have hcd := hc.contDiffAt
  have hdd := hd.contDiffAt
  obtain ⟨i, hsp, hu, he⟩ := exists_chart_at hcover p hp hi
  obtain ⟨j, hsq, hw, he'⟩ := exists_chart_at hcover q hq (hpq ▸ hi)
  obtain ⟨b, μ, α, β, ρ, hρ, hρ0, hρ', hag⟩ := SurfaceChart.exists_bent_agree hcd
    hc.deriv_ne (hc.apply_zero.symm ▸ hsp) hc.eventually_mem
  obtain ⟨b', pos, μ', ν, a, a', hag'⟩ := SurfaceChart.exists_scaled_agree hdd hd.deriv_ne
    (hd.apply_zero.symm ▸ hsq) hd.eventually_mem hρ hρ0 hρ'
  rw [hc.apply_zero] at hag
  rw [hd.apply_zero] at hag'
  set g := curveShape b μ α β
  set g' := scaledShape b' pos μ' ν a a'
  have hsl := contDiffAt_bent hu g
  have hsl' := contDiffAt_bent hw g'
  have hft : ∀ {p : SpaceTime} {c : ℝ → SpaceTime}, T.IsLevelCurveAt p 3 c →
      AgreeToOrder 4 (fun s => timeCLM (c s)) (fun _ => p.2) := fun {p c} hc =>
    AgreeToOrder.const_iff.2 ⟨by simp [hc.apply_zero], fun j h1 h2 => by
      rw [iteratedDeriv_clm timeCLM hc.contDiffAt]; exact hc.time_eq j h1 h2⟩
  have hT := (agree_clm hu _ timeCLM hcd hρ hρ0 hag le_rfl).symm.trans
    ((hft hc).comp_right hρ hρ0 (timeCLM.contDiff.contDiffAt.comp 0 hcd) contDiffAt_const)
  have hT' := (agree_clm hw _ timeCLM hdd hρ hρ0 hag' le_rfl).symm.trans
    ((hft hd).comp_right hρ hρ0 (timeCLM.contDiff.contDiffAt.comp 0 hdd) contDiffAt_const)
  have hfw : AgreeToOrder 4 (fun s => shadowCLM (c s)) (fun s => shadowCLM (d s)) := by
    intro k hk
    rw [iteratedDeriv_clm shadowCLM hcd, iteratedDeriv_clm shadowCLM hdd]
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · simpa [hc.apply_zero, hd.apply_zero] using hs
    · exact hall k h1 (by omega)
  have hW := ((agree_clm hu _ shadowCLM hcd hρ hρ0 hag le_rfl).symm.trans (hfw.comp_right hρ hρ0
    (shadowCLM.contDiff.contDiffAt.comp 0 hcd) (shadowCLM.contDiff.contDiffAt.comp 0 hdd))).trans
      (agree_clm hw _ shadowCLM hdd hρ hρ0 hag' le_rfl)
  obtain ⟨s1, s2, s3⟩ := iteratedDeriv_slice hsl
  obtain ⟨u1, u2, u3⟩ := iteratedDeriv_slice hsl'
  have a1 := hT 1 (by norm_num)
  have a2 := hT 2 (by norm_num)
  have a3 := hT 3 (by norm_num)
  have c1 := hT' 1 (by norm_num)
  have c2 := hT' 2 (by norm_num)
  have c3 := hT' 3 (by norm_num)
  have b1 := hW 1 (by norm_num)
  have b2 := hW 2 (by norm_num)
  have b3 := hW 3 (by norm_num)
  rw [iteratedDeriv_clm timeCLM (contDiffAt_slice hsl)] at a1 a2 a3
  rw [iteratedDeriv_clm timeCLM (contDiffAt_slice hsl')] at c1 c2 c3
  rw [iteratedDeriv_clm shadowCLM (contDiffAt_slice hsl),
    iteratedDeriv_clm shadowCLM (contDiffAt_slice hsl')] at b1 b2 b3
  simp [iteratedDeriv_one, s1, s2, s3, u1, u2, u3, iteratedDeriv_const, shadowPoint]
    at a1 a2 a3 b1 b2 b3 c1 c2 c3
  obtain ⟨e0, -, -⟩ := surfaceJet_bent hu g
  obtain ⟨g0, -, -⟩ := surfaceJet_bent hw g'
  simp only [shadowPoint, Prod.ext_iff] at hs
  refine not_solved_two hθ (.osculatingSlices b b' pos) i _ hu j _ hw (by rw [he, he']; exact hne)
    ![μ, α, β, μ', ν, a.1, a.2, a'.1, a'.2] fun r => ?_
  simp only [osculatingSlices] at r ⊢
  fin_cases r <;> simp [e0, g0, he, he', hpq, hs.1, hs.2, a1, a2, a3, c1, c2, c3, b1.1, b1.2,
    b2.1, b2.2, b3.1, b3.2, g, g'] at *

/-- A surface on which no excluded system occurs and whose ends are in general position is
nice. -/
theorem isNice_of_forall_not_occursIn (h₀ : T.IsGenericOver 0 univ) (h₁ : T.IsGenericOver 1 univ) :
    T.IsNice := by
  have hinner : ∀ p, T.IsCriticalPoint p → p.2 ∈ Ioo (0 : ℝ) 1 := fun p hp =>
    by_contra fun hi => (end_regular h₀ h₁ hp.1 hi).1 hp
  refine ⟨h₀, h₁,
    fun p hp f hf v hv hH =>
      critical_cubic_of_forall_not_occursIn hθ hcover hp (hinner p hp) hf hv hH,
    fun p hp hvert => ?_,
    fun p hp f hf v w hv hv0 hw =>
      cross_cap_of_forall_not_occursIn hθ hcover hp (hinner p hp) hf hv hv0 hw,
    fun p hp hn q hq hqt hqs =>
      degenerate_critical_of_forall_not_occursIn hθ hcover hp (hinner p hp) hn hq hqt hqs,
    fun p hp q hq hne hqt hqs =>
      over_critical_of_forall_not_occursIn hθ hcover hp (hinner p hp) hq hne hqt hqs,
    fun p c hc hc1 => ?_, fun p q c d hc hd hne hpq hs => ?_⟩
  · obtain ⟨hn, hw, ha⟩ := vertical_critical_of_forall_not_occursIn hθ hcover hp (hinner p hp) hvert
    exact ⟨hn, hw, fun c hc hcs =>
      vertical_curve_of_forall_not_occursIn hθ hcover hp (hinner p hp) hc hcs, ha⟩
  · by_cases hi : p.2 ∈ Ioo (0 : ℝ) 1
    · exact cusp_of_forall_not_occursIn hθ hcover hc hi hc1
    · refine (hc.deriv_ne ((end_regular h₀ h₁ (hc.apply_zero ▸ hc.eventually_mem.self_of_nhds)
        hi).2.1 _ ?_ (by simpa [iteratedDeriv_one] using hc.time_eq 1 le_rfl (by norm_num))
        hc1)).elim
      have := mem_tangentSpan_of_eventually
        (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt hc.eventually_mem
      rwa [hc.apply_zero] at this
  · by_cases hi : p.2 ∈ Ioo (0 : ℝ) 1
    · exact contact_of_forall_not_occursIn hθ hcover hc hd hne hpq hi hs
    by_contra hall
    push Not at hall
    have hv : ∀ {p : SpaceTime} {c : ℝ → SpaceTime}, T.IsLevelCurveAt p 3 c →
        deriv c 0 ∈ tangentSpan T.carrier p ∧ (deriv c 0).2 = 0 := fun {p c} hc =>
      ⟨by
        have := mem_tangentSpan_of_eventually
          (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt hc.eventually_mem
        rwa [hc.apply_zero] at this,
        by simpa [iteratedDeriv_one] using hc.time_eq 1 le_rfl (by norm_num)⟩
    have h1 := hall 1 le_rfl (by norm_num)
    simp only [iteratedDeriv_one] at h1
    exact ((end_regular h₀ h₁ (hc.apply_zero ▸ hc.eventually_mem.self_of_nhds) hi).2.2 q
      (hd.apply_zero ▸ hd.eventually_mem.self_of_nhds) hpq.symm hs hne _ (hv hc).1 _ (hv hd).1
      (hv hc).2 (hv hd).2 (by simp only [h1, Link.planeCross]; ring)).elim hc.deriv_ne hd.deriv_ne

end LinkCobordism

end Canon
