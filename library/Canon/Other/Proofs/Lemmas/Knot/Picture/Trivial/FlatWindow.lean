import Canon.Other.Proofs.Lemmas.Analysis.FoldArc
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Bent
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.RegularFibre

/-!
# Flat windows about degenerate critical points

A degenerate critical point of a nice surface has no vertical tangent vector and is alone over
its place. So near it the surface is the graph of a function of the place whose Hessian has rank
one and whose cubic term in the degenerate direction is not zero: its place has arbitrarily
small flat windows.

## Main results

* `LinkCobordism.exists_isFlatWindow`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime}

/-- The turn of the plane that carries the second axis to a given unit vector. -/
private def axes (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (s * y.1 + c * y.2, -c * y.1 + s * y.2)
      invFun := fun y => (s * y.1 - c * y.2, c * y.1 + s * y.2)
      map_add' := fun y z => by ext <;> simp <;> ring
      map_smul' := fun r y => by ext <;> simp <;> ring
      left_inv := fun y => by
        ext
        · linear_combination y.1 * h
        · linear_combination y.2 * h
      right_inv := fun y => by
        ext
        · linear_combination y.1 * h
        · linear_combination y.2 * h }

private lemma axes_apply (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (y : ℝ × ℝ) :
    axes c s h y = (s * y.1 + c * y.2, -c * y.1 + s * y.2) := rfl

/-- Turns keep the squared distance. -/
private lemma axes_normSq (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (y : ℝ × ℝ) :
    (axes c s h y).1 ^ 2 + (axes c s h y).2 ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
  rw [axes_apply]
  linear_combination (y.1 ^ 2 + y.2 ^ 2) * h

/-- The derivative of a function read backwards. -/
private lemma fderiv_neg_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (y : ℝ × ℝ) : fderiv ℝ (fun z => f (-z)) y = -fderiv ℝ f (-y) :=
  ((ContinuousLinearEquiv.neg ℝ).comp_right_fderiv (f := f) (x := y)).trans
    (ContinuousLinearMap.ext fun v => by simp)

/-- The projection to the plane, along a parametrisation, has the linear derivative. -/
private lemma fderiv_shadowPoint {f : ℝ × ℝ → SpaceTime} {w : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f w) :
    fderiv ℝ (fun y => shadowPoint (f y)) w = shadowCLM.comp (fderiv ℝ f w) :=
  (shadowCLM.hasFDerivAt.comp w hf.hasFDerivAt).fderiv

/-- Where the projection keeps the tangent plane the surface is a graph over the plane, read in
any linear coordinates about the place. -/
private lemma exists_graphParam (θ : SurfaceChart T.carrier) (hp : p ∈ θ.source)
    (hpT : p ∈ T.carrier) (hsh : Injective (shadowCLM.comp (fderiv ℝ θ.toFun (θ.inv p))))
    (R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) :
    ∃ f : ℝ × ℝ → SpaceTime, f 0 = p ∧
      (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ f w ∧ shadowPoint (f w) = shadowPoint p + R w ∧
        f w ∈ T.carrier ∧ (∀ u, shadowPoint (fderiv ℝ f w u) = R u) ∧
        tangentSpan T.carrier (f w) = LinearMap.range (fderiv ℝ f w).toLinearMap) ∧
      ∀ᶠ q in 𝓝[T.carrier] p, f (R.symm (shadowPoint q - shadowPoint p)) = q := by
  obtain ⟨hu, hup⟩ := θ.right_inv p hp hpT
  set u₀ := θ.inv p
  set sh : ℝ × ℝ → ℝ × ℝ := fun y => shadowPoint (θ.toFun y)
  have hs : ContDiffOn ℝ ∞ sh θ.dom := shadowCLM.contDiff.comp_contDiffOn θ.contDiffOn_toFun
  have hd : ∀ y ∈ θ.dom, fderiv ℝ sh y = shadowCLM.comp (fderiv ℝ θ.toFun y) := fun y hy =>
    fderiv_shadowPoint ((θ.contDiffAt_toFun hy).differentiableAt (by simp))
  have hbij : Bijective (fderiv ℝ sh u₀) := by
    rw [hd u₀ hu]
    exact ⟨hsh, LinearMap.injective_iff_surjective
      (f := (shadowCLM.comp (fderiv ℝ θ.toFun u₀)).toLinearMap) |>.1 hsh⟩
  obtain ⟨ψ, hψu, hψdom, hψeq, -, hψs⟩ := exists_smoothChart θ.isOpen_dom hs hu hbij
  set x := shadowPoint p
  have hψx : ψ u₀ = x := by rw [hψeq hψu]; exact congrArg shadowPoint hup
  have hxt : x ∈ ψ.target := hψx ▸ ψ.map_source hψu
  have haff : Continuous fun w => x + R w := continuous_const.add R.continuous
  have hnear : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), x + R w ∈ ψ.target :=
    (haff.tendsto' 0 x (by simp)).eventually (ψ.open_target.mem_nhds hxt)
  refine ⟨fun w => θ.toFun (ψ.symm (x + R w)), ?_, hnear.mono fun w hw => ?_, ?_⟩
  · simp only [map_zero, add_zero, ← hψx, ψ.left_inv hψu]
    exact hup
  · have hy : ψ.symm (x + R w) ∈ θ.dom := hψdom (ψ.map_target hw)
    have h₁ : ContDiffAt ℝ ∞ (fun w => ψ.symm (x + R w)) w :=
      (hψs.contDiffAt (ψ.open_target.mem_nhds hw)).comp w
        (contDiffAt_const.add R.contDiff.contDiffAt)
    have hf := (θ.contDiffAt_toFun hy).comp w h₁
    have hplace : ∀ z, x + R z ∈ ψ.target →
        shadowPoint (θ.toFun (ψ.symm (x + R z))) = x + R z := fun z hz => by
      have := ψ.right_inv hz
      rwa [hψeq (ψ.map_target hz)] at this
    have hsf : ∀ u, shadowPoint (fderiv ℝ (fun w => θ.toFun (ψ.symm (x + R w))) w u) = R u := by
      intro u
      have h := fderiv_shadowPoint (f := fun w => θ.toFun (ψ.symm (x + R w)))
        (hf.differentiableAt (by simp))
      have he : (fun z => shadowPoint (θ.toFun (ψ.symm (x + R z)))) =ᶠ[𝓝 w] fun z => x + R z :=
        (haff.continuousAt.eventually (ψ.open_target.mem_nhds hw)).mono hplace
      rw [he.fderiv_eq, (R.hasFDerivAt.const_add x).fderiv] at h
      exact (DFunLike.congr_fun h u).symm
    refine ⟨hf, hplace w hw, (θ.mapsTo _ hy).2.1, hsf, ?_⟩
    have hcomp : fderiv ℝ (fun w => θ.toFun (ψ.symm (x + R w))) w =
        (fderiv ℝ θ.toFun (ψ.symm (x + R w))).comp (fderiv ℝ (fun w => ψ.symm (x + R w)) w) :=
      fderiv_comp w ((θ.contDiffAt_toFun hy).differentiableAt (by simp))
        (h₁.differentiableAt (by simp))
    have hinj : Injective (fderiv ℝ (fun w => ψ.symm (x + R w)) w) := fun a b hab => R.injective (by
      rw [← hsf a, ← hsf b, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hab])
    rw [θ.tangentSpan_eq hy, hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj), Submodule.map_top]
  · have hinv : ContinuousAt θ.inv p := (θ.contDiffAt_inv hp).continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((θ.isOpen_source.mem_nhds hp)),
      mem_nhdsWithin_of_mem_nhds (hinv.preimage_mem_nhds (ψ.open_source.mem_nhds hψu)),
      self_mem_nhdsWithin] with q hq hqψ hqT
    have hsq : ψ (θ.inv q) = shadowPoint q := by
      rw [hψeq hqψ]
      exact congrArg shadowPoint (θ.right_inv q hq hqT).2
    simp only [R.apply_symm_apply, add_sub_cancel, ← hsq, ψ.left_inv hqψ]
    exact (θ.right_inv q hq hqT).2

/-- A degenerate critical point of a nice surface is, in suitable turned coordinates about its
place, the graph of a function that is folded with a cubic term. -/
private lemma exists_foldParam (hT : T.IsNice) (hp : T.IsCriticalPoint p) (ht : p.2 ∈ Ioo 0 1)
    (hdeg : ¬ T.IsNondegenerateCriticalPoint p) :
    ∃ (σ c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (f : ℝ × ℝ → SpaceTime), σ ≠ 0 ∧ T.Bends σ p ∧
      f 0 = p ∧
      (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ f w ∧ shadowPoint (f w) = shadowPoint p + axes c s hcs w ∧
        f w ∈ T.carrier ∧ (∀ u, shadowPoint (fderiv ℝ f w u) = axes c s hcs u) ∧
        tangentSpan T.carrier (f w) = LinearMap.range (fderiv ℝ f w).toLinearMap) ∧
      (∀ᶠ q in 𝓝[T.carrier] p, f ((axes c s hcs).symm (shadowPoint q - shadowPoint p)) = q) ∧
      let k := fun w => σ * ((f w).2 - p.2)
      0 < fderiv ℝ (fderiv ℝ k) 0 (1, 0) (1, 0) ∧ fderiv ℝ (fderiv ℝ k) 0 (1, 0) (0, 1) = 0 ∧
        fderiv ℝ (fderiv ℝ k) 0 (0, 1) (0, 1) = 0 ∧
        0 < iteratedDeriv 3 (fun s : ℝ => k (0, s)) 0 := by
  obtain ⟨n, θs, hθs⟩ := T.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθs p hp.1 ht
  set θ := θs i
  obtain ⟨hu, hup⟩ := θ.right_inv p hi hp.1
  set u₀ := θ.inv p
  have hc : T.IsCriticalPoint (θ.toFun u₀) := hup.symm ▸ hp
  have hc' := (isCriticalPoint_toFun_iff θ hu).1 hc
  have hv : T.HasNoVerticalTangent p := by_contra fun h => hdeg (hT.vertical_critical p hp h).1
  have hsh : Injective (shadowCLM.comp (fderiv ℝ θ.toFun u₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv0 => θ.injective_fderiv hu ?_
    have hmem : fderiv ℝ θ.toFun u₀ v ∈ tangentSpan T.carrier p := by
      rw [← hup, θ.tangentSpan_eq hu]
      exact ⟨v, rfl⟩
    rw [map_zero]
    exact hv _ hmem (hp.2 _ hmem) hv0
  obtain ⟨z, hz, hz0⟩ : ∃ z, fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) u₀ z = 0 ∧ z ≠ 0 := by
    have h := hdeg
    rw [← hup, isNondegenerateCriticalPoint_iff θ hu hc, injective_iff_map_eq_zero] at h
    push Not at h
    exact h
  set n₀ := shadowCLM.comp (fderiv ℝ θ.toFun u₀) z
  have hn₀ : 0 < n₀.1 ^ 2 + n₀.2 ^ 2 := by
    have hne : n₀ ≠ 0 := fun h => hz0 (hsh (h.trans (map_zero _).symm))
    rcases eq_or_ne n₀.1 0 with h | h
    · have : n₀.2 ≠ 0 := fun h' => hne (Prod.ext h h')
      positivity
    · positivity
  set N := √(n₀.1 ^ 2 + n₀.2 ^ 2)
  have hN : 0 < N := Real.sqrt_pos.2 hn₀
  -- one choice of the sense of the degenerate direction
  have key : ∀ e : ℝ, e ^ 2 = 1 → ∀ hcs : (e * n₀.1 / N) ^ 2 + (e * n₀.2 / N) ^ 2 = 1,
      ∃ f : ℝ × ℝ → SpaceTime, f 0 = p ∧
      (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ f w ∧
        shadowPoint (f w) = shadowPoint p + axes _ _ hcs w ∧ f w ∈ T.carrier ∧
        (∀ u, shadowPoint (fderiv ℝ f w u) = axes _ _ hcs u) ∧
        tangentSpan T.carrier (f w) = LinearMap.range (fderiv ℝ f w).toLinearMap) ∧
      (∀ᶠ q in 𝓝[T.carrier] p, f ((axes _ _ hcs).symm (shadowPoint q - shadowPoint p)) = q) ∧
      timeHessian f (0, 1) = 0 ∧ timeHessian f (1, 0) (1, 0) ≠ 0 ∧
        iteratedDeriv 3 (fun s : ℝ => (f (0, s)).2) 0 ≠ 0 ∧
        ∃ v, timeHessian f (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) u₀ v v := by
    intro e he hcs
    obtain ⟨f, hf0, hf, hcov⟩ := exists_graphParam θ hi hp.1 hsh (axes _ _ hcs)
    have hparam : T.IsParamAt p f := ⟨hf.self_of_nhds.1, hf0, fun a b hab =>
      (axes _ _ hcs).injective (by
        rw [← hf.self_of_nhds.2.2.2.1 a, ← hf.self_of_nhds.2.2.2.1 b, hab]),
      hf.mono fun w hw => hw.2.2.1⟩
    obtain ⟨D, hD, hfD, hH⟩ := timeHessian_eq θ hu hc' (f := f) (hup.symm ▸ hparam)
    have hD01 : D (0, 1) = (e / N) • z := hsh (by
      rw [map_smul, show shadowCLM.comp (fderiv ℝ θ.toFun u₀) (D (0, 1)) =
          shadowPoint (fderiv ℝ f 0 (0, 1)) by rw [hfD]; rfl,
        hf.self_of_nhds.2.2.2.1, axes_apply]
      ext <;> simp [n₀] <;> ring)
    have hker : timeHessian f (0, 1) = 0 := ContinuousLinearMap.ext fun w => by
      rw [hH, hD01, map_smul, hz]
      simp
    obtain ⟨hne, hcub⟩ := hT.critical_cubic p hp f hparam (0, 1) (by simp) hker
    refine ⟨f, hf0, hf, hcov, hker, fun h => hne ?_, by simpa using hcub, D (1, 0), hH _ _⟩
    have hsymm : IsSymmSndFDerivAt ℝ (fun y => (f y).2) 0 :=
      ((hparam.contDiffAt.snd).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
        (by simp)
    have h10 : timeHessian f (1, 0) (0, 1) = 0 := by
      show fderiv ℝ (fderiv ℝ fun y => (f y).2) 0 (1, 0) (0, 1) = 0
      rw [hsymm (1, 0) (0, 1)]
      exact DFunLike.congr_fun hker (1, 0)
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have e' : ∀ a : ℝ × ℝ, a = a.1 • ((1 : ℝ), (0 : ℝ)) + a.2 • ((0 : ℝ), (1 : ℝ)) := fun a => by
      simp
    rw [e' v, e' w]
    simp only [map_add, map_smul, smul_apply, zero_apply, hker, h, h10, smul_zero,
      add_zero]
  have hunit : ∀ e : ℝ, e ^ 2 = 1 → (e * n₀.1 / N) ^ 2 + (e * n₀.2 / N) ^ 2 = 1 := fun e he => by
    rw [div_pow, div_pow, ← add_div, mul_pow, mul_pow, he, Real.sq_sqrt hn₀.le, one_mul, one_mul,
      div_self hn₀.ne']
  obtain ⟨f, hf0, hf, hcov, hker, hH, hcub, v, hv'⟩ := key 1 (by norm_num) (hunit 1 (by norm_num))
  set σ := timeHessian f (1, 0) (1, 0)
  have hσ : σ ≠ 0 := hH
  have hbends : T.Bends σ p := ⟨θ, hi, v, by rw [← hv']; exact mul_self_pos.2 hσ⟩
  -- what the hypotheses of the fold say about a parametrisation
  have hhess : ∀ g : ℝ × ℝ → SpaceTime, ContDiffAt ℝ ∞ g 0 →
      fderiv ℝ (fderiv ℝ fun w => σ * ((g w).2 - p.2)) 0 = σ • timeHessian g ∧
      iteratedDeriv 3 (fun s : ℝ => σ * ((g (0, s)).2 - p.2)) 0 =
        σ * iteratedDeriv 3 (fun s : ℝ => (g (0, s)).2) 0 := by
    intro g hg
    have h2 : ContDiffAt ℝ 2 (fun w => (g w).2) 0 :=
      hg.snd.of_le (WithTop.coe_le_coe.2 le_top)
    constructor
    · have e : fderiv ℝ (fun w => σ * ((g w).2 - p.2)) =ᶠ[𝓝 0]
          fun w => σ • fderiv ℝ (fun w => (g w).2) w := by
        filter_upwards [h2.eventually (by simp)] with w hw
        exact (((hw.differentiableAt (by simp)).hasFDerivAt.sub_const p.2).const_mul σ).fderiv
      rw [e.fderiv_eq]
      exact ((h2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt.const_smul σ
        |>.fderiv
    · have e : deriv (fun s : ℝ => (g (0, s)).2 - p.2) = deriv fun s : ℝ => (g (0, s)).2 :=
        funext fun s => deriv_sub_const _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_succ' (n := 2), e, ← iteratedDeriv_succ']
  rcases lt_or_gt_of_ne (mul_ne_zero hσ hcub) with hneg | hpos
  · obtain ⟨g, hg0, hg, hgcov, hgker, -, -, -⟩ := key (-1) (by norm_num) (hunit _ (by norm_num))
    -- the opposite sense: the parametrisation read backwards
    have hsame : f =ᶠ[𝓝 0] fun w => g (-w) := by
      have hlim : Tendsto f (𝓝 0) (𝓝[T.carrier] p) := tendsto_nhdsWithin_iff.2
        ⟨hf0 ▸ hf.self_of_nhds.1.continuousAt, hf.mono fun w hw => hw.2.2.1⟩
      filter_upwards [hf, hlim.eventually hgcov] with w hw hq
      refine hq.symm.trans (congrArg g ((axes _ _ (hunit (-1) (by norm_num))).injective ?_))
      rw [ContinuousLinearEquiv.apply_symm_apply, hw.2.1, add_sub_cancel_left, axes_apply,
        axes_apply]
      ext <;> simp <;> ring
    have hflip : iteratedDeriv 3 (fun s : ℝ => (f (0, s)).2) 0 =
        -iteratedDeriv 3 (fun s : ℝ => (g (0, s)).2) 0 := by
      have h : (fun s : ℝ => (f (0, s)).2) =ᶠ[𝓝 0] fun s => (fun s => (g (0, s)).2) (-s) :=
        ((Continuous.prodMk_right (0 : ℝ)).tendsto' (0 : ℝ) 0 rfl).eventually hsame |>.mono
          fun s hs => by simp [hs]
      rw [h.iteratedDeriv_eq, iteratedDeriv_comp_neg 3 (fun s : ℝ => (g (0, s)).2) 0]
      norm_num
    have hHfg : timeHessian f (1, 0) (1, 0) = timeHessian g (1, 0) (1, 0) := by
      show fderiv ℝ (fderiv ℝ fun y => (f y).2) 0 (1, 0) (1, 0) = _
      rw [Filter.EventuallyEq.fderiv_eq (Filter.EventuallyEq.fderiv
        (hsame.mono fun w hw => congrArg Prod.snd hw))]
      have e : (fderiv ℝ fun y => (g (-y)).2) = fun y => -fderiv ℝ (fun y => (g y).2) (-y) :=
        funext fun y => fderiv_neg_arg (fun y => (g y).2) y
      rw [e, fderiv_fun_neg, fderiv_neg_arg (fderiv ℝ fun y => (g y).2), neg_neg, neg_zero]
      rfl
    obtain ⟨h1, h2⟩ := hhess g hg.self_of_nhds.1
    refine ⟨σ, _, _, hunit (-1) (by norm_num), g, hσ, hbends, hg0, hg, hgcov, ?_, ?_, ?_, ?_⟩
    · rw [h1, smul_apply, smul_apply, ← hHfg]
      exact mul_self_pos.2 hσ
    · rw [h1, smul_apply, smul_apply]
      have hsymm : timeHessian g (1, 0) (0, 1) = timeHessian g (0, 1) (1, 0) :=
        (hg.self_of_nhds.1.snd.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
          (by simp) _ _
      rw [hsymm, hgker]
      simp
    · simp [h1, hgker]
    · rw [h2]
      rw [hflip] at hneg
      linarith
  · obtain ⟨h1, h2⟩ := hhess f hf.self_of_nhds.1
    refine ⟨σ, _, _, hunit 1 (by norm_num), f, hσ, hbends, hf0, hf, hcov, ?_, ?_, ?_, h2 ▸ hpos⟩
    · rw [h1, smul_apply, smul_apply]
      exact mul_self_pos.2 hσ
    · rw [h1, smul_apply, smul_apply]
      have hsymm : timeHessian f (1, 0) (0, 1) = timeHessian f (0, 1) (1, 0) :=
        (hf.self_of_nhds.1.snd.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
          (by simp) _ _
      rw [hsymm, hker]
      simp
    · simp [h1, hker]

/-- A degenerate critical point of a nice surface inside the slab has arbitrarily small flat
windows. -/
theorem exists_isFlatWindow (hT : T.IsNice) (hp : T.IsCriticalPoint p) (ht : p.2 ∈ Ioo 0 1)
    (hdeg : ¬ T.IsNondegenerateCriticalPoint p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r a b : ℝ, r < δ ∧ p.2 - δ < a ∧ a < p.2 ∧ p.2 < b ∧ b < p.2 + δ ∧
      T.IsFlatWindow (shadowPoint p) r a b := by
  obtain ⟨σ, c, s, hcs, f, hσ, hbends, hf0, hf, hcov, huu, huv, hvv, hvvv⟩ :=
    exists_foldParam hT hp ht hdeg
  set x := shadowPoint p
  set t := p.2
  set R := axes c s hcs
  set k := fun w => σ * ((f w).2 - t) with hk
  have hksm : ContDiffAt ℝ ∞ k 0 :=
    contDiffAt_const.mul (hf.self_of_nhds.1.snd.sub contDiffAt_const)
  have htime : ∀ᶠ w in 𝓝 0, ∀ u, fderiv ℝ k w u = σ * (fderiv ℝ f w u).2 := by
    filter_upwards [hf] with w hw u
    rw [((((hw.1.differentiableAt (by simp)).hasFDerivAt.snd).sub_const t).const_mul σ).fderiv]
    rfl
  have hk1 : fderiv ℝ k 0 = 0 := ContinuousLinearMap.ext fun u => by
    rw [htime.self_of_nhds, hp.2 _ (by
      rw [← hf0, hf.self_of_nhds.2.2.2.2]; exact ⟨u, rfl⟩)]
    simp
  obtain ⟨hcrit, harc⟩ := exists_fold_arc hksm (by simp [k, hf0, t]) hk1 huu huv hvv hvvv
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hf.and htime).and hcrit)
  -- the other points over the place do not come near
  set U : Set SpaceTime := {q | q ∈ T.carrier → f (R.symm (shadowPoint q - x)) = q}
  have hU : U ∈ 𝓝 p := eventually_nhdsWithin_iff.1 hcov
  have hnear := T.eventually_near_fibre (x := x) (t := t) (fun _ => U) fun q => by
    rw [hT.degenerate_critical p hp hdeg q q.2.1 q.2.2.1 q.2.2.2]
    exact hU
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min δ ρ) := Ioo_mem_nhdsGT (lt_min hδ hρ)
  obtain ⟨r, hr, hnear, harc⟩ := (hsmall.and (hnear.and harc)).exists
  have hscale : Tendsto (fun τ => σ * (τ - t)) (𝓝 t) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hslab : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds ht.1 ht.2
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff_ball.1
    ((hnear.and (hscale.eventually harc)).and hslab)
  set θ := min η δ / 2
  have hθ : 0 < θ := half_pos (lt_min hη hδ)
  have hθη : θ < η := (half_lt_self (lt_min hη hδ)).trans_le (min_le_left _ _)
  have hθδ : θ < δ := (half_lt_self (lt_min hη hδ)).trans_le (min_le_right _ _)
  have hin : ∀ τ ∈ Icc (t - θ) (t + θ), τ ∈ Metric.ball t η := fun τ hτ => by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdisc : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2 → w ∈ Metric.closedBall 0 ρ := fun w hw => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_ <;> refine (abs_le_of_sq_le_sq ?_ hr.1.le).trans
      (hr.2.le.trans (min_le_right _ _)) <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  -- the surface over the disc is the graph
  have hpiece : ∀ q ∈ T.carrier, q.2 ∈ Icc (t - θ) (t + θ) → shadowPoint q ∈ roundDisc x r →
      ∃ w : ℝ × ℝ, f w = q ∧ R w = shadowPoint q - x ∧ w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2 := by
    intro q hq hqt hqd
    obtain ⟨⟨hn, -⟩, -⟩ := hall _ (hin _ hqt)
    obtain ⟨-, hqU⟩ := hn q hq rfl hqd
    refine ⟨R.symm (shadowPoint q - x), hqU hq, R.apply_symm_apply _, ?_⟩
    rw [← axes_normSq c s hcs, R.apply_symm_apply]
    exact hqd
  have hsh : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2 →
      shadowPoint (f w) ∈ roundDisc x r ∧ shadowPoint (f w) = x + R w ∧ f w ∈ T.carrier := by
    intro w hw
    obtain ⟨⟨⟨-, h, hm, -⟩, -⟩, -⟩ := hball (hdisc w hw)
    refine ⟨?_, h, hm⟩
    rw [h]
    show ((x + R w).1 - x.1) ^ 2 + ((x + R w).2 - x.2) ^ 2 ≤ r ^ 2
    simpa [R] using (axes_normSq c s hcs w).le.trans hw
  have honly : ∀ q ∈ T.carrier, q.2 ∈ Icc (t - θ) (t + θ) → shadowPoint q ∈ roundDisc x r →
      T.IsCriticalPoint q → q = p := by
    intro q hq hqt hqd hqc
    obtain ⟨w, rfl, -, hw⟩ := hpiece q hq hqt hqd
    obtain ⟨⟨⟨-, -, -, -, hspan⟩, htw⟩, hcw⟩ := hball (hdisc w hw)
    rw [hcw (ContinuousLinearMap.ext fun u => by
      rw [htw u, hqc.2 _ (by rw [hspan]; exact ⟨u, rfl⟩)]
      simp), hf0]
  refine ⟨r, t - θ, t + θ, hr.2.trans_le (min_le_left _ _), by linarith, by linarith,
    by linarith, by linarith,
    { radius_pos := hr.1
      lt := by linarith
      subset := fun τ hτ => Ioo_subset_Icc_self (hall τ (hin τ hτ)).2
      inner := fun τ hτ => (hall τ (hin τ hτ)).2
      regular_start := fun q hq hqa hqd hqc => ?_
      regular_end := fun q hq hqb hqd hqc => ?_
      rim_transverse := fun q hq hqt hrim v hv hv2 horth => ?_
      rim_injective := fun q hq q' hq' hqt hrim hqq hsh' => ?_
      injOn := fun q hq q' hq' h => ?_
      immersed := fun q hq v hv hv1 hv2 => ?_
      arc := fun τ hτ => ?_
      bends := ⟨σ, hσ, fun q hq hqc => honly q hq.1 hq.2.2 hq.2.1 hqc ▸ hbends⟩ }⟩
  · have := honly q hq (hqa ▸ left_mem_Icc.2 (by linarith)) hqd hqc
    rw [this] at hqa
    linarith
  · have := honly q hq (hqb ▸ right_mem_Icc.2 (by linarith)) hqd hqc
    rw [this] at hqb
    linarith
  · obtain ⟨w, rfl, hRw, hw⟩ := hpiece q hq hqt (le_of_eq hrim)
    obtain ⟨⟨⟨-, -, -, hsd, hspan⟩, htw⟩, -⟩ := hball (hdisc w hw)
    rw [hspan] at hv
    obtain ⟨u, rfl⟩ := hv
    have hrim' : w.1 ^ 2 + w.2 ^ 2 = r ^ 2 := by
      rw [← axes_normSq c s hcs w, hRw]
      exact hrim
    have hne := (hall _ (hin _ hqt)).1.2.1 w hrim' rfl
    have horth' : w.1 * u.1 + w.2 * u.2 = 0 := by
      have h1 : (R w).1 * (R u).1 + (R w).2 * (R u).2 = 0 := by
        rw [hRw, ← hsd u]
        exact horth
      simp only [R, axes_apply] at h1
      linear_combination h1 - (w.1 * u.1 + w.2 * u.2) * hcs
    have hw0 : 0 < w.1 ^ 2 + w.2 ^ 2 := hrim' ▸ pow_pos hr.1 2
    have hu : (w.1 ^ 2 + w.2 ^ 2) • u = (w.1 * u.2 - w.2 * u.1) • (-w.2, w.1) := by
      ext
      · simp; linear_combination w.1 * horth'
      · simp; linear_combination w.2 * horth'
    have h0 : (w.1 * u.2 - w.2 * u.1) * fderiv ℝ k w (-w.2, w.1) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hu, map_smul, htw u]
      simp only [smul_eq_mul] at *
      rw [show (fderiv ℝ f w u).2 = 0 from hv2]
      simp
    rw [(mul_eq_zero.1 h0).resolve_right hne, zero_smul, smul_eq_zero] at hu
    rw [hu.resolve_left hw0.ne']
    exact map_zero _
  · obtain ⟨w, rfl, hRw, -⟩ := hpiece q hq hqt (le_of_eq hrim)
    obtain ⟨w', rfl, hRw', -⟩ := hpiece q' hq' (hqq ▸ hqt) (hsh' ▸ le_of_eq hrim)
    rw [R.injective (hRw.trans ((congrArg (· - x) hsh').trans hRw'.symm))]
  · obtain ⟨w, rfl, hRw, -⟩ := hpiece q hq.1 hq.2.2 hq.2.1
    obtain ⟨w', rfl, hRw', -⟩ := hpiece q' hq'.1 hq'.2.2 hq'.2.1
    rw [R.injective (hRw.trans ((congrArg (· - x) (Prod.ext_iff.1 h).1).trans hRw'.symm))]
  · obtain ⟨w, rfl, -, hw⟩ := hpiece q hq.1 hq.2.2 hq.2.1
    obtain ⟨⟨⟨-, -, -, hsd, hspan⟩, -⟩, -⟩ := hball (hdisc w hw)
    rw [hspan] at hv
    obtain ⟨u, rfl⟩ := hv
    rw [show u = 0 from R.injective ((hsd u).symm.trans (hv1.trans (map_zero R).symm))]
    exact map_zero _
  · have hτI : τ ∈ Icc (t - θ) (t + θ) := by
      rcases hτ with rfl | rfl <;> constructor <;> linarith
    obtain ⟨e⟩ := (hall τ (hin τ hτI)).1.2.2
    set A := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2 ∧ k w = σ * (τ - t)}
    have hfA : ∀ w ∈ A, (f w).2 = τ := fun w hw => by
      have := mul_left_cancel₀ hσ hw.2
      linarith
    have hcA : ContinuousOn f A := fun w hw =>
      (hball (hdisc w hw.1)).1.1.1.continuousAt.continuousWithinAt
    let F : A → {q ∈ T.carrier | q.2 = τ ∧ shadowPoint q ∈ roundDisc x r} := fun w =>
      ⟨f w, (hsh w w.2.1).2.2, hfA w w.2, (hsh w w.2.1).1⟩
    let G : {q ∈ T.carrier | q.2 = τ ∧ shadowPoint q ∈ roundDisc x r} → A := fun q =>
      ⟨R.symm (shadowPoint q.1 - x), by
        obtain ⟨w, hwq, hRw, hw⟩ := hpiece q.1 q.2.1 (q.2.2.1.symm ▸ hτI) q.2.2.2
        rw [← hRw, R.symm_apply_apply]
        exact ⟨hw, by simp only [k, hwq, q.2.2.1]⟩⟩
    refine ⟨(Homeomorph.mk ⟨G, F, fun q => Subtype.ext ?_, fun w => Subtype.ext ?_⟩ ?_ ?_).trans e⟩
    · obtain ⟨w, hwq, hRw, -⟩ := hpiece q.1 q.2.1 (q.2.2.1.symm ▸ hτI) q.2.2.2
      show f (R.symm (shadowPoint q.1 - x)) = q.1
      rw [← hRw, R.symm_apply_apply, hwq]
    · show R.symm (shadowPoint (f w.1) - x) = w.1
      rw [(hsh w w.2.1).2.1, add_sub_cancel_left, R.symm_apply_apply]
    · refine Continuous.subtype_mk ?_ _
      exact R.symm.continuous.comp (((shadowCLM.continuous).comp continuous_subtype_val).sub
        continuous_const)
    · exact ((continuousOn_iff_continuous_domRestrict.1 hcA)).subtype_mk _

end Canon.LinkCobordism
