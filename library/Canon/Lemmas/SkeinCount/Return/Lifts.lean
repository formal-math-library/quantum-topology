/-
Loops near a given one in the first derivatives, read in the cover of the solid torus.
-/
import Canon.Lemmas.SkeinCount.Bands.Germs
import Canon.Lemmas.SkeinCount.Bands.SolidTorus
import Canon.Lemmas.SkeinCount.Tangency.DiscLimit

/-!
# Near lifts

## Main definitions

* `SkeinsOnBranes.nearLifts`: the lifts of loops close to a given one in the first derivatives.
* `SkeinsOnBranes.strip`: the strip swept out by moving a lift along a vector.

## Main results

* `SkeinsOnBranes.mem_nearSet_of_Icc`: closeness over one period is enough.
* `SkeinsOnBranes.tendstoC1At_strip`: the strips converge with their tangent maps.
-/

open Set Filter Metric Manifold Bundle Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {V W Λ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {l : Filter Λ} {f : Λ → V → W} {f₀ : V → W} {x₀ : V}

/-- Maps of vector spaces which converge with their derivatives converge with their tangent
maps. -/
theorem tendstoC1At_of_fderiv (hd : ∃ R ∈ 𝓝 x₀, ∀ᶠ a in l, ∀ x ∈ R, DifferentiableAt ℝ (f a) x)
    (h0 : Tendsto (fun p : Λ × V => f p.1 p.2) (l ×ˢ 𝓝 x₀) (𝓝 (f₀ x₀)))
    (h1 : Tendsto (fun p : Λ × V => fderiv ℝ (f p.1) p.2) (l ×ˢ 𝓝 x₀) (𝓝 (fderiv ℝ f₀ x₀))) :
    TendstoC1At 𝓘(ℝ, V) 𝓘(ℝ, W) l f f₀ x₀ := by
  refine ⟨hd.imp fun R hR => ⟨hR.1, hR.2.mono fun a ha x hx => (ha x hx).mdifferentiableAt⟩,
    fun v hv => ?_⟩
  subst hv
  have hV : Tendsto (fun p : Λ × TangentBundle 𝓘(ℝ, V) V => (p.1, p.2.proj)) (l ×ˢ 𝓝 v)
      (l ×ˢ 𝓝 v.proj) :=
    tendsto_fst.prodMk (((FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V))).tendsto v).comp
      tendsto_snd)
  have hV2 : Tendsto (fun p : Λ × TangentBundle 𝓘(ℝ, V) V => (p.2.2 : V)) (l ×ˢ 𝓝 v) (𝓝 v.2) :=
    ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).tendsto v).comp
      tendsto_snd
  rw [(tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W)).isInducing.tendsto_nhds_iff]
  have h2 : Tendsto (fun p : Λ × TangentBundle 𝓘(ℝ, V) V =>
      ((f p.1 p.2.proj, fderiv ℝ (f p.1) p.2.proj p.2.2) : W × W)) (l ×ˢ 𝓝 v)
      (𝓝 (f₀ v.proj, fderiv ℝ f₀ v.proj v.2)) :=
    (h0.comp hV).prodMk_nhds ((isBoundedBilinearMap_apply.continuous.tendsto
        (fderiv ℝ f₀ v.proj, (v.2 : V))).comp ((h1.comp hV).prodMk_nhds hV2))
  have he : ∀ (g : V → W) (w : TangentBundle 𝓘(ℝ, V) V),
      tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W) (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, W) g w) =
        ((g w.proj, fderiv ℝ g w.proj w.2) : W × W) := fun g w =>
    Prod.ext rfl (DFunLike.congr_fun mfderiv_eq_fderiv _)
  rw [he]
  exact h2.congr fun p => (he _ _).symm

end Manifold

namespace SkeinsOnBranes

/-- The smooth curves with the periods of `a₀` which are closer than `ε` to it in the first
derivatives. -/
def nearSet (a₀ : ℝ → ℝ × ℂ) (ε : ℝ) : Set (ℝ → ℝ × ℂ) :=
  {a | ContDiff ℝ ∞ a ∧ (∀ θ, a (θ + 1) - a θ = a₀ (θ + 1) - a₀ θ) ∧
    ∀ θ, ‖a θ - a₀ θ‖ < ε ∧ ‖deriv a θ - deriv a₀ θ‖ < ε}

/-- The filter of the curves near `a₀` in the first derivatives. -/
def nearLifts (a₀ : ℝ → ℝ × ℂ) : Filter (ℝ → ℝ × ℂ) :=
  ⨅ ε ∈ Ioi (0 : ℝ), 𝓟 (nearSet a₀ ε)

theorem hasBasis_nearLifts (a₀ : ℝ → ℝ × ℂ) :
    (nearLifts a₀).HasBasis (fun ε => ε ∈ Ioi (0 : ℝ)) (nearSet a₀) := by
  refine hasBasis_biInf_principal' (fun ε hε δ hδ => ⟨min ε δ, mem_Ioi.2 (lt_min hε hδ), ?_, ?_⟩)
    ⟨1, mem_Ioi.2 one_pos⟩
  · exact fun a ha => ⟨ha.1, ha.2.1, fun θ => ⟨(ha.2.2 θ).1.trans_le (min_le_left _ _),
      (ha.2.2 θ).2.trans_le (min_le_left _ _)⟩⟩
  · exact fun a ha => ⟨ha.1, ha.2.1, fun θ => ⟨(ha.2.2 θ).1.trans_le (min_le_right _ _),
      (ha.2.2 θ).2.trans_le (min_le_right _ _)⟩⟩

/-- The curve itself is near. -/
theorem pure_le_nearLifts {a₀ : ℝ → ℝ × ℂ} (ha₀ : ContDiff ℝ ∞ a₀) : pure a₀ ≤ nearLifts a₀ :=
  (hasBasis_nearLifts a₀).ge_iff.2 fun ε hε => mem_pure.2
    ⟨ha₀, fun _ => rfl, fun θ => by simpa using hε⟩

/-- Closeness over one period is enough. -/
theorem mem_nearSet_of_Icc {a a₀ : ℝ → ℝ × ℂ} {ε : ℝ} (hε : ε ≤ 1) (ha : ContDiff ℝ ∞ a)
    (ha₀ : ContDiff ℝ ∞ a₀) (hp : ∀ θ, a (θ + 1) - a θ ∈ SolidTorus.deck)
    (hp₀ : ∀ θ, a₀ (θ + 1) - a₀ θ ∈ SolidTorus.deck)
    (hc : ∀ θ ∈ Icc (0 : ℝ) 1, ‖a θ - a₀ θ‖ < ε ∧ ‖deriv a θ - deriv a₀ θ‖ < ε) :
    a ∈ nearSet a₀ ε := by
  set e : ℝ → ℝ × ℂ := fun θ => a (θ + 1) - a θ - (a₀ (θ + 1) - a₀ θ) with he
  have hec : Continuous e := by
    have := ha.continuous
    have := ha₀.continuous
    fun_prop
  have hed : ∀ θ, e θ ∈ SolidTorus.deck := fun θ => sub_mem (hp θ) (hp₀ θ)
  have hsmall : ∀ z ∈ SolidTorus.deck, ‖z‖ < 2 → z = 0 := fun z hz hn => by
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    rw [SolidTorus.eq_zero_of_norm_zsmul_deck_lt (hn.trans (by linarith [Real.pi_gt_three])),
      zero_smul]
  have h0 : e 0 = 0 := hsmall _ (hed 0) <| by
    have h1 := (hc 1 ⟨zero_le_one, le_rfl⟩).1
    have h2 := (hc 0 ⟨le_rfl, zero_le_one⟩).1
    have h3 : e 0 = (a 1 - a₀ 1) - (a 0 - a₀ 0) := by simp only [he, zero_add]; abel
    rw [h3]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hall : ∀ θ, e θ = 0 := fun θ => by
    have hcl : IsClopen {θ | e θ = 0} := by
      refine ⟨isClosed_eq hec continuous_const, ?_⟩
      have : {θ | e θ = 0} = e ⁻¹' ball 0 2 := Set.ext fun θ =>
        ⟨fun h => by simp [show e θ = 0 from h], fun h => hsmall _ (hed θ) (by simpa using h)⟩
      rw [this]
      exact isOpen_ball.preimage hec
    exact (hcl.eq_univ ⟨0, h0⟩).ge (mem_univ θ)
  have hinc : ∀ θ, a (θ + 1) - a θ = a₀ (θ + 1) - a₀ θ := fun θ => sub_eq_zero.1 (hall θ)
  have hper : Function.Periodic (fun θ => a θ - a₀ θ) 1 := fun θ => by
    have := hinc θ
    rw [sub_eq_sub_iff_add_eq_add] at this
    show a (θ + 1) - a₀ (θ + 1) = a θ - a₀ θ
    rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
  have hd : ∀ θ, deriv a θ - deriv a₀ θ = deriv (fun θ => a θ - a₀ θ) θ := fun θ =>
    (deriv_fun_sub (ha.differentiable (by simp) θ) (ha₀.differentiable (by simp) θ)).symm
  have hper' : Function.Periodic (fun θ => deriv a θ - deriv a₀ θ) 1 := fun θ => by
    simp only [hd]
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f θ) (funext hper)
  refine ⟨ha, hinc, fun θ => ?_⟩
  have h1 : ∀ {f : ℝ → ℝ × ℂ}, Function.Periodic f 1 → f (Int.fract θ) = f θ := fun {f} hf => by
    have := hf.sub_int_mul_eq (x := θ) ⌊θ⌋
    rwa [mul_one] at this
  have h2 := hc (Int.fract θ) ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
  rwa [h1 hper, h1 hper'] at h2

/-- The strip swept out by moving the curve `a` along the vector `v`. -/
def strip (a : ℝ → ℝ × ℂ) (v : ℝ × ℂ) (z : ℂ) : ℝ × ℂ := a z.im + z.re • v

theorem hasFDerivAt_strip {a : ℝ → ℝ × ℂ} (ha : ContDiff ℝ ∞ a) (v : ℝ × ℂ) (z : ℂ) :
    HasFDerivAt (strip a v) (Complex.imCLM.smulRight (deriv a z.im) + Complex.reCLM.smulRight v)
      z := by
  have h1 : HasFDerivAt (fun z : ℂ => a z.im) (Complex.imCLM.smulRight (deriv a z.im)) z :=
    HasFDerivAt.congr_fderiv ((ha.differentiable (by simp) z.im).hasDerivAt.hasFDerivAt.comp z
      Complex.imCLM.hasFDerivAt) (ContinuousLinearMap.ext fun w => rfl)
  exact h1.add (Complex.reCLM.hasFDerivAt.smul_const v)

theorem contDiff_strip {a : ℝ → ℝ × ℂ} (ha : ContDiff ℝ ∞ a) (v : ℝ × ℂ) :
    ContDiff ℝ ∞ (strip a v) :=
  (ha.comp Complex.imCLM.contDiff).add (Complex.reCLM.contDiff.smul contDiff_const)

/-- The strips converge with their tangent maps. -/
theorem tendstoC1At_strip {a₀ : ℝ → ℝ × ℂ} (ha₀ : ContDiff ℝ ∞ a₀) (v : ℝ × ℂ) (z₀ : ℂ) :
    TendstoC1At 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (nearLifts a₀) (fun a => strip a v) (strip a₀ v) z₀ := by
  have hb := hasBasis_nearLifts a₀
  have hsm : ∀ᶠ a in nearLifts a₀, ContDiff ℝ ∞ a :=
    hb.eventually_iff.2 ⟨1, mem_Ioi.2 one_pos, fun a ha => ha.1⟩
  have key : ∀ F : (ℝ → ℝ × ℂ) → ℝ → ℝ × ℂ, Continuous (F a₀) →
      (∀ ε > 0, ∀ a ∈ nearSet a₀ ε, ∀ θ, ‖F a θ - F a₀ θ‖ < ε) →
      Tendsto (fun p : (ℝ → ℝ × ℂ) × ℂ => F p.1 p.2.im) (nearLifts a₀ ×ˢ 𝓝 z₀)
        (𝓝 (F a₀ z₀.im)) := fun F hF hFε => by
    have h1 : Tendsto (fun p : (ℝ → ℝ × ℂ) × ℂ => F p.1 p.2.im - F a₀ p.2.im)
        (nearLifts a₀ ×ˢ 𝓝 z₀) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [(hb.eventually_iff.2 ⟨ε, hε, fun a ha => hFε ε hε a ha⟩ :
        ∀ᶠ a in nearLifts a₀, ∀ θ, ‖F a θ - F a₀ θ‖ < ε).prod_inl (𝓝 z₀)] with p hp
      rw [dist_zero_right]
      exact hp _
    have h2 := h1.add (((hF.comp Complex.continuous_im).tendsto z₀).comp
      (tendsto_snd (f := nearLifts a₀)))
    rw [zero_add] at h2
    exact h2.congr fun p => sub_add_cancel _ _
  refine tendstoC1At_of_fderiv ⟨univ, univ_mem, hsm.mono fun a ha z _ =>
    (hasFDerivAt_strip ha v z).differentiableAt⟩ ?_ ?_
  · exact (key (fun a => a) ha₀.continuous fun ε hε a ha θ => (ha.2.2 θ).1).add
      (((Complex.continuous_re.smul continuous_const).tendsto z₀).comp tendsto_snd)
  · rw [(hasFDerivAt_strip ha₀ v z₀).fderiv]
    have h1 := key deriv (ha₀.continuous_deriv (by simp)) fun ε hε a ha θ => (ha.2.2 θ).2
    have h2 : Continuous fun x : ℝ × ℂ => Complex.imCLM.smulRight x + Complex.reCLM.smulRight v :=
      ((ContinuousLinearMap.smulRightL ℝ ℂ (ℝ × ℂ) Complex.imCLM).continuous).add continuous_const
    refine ((h2.tendsto _).comp h1).congr' ?_
    filter_upwards [hsm.prod_inl (𝓝 z₀)] with p hp
    exact (hasFDerivAt_strip hp v p.2).fderiv.symm

end SkeinsOnBranes
