/-
The flow of a time-dependent holomorphic vector field near a point where it vanishes to second
order.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The flow of a holomorphic vector field with parameters

Let `v t`, `0 ≤ t ≤ 1`, be holomorphic vector fields on an open subset of a complex Banach space
`E`, depending continuously on `t` together with their derivatives, and suppose that they vanish
with their derivatives at a point `x₀`. Near `x₀` their solutions exist up to time `1`, are
unique, depend holomorphically on the initial point, satisfy the equation of variations and do
not move the common zeros of the fields. A parameter is a coordinate of `E` with zero velocity.

The solutions are the zeros of `γ ↦ γ - ∫₀ v (s, γ s) ds - x` on `C([0, 1], E)`, and the
derivative of this map at the constant path `x₀` is the identity, so they are given by the
inverse function theorem.

## Main results

* `FarTopology.SkeinFloer.exists_flow`
-/

open Set Filter Topology Metric Function
open scoped Interval

noncomputable section

namespace FarTopology.SkeinFloer

section Substitute

variable {K X G : Type*} [PseudoMetricSpace K] [CompactSpace K] [PseudoMetricSpace X]
  [NormedAddCommGroup G]

/-- A function continuous along a path from a compact space is uniformly continuous along it. -/
private theorem exists_forall_dist_lt {w : K × X → G} {γ : C(K, X)}
    (hw : ∀ t, ContinuousAt w (t, γ t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t y, dist y (γ t) < δ → dist (w (t, y)) (w (t, γ t)) < ε := by
  have hK : IsCompact (range fun t => (t, γ t)) := isCompact_range (by fun_prop)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt w (forall_mem_range.2 fun t => hw t)
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun t y hy => ?_⟩
  have := h (a := (t, γ t)) (b := (t, y)) (by simpa [Prod.dist_eq, dist_comm, hδ] using hy)
    (mem_range_self t)
  rwa [dist_comm]

/-- The composition of a path with a function of time and place. -/
private def substitute (w : K × X → G) (γ : C(K, X)) : C(K, G) :=
  open Classical in
  if h : Continuous fun t => w (t, γ t) then ⟨fun t => w (t, γ t), h⟩ else 0

omit [CompactSpace K] in
private theorem substitute_apply {w : K × X → G} {γ : C(K, X)}
    (hw : ∀ t, ContinuousAt w (t, γ t)) (t : K) : substitute w γ t = w (t, γ t) := by
  have h : Continuous fun t => w (t, γ t) := continuous_iff_continuousAt.2 fun t =>
    (hw t).comp (f := fun t => (t, γ t)) (by fun_prop)
  simp [substitute, dif_pos h]

/-- Composition with a function continuous near a path is continuous at this path. -/
private theorem continuousAt_substitute {w : K × X → G} {γ : C(K, X)}
    (hw : ∀ᶠ γ' in 𝓝 γ, ∀ t, ContinuousAt w (t, γ' t)) : ContinuousAt (substitute w) γ := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_forall_dist_lt hw.self_of_nhds (half_pos hε)
  filter_upwards [hw, Metric.ball_mem_nhds γ hδ] with γ' hγ' hd
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun t => ?_) (half_lt_self hε)
  rw [substitute_apply hγ', substitute_apply hw.self_of_nhds]
  exact (h t _ ((ContinuousMap.dist_apply_le_dist t).trans_lt hd)).le

end Substitute

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped unitInterval

/-- The projection of the line to the unit interval. -/
private abbrev proj : ℝ → I := Set.projIcc (0 : ℝ) 1 zero_le_one

/-- Pointwise application of a path of operators to a path. -/
private def pointwise : C(I, E →L[ℂ] E) →L[ℂ] C(I, E) →L[ℂ] C(I, E) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun (A : C(I, E →L[ℂ] E)) (f : C(I, E)) =>
        (⟨fun t => A t (f t), by fun_prop⟩ : C(I, E)))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp))
    1 fun A f => (ContinuousMap.norm_le _ (by positivity)).2 fun t => by
      rw [one_mul]
      exact ((A t).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm t) (f.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg A))

private theorem pointwise_apply (A : C(I, E →L[ℂ] E)) (f : C(I, E)) (t : I) :
    pointwise A f t = A t (f t) := rfl

variable [CompleteSpace E]

/-- The integral of a path from time `0`. -/
private def primitive : C(I, E) →L[ℂ] C(I, E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => ∫ s in (0 : ℝ)..t, f (proj s),
        (intervalIntegral.continuous_primitive
          (fun a b => (f.continuous.comp continuous_projIcc).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun f g => by
        ext t
        exact intervalIntegral.integral_add ((f.continuous.comp
          continuous_projIcc).intervalIntegrable _ _)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := fun c f => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 fun f => (ContinuousMap.norm_le _ (by positivity)).2 fun t => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        fun s _ => f.norm_coe_le_norm _).trans ?_
      rw [sub_zero, abs_of_nonneg t.2.1, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) t.2.2

omit [CompleteSpace E] in
private theorem primitive_apply (f : C(I, E)) (t : I) :
    primitive f t = ∫ s in (0 : ℝ)..t, f (proj s) := rfl

/-- A path which is a constant plus an integral solves the differential equation. -/
private theorem hasDerivWithinAt_of_eq {γ f : C(I, E)} {x : E}
    (h : γ = ContinuousMap.const I x + primitive f) :
    γ (proj 0) = x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => γ (proj s)) (f (proj t)) (Icc 0 1) t := by
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, γ (proj s) = x + ∫ r in (0 : ℝ)..s, f (proj r) := fun s hs => by
    rw [show proj s = ⟨s, hs⟩ from projIcc_of_mem _ hs, h]
    rfl
  refine ⟨by simpa using heq 0 ⟨le_rfl, zero_le_one⟩, fun t ht => ?_⟩
  have hd := (show Continuous fun s => f (proj s) from
    f.continuous.comp continuous_projIcc).integral_hasStrictDerivAt 0 t
  exact ((hd.hasDerivAt.const_add x).hasDerivWithinAt).congr heq (heq t ht)

set_option synthInstance.maxHeartbeats 80000 in
/-- **The flow.** Near a point where holomorphic fields `v t` and their derivatives vanish, the
solutions up to time `1` exist, are unique, holomorphic in the initial point with derivatives
solving the equation of variations, and constant at the common zeros of the fields. -/
theorem exists_flow {v : ℝ → E → E} {v' : ℝ → E → E →L[ℂ] E} {U : Set E} (hU : IsOpen U)
    {x₀ : E} (hx₀ : x₀ ∈ U) (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, HasFDerivAt (v t) (v' t x) x)
    (hvc : ContinuousOn (uncurry v) (Icc 0 1 ×ˢ U))
    (hv'c : ContinuousOn (uncurry v') (Icc 0 1 ×ˢ U))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, v t x₀ = 0) (h0' : ∀ t ∈ Icc (0 : ℝ) 1, v' t x₀ = 0) :
    ∃ (W V : Set E) (φ : ℝ → E → E), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ V ∧ IsOpen V ∧ V ⊆ U ∧
      ContinuousOn (uncurry φ) (Icc 0 1 ×ˢ W) ∧
      (∀ x ∈ W, φ 0 x = x) ∧ (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (φ t) W V) ∧
      (∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => φ s x) (v t (φ t x)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (φ t) W) ∧
      (∀ x ∈ W, ∀ h : E, fderiv ℂ (φ 0) x h = h ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => fderiv ℂ (φ s) x h)
          (v' t (φ t x) (fderiv ℂ (φ t) x h)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, φ t x₀ = x₀ ∧ fderiv ℂ (φ t) x₀ = ContinuousLinearMap.id ℂ E) ∧
      (∀ x ∈ W, ∀ γ : ℝ → E, ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) V → γ 0 = x →
        (∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt γ (v t (γ t)) (Ici t) t) →
        EqOn γ (fun t => φ t x) (Icc 0 1)) ∧
      ∀ x ∈ W, (∀ t ∈ Icc (0 : ℝ) 1, v t x = 0) → ∀ t ∈ Icc (0 : ℝ) 1, φ t x = x := by
  classical
  let w : I × E → E := fun p => v p.1 p.2
  let w' : I × E → E →L[ℂ] E := fun p => v' p.1 p.2
  have hmap : MapsTo (fun p : I × E => ((p.1 : ℝ), p.2)) (univ ×ˢ U) (Icc 0 1 ×ˢ U) :=
    fun p hp => ⟨p.1.2, hp.2⟩
  have hw : ∀ t : I, ∀ y ∈ U, ContinuousAt w (t, y) := fun t y hy =>
    (hvc.comp (Continuous.continuousOn (by fun_prop)) hmap).continuousAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hy⟩)
  have hw' : ∀ t : I, ∀ y ∈ U, ContinuousAt w' (t, y) := fun t y hy =>
    (hv'c.comp (Continuous.continuousOn (by fun_prop)) hmap).continuousAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hy⟩)
  let 𝒰 : Set C(I, E) := {γ | MapsTo γ univ U}
  have h𝒰 : IsOpen 𝒰 := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU
  -- the equation, and its derivative
  let F : C(I, E) → C(I, E) := fun γ => γ - primitive (substitute w γ)
  let F' : C(I, E) → C(I, E) →L[ℂ] C(I, E) := fun γ =>
    ContinuousLinearMap.id ℂ _ - primitive.comp (pointwise (substitute w' γ))
  have hN : ∀ γ ∈ 𝒰, HasFDerivAt (substitute w) (pointwise (substitute w' γ)) γ := by
    intro γ hγ
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
    obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_dist_lt (fun t => hw' t _ (hγ (mem_univ t))) hc
    obtain ⟨δ₂, hδ₂, h₂⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open hU
      (range_subset_iff.2 fun t => hγ (mem_univ t))
    filter_upwards [h𝒰.mem_nhds hγ, ball_mem_nhds γ (lt_min hδ₁ hδ₂)] with γ' hγ' hd
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    simp only [ContinuousMap.sub_apply, pointwise_apply,
      substitute_apply (fun t => hw t _ (hγ (mem_univ t))),
      substitute_apply (fun t => hw t _ (hγ' (mem_univ t))),
      substitute_apply (fun t => hw' t _ (hγ (mem_univ t)))]
    have hball : ball (γ t) (min δ₁ δ₂) ⊆ U := fun y hy =>
      h₂ (mem_thickening_iff.2 ⟨γ t, mem_range_self t, (lt_min_iff.1 (mem_ball.1 hy)).2⟩)
    refine ((convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le' (C := c)
      (fun y hy => (hv t t.2 y (hball hy)).hasFDerivWithinAt)
      (fun y hy => ?_) (mem_ball_self (lt_min hδ₁ hδ₂))
      (mem_ball.2 ((ContinuousMap.dist_apply_le_dist t).trans_lt hd))).trans ?_
    · rw [← dist_eq_norm]
      exact (h₁ t y (lt_min_iff.1 (mem_ball.1 hy)).1).le
    · exact mul_le_mul_of_nonneg_left ((γ' - γ).norm_coe_le_norm t) hc.le
  have hF : ∀ γ ∈ 𝒰, HasFDerivAt F (F' γ) γ := fun γ hγ =>
    (hasFDerivAt_id γ).sub ((primitive (E := E)).hasFDerivAt.comp γ (hN γ hγ))
  have hF'c : ∀ γ ∈ 𝒰, ContinuousAt F' γ := fun γ hγ => by
    have h1 : ContinuousAt (substitute w') γ := continuousAt_substitute
      ((h𝒰.eventually_mem hγ).mono fun γ' h t => hw' t _ (h (mem_univ t)))
    have h2 : Continuous fun A : C(I, E →L[ℂ] E) =>
        ContinuousLinearMap.id ℂ C(I, E) - primitive.comp (pointwise A) :=
      continuous_const.sub (continuous_const.clm_comp pointwise.continuous)
    exact h2.continuousAt.comp h1
  -- at the constant path
  set c₀ : C(I, E) := ContinuousMap.const I x₀
  have hc₀ : c₀ ∈ 𝒰 := fun t _ => hx₀
  have hw₀ : substitute w c₀ = 0 := by
    ext t
    rw [substitute_apply fun t => hw t _ hx₀]
    exact h0 t t.2
  have hw₀' : substitute w' c₀ = 0 := by
    ext t : 1
    rw [substitute_apply fun t => hw' t _ hx₀]
    exact h0' t t.2
  have hF₀ : F c₀ = c₀ := by simp [F, hw₀]
  have hF'₀ : F' c₀ = ContinuousLinearMap.id ℂ _ := by
    simp only [F', hw₀', map_zero, ContinuousLinearMap.comp_zero, sub_zero]
  have hstrict : HasStrictFDerivAt F
      ((ContinuousLinearEquiv.refl ℂ C(I, E) : C(I, E) →L[ℂ] C(I, E))) c₀ := by
    have := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      ((h𝒰.eventually_mem hc₀).mono hF) (hF'c c₀ hc₀)
    rwa [hF'₀] at this
  set e := hstrict.toOpenPartialHomeomorph F with he
  have hec₀ : e.symm c₀ = c₀ := by
    conv_lhs => rw [← hF₀]
    exact e.left_inv hstrict.mem_toOpenPartialHomeomorph_source
  -- the neighbourhood in which the derivative is invertible and the fields are contracting
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_forall_dist_lt (γ := c₀) (fun t => hw' t _ hx₀) one_pos
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set V := ball x₀ (min r₁ r₂) with hV
  have hVU : V ⊆ U := fun y hy => hr₂' (ball_subset_ball (min_le_right _ _) hy)
  have hLip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith 1 (v t) V := fun t ht =>
    (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y hy => (hv t ht y (hVU hy)).hasFDerivWithinAt) fun y hy => by
        have := hr₁' ⟨t, ht⟩ y ((mem_ball.1 hy).trans_le (min_le_left _ _))
        rw [dist_eq_norm, show w' (⟨t, ht⟩, c₀ ⟨t, ht⟩) = 0 from h0' t ht, sub_zero] at this
        exact NNReal.coe_le_coe.1 (by simpa using this.le)
  let 𝒪 : Set C(I, E) := {γ | MapsTo γ univ V} ∩
    (𝒰 ∩ F' ⁻¹' {A | IsUnit A})
  have h𝒪 : IsOpen 𝒪 := (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_ball).inter
    (ContinuousOn.isOpen_inter_preimage (fun γ hγ => (hF'c γ hγ).continuousWithinAt) h𝒰
      (Units.isOpen (R := C(I, E) →L[ℂ] C(I, E))))
  have hc₀𝒪 : c₀ ∈ 𝒪 := ⟨fun t _ => mem_ball_self (lt_min hr₁ hr₂), hc₀, by
    simp only [mem_preimage, mem_ofPred_eq, hF'₀]
    exact isUnit_one⟩
  let cst : E →L[ℂ] C(I, E) := ContinuousLinearMap.const ℂ I
  let W : Set E := cst ⁻¹' (e.target ∩ e.symm ⁻¹' 𝒪)
  let Γ : E → C(I, E) := fun x => e.symm (cst x)
  have hΓeq : ∀ x ∈ W, F (Γ x) = cst x := fun x hx => e.right_inv hx.1
  have hΓint : ∀ x ∈ W, Γ x = ContinuousMap.const I x + primitive (substitute w (Γ x)) :=
    fun x hx => eq_add_of_sub_eq (hΓeq x hx)
  have hW : IsOpen W := (e.symm.isOpen_inter_preimage h𝒪).preimage cst.continuous
  have hx₀W : x₀ ∈ W := ⟨(congrArg (· ∈ e.target) hF₀).mp
      hstrict.image_mem_toOpenPartialHomeomorph_target, by
    show e.symm c₀ ∈ 𝒪
    rwa [hec₀]⟩
  have hΓd : ∀ x ∈ W, ∃ B : E →L[ℂ] C(I, E), HasFDerivAt Γ B x ∧
      ∀ h, B h = ContinuousMap.const I h + primitive (pointwise (substitute w' (Γ x)) (B h)) := by
    intro x hx
    obtain ⟨-, hU', ⟨A, hA⟩⟩ := hx.2
    set Ae := ContinuousLinearEquiv.unitsEquiv ℂ C(I, E) A
    have hAe : (Ae : C(I, E) →L[ℂ] C(I, E)) = F' (Γ x) := hA
    refine ⟨(Ae.symm : C(I, E) →L[ℂ] C(I, E)).comp cst,
      (e.hasFDerivAt_symm hx.1 (hAe ▸ hF _ hU')).comp x cst.hasFDerivAt, fun h => ?_⟩
    have h2 : F' (Γ x) (Ae.symm (cst h)) = cst h := by
      rw [← hAe]
      exact Ae.apply_symm_apply _
    exact eq_add_of_sub_eq h2
  have hΓV : ∀ x ∈ W, ∀ t, Γ x t ∈ V := fun x hx t => hx.2.1 (mem_univ t)
  have hsub : ∀ x ∈ W, ∀ t, substitute w (Γ x) t = v t (Γ x t) := fun x hx t =>
    substitute_apply (fun t => hw t _ (hVU (hΓV x hx t))) t
  have hφ0 : ∀ x ∈ W, Γ x (proj 0) = x := fun x hx => (hasDerivWithinAt_of_eq (hΓint x hx)).1
  have hφd : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => Γ x (proj s)) (v t (Γ x (proj t))) (Icc 0 1) t :=
      fun x hx t ht => by
    have := (hasDerivWithinAt_of_eq (hΓint x hx)).2 t ht
    simpa only [hsub x hx, projIcc_of_mem _ ht] using this
  have hevd : ∀ (x : E) (B : E →L[ℂ] C(I, E)), HasFDerivAt Γ B x → ∀ s,
      HasFDerivAt (fun y => Γ y (proj s)) ((ContinuousMap.evalCLM ℂ (proj s)).comp B) x :=
    fun x B hB s => (ContinuousMap.evalCLM ℂ (proj s) : C(I, E) →L[ℂ] E).hasFDerivAt.comp x hB
  have huniq : ∀ x ∈ W, ∀ γ : ℝ → E, ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) V → γ 0 = x →
      (∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt γ (v t (γ t)) (Ici t) t) →
      EqOn γ (fun t => Γ x (proj t)) (Icc 0 1) := by
    intro x hx γ hγc hγV hγ0 hγ
    refine ODE_solution_unique_of_mem_Icc_right (K := 1) (s := fun _ => V)
      (fun t ht => hLip t (Ico_subset_Icc_self ht)) hγc hγ
      (fun t ht => hγV (Ico_subset_Icc_self ht))
      ((Γ x).continuous.comp continuous_projIcc).continuousOn (fun t ht => ?_)
      (fun t _ => hΓV x hx _) (hγ0.trans (hφ0 x hx).symm)
    exact (hφd x hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  refine ⟨W, V, fun t x => Γ x (proj t), hW, hx₀W, ?_, isOpen_ball, hVU, ?_, hφ0,
    fun t _ x hx => hΓV x hx _, hφd, ?_, ?_, ?_, huniq, ?_⟩
  · intro x hx
    simpa only [hφ0 x hx] using hΓV x hx (proj 0)
  · have hΓc : ContinuousOn Γ W :=
      e.symm.continuousOn.comp cst.continuous.continuousOn fun x hx => hx.1
    exact continuous_eval.comp_continuousOn ((hΓc.comp continuousOn_snd fun p hp => hp.2).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp continuous_fst).continuousOn)
  · intro t _ x hx
    obtain ⟨B, hB, -⟩ := hΓd x hx
    exact (hevd x B hB t).differentiableAt.differentiableWithinAt
  · intro x hx h
    obtain ⟨B, hB, hBeq⟩ := hΓd x hx
    have hfd : ∀ s, fderiv ℂ (fun y => Γ y (proj s)) x h = B h (proj s) := fun s => by
      rw [(hevd x B hB s).fderiv]
      rfl
    obtain ⟨h0B, hdB⟩ := hasDerivWithinAt_of_eq (hBeq h)
    refine ⟨(hfd 0).trans h0B, fun t ht => ?_⟩
    simp only [hfd]
    have := hdB t ht
    rw [pointwise_apply, substitute_apply fun t => hw' t _ (hVU (hΓV x hx t))] at this
    rw [show proj t = ⟨t, ht⟩ from projIcc_of_mem _ ht] at this ⊢
    exact this
  · intro t _
    refine ⟨congrArg (· (proj t)) hec₀, ?_⟩
    obtain ⟨B, hB, hBeq⟩ := hΓd x₀ hx₀W
    have hBc : ∀ h, B h = ContinuousMap.const I h := fun h => by
      rw [hBeq h, show Γ x₀ = c₀ from hec₀, hw₀']
      simp
    rw [(hevd x₀ B hB t).fderiv]
    ext h
    simp [hBc]
  · intro x hx hz t ht
    refine (huniq x hx (fun _ => x) continuousOn_const
      (fun _ _ => by simpa only [hφ0 x hx] using hΓV x hx (proj 0)) rfl (fun s hs => ?_) ht).symm
    simpa only [hz s (Ico_subset_Icc_self hs)] using hasDerivWithinAt_const s (Ici s) x

end FarTopology.SkeinFloer
