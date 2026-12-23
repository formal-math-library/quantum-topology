/-
Points on a line across a surface.
-/
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisTangent
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscPoint

/-!
# Points on a line across a surface

Let `Ψ` and `Ψ'` be coordinates along a surface in the product of the line with a three-manifold,
about the same point. If points on a line across the surface lie at distances `δ n ζ` from it, then
the vector `ζ` is a multiple of the direction of the line, up to vectors tangent to the surface. So
it is not the direction of time, unless this is in the span of the line and the tangent plane.

## Main results

* `SeibergWitten.VortexPosition.IsAxisChart.exists_curveDeriv_eq`: the tangent plane.
* `SeibergWitten.VortexPosition.IsAxisChart.exists_change`: changes of coordinates along a surface.
* `SeibergWitten.VortexPosition.IsAxisChart.eq_zero_of_eventually`: points on a line.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Function Manifold Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ} {K K' : ℝ}
  {Z' : Set (ℝ × Y)} {Ψ Ψ' : ℂ × ℂ → ℝ × Y} {J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- **The axis of coordinates** along an immersed surface is tangent to it. -/
theorem IsAxisChart.exists_curveDeriv_eq (h : IsAxisChart he v K Z' Ψ J) {u : Parametrisation Y}
    {z : u.Domain} (hu : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map z)
    (hi : Injective (curveDeriv u z)) (h0 : Ψ 0 = u.map z) (hZ : ∀ᶠ w in 𝓝 z, u.map w ∈ Z')
    (c : ℂ) : ∃ a, curveDeriv u z a = boxDeriv Ψ 0 (c, 0) := by
  have hb : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  obtain ⟨Θ, h1, h2⟩ := h.isBox.exists_inverse isOpen_ball
  have h3 : Ψ '' ball 0 2 ∈ 𝓝 (u.map z) := by
    rw [← h0, ← h.isBox.map_nhds isOpen_ball hb]
    exact image_mem_map (isOpen_ball.mem_nhds hb)
  have h4 : ∀ᶠ w in 𝓝 z, (Ψ ∘ Θ ∘ u.map) w = u.map w ∧ (Θ (u.map w)).2 = 0 := by
    filter_upwards [hu.continuousAt.preimage_mem_nhds h3, hZ] with w hw hwZ
    obtain ⟨y, hy, hyw⟩ := hw
    rw [← hyw] at hwZ
    simp only [Function.comp, ← hyw, h2 hy]
    exact ⟨trivial, (h.mem_iff y hy).1 hwZ⟩
  have h5 : (Θ ∘ u.map) z = 0 := by
    rw [Function.comp, ← h0, h2 hb]
  have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (Θ ∘ u.map) z :=
    ((h1.contMDiffAt h3).comp z hu).mdifferentiableAt (by simp)
  have h7 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ ((Θ ∘ u.map) z) := by
    rw [h5]
    exact (h.isBox.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hb)).mdifferentiableAt (by simp)
  let L : ℂ →L[ℝ] ℂ × ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (Θ ∘ u.map) z
  have h8 (a : ℂ) : curveDeriv u z a = boxDeriv Ψ 0 (L a) := by
    have h8 := DFunLike.congr_fun (mfderiv_comp z h7 h6) a
    rw [EventuallyEq.mfderiv_eq (h4.mono fun w hw => hw.1)] at h8
    refine (pairDeriv_eq_mfderiv (hu.mdifferentiableAt (by simp)) a).trans (h8.trans ?_)
    rw [← h5]
    exact (boxDeriv_eq_mfderiv h7 (L a)).symm
  have h9 (a : ℂ) : (L a).2 = 0 := by
    have h9 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => (Θ (u.map w)).2) z = _ :=
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt.comp z h6.hasMFDerivAt).mfderiv
    rw [EventuallyEq.mfderiv_eq (h4.mono fun w hw => hw.2), mfderiv_const] at h9
    exact (DFunLike.congr_fun h9 a).symm
  have h10 : Surjective ((LinearMap.fst ℝ ℂ ℂ).comp (L : ℂ →ₗ[ℝ] ℂ × ℂ)) := by
    refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
    refine (injective_iff_map_eq_zero _).1 hi a ?_
    rw [h8, show L a = 0 from Prod.ext ha (h9 a), map_zero]
  obtain ⟨a, rfl⟩ := h10 c
  exact ⟨a, (h8 a).trans (congrArg _ (Prod.ext rfl (h9 a)))⟩

/-- **Changes of coordinates** along a surface. -/
theorem IsAxisChart.exists_change (h : IsAxisChart he v K Z' Ψ J)
    (h' : IsAxisChart he v K' Z' Ψ' J') (h0 : Ψ 0 = Ψ' 0) :
    ∃ (G : ℂ × ℂ → ℂ × ℂ) (M : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ), G 0 = 0 ∧
      HasFDerivAt G (M : ℂ × ℂ →L[ℝ] ℂ × ℂ) 0 ∧ (∀ᶠ x in 𝓝 0, Ψ' (G x) = Ψ x) ∧
      (∀ x, boxQuaternion he Ψ' 0 (M x) = boxQuaternion he Ψ 0 x) ∧ ∀ a, (M.symm (a, 0)).2 = 0 := by
  have hb : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  obtain ⟨G, hG0, h1⟩ := h.isBox.exists_change isOpen_ball h'.isBox isOpen_ball hb hb h0
  obtain ⟨h2, -, h3, h4, h5, -⟩ := h1.self_of_nhds
  let M : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ G 0 : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) h5).toContinuousLinearEquiv
  have hM (x : ℂ × ℂ) : boxQuaternion he Ψ' 0 (M x) = boxQuaternion he Ψ 0 x := by
    refine boxQuaternion_eq_of_boxDeriv_eq h0.symm ?_
    rw [h4, hG0]
    rfl
  refine ⟨G, M, hG0, (h2.differentiableAt (by simp)).hasFDerivAt, h1.mono fun x hx => hx.2.2.1, hM,
    fun c => ?_⟩
  obtain ⟨a, ha⟩ := h.exists_eq_of_graph h'.isBox isOpen_ball (f := fun _ => 0) (x := 0) hb h0
    (differentiableAt_const _) (((isOpen_ball.preimage (by fun_prop :
      Continuous fun y : ℂ => (y, (0 : ℂ)))).eventually_mem hb).mono fun y hy =>
        (h'.mem_iff _ hy).2 rfl) c
  have h6 := h.norm_le 0 hb (M.symm (c, 0) - (a, 0))
  rw [map_sub, ← hM, M.apply_symm_apply, ha] at h6
  have h7 : M.symm (c, 0) - (a, 0) = 0 := by
    simpa [Prod.mk_zero_zero] using h6
  exact congrArg Prod.snd (sub_eq_zero.1 h7)

/-- **Points on a line across a surface**: if they are at distances `δ n ζ` from it, then the normal
vector `ζ` is not the direction of time. -/
theorem IsAxisChart.eq_zero_of_eventually (h : IsAxisChart he v K Z' Ψ J)
    (h' : IsAxisChart he v K' Z' Ψ' J') (h0 : Ψ 0 = Ψ' 0) {x₁ : ℂ}
    (hx₁ : ∀ (s t : ℝ) (c : ℂ), boxQuaternion he Ψ 0 (c, t * x₁) = s → s = 0 ∧ t = 0)
    {t δ : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hδ : ∀ᶠ n in atTop, 0 < δ n) {ζ : ℂ}
    (hζ : ∀ ε > 0, ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 0, Ψ' x.2 = Ψ (0, t x.1 * x₁) →
      ‖x.2.2 - δ x.1 * ζ‖ ≤ ε * δ x.1) {a : ℂ} {c : ℝ}
    (hc : boxQuaternion he Ψ' 0 (a, ζ) = c) : c = 0 := by
  obtain ⟨G, M, hG0, hG, hΨG, hM, hM0⟩ := h.exists_change h' h0
  have hx0 : x₁ ≠ 0 := fun h => one_ne_zero (hx₁ 0 1 0 (by simp [h, Prod.mk_zero_zero])).2
  obtain ⟨A, hA⟩ : ∃ A, A = (M (0, x₁)).2 := ⟨_, rfl⟩
  have hA0 : A ≠ 0 := fun h => hx0 <| by
    have h1 := hM0 (M (0, x₁)).1
    rwa [show ((M (0, x₁)).1, (0 : ℂ)) = M (0, x₁) from Prod.ext rfl (by rw [← hA, h]),
      M.symm_apply_apply] at h1
  -- the points in the coordinates `Ψ'`
  have h1 : HasDerivAt (fun t : ℝ => ((0 : ℂ), (t : ℂ) * x₁)) (0, x₁) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk (ofRealCLM.hasDerivAt.mul_const x₁)
    simpa using h1
  have h2 : Tendsto (fun n => ((0 : ℂ), (t n : ℂ) * x₁)) atTop (𝓝 0) := by
    have h2 := h1.continuousAt.tendsto.comp ht
    simpa [Function.comp_def, Prod.mk_zero_zero] using h2
  have h3 : HasDerivAt (fun t : ℝ => (G (0, (t : ℂ) * x₁)).2) A 0 := by
    have h3 : HasFDerivAt G (M : ℂ × ℂ →L[ℝ] ℂ × ℂ) ((0 : ℂ), ((0 : ℝ) : ℂ) * x₁) := by
      simpa [Prod.mk_zero_zero] using hG
    have h4 := h3.comp_hasDerivAt (0 : ℝ) h1
    rw [hA]
    exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  have h4 : (fun n => (G (0, (t n : ℂ) * x₁)).2 - t n • A) =o[atTop] t := by
    have h4 := (hasDerivAt_iff_isLittleO.1 h3).comp_tendsto ht
    simpa [Function.comp_def, hG0, Prod.mk_zero_zero] using h4
  have h5 : (fun n => (G (0, (t n : ℂ) * x₁)).2 - δ n • ζ) =o[atTop] δ := by
    refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
    have h5 : Tendsto (fun n => G (0, (t n : ℂ) * x₁)) atTop (𝓝 0) := by
      have h5 := hG.continuousAt.tendsto.comp h2
      rwa [hG0] at h5
    filter_upwards [(tendsto_id.prodMk h5).eventually (hζ ε hε), h2.eventually hΨG, hδ]
      with n h6 h7 h8
    rw [Real.norm_of_nonneg h8.le, real_smul]
    exact h6 h7
  -- so `ζ` is a real multiple of `A`
  have h6 : (fun n => δ n • ζ) =O[atTop] δ :=
    .of_bound ‖ζ‖ (.of_forall fun n => (norm_smul _ _).trans_le (mul_comm _ _).le)
  have h7 : (fun n => (G (0, (t n : ℂ) * x₁)).2) =O[atTop] δ := by
    simpa using h5.isBigO.add h6
  have h8 : t =O[atTop] fun n => t n • A :=
    .of_bound ‖A‖⁻¹ (.of_forall fun n => by
      rw [norm_smul, mul_comm ‖t n‖, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hA0)])
  have h9 : t =O[atTop] δ := by
    have h9 := (h4.neg_left.trans_isBigO h8).right_isBigO_sub
    simp only [neg_sub, sub_sub_cancel] at h9
    exact h8.trans (h9.trans h7)
  have h10 := (h5.sub (h4.trans_isBigO h9)).tendsto_inv_smul_nhds_zero
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ, τ • A = ζ := by
    have h11 : Tendsto (fun n => ((δ n)⁻¹ * t n) • A) atTop (𝓝 ζ) := by
      rw [← zero_add ζ]
      refine (h10.add_const ζ).congr' ?_
      filter_upwards [hδ] with n hn
      rw [sub_sub_sub_cancel_left, smul_sub, smul_smul, inv_smul_smul₀ hn.ne', sub_add_cancel]
    exact Submodule.mem_span_singleton.1 ((Submodule.closed_of_finiteDimensional
      (Submodule.span ℝ {A})).mem_of_tendsto h11 (.of_forall fun n =>
        Submodule.mem_span_singleton.2 ⟨_, rfl⟩))
  obtain ⟨b, hb⟩ : ∃ b, M (b, 0) = (a - τ • (M (0, x₁)).1, 0) := by
    refine ⟨(M.symm (a - τ • (M (0, x₁)).1, 0)).1, ?_⟩
    rw [show ((M.symm (a - τ • (M (0, x₁)).1, 0)).1, (0 : ℂ)) =
      M.symm (a - τ • (M (0, x₁)).1, 0) from Prod.ext rfl (hM0 _).symm, M.apply_symm_apply]
  refine (hx₁ c τ b ?_).1
  rw [← hM, ← hc]
  congr 1
  have h11 : (b, (τ : ℂ) * x₁) = (b, 0) + τ • ((0 : ℂ), x₁) := by ext <;> simp
  rw [h11, map_add, map_smul, hb]
  ext <;> simp [hA]

end SeibergWitten.VortexPosition
