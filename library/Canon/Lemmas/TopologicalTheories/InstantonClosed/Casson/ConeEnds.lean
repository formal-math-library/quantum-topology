/-
The signs of the bordered operator of a cone at the ends of a path of shifted Hessians.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.Cone
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Schur complement of a slightly shifted Hessian

Let `G δ` solve `(L - δ) G = border` for the extended Hessian `L` of a cone.  Where `L` has a gap,
`G δ` tends to a solution at zero, so the Schur complement has for small `δ` the sign of the
corner.  Where the finite complex has `J = 0` and `R = 0` and the kernel of `L` is that of `d`,
the solution has the pole `-π Φ₀ / δ` there, and the Schur complement has for small positive `δ`
the sign of the block sum of `-Dᵗ` and `Ψ₃ π Φ₀`.

## Main results

* `FarTopology.InstantonClosed.Casson.ConeData.IsExact.eventually_det_schur_mul_pos`: with a gap.
* `FarTopology.InstantonClosed.Casson.ConeData.IsExact.eventually_det_schur_mul_pos_of_kernel`:
  with the kernel of `d`.
-/

noncomputable section

open Set Filter
open scoped RealInnerProductSpace Topology

namespace FarTopology.InstantonClosed.Casson

/-- A map with an inner transpose, into a finite-dimensional space, is continuous. -/
theorem continuous_of_inner_transpose {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (Ψ : V →ₗ[ℝ] F)
    (Φ : F →ₗ[ℝ] V) (h : ∀ b f, ⟪Ψ b, f⟫ = ⟪b, Φ f⟫) : Continuous Ψ := by
  let e := stdOrthonormalBasis ℝ F
  rw [show ⇑Ψ = fun b => ∑ i, ⟪b, Φ (e i)⟫ • e i from funext fun b => by
    conv_lhs => rw [← e.sum_repr' (Ψ b)]
    simp only [real_inner_comm (Ψ b), h]]
  exact continuous_finsetSum _ fun i _ => (continuous_id.inner continuous_const).smul
    continuous_const

/-- Determinants follow pointwise limits in finite dimension. -/
theorem tendsto_det_of_forall_tendsto {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {l : Filter ι} {T : ι → W →ₗ[ℝ] W} {T₀ : W →ₗ[ℝ] W}
    (h : ∀ x, Tendsto (fun i => T i x) l (𝓝 (T₀ x))) :
    Tendsto (fun i => LinearMap.det (T i)) l (𝓝 (LinearMap.det T₀)) := by
  classical
  let B := Module.finBasis ℝ W
  simp only [← LinearMap.det_toMatrix B]
  refine (continuous_id.matrix_det.tendsto _).comp
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_)
  simp only [LinearMap.toMatrix_apply]
  exact ((B.coord i).continuous_of_finiteDimensional.tendsto _).comp (h (B k))

/-- A vector whose image is a small multiple of itself moved by another is small. -/
theorem norm_le_of_gap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : V →ₗ[ℝ] V}
    {C δ : ℝ} {y a : V} (hgap : ‖y‖ ≤ C * ‖L y‖) (hL : L y = δ • (y + a))
    (hδ : |C| * |δ| ≤ 1 / 2) : ‖y‖ ≤ 2 * |C| * |δ| * ‖a‖ := by
  rw [hL, norm_smul, Real.norm_eq_abs] at hgap
  have h : C * (|δ| * ‖y + a‖) ≤ |C| * |δ| * (‖y‖ + ‖a‖) := by
    rw [mul_assoc |C|]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le y a) (abs_nonneg δ))
        (abs_nonneg C))
  nlinarith [norm_nonneg y, norm_nonneg a, mul_le_mul_of_nonneg_right hδ (norm_nonneg y)]

namespace ConeData

variable {V₀ V₁ F₀ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]
  {c : ConeData V₀ V₁ F₀ F₁ F₂ F₃} [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₃]

/-- The border to the finite part is continuous. -/
theorem continuous_coborder (c : ConeData V₀ V₁ F₀ F₁ F₂ F₃) : Continuous c.coborder :=
  ((continuous_of_inner_transpose c.Ψ₁ c.Φ₁ c.inner_Ψ₁).comp continuous_snd).prodMk
    ((continuous_of_inner_transpose c.Ψ₃ c.Φ₃ c.inner_Ψ₃).comp continuous_fst)

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₃] in
/-- The components of the Hessian. -/
theorem hessian_apply (c : ConeData V₀ V₁ F₀ F₁ F₂ F₃) (y : V₀ × V₁) :
    c.hessian y = (c.δ y.2, c.d y.1 + c.P y.2) := rfl

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₃] in
/-- The components of the border. -/
theorem border_apply (c : ConeData V₀ V₁ F₀ F₁ F₂ F₃) (x : F₂ × F₀) :
    c.border x = (c.Φ₀ x.2, c.Φ₂ x.1) := rfl

variable [FiniteDimensional ℝ F₀] [FiniteDimensional ℝ F₂]

/-- **Near zero with a gap**: the Schur complement of the shifted Hessian has the sign of the
corner. -/
theorem IsExact.eventually_det_schur_mul_pos (h : c.IsExact) (hT : Function.Injective c.corner)
    {C : ℝ} (hgap : ∀ y, ‖y‖ ≤ C * ‖c.hessian y‖) {G₀ : F₂ × F₀ →ₗ[ℝ] V₀ × V₁}
    (hG₀ : ∀ x, c.hessian (G₀ x) = c.border x) {G : ℝ → F₂ × F₀ →ₗ[ℝ] V₀ × V₁}
    (hG : ∀ᶠ δ in 𝓝 0, ∀ x, c.hessian (G δ x) - δ • G δ x = c.border x)
    (θ : (F₁ × F₃) ≃ₗ[ℝ] F₂ × F₀) :
    ∀ᶠ δ in 𝓝 0, 0 < LinearMap.det (θ.toLinearMap ∘ₗ c.schur (G δ) 1) *
      LinearMap.det (θ.toLinearMap ∘ₗ c.corner) := by
  refine Filter.Tendsto.eventually (p := fun u : ℝ => 0 < u)
    (((tendsto_det_of_forall_tendsto (T₀ := θ.toLinearMap ∘ₗ c.schur G₀ 1) fun x => ?_)).mul
      tendsto_const_nhds) (eventually_gt_nhds (h.det_schur_mul_pos hG₀ hT θ))
  refine (θ.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp ?_
  simp only [schur, one_pow, one_smul, LinearMap.sub_apply, LinearMap.comp_apply]
  refine tendsto_const_nhds.sub ((c.continuous_coborder.tendsto _).comp ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : ∀ᶠ δ in 𝓝 (0 : ℝ), |C| * |δ| ≤ 1 / 2 :=
    ((continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)).eventually
      (eventually_le_nhds (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (((continuous_const.mul continuous_abs).mul continuous_const).tendsto' 0 0
      (by simp : (2 * |C|) * |(0 : ℝ)| * ‖G₀ x‖ = 0))
  filter_upwards [hG, hs] with δ hδG hδ
  refine norm_le_of_gap (hgap _) ?_ hδ
  rw [map_sub, hG₀, ← hδG x, sub_sub_cancel, sub_add_cancel]

variable {π : V₀ →ₗ[ℝ] V₀} (hπd : ∀ γ, c.d (π γ) = 0) (hπ : ∀ γ, c.d γ = 0 → π γ = γ)

include hπd hπ in
/-- **Near zero with the kernel of `d`**: for small positive shifts the Schur complement has the
sign of the block sum of `-Dᵗ` and the pairing of the constants. -/
theorem IsExact.eventually_det_schur_mul_pos_of_kernel (h : c.IsExact) (hJ : c.J = 0)
    (hR : c.R = 0) (hDt : Function.Injective c.Dt)
    (hπs : ∀ γ γ', ⟪π γ, γ'⟫ = ⟪γ, π γ'⟫) {C : ℝ}
    (hgap : ∀ y, π y.1 = 0 → ‖y‖ ≤ C * ‖c.hessian y‖) {G₀ : F₂ × F₀ →ₗ[ℝ] V₀ × V₁}
    (hG₀ : ∀ x, c.hessian (G₀ x) = c.border x - (π (c.Φ₀ x.2), 0))
    (hG₀π : ∀ x, π (G₀ x).1 = 0) {G : ℝ → F₂ × F₀ →ₗ[ℝ] V₀ × V₁}
    (hG : ∀ᶠ δ in 𝓝[>] 0, ∀ x, c.hessian (G δ x) - δ • G δ x = c.border x)
    (θ : (F₁ × F₃) ≃ₗ[ℝ] F₂ × F₀) :
    ∀ᶠ δ in 𝓝[>] 0, 0 < LinearMap.det (θ.toLinearMap ∘ₗ c.schur (G δ) 1) *
      LinearMap.det (θ.toLinearMap ∘ₗ (-c.Dt).prodMap (c.Ψ₃ ∘ₗ π ∘ₗ c.Φ₀)) := by
  -- the solution of the second degree has no function part
  have hγ₀ : ∀ g, (G₀ (g, 0)).1 = 0 ∧ c.δ (G₀ (g, 0)).2 = 0 ∧
      c.P (G₀ (g, 0)).2 = c.Φ₂ g := fun g => by
    have e := hG₀ (g, 0)
    simp only [hessian_apply, border_apply, map_zero, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
      sub_zero] at e
    have hd : c.d (G₀ (g, 0)).1 = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 1 [eq_sub_of_add_eq e.2]
      rw [inner_sub_left, c.inner_P, c.P_d, inner_zero_right, sub_zero, ← c.inner_δ, c.δ_Φ₂, hR,
        LinearMap.zero_apply, map_zero, inner_zero_left]
    exact ⟨(hπ _ hd).symm.trans (hG₀π _), e.1, by simpa [hd] using e.2⟩
  -- the limit of the scaled complements, and its homotopy to the block sum
  set b₀ : F₂ →ₗ[ℝ] F₁ :=
    c.Ψ₁ ∘ₗ LinearMap.snd ℝ V₀ V₁ ∘ₗ G₀ ∘ₗ LinearMap.inl ℝ F₂ F₀ with hb₀
  set T : ℝ → F₂ × F₀ →ₗ[ℝ] F₁ × F₃ := fun ε =>
    (-c.Dt - ε ^ 2 • b₀).prodMap (c.Ψ₃ ∘ₗ π ∘ₗ c.Φ₀) with hTdef
  have hTi : ∀ ε, Function.Injective (T ε) := fun ε => by
    refine (injective_iff_map_eq_zero _).2 fun ⟨g, f⟩ e => ?_
    simp only [hTdef, LinearMap.prodMap_apply, Prod.mk_eq_zero, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply] at e
    obtain ⟨eg, ef⟩ := e
    have hf : f = 0 := by
      have hd : c.d (c.Φ₀ f) = 0 := by rw [c.d_Φ₀, hJ, LinearMap.zero_apply, map_zero]
      rw [hπ _ hd] at ef
      exact h.bottom f (h.top _ hd ef) (by rw [hJ, LinearMap.zero_apply])
    subst hf
    rcases eq_or_ne ε 0 with rfl | hε
    · rw [zero_pow two_ne_zero, zero_smul, sub_zero, neg_eq_zero] at eg
      exact Prod.ext (hDt (eg.trans (map_zero _).symm)) rfl
    · obtain ⟨-, h0, hP⟩ := hγ₀ g
      have e0 : c.bordered ε ((0, -(ε • (G₀ (g, 0)).2)), (g, 0)) = 0 := by
        rw [bordered_apply]
        simp only [map_neg, map_smul, map_zero, h0, hP, hR, LinearMap.zero_apply, smul_zero,
          neg_zero, add_zero, zero_add, sub_zero, neg_add_cancel, Prod.mk_zero_zero,
          Prod.mk_eq_zero, and_true, true_and]
        rw [← eg, smul_neg, smul_smul, ← pow_two, hb₀]
        simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.snd_apply]
        abel
      exact (Prod.ext_iff.1 ((h.injective_bordered hε) (e0.trans (map_zero _).symm))).2
  have hpos : 0 < LinearMap.det (θ.toLinearMap ∘ₗ T 1) *
      LinearMap.det (θ.toLinearMap ∘ₗ (-c.Dt).prodMap (c.Ψ₃ ∘ₗ π ∘ₗ c.Φ₀)) := by
    let φ : ℝ → ℝ := fun ε => LinearMap.det (θ.toLinearMap ∘ₗ T ε)
    have hφ : Continuous φ := continuous_iff_continuousAt.2 fun ε =>
      tendsto_det_of_forall_tendsto fun x =>
        (θ.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
          ((Continuous.prodMk (by
            simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply]
            fun_prop)
            continuous_const).tendsto ε)
    have hne : ∀ ε, φ ε ≠ 0 := fun ε => (LinearMap.isUnit_det _
      ((LinearMap.isUnit_iff_ker_eq_bot _).2
        (LinearMap.ker_eq_bot.2 (θ.injective.comp (hTi ε))))).ne_zero
    rw [show (-c.Dt).prodMap (c.Ψ₃ ∘ₗ π ∘ₗ c.Φ₀) = T 0 by simp [hTdef]]
    by_contra hle
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one hφ.continuousOn ⟨h2, h1⟩
      exact hne x hx
    · obtain ⟨x, -, hx⟩ := intermediate_value_Icc' zero_le_one hφ.continuousOn ⟨h1, h2⟩
      exact hne x hx
  -- scale the constants by the shift
  let S : ℝ → F₂ × F₀ →ₗ[ℝ] F₂ × F₀ := fun δ =>
    LinearMap.id.prodMap (δ • LinearMap.id)
  have hS : ∀ δ : ℝ, LinearMap.det (S δ) = δ ^ Module.finrank ℝ F₀ := fun δ => by
    simp [S, LinearMap.det_prodMap]
  have hππ : ∀ γ, π (π γ) = π γ := fun γ => hπ _ (hπd γ)
  have hπδ : ∀ b, π (c.δ b) = 0 := fun b => by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hπs, hππ, c.inner_δ, hπd, inner_zero_right]
  have hlim : Tendsto (fun δ => LinearMap.det ((θ.toLinearMap ∘ₗ c.schur (G δ) 1) ∘ₗ S δ))
      (𝓝[>] 0) (𝓝 (LinearMap.det (θ.toLinearMap ∘ₗ T 1))) := by
    refine tendsto_det_of_forall_tendsto fun ⟨g, f⟩ => ?_
    have hz : Tendsto (fun δ : ℝ => G δ (g, δ • f)) (𝓝[>] 0)
        (𝓝 (G₀ (g, 0) - (π (c.Φ₀ f), 0))) := by
      have hG₀c : Continuous fun δ : ℝ => G₀ (g, δ • f) := by
        have e : (fun δ : ℝ => G₀ (g, δ • f)) = fun δ => G₀ (g, 0) + δ • G₀ (0, f) :=
          funext fun δ => by rw [← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
            add_zero, zero_add]
        rw [e]
        fun_prop
      have h1 : Tendsto (fun δ : ℝ => G₀ (g, δ • f) - (π (c.Φ₀ f), (0 : V₁))) (𝓝[>] 0)
          (𝓝 (G₀ (g, 0) - (π (c.Φ₀ f), 0))) :=
        ((hG₀c.sub continuous_const).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      refine tendsto_sub_nhds_zero_iff.1 ?_
      have hy : Tendsto (fun δ : ℝ => G δ (g, δ • f) - (G₀ (g, δ • f) - (π (c.Φ₀ f), (0 : V₁))))
          (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |C| * |δ| ≤ 1 / 2 :=
          (((continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)).eventually
            (eventually_le_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          ((((continuous_const.mul continuous_abs).mul hG₀c.norm).tendsto' 0 0
            (by simp : (2 * |C|) * |(0 : ℝ)| * ‖G₀ (g, (0 : ℝ) • f)‖ = 0)).mono_left
              nhdsWithin_le_nhds)
        filter_upwards [hG, hs, self_mem_nhdsWithin] with δ hδG hδ hδpos
        have hδ0 : δ ≠ 0 := ne_of_gt hδpos
        set z := G δ (g, δ • f) with hzdef
        have hrow : π z.1 = -π (c.Φ₀ f) := by
          have e := congrArg (fun p : V₀ × V₁ => π p.1) (hδG (g, δ • f))
          simp only [← hzdef, hessian_apply, border_apply, Prod.fst_sub, Prod.smul_fst, map_sub,
            map_smul, hπδ] at e
          refine smul_right_injective _ hδ0 ?_
          simp only [smul_neg]
          rw [← e]
          abel
        refine norm_le_of_gap (hgap _ ?_) ?_ hδ
        · simp [hrow, hG₀π, hππ]
        · have hk : c.hessian (π (c.Φ₀ f), 0) = 0 := by simp [hessian_apply, hπd]
          have e := eq_add_of_sub_eq (hδG (g, δ • f))
          rw [← hzdef] at e
          have hp : ((π (c.Φ₀ (δ • f)), 0) : V₀ × V₁) = δ • (π (c.Φ₀ f), 0) := by simp
          rw [map_sub, map_sub, hk, sub_zero, hG₀, hp, e]
          simp only [smul_add, smul_sub]
          abel
      have hsum := hy.add (tendsto_sub_nhds_zero_iff.2 h1)
      rw [add_zero] at hsum
      exact hsum.congr fun δ => by abel
    simp only [LinearMap.comp_apply, S, LinearMap.prodMap_apply, LinearMap.id_apply,
      LinearMap.smul_apply, schur, one_pow, one_smul, LinearMap.sub_apply]
    refine (θ.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp ?_
    have hc : c.corner (g, 0) = (-c.Dt g, 0) := by simp [corner, hR]
    have hcont : Tendsto (fun δ : ℝ => c.corner (g, δ • f)) (𝓝[>] 0) (𝓝 (c.corner (g, 0))) :=
      ((c.corner.continuous_of_finiteDimensional.comp (by fun_prop :
        Continuous fun δ : ℝ => (g, δ • f))).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    convert hcont.sub ((c.continuous_coborder.tendsto _).comp hz) using 2
    · rfl
    · obtain ⟨h0, -, -⟩ := hγ₀ g
      simp only [hTdef, hb₀, hc, one_pow, one_smul]
      ext <;> simp [coborder, h0]
  have hev := (hlim.mul (tendsto_const_nhds
    (x := LinearMap.det (θ.toLinearMap ∘ₗ (-c.Dt).prodMap (c.Ψ₃ ∘ₗ π ∘ₗ c.Φ₀))))).eventually
      (eventually_gt_nhds hpos)
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ hδpos
  rw [LinearMap.det_comp, hS, mul_right_comm] at hδ
  exact (mul_pos_iff_of_pos_right (pow_pos hδpos _)).1 hδ

end ConeData

end FarTopology.InstantonClosed.Casson

end
