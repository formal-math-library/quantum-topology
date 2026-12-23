import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Product boxes over a regular value

Let `G` be a map to a vector space and `f` a function. If `G` is regular along the compact set
`C` of zeros of `G` with `0 ≤ f`, and `(G, f)` along the zeros of `f` in it, then over a small
ball the part of `0 ≤ f` near `C` is the product of `C` with the ball, with `G` as second
coordinate and the zeros of `f` over those in `C`. The coordinates are moves along flows of fields
that are carried to constant vectors by `G` and are tangent to the zeros of `f`.

## Main results

* `Canon.exists_field_mfderiv_eq_tangent`
* `Canon.exists_move`
* `Canon.exists_productBox`
* `Canon.exists_open_forall_surjective`
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : M → V} {f : M → ℝ} {W C : Set M}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The components of the differential of a pair. -/
theorem mfderiv_prod_self_apply {x : M} (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) G x)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) (u : E) :
    (show V × ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) (fun y => (G y, f y)) x u) =
      ((show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x u),
        (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x u)) := by
  have h := (hG.prodMk_space hf).hasMFDerivAt
  refine Prod.ext ?_ ?_
  · exact (DFunLike.congr_fun
      ((ContinuousLinearMap.fst ℝ V ℝ).hasMFDerivAt.comp x h).mfderiv u).symm
  · exact (DFunLike.congr_fun
      ((ContinuousLinearMap.snd ℝ V ℝ).hasMFDerivAt.comp x h).mfderiv u).symm

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ V]

/-- Near a compact set there is a field with compact support which `G` carries to a given vector
and which is tangent to the zeros of `f`. -/
theorem exists_field_mfderiv_eq_tangent (hW : IsOpen W)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ G W) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f W)
    (hC : IsCompact C) (hCW : C ⊆ W)
    (hreg : ∀ x ∈ C, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x))
    (hregf : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) (fun y => (G y, f y)) x)) (v : V) :
    ∃ (X : (y : M) → TangentSpace 𝓘(ℝ, E) y) (K V₁ : Set M),
      CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧ IsCompact K ∧
      (∀ y ∉ K, X y = 0) ∧ IsOpen V₁ ∧ C ⊆ V₁ ∧ V₁ ⊆ W ∧
      (∀ y ∈ V₁, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y (X y) = v) ∧
      ∀ y ∈ V₁, f y = 0 → ∀ᶠ z in 𝓝 y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z (X z) = (0 : ℝ) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hloc : ∀ x ∈ C, ∃ (U : Set M) (Y : (y : M) → TangentSpace 𝓘(ℝ, E) y),
      IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ CMDiff[U] ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ y ∈ U, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y (Y y) = v) ∧
      ((∀ y ∈ U, f y ≠ 0) ∨ ∀ y ∈ U, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (Y y) = (0 : ℝ)) := by
    intro x hx
    by_cases h0 : f x = 0
    · obtain ⟨U, Y, hU, hxU, hUW, hY, hYG⟩ := exists_local_field_mfderiv_eq hW
        (hG.prodMk_space hf) (hCW hx) (hregf x hx h0) ((v, 0) : V × ℝ)
      have key : ∀ y ∈ U, ((show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y (Y y)),
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (Y y))) = (v, 0) := fun y hy =>
        (mfderiv_prod_self_apply ((hG.contMDiffAt (hW.mem_nhds (hUW hy))).mdifferentiableAt (by simp))
          ((hf.contMDiffAt (hW.mem_nhds (hUW hy))).mdifferentiableAt (by simp)) (Y y)).symm.trans
          (hYG y hy)
      exact ⟨U, Y, hU, hxU, hUW, hY, fun y hy => congrArg Prod.fst (key y hy),
        Or.inr fun y hy => congrArg Prod.snd (key y hy)⟩
    · obtain ⟨U, Y, hU, hxU, hUW, hY, hYG⟩ := exists_local_field_mfderiv_eq
        (hf.continuousOn.isOpen_inter_preimage hW (isOpen_compl_singleton (x := (0 : ℝ))))
        (hG.mono inter_subset_left) ⟨hCW hx, h0⟩ (hreg x hx) v
      exact ⟨U, Y, hU, hxU, fun y hy => (hUW hy).1, hY, hYG, Or.inl fun y hy => (hUW hy).2⟩
  choose! U Y hU hxU hUW hY hYG hYf using hloc
  have hb : ∀ x ∈ C, ∃ χ : SmoothBumpFunction 𝓘(ℝ, E) x, tsupport χ ⊆ U x := fun x hx => by
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E))
      ((hU x hx).mem_nhds (hxU x hx))).ex_mem
    exact ⟨χ, hχ⟩
  choose! χ hχ using hb
  obtain ⟨s, hs⟩ := hC.elim_nhds_subcover' (fun x _ => {y | (1 : ℝ) / 2 < χ x y}) fun x hx => by
    have : (1 : ℝ) / 2 < χ x x := by rw [SmoothBumpFunction.eq_one]; norm_num
    exact (χ x).continuous.continuousAt.eventually_const_lt this |> id
  let F : M → ℝ := fun y => ∑ x ∈ s, χ x.1 y
  have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F := contMDiff_finsetSum fun x _ => (χ x.1).contMDiff
  let ψ : ℝ → ℝ := fun t => (t + Real.smoothTransition (2 - 4 * t))⁻¹
  let X : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y => ψ (F y) • ∑ x ∈ s, χ x.1 y • Y x.1 y
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun y => ψ (F y) := by
    refine fun y => ContMDiffAt.comp y (g := ψ) (f := F) (ContDiffAt.contMDiffAt ?_) (hF y)
    have hne : F y + Real.smoothTransition (2 - 4 * F y) ≠ 0 := by
      have hnn : 0 ≤ F y := Finset.sum_nonneg fun x _ => (χ x.1).nonneg
      refine ne_of_gt ?_
      rcases le_or_gt (1 / 4) (F y) with h | h
      · linarith [Real.smoothTransition.nonneg (2 - 4 * F y)]
      · rw [Real.smoothTransition.one_of_one_le (by linarith)]
        linarith
    exact (contDiffAt_id.add (Real.smoothTransition.contDiff.contDiffAt.comp _
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)))).inv hne
  have hXs : CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    hψ.smul_section (ContMDiff.sum_section fun x _ =>
      ContMDiffOn.smul_section_of_tsupport (χ x.1).contMDiff.contMDiffOn (hU x.1 x.2)
        (hχ x.1 x.2) (hY x.1 x.2))
  have hK : IsCompact (⋃ x ∈ s, tsupport (χ x.1)) :=
    s.isCompact_biUnion fun x _ => (χ x.1).hasCompactSupport
  have hzero : ∀ y ∉ ⋃ x ∈ s, tsupport (χ x.1), X y = 0 := fun y hy => by
    have h1 : (∑ x ∈ s, χ x.1 y • Y x.1 y : TangentSpace 𝓘(ℝ, E) y) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hy (mem_biUnion hx h)]
        exact zero_smul ℝ _
    show ψ (F y) • (∑ x ∈ s, χ x.1 y • Y x.1 y : TangentSpace 𝓘(ℝ, E) y) = 0
    rw [h1]
    exact smul_zero (A := TangentSpace 𝓘(ℝ, E) y) (ψ (F y))
  set V₁ := W ∩ F ⁻¹' Ioi (1 / 2)
  have hV₁ : IsOpen V₁ := hW.inter (isOpen_Ioi.preimage hF.continuous)
  have hXG : ∀ y ∈ V₁, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y (X y) = v := fun y hy => by
    have hterm : ∀ x ∈ s, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y (χ x.1 y • Y x.1 y) = χ x.1 y • v := by
      intro x hx
      refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y) _ _).trans ?_
      by_cases hχy : y ∈ tsupport (χ x.1)
      · exact congrArg (χ x.1 y • ·) (hYG x.1 x.2 y (hχ x.1 x.2 hχy))
      · rw [image_eq_zero_of_notMem_tsupport hχy]
        exact (zero_smul ℝ _).trans (zero_smul ℝ v).symm
    refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y) _ _).trans ?_
    rw [map_sum, Finset.sum_congr rfl hterm]
    show ψ (F y) • (∑ x ∈ s, χ x.1 y • v : V) = v
    rw [← Finset.sum_smul]
    refine (smul_smul (ψ (F y)) (F y) v).trans ?_
    have hFy : 1 / 2 < F y := hy.2
    simp only [ψ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * F y ≤ 0), add_zero]
    rw [inv_mul_cancel₀ (by linarith), one_smul]
  have hCV : C ⊆ V₁ := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 (hs hx)
    exact ⟨hCW hx, lt_of_lt_of_le hzx
      (Finset.single_le_sum (f := fun i : ↥C => χ i.1 x) (fun i _ => (χ i.1).nonneg) hz)⟩
  refine ⟨X, _, V₁, hXs, hK, hzero, hV₁, hCV, inter_subset_left, hXG, fun y hy hfy => ?_⟩
  have hev : ∀ x ∈ s, ∀ᶠ z in 𝓝 y,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z (χ x.1 z • Y x.1 z) = (0 : ℝ) := fun x hx => by
    by_cases hyU : y ∈ U x.1
    · have h := (hYf x.1 x.2).resolve_left fun h => h y hyU hfy
      filter_upwards [(hU x.1 x.2).mem_nhds hyU] with z hz
      refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z) _ _).trans ?_
      rw [h z hz]
      exact smul_zero (A := ℝ) _
    · filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds fun h => hyU (hχ x.1 x.2 h)]
        with z hz
      refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z) _ _).trans ?_
      rw [image_eq_zero_of_notMem_tsupport hz]
      exact zero_smul ℝ _
  filter_upwards [(eventually_all_finset s).2 hev] with z hz
  refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z) _ _).trans ?_
  rw [map_sum, Finset.sum_eq_zero hz]
  exact smul_zero _

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ V] in
/-- The derivative of a function along an integral curve. -/
theorem hasDerivAt_comp_integralCurve {γ : ℝ → M} {X : (y : M) → TangentSpace 𝓘(ℝ, E) y}
    (hγ : IsMIntegralCurve γ X) {g : M → V} {s : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) g (γ s)) :
    HasDerivAt (fun r => g (γ r))
      (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g (γ s) (X (γ s))) s := by
  have h1 := (hg.hasMFDerivAt.comp s (hγ s)).hasFDerivAt
  let L : ℝ →L[ℝ] V := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g (γ s)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ s)))
  have h3 : L 1 = (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g (γ s) (X (γ s))) :=
    congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g (γ s)) (one_smul ℝ (X (γ s)))
  have h4 : HasFDerivAt (fun r => g (γ r)) L s := h1
  simpa [h3] using h4.hasDerivAt

/-- A flow which for short times moves `G` at a constant velocity and keeps the sign of `f`; along
it every smooth function has bounded speed. -/
theorem exists_flow_tangent (hW : IsOpen W)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ G W) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f W)
    (hC : IsCompact C) (hCW : C ⊆ W)
    (hreg : ∀ x ∈ C, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x))
    (hregf : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) (fun y => (G y, f y)) x)) (v : V) :
    ∃ (Φ : ℝ → M → M) (O : Set M) (τ : ℝ), Continuous (uncurry Φ) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧ IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧ 0 < τ ∧
      (∀ x ∈ O, ∀ t, |t| ≤ τ → Φ t x ∈ W ∧ G (Φ t x) = G x + t • v ∧
        (f (Φ t x) = 0 ↔ f x = 0) ∧ (0 < f (Φ t x) ↔ 0 < f x)) ∧
      ∀ q : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ q →
        ∃ B, ∀ x t t', |q (Φ t x) - q (Φ t' x)| ≤ B * |t - t'| := by
  obtain ⟨X, K, V₁, hXs, hK, hzero, hV₁, hCV, hV₁W, hXG, hXf⟩ :=
    exists_field_mfderiv_eq_tangent hW hG hf hC hCW hreg hregf v
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hXs hK hzero
  have hΦ := contMDiff_flow_of_eq_zero hXs hΦ0 hint hK hzero
  have hΦc : Continuous fun p : ℝ × M => Φ p.1 p.2 := hΦ.continuous
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.1
    (hC.eventually_forall_of_forall_eventually (P := fun t x => Φ t x ∈ V₁) (x₀ := (0 : ℝ))
      fun x hx => (hΦc.tendsto (0, x)).eventually_mem (hV₁.mem_nhds (by rw [hΦ0]; exact hCV hx)))
  refine ⟨Φ, {x | ∀ t ∈ Icc (-(ε / 2)) (ε / 2), Φ t x ∈ V₁}, ε / 2, hΦc, hΦ0, hadd, ?_, ?_,
    fun x hx => hV₁W (by simpa [hΦ0] using hx 0 ⟨by linarith, by linarith⟩), half_pos hε, ?_,
    fun q hq => ?_⟩
  · exact isOpen_iff_mem_nhds.2 fun x hx => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht =>
        ((hΦc.comp continuous_swap).tendsto (x, t)).eventually_mem (hV₁.mem_nhds (hx t ht))
  · exact fun x hx t ht => hεC (y := t)
      (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2]) x hx
  rotate_left
  · set S : M → ℝ := fun y => (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) q y (X y))
    have hS : Continuous S :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
        (((hq.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_tangentMap (by simp)).comp hXs.continuous)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hS.continuousOn
    refine ⟨max B 0, fun x t t' => ?_⟩
    have hbd : ∀ y, ‖S y‖ ≤ max B 0 := fun y => by
      by_cases hy : y ∈ K
      · exact (hB y hy).trans (le_max_left _ _)
      · simp only [S, hzero y hy, map_zero]
        exact (norm_zero (E := ℝ)).le.trans (le_max_right _ _)
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => q (Φ r x))
      (fun r _ => (hasDerivAt_comp_integralCurve (hint x)
        (hq.mdifferentiableAt (by simp))).hasDerivWithinAt)
      (fun r _ => hbd _) (mem_univ t') (mem_univ t)
  intro x hx t ht
  set J := Icc (-(ε / 2)) (ε / 2)
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have htJ : t ∈ J := abs_le.1 ht
  have hmd : ∀ s ∈ J, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) G (Φ s x) ∧
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Φ s x) := fun s hs =>
    have hm := hW.mem_nhds (hV₁W (hx s hs))
    ⟨(hG.contMDiffAt hm).mdifferentiableAt (by simp),
      (hf.contMDiffAt hm).mdifferentiableAt (by simp)⟩
  refine ⟨hV₁W (hx t htJ), ?_, ?_⟩
  · have hd : ∀ s ∈ J, HasDerivWithinAt (fun r => G (Φ r x) - r • v) 0 J s := fun s hs => by
      have h1 := (hasDerivAt_comp_integralCurve (hint x) (hmd s hs).1).fun_sub ((hasDerivAt_id' s).smul_const v)
      rw [one_smul, show (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G (Φ s x) (X (Φ s x))) = v from
        hXG _ (hx s hs), sub_self] at h1
      exact h1.hasDerivWithinAt
    have := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun _ _ => by simp) h0J htJ
    simp only [zero_mul, norm_le_zero_iff, hΦ0, zero_smul, sub_zero, sub_eq_zero] at this
    exact sub_eq_iff_eq_add.1 this
  -- the times at which `f` vanishes are open and closed
  have hfc : ContinuousOn (fun s => f (Φ s x)) J := fun s hs =>
    ((hmd s hs).2.continuousAt.comp (f := fun s => Φ s x)
      ((hΦc.comp (continuous_id.prodMk continuous_const)).continuousAt)).continuousWithinAt
  let T : Set J := {s | f (Φ s.1 x) = 0}
  have hTc : IsClosed T := isClosed_eq hfc.domRestrict continuous_const
  have hTo : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    have hpull : ∀ᶠ r in 𝓝 s.1,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Φ r x) (X (Φ r x)) = (0 : ℝ) :=
      (hΦc.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (hXf _ (hx s.1 s.2) hs)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpull
    refine mem_nhds_iff.2 ⟨{r | dist r.1 s.1 < δ}, fun r hr => ?_,
      isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const, by simpa using hδ⟩
    have hd : ∀ q ∈ J ∩ ball s.1 δ, HasDerivWithinAt (fun r => f (Φ r x)) 0 (J ∩ ball s.1 δ) q :=
      fun q hq => by
        have h1 := hasDerivAt_comp_integralCurve (hint x) (hmd q hq.1).2
        rw [show (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Φ q x) (X (Φ q x))) = 0 from
          hball hq.2] at h1
        exact h1.hasDerivWithinAt
    have := ((convex_Icc _ _).inter (convex_ball s.1 δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) hd (fun _ _ => by simp) ⟨s.2, mem_ball_self hδ⟩ ⟨r.2, hr⟩
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this.trans hs
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  rcases isClopen_iff.1 (show IsClopen T from ⟨hTc, hTo⟩) with hT | hT
  · have hne : ∀ s ∈ J, f (Φ s x) ≠ 0 := fun s hs h =>
      eq_empty_iff_forall_notMem.1 hT ⟨s, hs⟩ h
    have hx0 : f x ≠ 0 := by simpa [hΦ0] using hne 0 h0J
    refine ⟨iff_of_false (hne t htJ) hx0, ?_, ?_⟩ <;> intro h <;> by_contra h'
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t)
        (hfc.mono (uIcc_subset_Icc h0J htJ)) (mem_uIcc.2 (Or.inl ⟨le_of_eq_of_le
          (congrArg f (hΦ0 x)) (not_lt.1 h'), h.le⟩))
      exact hne s (uIcc_subset_Icc h0J htJ hs) hs0
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t)
        (hfc.mono (uIcc_subset_Icc h0J htJ)) (mem_uIcc.2 (Or.inr ⟨not_lt.1 h',
          (congrArg f (hΦ0 x)).symm ▸ h.le⟩))
      exact hne s (uIcc_subset_Icc h0J htJ hs) hs0
  · have hall : ∀ s ∈ J, f (Φ s x) = 0 := fun s hs => (eq_univ_iff_forall.1 hT ⟨s, hs⟩ :)
    have hx0 : f x = 0 := by simpa [hΦ0] using hall 0 h0J
    simp [hall t htJ, hx0]

/-- Finitely many vectors give a family of homeomorphisms which for small parameters moves `G` by
the combination of the vectors and keeps the sign of `f`. -/
theorem exists_move (hW : IsOpen W)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ G W) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f W)
    (hC : IsCompact C) (hCW : C ⊆ W)
    (hreg : ∀ x ∈ C, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x))
    (hregf : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) (fun y => (G y, f y)) x)) :
    ∀ {j : ℕ} (l : Fin j → V), ∃ (μ ν : (Fin j → ℝ) → M → M) (O : Set M) (τ : ℝ),
      Continuous (uncurry μ) ∧ Continuous (uncurry ν) ∧ (∀ x, μ 0 x = x) ∧ (∀ x, ν 0 x = x) ∧
      (∀ c x, ν c (μ c x) = x) ∧ (∀ c x, μ c (ν c x) = x) ∧
      IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧ 0 < τ ∧
      ∀ x ∈ O, ∀ c, ‖c‖ ≤ τ → μ c x ∈ W ∧ G (μ c x) = G x + ∑ i, c i • l i ∧
        (f (μ c x) = 0 ↔ f x = 0) ∧ (0 < f (μ c x) ↔ 0 < f x) := by
  intro j
  induction j with
  | zero =>
    exact fun l => ⟨fun _ x => x, fun _ x => x, W, 1, continuous_snd, continuous_snd,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hW, hCW, subset_rfl, one_pos,
      fun x hx c _ => ⟨hx, by simp, Iff.rfl, Iff.rfl⟩⟩
  | succ j ih =>
    intro l
    obtain ⟨μ, ν, O, τ, hμ, hν, hμ0, hν0, hνμ, hμν, hO, hCO, hOW, hτ, hmove⟩ :=
      ih (Fin.tail l)
    obtain ⟨Φ, O₁, τ₁, hΦ, hΦ0, hadd, hO₁, hCO₁, hO₁W, hτ₁, hflow, -⟩ :=
      exists_flow_tangent hW hG hf hC hCW hreg hregf (l 0)
    obtain ⟨ρ, hρ, hρC⟩ := Metric.eventually_nhds_iff.1
      (hC.eventually_forall_of_forall_eventually (P := fun c x => μ c x ∈ O₁)
        (x₀ := (0 : Fin j → ℝ)) fun x hx =>
          (hμ.tendsto ((0 : Fin j → ℝ), x)).eventually_mem
            (hO₁.mem_nhds (by rw [uncurry_apply_pair, hμ0]; exact hCO₁ hx)))
    have hfst : Continuous fun q : (Fin (j + 1) → ℝ) × M => q.1 0 := by fun_prop
    have htail : Continuous fun q : (Fin (j + 1) → ℝ) × M => (Fin.tail q.1 : Fin j → ℝ) :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst
    have hμ' : Continuous fun q : (Fin (j + 1) → ℝ) × M =>
        uncurry Φ (q.1 0, uncurry μ (Fin.tail q.1, q.2)) :=
      hΦ.comp (hfst.prodMk (hμ.comp (htail.prodMk continuous_snd)))
    have hν' : Continuous fun q : (Fin (j + 1) → ℝ) × M =>
        uncurry ν (Fin.tail q.1, uncurry Φ (-q.1 0, q.2)) :=
      hν.comp (htail.prodMk (hΦ.comp (hfst.neg.prodMk continuous_snd)))
    refine ⟨fun c x => Φ (c 0) (μ (Fin.tail c) x), fun c x => ν (Fin.tail c) (Φ (-c 0) x),
      O ∩ {x | ∀ c ∈ closedBall (0 : Fin j → ℝ) (ρ / 2), μ c x ∈ O₁}, min τ (min τ₁ (ρ / 2)),
      hμ', hν',
      fun x => ?_, fun x => ?_, fun c x => ?_, fun c x => ?_, hO.inter ?_,
      fun x hx => ⟨hCO hx, fun c hc => hρC (y := c) ?_ x hx⟩, fun x hx => hOW hx.1,
      lt_min hτ (lt_min hτ₁ (half_pos hρ)), fun x hx c hc => ?_⟩
    · exact (hΦ0 _).trans (hμ0 x)
    · show ν 0 (Φ (-(0 : ℝ)) x) = x
      rw [neg_zero, hΦ0, hν0]
    · show ν _ (Φ _ (Φ _ _)) = x
      rw [← hadd, neg_add_cancel, hΦ0, hνμ]
    · show Φ _ (μ _ (ν _ _)) = x
      rw [hμν, ← hadd, add_neg_cancel, hΦ0]
    · exact isOpen_iff_mem_nhds.2 fun x hx =>
        (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun c hc =>
          ((hμ.comp continuous_swap).tendsto (x, c)).eventually_mem (hO₁.mem_nhds (hx c hc))
    · rw [mem_closedBall] at hc
      linarith
    have hc₀ : |c 0| ≤ ‖c‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm c 0
    have hct : ‖Fin.tail c‖ ≤ ‖c‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun i => norm_le_pi_norm c i.succ
    simp only [le_min_iff] at hc
    obtain ⟨-, hG1, hz1, hp1⟩ := hmove x hx.1 _ (hct.trans hc.1)
    obtain ⟨hW2, hG2, hz2, hp2⟩ := hflow _ (hx.2 (Fin.tail c)
      (mem_closedBall_zero_iff.2 (hct.trans hc.2.2))) (c 0) (hc₀.trans hc.2.1)
    refine ⟨hW2, ?_, hz2.trans hz1, hp2.trans hp1⟩
    rw [hG2, hG1, Fin.sum_univ_succ, add_assoc]
    congr 1
    exact add_comm _ _

/-- The product box: over a small ball the part of `0 ≤ f` near the zeros of `G` is their product
with the ball. -/
theorem exists_productBox (hW : IsOpen W)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ G W) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f W)
    (hCeq : C = {x | x ∈ W ∧ 0 ≤ f x ∧ G x = 0}) (hC : IsCompact C)
    (hreg : ∀ x ∈ C, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x))
    (hregf : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) (fun y => (G y, f y)) x)) :
    ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧ ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀,
      ∃ e : {x | x ∈ O ∧ 0 ≤ f x ∧ G x ∈ ball (0 : V) r} ≃ₜ C × ball (0 : V) r,
        (∀ x, ((e x).2 : V) = G x.1) ∧ (∀ x, f x.1 = 0 ↔ f (e x).1.1 = 0) ∧
        ∀ x, x.1 ∈ C → (e x).1.1 = x.1 := by
  have hCW : C ⊆ W := fun x hx => (hCeq.le hx).1
  obtain ⟨μ, ν, O, τ, hμ, hν, hμ0, hν0, hνμ, hμν, hO, hCO, hOW, hτ, hmove⟩ :=
    exists_move hW hG hf hC hCW hreg hregf (Module.finBasis ℝ V)
  let L : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  have hL : ∀ y, ∑ i, L y i • Module.finBasis ℝ V i = y := (Module.finBasis ℝ V).sum_equivFun
  -- a neighbourhood which small moves back keep in the first one
  obtain ⟨δ, hδ, hδC⟩ := Metric.eventually_nhds_iff.1
    (hC.eventually_forall_of_forall_eventually (P := fun c x => ν c x ∈ O)
      (x₀ := (0 : Fin (Module.finrank ℝ V) → ℝ)) fun x hx =>
        (hν.tendsto ((0 : Fin (Module.finrank ℝ V) → ℝ), x)).eventually_mem
          (hO.mem_nhds (by rw [uncurry_apply_pair, hν0]; exact hCO hx)))
  let O₁ := O ∩ {x | ∀ c ∈ closedBall (0 : Fin (Module.finrank ℝ V) → ℝ) (δ / 2), ν c x ∈ O}
  have hO₁ : IsOpen O₁ := hO.inter <| isOpen_iff_mem_nhds.2 fun x hx =>
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun c hc =>
      ((hν.comp continuous_swap).tendsto (x, c)).eventually_mem (hO.mem_nhds (hx c hc))
  have hCO₁ : C ⊆ O₁ := fun x hx => ⟨hCO hx, fun c hc => hδC (y := c) (by
    rw [mem_closedBall] at hc
    linarith) x hx⟩
  obtain ⟨ρ, hρ, hρC⟩ := Metric.eventually_nhds_iff.1
    (hC.eventually_forall_of_forall_eventually (P := fun c x => μ c x ∈ O₁)
      (x₀ := (0 : Fin (Module.finrank ℝ V) → ℝ)) fun x hx =>
        (hμ.tendsto ((0 : Fin (Module.finrank ℝ V) → ℝ), x)).eventually_mem
          (hO₁.mem_nhds (by rw [uncurry_apply_pair, hμ0]; exact hCO₁ hx)))
  obtain ⟨r₀, hr₀, hrL⟩ := Metric.eventually_nhds_iff.1
    ((L.continuous.tendsto' 0 0 (map_zero L)).eventually
      (eventually_mem_nhds_iff.2 (ball_mem_nhds _ (lt_min hτ (lt_min (half_pos hδ) hρ)))))
  refine ⟨O₁, hO₁, hCO₁, fun x hx => hOW hx.1, r₀, hr₀, fun r hr => ?_⟩
  have hsmall : ∀ {y : V}, y ∈ ball (0 : V) r →
      ‖L y‖ ≤ τ ∧ ‖L y‖ ≤ δ / 2 ∧ ‖L y‖ < ρ := fun {y} hy => by
    have h : ‖L y‖ < min τ (min (δ / 2) ρ) :=
      mem_ball_zero_iff.1 (mem_of_mem_nhds (hrL ((mem_ball.1 hy).trans_le hr.2)))
    simp only [lt_min_iff] at h
    exact ⟨h.1.le, h.2.1.le, h.2.2⟩
  have hsign : ∀ {x : M} {c}, x ∈ O → ‖c‖ ≤ τ → 0 ≤ f (μ c x) → 0 ≤ f x := fun {x c} hx hc h => by
    obtain ⟨-, -, hz, hp⟩ := hmove x hx c hc
    exact h.eq_or_lt.elim (fun h => (hz.1 h.symm).ge) fun h => (hp.1 h).le
  have hback : ∀ x : {x | x ∈ O₁ ∧ 0 ≤ f x ∧ G x ∈ ball (0 : V) r},
      ν (L (G x)) x ∈ C ∧ (f (x : M) = 0 ↔ f (ν (L (G x)) x) = 0) := fun ⟨x, hx, hfx, hGx⟩ => by
    obtain ⟨h1, h2, -⟩ := hsmall hGx
    have hp : ν (L (G x)) x ∈ O := hx.2 _ (mem_closedBall_zero_iff.2 h2)
    obtain ⟨-, hG', hz, -⟩ := hmove _ hp _ h1
    rw [hμν, hL, right_eq_add] at hG'
    rw [hμν] at hz
    exact ⟨hCeq.ge ⟨hOW hp, hsign hp h1 (by rwa [hμν]), hG'⟩, hz⟩
  have hto : ∀ q : C × ball (0 : V) r, μ (L q.2) q.1 ∈ O₁ ∧ 0 ≤ f (μ (L q.2) q.1) ∧
      G (μ (L q.2) q.1) = q.2 := fun ⟨⟨p, hp⟩, ⟨y, hy⟩⟩ => by
    obtain ⟨h1, -, h3⟩ := hsmall hy
    obtain ⟨-, hG', hz, hpos⟩ := hmove p (hCO hp) _ h1
    obtain ⟨-, hfp, hGp⟩ := hCeq.le hp
    refine ⟨hρC (y := L y) (by rwa [dist_zero_right]) p hp,
      hfp.eq_or_lt.elim (fun h => (hz.2 h.symm).ge) fun h => (hpos.2 h).le, ?_⟩
    rw [hG', hGp, zero_add, hL]
  refine ⟨{
    toFun := fun x => (⟨_, (hback x).1⟩, ⟨G x, x.2.2.2⟩)
    invFun := fun q => ⟨μ (L q.2) q.1, (hto q).1, (hto q).2.1, (hto q).2.2.symm ▸ q.2.2⟩
    left_inv := fun x => Subtype.ext (hμν _ _)
    right_inv := fun q => ?_
    continuous_toFun := ?_
    continuous_invFun := (hμ.comp ((L.continuous.comp (continuous_subtype_val.comp
      continuous_snd)).prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _ },
    fun x => rfl, fun x => (hback x).2, fun x hx => ?_⟩
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hto q).2.2)
    show ν (L (G (μ (L q.2) q.1))) (μ (L q.2) q.1) = q.1
    rw [(hto q).2.2, hνμ]
  · have hGc : Continuous fun x : {x | x ∈ O₁ ∧ 0 ≤ f x ∧ G x ∈ ball (0 : V) r} => G x :=
      hG.continuousOn.comp_continuous continuous_subtype_val fun x => hOW x.2.1.1
    exact ((hν.comp ((L.continuous.comp hGc).prodMk continuous_subtype_val)).subtype_mk _).prodMk
      (hGc.subtype_mk _)
  · show ν (L (G x)) x = x
    rw [(hCeq.le hx).2.2, map_zero, hν0]

/-- Near the zeros the differential of `G` stays onto, and so does that of `(G, f)` on the zeros
of `f`, if `f` is regular there. -/
theorem exists_open_forall_surjective (hW : IsOpen W)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ G W) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f W)
    (hC : IsCompact C) (hCW : C ⊆ W)
    (hreg : ∀ x ∈ C, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x))
    (hregf : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) (fun y => (G y, f y)) x))
    (hf₀ : ∀ x ∈ W, f x = 0 → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)) :
    ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧ ∀ x ∈ O,
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x) ∧
      (f x = 0 → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V × ℝ) (fun y => (G y, f y)) x)) := by
  classical
  let b := Module.finBasis ℝ V
  choose X K U _ _ _ hU hCU hUW hXG hXf using fun i =>
    exists_field_mfderiv_eq_tangent hW hG hf hC hCW hreg hregf (b i)
  refine ⟨W ∩ ⋂ i, U i, hW.inter (isOpen_iInter_of_finite hU),
    subset_inter hCW (subset_iInter hCU), inter_subset_left, fun x ⟨hxW, hx⟩ => ?_⟩
  rw [mem_iInter] at hx
  set D : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x
  let Y : Fin (Module.finrank ℝ V) → E := fun i => X i x
  have hD : ∀ v, D (∑ i, b.repr v i • Y i) = v := fun v => by
    simp only [map_sum, map_smul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr v)
    rw [show D (Y i) = b i from hXG i x (hx i)]
  refine ⟨fun v => ⟨_, hD v⟩, fun hfx => ?_⟩
  rintro ⟨v, t⟩
  set F : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  obtain ⟨u, hu⟩ : ∃ u, F u = t := hf₀ x hxW hfx t
  have hF : F (∑ i, b.repr (v - D u) i • Y i) = 0 := by
    simp only [map_sum, map_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show F (Y i) = 0 from (hXf i x (hx i) hfx).self_of_nhds, smul_zero]
  refine ⟨u + ∑ i, b.repr (v - D u) i • Y i, (mfderiv_prod_self_apply
    ((hG.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)) _).trans ?_⟩
  show (D (u + _), F (u + _)) = (v, t)
  rw [map_add, map_add, hD, hF, hu, add_zero, add_sub_cancel]

end Canon
