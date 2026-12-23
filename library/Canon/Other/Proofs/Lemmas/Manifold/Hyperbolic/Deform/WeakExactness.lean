import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameCutoff
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.SquareIntegrableField
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Exactness in the mean square

Let `T`, `S` be invariant operators with `S ∘ T = 0`, and let the energy `‖S w‖² + ‖T† w‖²` of
periodised test fields bound their square on a fundamental domain. By cutting off and mollifying
the bound holds for square integrable invariant fields with weak images; by projecting to the weak
kernel of `S` and representing a functional, every square integrable invariant field in that kernel
is a weak image under `T` of a square integrable invariant field.

## Main results

* `Canon.IsInvariantOperator.exists_isWeakImage`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace Filter
open scoped ContDiff RealInnerProductSpace

namespace Canon

open UpperHalfSpace3 EquivariantForm

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {Ω : Set UpperHalfSpace3}

section

variable {E₀ E₁ E₂ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {R₀ : Γ → Space → E₀ →L[ℝ] E₀} {R₁ : Γ → Space → E₁ →L[ℝ] E₁}
  {R₂ : Γ → Space → E₂ →L[ℝ] E₂} {T : FrameOperator E₀ E₁} {S : FrameOperator E₁ E₂}

/-- The energy bound of periodised test fields holds for a square integrable field with weak
images cut off by an invariant function with a compactly supported sum of translates. -/
theorem IsInvariantOperator.norm_sq_cutoff_le (hR₀ : IsTransport R₀) (hR₁ : IsTransport R₁)
    (hR₂ : IsTransport R₂) (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    (hS : IsInvariantOperator R₁ R₂ S) (hA : IsInvariantOperator R₁ R₀ T.formalAdjoint)
    (hW : ∀ w : Space → E₁, IsTest w →
      ∫⁻ p in Ω, ‖periodise R₁ w p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
        ∫⁻ p in Ω, ‖periodise R₂ (S.apply w) p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure +
          ∫⁻ p in Ω, ‖periodise R₀ (T.formalAdjoint.apply w) p.toEuclidean‖ₑ ^ 2
            ∂hyperbolicMeasure)
    {u : Space → E₁} {v : Space → E₀} {z : Space → E₂} (hu : IsSquareIntegrableField R₁ Ω u)
    (hv : IsSquareIntegrableField R₀ Ω v) (hz : IsSquareIntegrableField R₂ Ω z)
    (hSu : S.IsWeakImage u z) (hTu : T.formalAdjoint.IsWeakImage u v)
    {θ χ : Space → ℝ} (hθ : IsTest θ) (hχ : ContDiffOn ℝ ∞ χ upperHalf)
    (hsum : ∀ x ∈ upperHalf, ∑ᶠ γ : Γ, θ (chartMap γ.1 x) = χ x)
    (hχu : IsSquareIntegrableField R₁ Ω fun x => χ x • u x)
    (hLS : IsSquareIntegrableField R₂ Ω (Canon.leibnizImage S χ u z))
    (hLT : IsSquareIntegrableField R₀ Ω (Canon.leibnizImage T.formalAdjoint χ u v)) :
    ‖hχu.memLp.toLp‖ ^ 2 ≤ ‖hLS.memLp.toLp‖ ^ 2 + ‖hLT.memLp.toLp‖ ^ 2 := by
  set K₀ := tsupport θ
  have h0 : ∀ x ∉ K₀, θ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hd0 : ∀ j, ∀ x ∉ K₀, frameDeriv j θ x = 0 := fun j x hx => by
    simp [frameDeriv, image_eq_zero_of_notMem_tsupport fun h =>
      hx (tsupport_fderiv_subset ℝ h)]
  have hdc : ∀ j, ContinuousOn (frameDeriv j θ) upperHalf := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.smul
      ((hθ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hf := hu.memLp_smul hR₁ hΩ hθ.hasCompactSupport hθ.tsupport_subset
    hθ.contDiff.continuous.continuousOn h0
  have hg : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      {R' : Γ → Space → F →L[ℝ] F} (_ : IsTransport R') (U : FrameOperator E₁ F) {g : Space → F}
      (_ : IsSquareIntegrableField R' Ω g),
      MemLp (Canon.leibnizImage U θ u g) 2 halfMeasure ∧
        ∀ x ∉ K₀, Canon.leibnizImage U θ u g x = 0 := by
    intro F _ _ _ R' hR' U g hg
    refine ⟨(hg.memLp_smul hR' hΩ hθ.hasCompactSupport hθ.tsupport_subset
      hθ.contDiff.continuous.continuousOn h0).add (memLp_finsetSum _ fun j _ => ?_),
      fun x hx => by simp [Canon.leibnizImage, h0 x hx, hd0 _ x hx]⟩
    have := (U.lead j).comp_memLp' (hu.memLp_smul hR₁ hΩ hθ.hasCompactSupport
      hθ.tsupport_subset (hdc j) (hd0 j))
    simpa only [Function.comp_def, map_smul] using this
  obtain ⟨K, w, hK, hKu, hw, hwf, hwU⟩ := exists_test_tendsto hf hθ.hasCompactSupport
    hθ.tsupport_subset fun x hx => by simp [h0 x hx]
  have hweak : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] {R' : Γ → Space → F →L[ℝ] F} (_ : IsTransport R')
      (U : FrameOperator E₁ F) {g : Space → F} (_ : IsSquareIntegrableField R' Ω g),
      U.IsWeakImage u g → Tendsto (fun k => eLpNorm (U.apply (w k) -
        Canon.leibnizImage U θ u g) 2 halfMeasure) atTop (𝓝 0) :=
    fun {F} _ _ _ R' hR' U {g} hgf hUg => hwU U _ (hg hR' U hgf).1 (hg hR' U hgf).2
      (hUg.smul hθ.contDiff.contDiffOn (hu.integrableOn hR₁ hΩ) (hgf.integrableOn hR' hΩ))
  have hwt : ∀ k, IsTest (w k) := fun k => (hw k).1
  set K' := K ∪ K₀
  have hK' : IsCompact K' := hK.union hθ.hasCompactSupport
  have hK'u : K' ⊆ upperHalf := union_subset hKu hθ.tsupport_subset
  have hwK : ∀ k, tsupport (w k) ⊆ K' := fun k => (hw k).2.trans subset_union_left
  have lS := hS.tendsto_periodise_apply hR₁ hR₂ hΩ hu hz hSu hθ hχ hsum hχu hLS hK'
    hK'u subset_union_right hwt hwK hwf (hweak hR₂ S hz hSu) (hg hR₂ S hz).1.1
  have lT := hA.tendsto_periodise_apply hR₁ hR₀ hΩ hu hv hTu hθ hχ hsum hχu hLT hK'
    hK'u subset_union_right hwt hwK hwf (hweak hR₀ T.formalAdjoint hv hTu)
    (hg hR₀ T.formalAdjoint hv).1.1
  have l0 : Tendsto (fun k => (hR₁.memLp_periodise hΩ (hwt k)).toLp) atTop
      (𝓝 hχu.memLp.toLp) := by
    refine hR₁.tendsto_toLp_periodise hΩ hK' hK'u hwt hwK hf.1 hwf fun ξ hξ => ?_
    have hP := hR₁.isSquareIntegrableField_periodise hΩ hξ
    have hk := hR₁.memLp_indicator hΩ hP.isInvariantField hP.aestronglyMeasurable
      hP.lintegral_lt_top hK' hK'u
    rw [hR₁.inner_toLp_periodise hΩ hχu.isInvariantField hχu.aestronglyMeasurable
      hχu.memLp hξ, ← hu.integral_inner_cutoff hR₁ hΩ hθ hsum hχu hξ,
      ← integral_inner_indicator (K := K') fun x hx => by simp [h0 x fun h => hx (.inr h)]]
    refine (tendsto_integral_inner (fun k => (hwt k).memLp) hf hk hwf).congr fun k => ?_
    exact integral_inner_indicator fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
      hx (hwK k h)
  refine le_of_tendsto_of_tendsto' (l0.norm.pow 2) ((lS.norm.pow 2).add (lT.norm.pow 2))
    fun k => ?_
  have h := hW (w k) (hwt k)
  rw [← enorm_toLp_sq (hR₁.memLp_periodise hΩ (hwt k)),
    ← enorm_toLp_sq (hR₂.memLp_periodise hΩ (S.isTest_apply (hwt k)).1),
    ← enorm_toLp_sq (hR₀.memLp_periodise hΩ (T.formalAdjoint.isTest_apply (hwt k)).1)] at h
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h
  rwa [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

/-- The energy bound of periodised test fields holds for square integrable fields with weak
images. -/
theorem IsInvariantOperator.norm_le_of_isWeakImage (hR₀ : IsTransport R₀) (hR₁ : IsTransport R₁)
    (hR₂ : IsTransport R₂) (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    (hT : IsInvariantOperator R₀ R₁ T) (hS : IsInvariantOperator R₁ R₂ S)
    (hW : ∀ w : Space → E₁, IsTest w →
      ∫⁻ p in Ω, ‖periodise R₁ w p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
        ∫⁻ p in Ω, ‖periodise R₂ (S.apply w) p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure +
          ∫⁻ p in Ω, ‖periodise R₀ (T.formalAdjoint.apply w) p.toEuclidean‖ₑ ^ 2
            ∂hyperbolicMeasure)
    {u : Space → E₁} {v : Space → E₀} (hu : IsSquareIntegrableField R₁ Ω u)
    (hv : IsSquareIntegrableField R₀ Ω v) (hSu : S.IsWeakImage u fun _ => 0)
    (hTu : T.formalAdjoint.IsWeakImage u v) : ‖hu.memLp.toLp‖ ≤ ‖hv.memLp.toLp‖ := by
  obtain ⟨C, χ, θ, hprop, hev⟩ := exists_cutoff Γ
  have hz : IsSquareIntegrableField R₂ Ω fun _ => (0 : E₂) := isSquareIntegrableField_zero
  have hA := hT.formalAdjoint hR₀ hR₁
  have hbd := fun n => (hprop n).2.2.2.2.2
  have hχu := fun n => hu.smul (χ := χ n) (hprop n).2.2.1.continuousOn (hprop n).2.2.2.1
    fun x hx => (hbd n x hx).1
  have hLS := fun n => hu.leibnizImage hR₁ hR₂ hS hz (hprop n).2.2.1 (hprop n).2.2.2.1 (hbd n)
  have hLT := fun n => hu.leibnizImage hR₁ hR₀ hA hv (hprop n).2.2.1 (hprop n).2.2.2.1 (hbd n)
  have key : ∀ n, ‖(hχu n).memLp.toLp‖ ^ 2 ≤
      ‖(hLS n).memLp.toLp‖ ^ 2 + ‖(hLT n).memLp.toLp‖ ^ 2 := fun n =>
    IsInvariantOperator.norm_sq_cutoff_le hR₀ hR₁ hR₂ hΩ hS hA hW hu hv hz hSu hTu (hprop n).1
      (hprop n).2.2.1 (hprop n).2.2.2.2.1 (hχu n) (hLS n) (hLT n)
  have hone : ∀ x ∈ upperHalf, ∀ᶠ n in atTop, χ n x = 1 ∧ ∀ j, frameDeriv j (χ n) x = 0 :=
    fun x hx => (hev x hx).mono fun n hn => ⟨hn.self_of_nhds, fun j => by
      simp [frameDeriv, Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) hn]⟩
  have hlimit : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] {R' : Γ → Space → F →L[ℝ] F} (U : FrameOperator E₁ F) {g : Space → F}
      (hg : IsSquareIntegrableField R' Ω g)
      (hL : ∀ n, IsSquareIntegrableField R' Ω (Canon.leibnizImage U (χ n) u g)),
      Tendsto (fun n => (hL n).memLp.toLp) atTop (𝓝 hg.memLp.toLp) := by
    intro F _ _ _ R' U g hg hL
    refine tendsto_toLp_of_dominated _ hg.memLp
      (b := fun p => ‖g p.toEuclidean‖ + (∑ j, |C| * ‖U.lead j‖) * ‖u p.toEuclidean‖)
      (hg.memLp.norm.add (hu.memLp.norm.const_mul _)) (fun n => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => ?_)
    · have hp := toEuclidean_mem_upperHalf p
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hbd n _ hp).1
      · rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, mul_assoc]
        exact mul_le_mul (((hbd n _ hp).2 j).trans (le_abs_self C)) ((U.lead j).le_opNorm _)
          (norm_nonneg _) (abs_nonneg C)
    · refine tendsto_const_nhds.congr' ((hone _ (toEuclidean_mem_upperHalf p)).mono fun n hn => ?_)
      simp [Canon.leibnizImage, hn.1, hn.2]
  have h0 : Tendsto (fun n => (hχu n).memLp.toLp) atTop (𝓝 hu.memLp.toLp) := by
    refine tendsto_toLp_of_dominated _ hu.memLp (b := fun p => ‖u p.toEuclidean‖) hu.memLp.norm
      (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbd n _ (toEuclidean_mem_upperHalf p)).1
    · exact tendsto_const_nhds.congr' ((hone _ (toEuclidean_mem_upperHalf p)).mono
        fun n hn => by simp [hn.1])
  have hfinal := le_of_tendsto_of_tendsto' (h0.norm.pow 2)
    (((hlimit S hz hLS).norm.pow 2).add ((hlimit T.formalAdjoint hv hLT).norm.pow 2)) key
  have hz0 : hz.memLp.toLp = 0 := MemLp.toLp_zero hz.memLp
  rw [hz0, norm_zero, zero_pow two_ne_zero, zero_add] at hfinal
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hfinal

/-- The pairing of a weak image zero. -/
theorem IsSquareIntegrableField.isWeakImage_zero_iff (hR₁ : IsTransport R₁)
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {u : Space → E₁}
    (hu : IsSquareIntegrableField R₁ Ω u) :
    S.IsWeakImage u (fun _ => 0) ↔ ∀ (φ : Space → E₂) (hφ : IsTest φ),
      ⟪hu.memLp.toLp, (hR₁.memLp_periodise hΩ (S.formalAdjoint.isTest_apply hφ).1).toLp⟫ = 0 := by
  refine forall₂_congr fun φ hφ => ?_
  rw [hR₁.inner_toLp_periodise hΩ hu.isInvariantField hu.aestronglyMeasurable hu.memLp
    (S.formalAdjoint.isTest_apply hφ).1]
  simp [eq_comm]

omit [FiniteDimensional ℝ E₀] in
/-- The periodised image of a test field under `T` has the weak image zero under `S`. -/
theorem IsInvariantOperator.isWeakImage_zero_periodise_apply (hR₀ : IsTransport R₀)
    (hT : IsInvariantOperator R₀ R₁ T)
    (hST : ∀ f : Space → E₀, ContDiffOn ℝ ∞ f upperHalf → ∀ v ∈ upperHalf,
      S.apply (T.apply f) v = 0)
    {ξ : Space → E₀} (hξ : IsTest ξ) :
    S.IsWeakImage (periodise R₁ (T.apply ξ)) fun _ => 0 := fun φ hφ => by
  have hξ0 : ∀ x ∉ tsupport ξ, ξ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hPξ := hR₀.contDiffOn_periodise hξ.hasCompactSupport hξ.tsupport_subset hξ0
    hξ.contDiff.contDiffOn
  have hTξ := T.contDiffOn_apply hPξ
  have heq : ∀ᵐ x ∂halfMeasure, periodise R₁ (T.apply ξ) x = T.apply (periodise R₀ ξ) x := by
    filter_upwards [ae_mem_upperHalf] with x hx
    rw [hT.apply_periodise hR₀ hξ hx]
  rw [integral_congr_ae (heq.mono fun x hx => congrArg (inner ℝ · (S.formalAdjoint.apply φ x)) hx),
    ← S.integral_inner_apply (hTξ.of_le (by simp)) hφ]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_upperHalf] with x hx
  rw [hST _ hPξ x hx]

/-- Pairings with a field in the weak kernel of `S` are bounded by the periodised adjoint image:
projected to the weak kernel, a periodised test field keeps that image. -/
theorem IsInvariantOperator.abs_inner_periodise_le (hR₀ : IsTransport R₀) (hR₁ : IsTransport R₁)
    (hR₂ : IsTransport R₂) (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    (hT : IsInvariantOperator R₀ R₁ T) (hS : IsInvariantOperator R₁ R₂ S)
    (hST : ∀ f : Space → E₀, ContDiffOn ℝ ∞ f upperHalf → ∀ v ∈ upperHalf,
      S.apply (T.apply f) v = 0)
    (hW : ∀ w : Space → E₁, IsTest w →
      ∫⁻ p in Ω, ‖periodise R₁ w p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
        ∫⁻ p in Ω, ‖periodise R₂ (S.apply w) p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure +
          ∫⁻ p in Ω, ‖periodise R₀ (T.formalAdjoint.apply w) p.toEuclidean‖ₑ ^ 2
            ∂hyperbolicMeasure)
    {α : Space → E₁} (hα : IsSquareIntegrableField R₁ Ω α) (hSα : S.IsWeakImage α fun _ => 0)
    {φ : Space → E₁} (hφ : IsTest φ) :
    |⟪hα.memLp.toLp, (hR₁.memLp_periodise hΩ hφ).toLp⟫| ≤ ‖hα.memLp.toLp‖ *
      ‖(hR₀.memLp_periodise hΩ (T.formalAdjoint.isTest_apply hφ).1).toLp‖ := by
  let V : Submodule ℝ (Lp E₁ 2 (hyperbolicMeasure.restrict Ω)) :=
    Submodule.span ℝ {x | ∃ (φ : Space → E₂) (hφ : IsTest φ),
      x = (hR₁.memLp_periodise hΩ (S.formalAdjoint.isTest_apply hφ).1).toLp}
  have hpair : ∀ {u : Space → E₁} (hu : IsSquareIntegrableField R₁ Ω u),
      S.IsWeakImage u (fun _ => 0) ↔ hu.memLp.toLp ∈ Vᗮ := by
    intro u hu
    rw [hu.isWeakImage_zero_iff hR₁ hΩ, Submodule.mem_orthogonal']
    refine ⟨fun h y hy => ?_, fun h φ hφ => h _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨φ, hφ, rfl⟩ := hy
      exact h φ hφ
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]
  have hαV := (hpair hα).1 hSα
  have hexact : ∀ {ξ : Space → E₀} (hξ : IsTest ξ),
      (hR₁.memLp_periodise hΩ (T.isTest_apply hξ).1).toLp ∈ Vᗮ := fun hξ =>
    (hpair (hR₁.isSquareIntegrableField_periodise hΩ (T.isTest_apply hξ).1)).1
      (IsInvariantOperator.isWeakImage_zero_periodise_apply hR₀ hT hST hξ)
  set ψ := (hR₁.memLp_periodise hΩ hφ).toLp
  obtain ⟨u, hu, huψ⟩ := hR₁.exists_field hΩ (Vᗮ.starProjection ψ)
  have hperp : ∀ y ∈ Vᗮ, ⟪y, hu.memLp.toLp⟫ = ⟪y, ψ⟫ := fun y hy => by
    rw [huψ, eq_comm, ← sub_eq_zero, ← inner_sub_right]
    exact (real_inner_comm _ _).trans (Submodule.starProjection_inner_eq_zero ψ y hy)
  have huV : hu.memLp.toLp ∈ Vᗮ := huψ ▸ Submodule.starProjection_apply_mem _ ψ
  have hA := hT.formalAdjoint hR₀ hR₁
  have hv := hR₀.isSquareIntegrableField_periodise hΩ (T.formalAdjoint.isTest_apply hφ).1
  have hTu : T.formalAdjoint.IsWeakImage u (periodise R₀ (T.formalAdjoint.apply φ)) := by
    intro ξ hξ
    have hP := hR₁.isSquareIntegrableField_periodise hΩ hφ
    have hφ0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    rw [T.formalAdjoint_formalAdjoint, ← hR₁.inner_toLp_periodise hΩ hu.isInvariantField
      hu.aestronglyMeasurable hu.memLp (T.isTest_apply hξ).1, real_inner_comm,
      hperp _ (hexact hξ), real_inner_comm, hR₁.inner_toLp_periodise hΩ hP.isInvariantField
      hP.aestronglyMeasurable hP.memLp (T.isTest_apply hξ).1]
    have h := T.formalAdjoint.integral_inner_apply ((hR₁.contDiffOn_periodise
      hφ.hasCompactSupport hφ.tsupport_subset hφ0 hφ.contDiff.contDiffOn).of_le (by simp)) hξ
    rw [T.formalAdjoint_formalAdjoint] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_upperHalf] with x hx
    rw [hA.apply_periodise hR₁ hφ hx]
  rw [← hperp _ hαV]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (IsInvariantOperator.norm_le_of_isWeakImage hR₀ hR₁ hR₂ hΩ hT hS hW hu hv
      ((hpair hu).2 huV) hTu) (norm_nonneg _))

/-- Periodised test fields with their periodised adjoint images depend linearly on the field. -/
theorem exists_toLp_periodise_add_smul (hR₀ : IsTransport R₀) (hR₁ : IsTransport R₁)
    (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) {φ φ' : Space → E₁} (hφ : IsTest φ)
    (hφ' : IsTest φ') (c : ℝ) :
    ∃ h : IsTest (fun x => φ x + c • φ' x),
      ((hR₁.memLp_periodise hΩ h).toLp,
        (hR₀.memLp_periodise hΩ (T.formalAdjoint.isTest_apply h).1).toLp) =
      ((hR₁.memLp_periodise hΩ hφ).toLp,
        (hR₀.memLp_periodise hΩ (T.formalAdjoint.isTest_apply hφ).1).toLp) +
      c • ((hR₁.memLp_periodise hΩ hφ').toLp,
        (hR₀.memLp_periodise hΩ (T.formalAdjoint.isTest_apply hφ').1).toLp) := by
  have hK : IsCompact (tsupport φ ∪ tsupport φ') :=
    hφ.hasCompactSupport.union hφ'.hasCompactSupport
  have hKu := union_subset hφ.tsupport_subset hφ'.tsupport_subset
  have h1 : ∀ x ∉ tsupport φ ∪ tsupport φ', φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (.inl h)
  have h2 : ∀ x ∉ tsupport φ ∪ tsupport φ', φ' x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (.inr h)
  have hsub : tsupport (fun x => φ x + c • φ' x) ⊆ tsupport φ ∪ tsupport φ' :=
    closure_minimal (fun x hx => by_contra fun h => hx (by simp [h1 x h, h2 x h])) hK.isClosed
  have h : IsTest (fun x => φ x + c • φ' x) := ⟨hφ.contDiff.add (hφ'.contDiff.const_smul c),
    hK.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hKu⟩
  have hT1 : ∀ x ∉ tsupport φ ∪ tsupport φ', T.formalAdjoint.apply φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' =>
      hx (.inl ((T.formalAdjoint.isTest_apply hφ).2 h'))
  have hT2 : ∀ x ∉ tsupport φ ∪ tsupport φ', T.formalAdjoint.apply φ' x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' =>
      hx (.inr ((T.formalAdjoint.isTest_apply hφ').2 h'))
  have happ : T.formalAdjoint.apply (fun x => φ x + c • φ' x) =
      fun x => T.formalAdjoint.apply φ x + c • T.formalAdjoint.apply φ' x := funext fun x =>
    T.formalAdjoint.apply_add_smul (hφ.contDiff.differentiable (by simp) x)
      (hφ'.contDiff.differentiable (by simp) x) c
  refine ⟨h, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst]
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact ae_of_all _ fun p => periodise_add_smul hK hKu h1 h2 c (toEuclidean_mem_upperHalf p)
  · simp only [Prod.snd_add, Prod.smul_snd]
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    refine ae_of_all _ fun p => ?_
    rw [happ]
    exact periodise_add_smul hK hKu hT1 hT2 c (toEuclidean_mem_upperHalf p)

/-- **Exactness in the mean square.** A square integrable invariant field in the weak kernel of `S`
is a weak image under `T` of a square integrable invariant field. -/
theorem IsInvariantOperator.exists_isWeakImage (hR₀ : IsTransport R₀) (hR₁ : IsTransport R₁)
    (hR₂ : IsTransport R₂) (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure)
    (hT : IsInvariantOperator R₀ R₁ T) (hS : IsInvariantOperator R₁ R₂ S)
    (hST : ∀ f : Space → E₀, ContDiffOn ℝ ∞ f upperHalf → ∀ v ∈ upperHalf,
      S.apply (T.apply f) v = 0)
    (hW : ∀ w : Space → E₁, IsTest w →
      ∫⁻ p in Ω, ‖periodise R₁ w p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure ≤
        ∫⁻ p in Ω, ‖periodise R₂ (S.apply w) p.toEuclidean‖ₑ ^ 2 ∂hyperbolicMeasure +
          ∫⁻ p in Ω, ‖periodise R₀ (T.formalAdjoint.apply w) p.toEuclidean‖ₑ ^ 2
            ∂hyperbolicMeasure)
    {α : Space → E₁} (hα : IsSquareIntegrableField R₁ Ω α) (hSα : S.IsWeakImage α fun _ => 0) :
    ∃ η : Space → E₀, IsSquareIntegrableField R₀ Ω η ∧ T.IsWeakImage η α := by
  let pair := fun (φ : Space → E₁) (hφ : IsTest φ) =>
    ((hR₁.memLp_periodise hΩ hφ).toLp,
      (hR₀.memLp_periodise hΩ (T.formalAdjoint.isTest_apply hφ).1).toLp)
  have hlin : ∀ {φ φ' : Space → E₁} (hφ : IsTest φ) (hφ' : IsTest φ') (c : ℝ),
      ∃ h : IsTest (fun x => φ x + c • φ' x), pair _ h = pair φ hφ + c • pair φ' hφ' :=
    fun hφ hφ' c => exists_toLp_periodise_add_smul hR₀ hR₁ hΩ hφ hφ' c
  have htest0 : IsTest (fun _ => (0 : E₁)) :=
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  have hzero : pair _ htest0 = 0 := by
    obtain ⟨h, hh⟩ := hlin htest0 htest0 (-1)
    simpa using hh
  let W : Submodule ℝ (Lp E₁ 2 (hyperbolicMeasure.restrict Ω) ×
      Lp E₀ 2 (hyperbolicMeasure.restrict Ω)) :=
    { carrier := {x | ∃ (φ : Space → E₁) (hφ : IsTest φ), x = pair φ hφ}
      zero_mem' := ⟨_, htest0, hzero.symm⟩
      add_mem' := by
        rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
        obtain ⟨h, hh⟩ := hlin hφ hφ' 1
        exact ⟨_, h, by rw [hh, one_smul]⟩
      smul_mem' := by
        rintro c _ ⟨φ, hφ, rfl⟩
        obtain ⟨h, hh⟩ := hlin htest0 hφ c
        exact ⟨_, h, by rw [hh, hzero, zero_add]⟩ }
  let f : W →ₗ[ℝ] ℝ := (innerₛₗ ℝ hα.memLp.toLp).comp ((LinearMap.fst ℝ _ _).comp W.subtype)
  let g : W →ₗ[ℝ] Lp E₀ 2 (hyperbolicMeasure.restrict Ω) :=
    (LinearMap.snd ℝ _ _).comp W.subtype
  have hfg : ∀ x : W, |f x| ≤ ‖hα.memLp.toLp‖ * ‖g x‖ := by
    rintro ⟨_, φ, hφ, rfl⟩
    exact IsInvariantOperator.abs_inner_periodise_le hR₀ hR₁ hR₂ hΩ hT hS hST hW hα hSα hφ
  have hker : LinearMap.ker g ≤ LinearMap.ker f := fun x hx => by
    have h := hfg x
    rw [LinearMap.mem_ker.1 hx, norm_zero, mul_zero, abs_nonpos_iff] at h
    exact LinearMap.mem_ker.2 h
  let l : LinearMap.range g →ₗ[ℝ] ℝ :=
    ((LinearMap.ker g).liftQ f hker).comp g.quotKerEquivRange.symm.toLinearMap
  have hl : ∀ x : W, l ⟨g x, LinearMap.mem_range_self g x⟩ = f x := fun x => by
    simp [l, LinearMap.quotKerEquivRange_symm_apply_image]
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq (LinearMap.range g)
    (l.mkContinuous ‖hα.memLp.toLp‖ (by
      rintro ⟨_, x, rfl⟩
      rw [hl, Real.norm_eq_abs]
      exact hfg x))
  obtain ⟨η, hη, hηL⟩ := hR₀.exists_field hΩ ((toDual ℝ _).symm L)
  refine ⟨η, hη, fun φ hφ => ?_⟩
  rw [← hR₀.inner_toLp_periodise hΩ hη.isInvariantField hη.aestronglyMeasurable hη.memLp
      (T.formalAdjoint.isTest_apply hφ).1,
    ← hR₁.inner_toLp_periodise hΩ hα.isInvariantField hα.aestronglyMeasurable hα.memLp hφ,
    hηL, toDual_symm_apply]
  exact ((hL ⟨_, LinearMap.mem_range_self g ⟨_, φ, hφ, rfl⟩⟩).trans
    (hl ⟨_, φ, hφ, rfl⟩)).symm

end

end Canon

end
