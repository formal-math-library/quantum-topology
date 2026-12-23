/-
A compact surface as a part of an open one.
-/
import Canon.Lemmas.Checks.HigherBord.ClosedDouble
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SuperlevelPush
import Canon.Manifold.ModelChangeEuclidean

/-!
# A compact surface in a surface without boundary

A compact oriented surface with boundary lies in its double.  A function of the height of the double
describes it as a sublevel set; it vanishes on a given compact part of the interior and is regular
near the edge.

## Main results

* `Sutured.DiagramModel.exists_shell`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

/-- A decreasing function that vanishes from `δ` on and has the value one at zero. -/
private def profile (δ t : ℝ) : ℝ := Real.exp 1 * expNegInvGlue (1 - t / δ)

private theorem contDiff_profile (δ : ℝ) : ContDiff ℝ ∞ (profile δ) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop))

private theorem profile_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : profile δ t = 0 := by
  rw [profile, expNegInvGlue.zero_of_nonpos, mul_zero]
  rwa [sub_nonpos, one_le_div hδ]

private theorem profile_of_lt {δ t : ℝ} (hδ : 0 < δ) (ht : t < δ) :
    profile δ t = Real.exp (1 - (1 - t / δ)⁻¹) := by
  have h1 : 0 < 1 - t / δ := sub_pos.2 ((div_lt_one hδ).2 ht)
  rw [profile, expNegInvGlue, if_neg h1.not_ge, ← Real.exp_add, ← sub_eq_add_neg]

private theorem profile_le_one_iff {δ t : ℝ} (hδ : 0 < δ) : profile δ t ≤ 1 ↔ 0 ≤ t := by
  rcases lt_or_ge t δ with ht | ht
  · have h1 : 0 < 1 - t / δ := sub_pos.2 ((div_lt_one hδ).2 ht)
    rw [profile_of_lt hδ ht, Real.exp_le_one_iff, sub_nonpos, one_le_inv₀ h1, sub_le_self_iff,
      le_div_iff₀ hδ, zero_mul]
  · rw [profile_of_le hδ ht]
    exact iff_of_true zero_le_one (hδ.le.trans ht)

private theorem profile_eq_one_iff {δ t : ℝ} (hδ : 0 < δ) : profile δ t = 1 ↔ t = 0 := by
  rcases lt_or_ge t δ with ht | ht
  · have h1 : 0 < 1 - t / δ := sub_pos.2 ((div_lt_one hδ).2 ht)
    rw [profile_of_lt hδ ht, Real.exp_eq_one_iff, sub_eq_zero, eq_comm, inv_eq_one, sub_eq_self,
      div_eq_zero_iff, or_iff_left hδ.ne']
  · rw [profile_of_le hδ ht]
    exact iff_of_false zero_ne_one (hδ.trans_le ht).ne'

private theorem hasDerivAt_profile {δ t : ℝ} (hδ : 0 < δ) (ht : t < δ) :
    ∃ d ≠ 0, HasDerivAt (profile δ) d t := by
  have h1 : 0 < 1 - t / δ := sub_pos.2 ((div_lt_one hδ).2 ht)
  have h2 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - t / δ)
  have h3 : HasDerivAt (fun t : ℝ => 1 - t / δ) (-(1 / δ)) t :=
    ((hasDerivAt_id t).div_const δ).const_sub 1
  refine ⟨_, ?_, ((h2.comp t h3).const_mul (Real.exp 1)).congr_of_eventuallyEq
    (.of_forall fun t => by simp [profile])⟩
  have h4 := expNegInvGlue.pos_of_pos h1
  simp [h4.ne', h1.ne', hδ.ne']

/-- **A compact surface in an open one.**  A compact oriented surface `F` with boundary is the part
`ρ ≤ 1` of an oriented surface without boundary, where `ρ` vanishes near a given compact part of the
interior and is regular near the edge. -/
theorem exists_shell {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] (oF : Manifold.Orientation (𝓡∂ 2) F)
    {K : Set F} (hK : IsCompact K) (hKi : K ⊆ (𝓡∂ 2).interior F) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : SecondCountableTopology S)
      (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℝ, ℂ) ∞ S) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S)
      (θ : F → S) (ρ : S → ℝ),
      IsClosedEmbedding θ ∧
      (∀ x ∈ (𝓡∂ 2).interior F, IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ θ x ∧
        oF.PreservesAt oS θ x) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ y, 0 ≤ ρ y) ∧ range θ = {y | ρ y ≤ 1} ∧
      (∀ x, ρ (θ x) = 1 ↔ x ∈ (𝓡∂ 2).boundary F) ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 (θ x), ρ y = 0) ∧
      ∀ y, 3 / 4 ≤ ρ y → ρ y ≤ 1 → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ y ≠ 0 := by
  obtain ⟨X, i, h, -, -, hi, hinj, hio, hh, hrange, hbd, hreg⟩ :=
    Checks.BoundedManifold.exists_closed_half_retraction (m := 1) oF
  -- the closed surface over the plane
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let ψ := Manifold.halfSpaceInterior 2 ≫ₕ L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source :=
    L.contDiff.contMDiff.comp_contMDiffOn
      ((Manifold.contMDiffOn_halfSpaceInterior 2 ∞).mono fun _ hx => hx.1)
  have hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ.symm ψ.target :=
    (Manifold.contMDiffOn_halfSpaceInterior_symm 2 ∞).comp
      L.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy.2
  have hX (x : X.carrier) : chartAt (EuclideanHalfSpace 2) x x ∈ ψ.source :=
    ⟨Manifold.chartAt_mem_source_halfSpaceInterior 2 X.carrier x, mem_univ _⟩
  let S := Manifold.ModelChange ψ X.carrier hX
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := Manifold.ModelChange.isManifold _ _ hψ hψ' X.carrier hX
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  let Φ : X.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓘(ℝ, ℂ)⟯ S :=
    Manifold.ModelChange.diffeomorph _ _ hψ hψ' X.carrier hX
  let oS : Manifold.Orientation 𝓘(ℝ, ℂ) S := X.orientation.comap Φ.symm
    (Φ.symm.contMDiff.of_le (by simp))
    fun x => (Φ.symm.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let θ : F → S := Φ ∘ i
  let g : S → ℝ := h ∘ Φ.symm
  have hθ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ θ := Φ.contMDiff.comp hi
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g := hh.comp Φ.symm.contMDiff
  have hreg' (x : S) (hx : g x = 0) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x ≠ 0 := by
    intro h0
    refine hreg (Φ.symm x) hx ?_
    have h3 := mfderiv_comp (Φ.symm x) (hg.mdifferentiable (by simp) (Φ (Φ.symm x)))
      (Φ.mdifferentiable (by simp) _)
    rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g (Φ (Φ.symm x)) = 0 from h0] at h3
    exact h3.trans (ContinuousLinearMap.zero_comp _)
  obtain ⟨δ₀, hδ₀, hKδ⟩ := hK.exists_forall_le' (f := g ∘ θ) (a := 0)
    (hg.continuous.comp hθ.continuous).continuousOn fun x hx => by
      have h3 : i x ∈ {y | 0 ≤ h y} := hrange ▸ mem_range_self x
      refine lt_of_le_of_ne h3 fun h4 => ?_
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hKi hx) ((hbd x).2 h4.symm)
  obtain ⟨δ, hδ, hδδ, hδreg⟩ := Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hg hδ₀
    (isClosed_Icc.preimage hg.continuous).isCompact hreg'
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oS,
    θ, profile δ ∘ g, hθ.continuous.isClosedEmbedding hinj, fun x hx => ?_,
    (contDiff_profile δ).contMDiff.comp hg, fun y => ?_, ?_, fun x => ?_, fun x hx => ?_,
    fun y h3 h4 => ?_⟩
  · have h3 : oF.PreservesAt oS θ x := Manifold.Orientation.PreservesAt.of_comp_left (g := Φ.symm)
      (Manifold.Orientation.preserves_comap X.orientation Φ.symm _ _ _) (hio x)
      (Φ.symm.mdifferentiable (by simp) _) (hθ.mdifferentiable (by simp) x)
    refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx (.of_forall hθ) ?_, h3⟩
    obtain ⟨B, hB, -⟩ := h3
    exact (funext hB : (B : _ → _) = _) ▸ B.bijective
  · exact mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)
  · exact (hrange : range θ = {y | 0 ≤ g y}).trans
      (Set.ext fun y => (profile_le_one_iff hδ).symm)
  · exact (profile_eq_one_iff hδ).trans (hbd x).symm
  · filter_upwards [(hg.continuous.tendsto _).eventually (lt_mem_nhds (hδδ.trans_le (hKδ x hx)))]
      with y hy using profile_of_le hδ hy.le
  · have h5 : g y < δ := lt_of_not_ge fun h5 => by
      rw [comp_apply, profile_of_le hδ h5] at h3
      norm_num at h3
    have h6 : 0 ≤ g y := (profile_le_one_iff hδ).1 h4
    obtain ⟨d, hd, hd'⟩ := hasDerivAt_profile hδ h5
    obtain ⟨v, hv⟩ : ∃ v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g y v ≠ 0 := by
      by_contra! h7
      exact hδreg y (by rw [sub_zero, abs_of_nonneg h6]; exact h5.le) (ContinuousLinearMap.ext h7)
    intro h7
    have h8 := Manifold.mfderiv_real_comp_apply hd' (hg.mdifferentiable (by simp) y) v
    refine mul_ne_zero hd hv (h8.symm.trans ?_)
    exact congrArg (fun A => A v) h7

end Sutured.DiagramModel

end
