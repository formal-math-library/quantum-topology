/-
The factor of a holonomy perturbation over a family of cobordisms is smooth.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.ComplementaryLemmas.InstantonFamilies.GradientFamily
import Canon.Lemmas.ComplementaryLemmas.InstantonFamilies.JumpingGradient
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Metric
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.ConstantPerturbation

/-!
# Factors of a perturbation

The perturbation terms over a cylinder vary smoothly with the translation vector and the time.  So a
holonomy perturbation whose gradient is not zero can be switched on and off by smooth factors only.

## Main result

* `RefinedNotions.InstantonFloer.contDiffAt_of_isSmoothTerm`
-/

open SingularInstanton TranslationFamily ComplementaryLemmas Metric
open scoped ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

namespace RefinedNotions.InstantonFloer

variable {N n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {G : (Fin N → ℝ) → Gram4} {c : EuclideanSpace ℝ (Fin 2)} {μ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- **The factor is smooth.**  If the gradients of `k p`, for the cylinder function `p` of a tube, are
smooth perturbation terms over the cylinder over a link, then the factor `k` is smooth. -/
theorem contDiffAt_of_isSmoothTerm (a : AuxData Γ M)
    (hμ : IsCylinder Γ.complement (farTube c) (fun w => (w 0).re) μ)
    (h : ∀ s : ℝ, cylinderFunctional (farTube c) (fun w => (w 0).re) μ (fun b _ => s • imUnit b) =
      Real.cos (s * (2 * Real.pi)))
    {k : (Fin N → ℝ) × ℝ → ℝ} {q₀ : (Fin N → ℝ) × ℝ}
    (hk : IsSmoothTermAt (fun _ _ => Γ.complement) G (fun τ t B => starTwo a.metric
      (variation Γ.complement
        (fun B => k (τ, t) * cylinderFunctional (farTube c) (fun w => (w 0).re) μ B) B))
      q₀.1 q₀.2) :
    ContDiffAt ℝ ∞ k q₀ := by
  set p := cylinderFunctional (farTube c) (fun w => (w 0).re) μ
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  -- for all auxiliary data on these slices there is a connection where the gradient is not zero
  have key {n' : ℕ} {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'} {M' : Form}
      (b : AuxData Γ' M') (e : Γ'.complement = Γ.complement) :
      ∃ B ∈ configurationSpace Γ'.complement b.metric M', ∃ x ∈ Γ.complement, ∃ l,
        starTwo a.metric (variation Γ.complement p B) l x ≠ 0 ∧ ∀ r : ℝ,
          starTwo a.metric (variation Γ.complement (fun B => r * p B) B) l x =
            r • starTwo a.metric (variation Γ.complement p B) l x := by
    have hG := b.isAdmissible.2.2.1
    have hA := b.isAdmissible.2.2.2.2.2.1
    rw [← e] at hμ
    obtain ⟨B, hB, i, x, hx, hne⟩ := exists_variation_farTube_ne_zero hG hA hμ h
    have h1 := (isTame_add hG hA hμ hμ 1 0).1.hasDifferentiableGradient
    simp only [one_mul, zero_mul, add_zero] at h1
    have h2 := (h1 B hB).1
    rw [e] at hx hne h2
    by_contra! h3
    refine hne (GaugeAnalysis.HopfHessian.starOne_starTwo (b := 0)
      (GaugeAnalysis.InstantonChain.posDef_metric a hx) (fun l => ?_) i |>.symm.trans ?_)
    · by_contra h4
      obtain ⟨r, hr⟩ := h3 B hB x hx l h4
      refine hr ?_
      rw [variation_const_mul hU hV (f := p) h2 r]
      simp [starTwo, Finset.smul_sum, smul_comm r]
    · simp [starOne]
  rcases hk with h0 | ⟨n', Γ', M', b, ⟨e, -⟩, hs⟩
  · obtain ⟨B, -, x, hx, l, hne, hr⟩ := key a rfl
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq (h0.mono fun q hq => ?_)
    have h1 := hq B l x hx
    exact (smul_eq_zero.1 ((hr (k q)).symm.trans h1)).resolve_right hne
  obtain ⟨B, hB, x, hx, l, hne, hr⟩ := key b e.symm
  set u := starTwo a.metric (variation Γ.complement p B) l x
  have h1 : ContDiffAt ℝ ∞ (fun q => k q • u) q₀ :=
    (hs B hB l x hx).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => (hr (k q)).symm)
  have h2 : ContDiffAt ℝ ∞ (fun q => ⟪u, k q • u⟫ / ‖u‖ ^ 2) q₀ :=
    (contDiffAt_const.inner ℝ h1).div_const _
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  change k q = ⟪u, k q • u⟫ / ‖u‖ ^ 2
  rw [inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))]

end RefinedNotions.InstantonFloer
