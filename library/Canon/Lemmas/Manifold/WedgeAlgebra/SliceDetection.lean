/-
The integrals of a form on a product over the copies of the first factor.
-/
import Canon.Lemmas.Manifold.Integral.ParametricContinuity
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.Manifold.LocalCohomology.PairingDetection

/-!
# The integrals over the copies of the first factor

Let `r` be a form on `M × N` whose degree is the dimension of `M`.  Its integral over `M × {y}` is a
continuous function of `y`, which is given by the integrals of `r ∧ π₂*ζ` for forms `ζ` on `N`.

## Main results

* `Manifold.WedgeAlgebra.integral_wedgeForms_pullback_snd_eq_integral`: Fubini's theorem.
* `Manifold.WedgeAlgebra.integral_slice_eq_of_forall`: the integral over `M × {y}` is detected by
  forms with support near `y`.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.WedgeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N] {k l : ℕ}
  {r : (z : M × N) → TangentSpace (I.prod J) z [⋀^Fin k]→L[ℝ] ℝ}

/-- **Fubini's theorem** for the product of a form of the degree of `M` and a form of top degree
pulled back from `N`. -/
theorem integral_wedgeForms_pullback_snd_eq_integral (oM : Orientation I M) (oN : Orientation J N)
    (hk : k = finrank ℝ E) (hl : l = finrank ℝ F) (hr : IsSmoothForm (I.prod J) r)
    {ζ : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] ℝ} (hζ : IsSmoothForm J ζ) :
    integral (I.prod J) (oM.prod oN) (wedgeForms r (pullback (I.prod J) J Prod.snd ζ)) =
      integral J oN fun y => integral I oM (pullback I (I.prod J) (fun x => (x, y)) r) • ζ y := by
  subst hk hl
  refine integral_prod_eq_integral_integral_swap oM oN rfl rfl finrank_prod.symm
    ((isSmoothForm_wedgeForms hr (hζ.pullback contMDiff_snd)).continuousInCharts (I.prod J))
    (β := fun y w => ζ y w • pullback I (I.prod J) (fun x => (x, y)) r)
    (fun x y v w => ?_) fun y w => ?_
  · rw [concatFrame_eq_elimVectors v w rfl rfl rfl]
    have hsnd : (show (E × F) [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ from
        pullback (I.prod J) J Prod.snd ζ (x, y)) =
        (show F [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ from ζ y).compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ E F) := by
      rw [pullback, mfderiv_snd]
      rfl
    have hfst : pullback I (I.prod J) (fun x => (x, y)) r x v =
        (show (E × F) [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ from r (x, y)) fun i => (v i, 0) := by
      rw [pullback_apply, mfderiv_prod_left]
      rfl
    have e := wedgeAt_snd (E := E) (F := F)
      (show (E × F) [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ from r (x, y))
      (show F [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ from ζ y) v w
    rw [← hsnd, ← hfst, mul_comm] at e
    refine Eq.trans (congrArg _ (funext fun i => ?_)) e
    obtain ⟨i | i, rfl⟩ := (ContinuousAlternatingMap.appendSlots rfl).surjective i
    · exact (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)).trans
        (Fin.append_left (fun i => ((v i, 0) : E × F)) (fun j => (0, w j)) i).symm
    · exact (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)).trans
        (Fin.append_right (fun i => ((v i, 0) : E × F)) (fun j => (0, w j)) i).symm
  · exact (mul_comm _ _).trans (LocalCohomology.integral_smul_form _ _ _ rfl).symm

omit [MeasurableSpace F] [BorelSpace F] in
/-- The integral over `M × {y}` depends continuously on `y`. -/
theorem continuous_integral_slice (oM : Orientation I M) (hk : k = finrank ℝ E)
    (hr : IsSmoothForm (I.prod J) r) :
    Continuous fun y : N => integral I oM (pullback I (I.prod J) (fun x => (x, y)) r) := by
  have hs : ContMDiff (J.prod I) (I.prod J) ∞ (Prod.swap : N × M → M × N) :=
    contMDiff_snd.prodMk contMDiff_fst
  refine (continuous_integral_pullback_slice hk oM (hr.pullback hs)).congr fun y => ?_
  rw [← pullback_comp (hs.mdifferentiable (by simp))
    ((contMDiff_const.prodMk contMDiff_id : ContMDiff I (J.prod I) ∞ fun x : M =>
      ((y, x) : N × M)).mdifferentiable (by simp))]
  rfl

/-- **The integral over `M × {y}` is detected by forms on `N` with support near `y`.** -/
theorem integral_slice_eq_of_forall (oM : Orientation I M) (oN : Orientation J N)
    (hk : k = finrank ℝ E) (hl : l = finrank ℝ F) (hr : IsSmoothForm (I.prod J) r) {y : N}
    {V : Set N} (hV : V ∈ 𝓝 y) {c : ℝ}
    (h : ∀ ζ : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] ℝ, IsSmoothForm J ζ →
      (∀ y ∉ V, ζ y = 0) → integral (I.prod J) (oM.prod oN)
        (wedgeForms r (pullback (I.prod J) J Prod.snd ζ)) = c * integral J oN ζ) :
    integral I oM (pullback I (I.prod J) (fun x => (x, y)) r) = c := by
  have hc := continuous_integral_slice (J := J) (N := N) oM hk hr
  set Φ : N → ℝ := fun y => integral I oM (pullback I (I.prod J) (fun x => (x, y)) r)
  subst hl
  obtain ⟨ζ, hζ, hζy, hζV⟩ := LocalCohomology.exists_isSmoothForm_apply_eq_of_mem_nhds (I := J) hV
    (basisDetForm (finBasis ℝ F))
  have hcont {f : N → ℝ} (hf : Continuous f)
      {ζ : (y : N) → TangentSpace J y [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ}
      (hζ : ContinuousInCharts J ζ) : ContinuousInCharts J fun y => f y • ζ y := fun e v =>
    hf.continuousOn.smul (hζ e v)
  have h0 := apply_eq_zero_of_forall_exists_integral_smul_eq_zero oN rfl
    (hcont (hc.sub (continuous_const (y := c))) (hζ.continuousInCharts J)) (x := y) fun U hU => by
    obtain ⟨g, -, hg⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := J) y).mem_iff.1 hU
    refine ⟨g, g.contMDiff.continuous, fun _ => g.nonneg, by simp, fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hg h), ?_⟩
    have hgζ := IsSmoothForm.fun_smul g.contMDiff hζ
    have h1 := h _ hgζ fun z hz => by rw [hζV z hz, smul_zero]
    rw [integral_wedgeForms_pullback_snd_eq_integral oM oN hk rfl hr hgζ] at h1
    have h2 := integral_add_of_continuousInCharts J oN
      (hcont g.contMDiff.continuous (hcont (hc.sub (continuous_const (y := c)))
        (hζ.continuousInCharts J))) (hcont (continuous_const (y := c)) (hgζ.continuousInCharts J))
          rfl
    have h3 := LocalCohomology.integral_smul_form oN c (fun y => g y • ζ y) rfl
    refine add_eq_right.1 (h2.symm.trans (Eq.trans (congrArg _ (funext fun z => ?_))
      (h1.trans h3.symm)))
    rw [smul_comm (g z), ← add_smul, Pi.sub_apply, sub_add_cancel]
  have h1 : (Φ y - c) * (finBasis ℝ F).det (finBasis ℝ F) = 0 := DFunLike.congr_fun (hζy ▸ h0) _
  rwa [Basis.det_self, mul_one, sub_eq_zero] at h1

end Manifold.WedgeAlgebra
