/-
Functions that are holomorphic for a complex structure, along holomorphic maps.
-/
import Canon.Lemmas.StatementNotions.ChernForm.ComplexStructure

/-!
# Holomorphic functions along holomorphic maps

A function on the smooth points of a complex scheme whose differential is linear for the complex
structure is, to first order, a complex linear combination of regular functions.  So it is complex
differentiable along every map along which the regular functions are.

## Main results

* `StatementNotions.IsComplexStructure.differentiableAt_comp`
-/

open AlgebraicGeometry CategoryTheory Scheme.ValuedPoints Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

/-- A real linear map that turns `J` into the multiplication by `i` is a complex linear function of
every injective map with this property. -/
theorem exists_complexLinear_factor {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q]
    [Module ℂ Q] {D : E →ₗ[ℝ] Q} {A : E →ₗ[ℝ] ℂ} {J : E → E}
    (hD : ∀ v, D (J v) = Complex.I • D v) (hA : ∀ v, A (J v) = Complex.I * A v)
    (hinj : LinearMap.ker D = ⊥) : ∃ L : Q →ₗ[ℂ] ℂ, ∀ v, L (D v) = A v := by
  obtain ⟨R, hR⟩ := D.exists_leftInverse_of_injective hinj
  replace hR (v : E) : R (D v) = v := LinearMap.congr_fun hR v
  refine ⟨{ toFun := fun w => (A (R w) - Complex.I * A (R (Complex.I • w))) / 2
            map_add' := fun w w' => ?_
            map_smul' := fun c w => ?_ }, fun v => ?_⟩
  · simp only [smul_add, map_add]
    ring
  · have h (w : Q) : R (c • w) = c.re • R w + c.im • R (Complex.I • w) := by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
      rw [map_add, map_smul, map_smul]
    rw [smul_comm, h, h, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    simp only [map_add, map_smul, map_neg, smul_neg, Complex.real_smul, RingHom.id_apply,
      smul_eq_mul]
    linear_combination (A (R w) - Complex.I * A (R (Complex.I • w))) / 2 * Complex.re_add_im c +
      c.im / 2 * A (R (Complex.I • w)) * Complex.I_mul_I
  · change (A (R (D v)) - Complex.I * A (R (Complex.I • D v))) / 2 = A v
    rw [← hD, hR, hR, hA, ← mul_assoc, Complex.I_mul_I]
    ring

/-- A function `φ` on a manifold whose differential at `s y` is linear for the complex structure `J`
is complex differentiable along `s` if `F` is, for a map `F` with an injective differential that is
linear for `J`. -/
theorem differentiableAt_comp_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Q V : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] [FiniteDimensional ℂ Q] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {φ : M → ℂ} {F : M → Q} {s : V → M} {y : V}
    {J : TangentSpace I (s y) → TangentSpace I (s y)} (hs : ContinuousAt s y)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℂ) φ (s y)) (hF : MDifferentiableAt I 𝓘(ℝ, Q) F (s y))
    (hφJ : ∀ v, mvfderiv I φ (s y) (J v) = Complex.I * mvfderiv I φ (s y) v)
    (hFJ : ∀ v, mvfderiv I F (s y) (J v) = Complex.I • mvfderiv I F (s y) v)
    (hinj : ∀ v, mvfderiv I F (s y) v = 0 → v = 0)
    (hFs : DifferentiableAt ℂ (fun z => F (s z)) y) : DifferentiableAt ℂ (fun z => φ (s z)) y := by
  let D : E →L[ℝ] Q := mvfderiv I F (s y)
  let A : E →L[ℝ] ℂ := mvfderiv I φ (s y)
  have hker : LinearMap.ker D.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.2 hinj
  obtain ⟨L, hL⟩ := exists_complexLinear_factor (A := A.toLinearMap) hFJ hφJ hker
  let κ := extChartAt I (s y)
  have h1 : HasFDerivWithinAt (φ ∘ κ.symm) A (Set.range I) (κ (s y)) := hφ.hasMFDerivAt.2
  have h2 : HasFDerivWithinAt (F ∘ κ.symm) D (Set.range I) (κ (s y)) := hF.hasMFDerivAt.2
  have h3 := h1.sub ((L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasFDerivWithinAt
    _ h2)
  have h4 : A - (L.toContinuousLinearMap.restrictScalars ℝ).comp D = 0 :=
    ContinuousLinearMap.ext fun v => sub_eq_zero.2 (hL v).symm
  rw [h4] at h3
  have h5 : Tendsto (fun z => κ (s z)) (𝓝 y) (𝓝[Set.range I] κ (s y)) := tendsto_nhdsWithin_iff.2
    ⟨(continuousAt_extChartAt (s y)).comp hs, .of_forall fun z => ⟨_, rfl⟩⟩
  have h6 := ((hasFDerivWithinAt_iff_isLittleO.1 h3).trans_isBigO (h2.isTheta_sub
    (LinearMap.isClosedEmbedding_of_injective hker).isInducing).isBigO_symm).comp_tendsto h5
  have h7 : ∀ᶠ z in 𝓝 y, κ.symm (κ (s z)) = s z :=
    (hs.eventually (extChartAt_source_mem_nhds _)).mono fun z hz => κ.left_inv hz
  have h8 : HasFDerivAt (𝕜 := ℂ) (fun z => φ (s z) - L (F (s z))) 0 y := by
    refine hasFDerivAt_iff_isLittleO.2 ((h6.congr' (h7.mono fun z hz => ?_)
      (h7.mono fun z hz => ?_)).trans_isBigO hFs.hasFDerivAt.isBigO_sub)
    · simp [hz, h7.self_of_nhds]
    · simp [hz, h7.self_of_nhds]
  exact (h8.differentiableAt.add (L.toContinuousLinearMap.differentiableAt.comp y
    hFs)).congr_of_eventuallyEq (.of_forall fun z => (sub_add_cancel _ _).symm)

/-- **Holomorphic functions along holomorphic maps**: a function whose differential is linear for
the complex structure is complex differentiable along a map if the regular functions are. -/
theorem IsComplexStructure.differentiableAt_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {X : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X}
    {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} (h : IsComplexStructure I j J)
    {φ : M → ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {s : V → M} {y : V}
    (hs : ContinuousAt s y) (hφ : MDifferentiableAt I 𝓘(ℝ, ℂ) φ (s y))
    (hJ : ∀ v, mvfderiv I φ (s y) (J (s y) v) = Complex.I * mvfderiv I φ (s y) v)
    (hf : ∀ {W : X.left.Opens} (f : Γ(X.left, W)), s y ∈ pointsOver j W →
      DifferentiableAt ℂ (fun z => regularFunction j f (s z)) y) :
    DifferentiableAt ℂ (fun z => φ (s z)) y := by
  obtain ⟨t, ht⟩ := exists_finset_injective (V := E)
    (ι := {f : Σ W : X.left.Opens, Γ(X.left, W) // s y ∈ pointsOver j f.1})
    (fun f => (show E →L[ℝ] ℂ from mvfderiv I (regularFunction j f.1.2) (s y)).toLinearMap)
    fun v hv => h.2.2 (s y) v fun {W} f hf => hv ⟨⟨W, f⟩, hf⟩
  let F (x : M) (f : t) : ℂ := regularFunction j f.1.1.2 x
  have hF : MDifferentiableAt I 𝓘(ℝ, t → ℂ) F (s y) :=
    (contMDiffAt_pi_space.2 fun f : t => h.contMDiffAt _ f.1.2).mdifferentiableAt (by simp)
  have hFd (f : t) (v : E) : (mvfderiv I F (s y) v : t → ℂ) f =
      mvfderiv I (regularFunction j f.1.1.2) (s y) v := by
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : t => ℂ)
      f).hasFDerivAt.hasMFDerivAt.comp (s y) hF.hasMFDerivAt).mfderiv
    exact (congrArg (fun L : E →L[ℝ] ℂ => L v) this).symm
  refine differentiableAt_comp_of_injective hs hφ hF hJ (fun v => funext fun f => ?_)
    (fun v hv => ht v fun f hf => ?_) (differentiableAt_pi.2 fun f => hf _ f.1.2)
  · exact (hFd f _).trans (((h.2.1 f.1.1.2).2 _ f.1.2 v).trans
      (congrArg (fun w => Complex.I * w) (hFd f v).symm))
  · exact (hFd ⟨f, hf⟩ v).symm.trans (congrFun hv _)

end StatementNotions
