/-
The kernel on forms and functions of a simply connected closed three-manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation.Basic
import Canon.Lemmas.SeibergWitten.TurnDefect.FrameKernel

/-!
# The kernel on forms and functions when the manifold is simply connected

A pair of a form `b` and a function `f` in the kernel at zero is, written as the quaternion
`-2 f + b`, a weak solution of the signature operator, so it is smooth, `f` is constant and `b` is
harmonic.  On a simply connected manifold `b` is exact, hence zero.  So the kernel is the line of
the constant functions.

## Main results

* `SeibergWitten.finrank_formKernel_eq_one`: one dimension.
-/

open MeasureTheory Set Module Quaternion Manifold Manifold.SobolevEmbedding
open Manifold.FrameHodge
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- The quaternion of a form and a function. -/
private def pairQuaternion : V₈ →L[ℝ] ℍ[ℝ] :=
  ((-2 : ℝ) • (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] _)).smulRight (1 : ℍ[ℝ]) +
    imQCLM.comp ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] _))

/-- The real coordinate of the quaternion. -/
private theorem reCoord_pairQuaternion (v : V₈) :
    reCoord (pairQuaternion v) = -2 * v.2.2 := by
  have h : reCoord (1 : ℍ[ℝ]) = 1 := by simp [reCoord_apply]
  simp [pairQuaternion, h]

/-- The imaginary coordinates of the quaternion. -/
private theorem imCoord_pairQuaternion (v : V₈) (k : Fin 3) :
    imCoord k (pairQuaternion v) = v.2.1 k := by
  have h : imCoord k (1 : ℍ[ℝ]) = 0 := by fin_cases k <;> simp [imCoord_apply]
  simp [pairQuaternion, h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] in
/-- **A closed form of a simply connected manifold is exact.** -/
private theorem exists_frameDeriv_eq (he : IsLocalFrameOn I E ∞ e univ) {b : M → Fin 3 → ℝ}
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hcl : ∀ k x, frameCurl he (fun i y => b y i) k x = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ x k, b x k = frameDeriv e k f x := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have : Finite (Additive (Abelianization (FundamentalGroup M x₀))) :=
    Finite.of_surjective _
      (Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _))
  have : Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv x₀).toEquiv
  have hbs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => b x i := contMDiff_pi_space.1 hb
  obtain ⟨g, hg, hgd⟩ := exists_extDeriv_eq_of_finite_homology
    (isSmoothForm_ofFrame he hbs) (extDeriv_ofFrame_eq_zero he hbs hcl)
  have hgf : functionForm I (fun x => g x ![]) = g := funext fun x =>
    ContinuousAlternatingMap.ext fun v => by
      rw [Subsingleton.elim v ![]]
      rfl
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun x => g x ![] :=
    (isSmoothForm_constOfIsEmpty_iff _).1 (by rw [← hgf] at hg; exact hg)
  refine ⟨_, hf, fun x k => ?_⟩
  rw [← ofFrame_apply_frame he (fun i y => b y i) k x, ← hgd]
  conv_lhs => rw [← hgf]
  exact differential_apply (hf.mdifferentiableAt (by simp)) (e k x)

/-- A pair in the kernel is a constant function. -/
private theorem exists_const_of_mem_formKernel (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {v : Lp TripleSpace 2 (frameVolume e)} (hv : v ∈ formKernel hE he hu) :
    ∃ c : ℝ, v =ᵐ[frameVolume e] fun _ => tripleEquiv (0, 0, c) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨⟨J, hJ, rfl⟩, hP⟩ := hv
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, ContinuousLinearMap.coe_coe] at hJ hP
  obtain ⟨T, hT⟩ := exists_jetComp he pairQuaternion
  -- the quaternion solves the signature equation
  have hker : ∀ᵐ x ∂frameVolume e, signatureAt he x ((T J).1 x) = 0 := by
    filter_upwards [hT J, coeFn_linearizationL_zero hE he hu J,
      Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3
    rw [hJ, h3] at h2
    have h4 := tripleEquiv.injective (h2.symm.trans (map_zero tripleEquiv).symm)
    rw [← mk_coord (signatureAt he x ((T J).1 x)), h1]
    have h5 := fun k => congrArg (fun w : V₈ => w.2.1 k) h4
    have h6 := congrArg (fun w : V₈ => w.2.2) h4
    simp [linearizationSymbol, linearizationForm, linearizationFunction, quadraticPolar_eq,
      spinorInner, spinorSMul, clifford] at h5 h6
    have h7 : reCoord (signatureAt he x (pairQuaternion (J.1 x).1,
        fun i => pairQuaternion ((J.1 x).2 i))) = 0 := by
      simp only [reCoord_signatureAt, imCoord_pairQuaternion, h6, neg_zero]
    have h8 : (fun k => imCoord k (signatureAt he x (pairQuaternion (J.1 x).1,
        fun i => pairQuaternion ((J.1 x).2 i)))) = 0 := funext fun k => by
      simp only [imCoord_signatureAt, reCoord_pairQuaternion, imCoord_pairQuaternion,
        Pi.zero_apply]
      linarith [h5 k]
    rw [h7, h8]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Manifold.FrameHodge.mk]
  obtain ⟨q, hq, hTq, hSq⟩ := exists_contMDiff_ae_eq_of_weak he (h := fun x => ((T J).1 x).1)
    (k := fun _ => (0 : ℍ[ℝ])) ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp'
      (Lp.memLp (T J).1)) contMDiff_const fun φ hφ => by
    rw [← integral_inner_signatureAt he (T J) hφ]
    exact integral_congr_ae (hker.mono fun x hx => by simp only [hx])
  obtain ⟨hd, hh⟩ := frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq
  obtain ⟨hb, hcl, -⟩ := (mem_harmonicForms he).1 hh
  obtain ⟨f, hf, hbf⟩ := exists_frameDeriv_eq he hb hcl
  have h0 := eq_zero_of_mem_harmonicForms he hh hf hbf
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  refine ⟨-(1 / 2) * reCoord (q x₀), ?_⟩
  filter_upwards [coeFn_tripleIncl he J, hT J, hTq,
    coeFn_tripleProj (frameVolume e) formProj (tripleIncl he J)] with x h1 h2 h3 h4
  rw [← hP, h1] at h4
  have h5 := tripleEquiv.injective h4
  rw [ContinuousLinearEquiv.symm_apply_apply, formProj_apply] at h5
  rw [h2] at h3
  replace h3 : pairQuaternion (J.1 x).1 = q x := h3
  have h6 : (J.1 x).1.1 = 0 := congrArg Prod.fst h5
  have hre : reCoord (q x) = reCoord (q x₀) :=
    eq_of_frameDeriv_eq_zero he ((reCoord.contMDiff.comp hq).mdifferentiable (by simp)) hd x x₀
  refine h1.trans ?_
  refine congrArg tripleEquiv (Prod.ext h6 (Prod.ext (funext fun k => ?_) ?_))
  · rw [← imCoord_pairQuaternion (J.1 x).1 k, h3]
    exact congrFun (congrFun h0 x) k
  · have h7 := reCoord_pairQuaternion (J.1 x).1
    rw [h3, hre] at h7
    show (J.1 x).1.2.2 = -(1 / 2) * reCoord (q x₀)
    linarith

/-- **The kernel on forms and functions of a simply connected manifold** is a line. -/
theorem finrank_formKernel_eq_one (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    finrank ℝ (formKernel hE he hu) = 1 := by
  have hconst : ContMDiff I 𝓘(ℝ, V₈) ∞ fun _ : M => ((0, 0, 1) : V₈) := contMDiff_const
  have := isOpenPosMeasure_frameVolume he
  have hw := coeFn_tripleIncl he (smoothJet he hconst)
  have hjet := coeFn_smoothJet he hconst
  have hz : linearizationL hE he hu 0 (smoothJet he hconst) = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_linearizationL_zero hE he hu (smoothJet he hconst), hjet,
      Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply, ← map_zero tripleEquiv]
    refine congrArg tripleEquiv ?_
    simp [linearizationSymbol, linearizationSpinor, linearizationForm, linearizationFunction,
      frameDeriv_fun_const, quadraticPolar_eq, spinorInner, spinorSMul, clifford, dirac,
      spinorDeriv, Prod.ext_iff, funext_iff]
  have hmem : tripleIncl he (smoothJet he hconst) ∈ formKernel hE he hu := by
    refine ⟨⟨_, hz, rfl⟩, ?_⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero, ContinuousLinearMap.coe_coe]
    refine Lp.ext ?_
    filter_upwards [coeFn_tripleProj (frameVolume e) formProj
      (tripleIncl he (smoothJet he hconst)), hw, hjet] with x h1 h2 h3
    rw [h1, h2, h3]
    simp
  have hne : tripleIncl he (smoothJet he hconst) ≠ 0 := fun h => by
    have h1 : (fun _ : M => ((0, 0, 1) : V₈)) =ᵐ[frameVolume e] fun _ => 0 := by
      filter_upwards [hw, hjet, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x a1 a2 a3
      rw [h, a3, a2] at a1
      exact tripleEquiv.injective (a1.symm.trans (map_zero tripleEquiv).symm)
    obtain ⟨x₀⟩ : Nonempty M := inferInstance
    have h2 := congrFun ((continuous_const.ae_eq_iff_eq _ continuous_const).1 h1) x₀
    simp at h2
  refine finrank_eq_one ⟨_, hmem⟩ (fun h => hne (congrArg Subtype.val h)) fun v => ?_
  obtain ⟨c, hc⟩ := exists_const_of_mem_formKernel hE he hu v.2
  refine ⟨c, Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [Lp.coeFn_smul c (tripleIncl he (smoothJet he hconst)), hw, hjet, hc]
    with x h1 h2 h3 h4
  show (c • tripleIncl he (smoothJet he hconst) : Lp TripleSpace 2 (frameVolume e)) x = v.1 x
  rw [h1, Pi.smul_apply, h2, h3, h4, ← map_smul]
  simp

end SeibergWitten

end
