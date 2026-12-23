/-
The adjoint of the linearised equation of the surface of a holomorphic disc in the pages of a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.MotionEquation
import Canon.Lemmas.FloerAnalysis.Transverse.AdjointTest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TupleForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UprightSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyDualSolvable

/-!
# The adjoint equation in the pages

In the pages of a plug the conormal spinors and the normal fields along the surface of a disc are
linear forms on the motions of its tuples. The adjoint of the linearised equation of the surface is
the adjoint of that of the disc, for these forms.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.isTupleForm_of_isDualValue`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Disc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {Tα Tβ : Set (SymmetricProductSpace S g)}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- The adjoint equation of a disc, tested with motions of one point. -/
private theorem eqOn_apply_pointMotion (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ} (hc : closedBall c r ⊆ φ.target)
    {w l : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ}
    (hw : Transverse.IsAdjointTest (linearExpr Φ (complexStructurePath _) (CR.rep ξ)) w l)
    {U : Set ℂ} (hU : IsOpen U) (hUq : ∀ ζ ∈ U, (ζ.re, ζ.im) ∈ openStrip ∧
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r g ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup)
    {b : ℂ} {A : ℂ → ℝ} (hA : ContinuousOn A U)
    (hAw : ∀ χ : ℂ → ℝ, IsPlaneTest U χ → ∫ ζ in tsupport χ, (χ ζ * A ζ - w (ζ.re, ζ.im)
      (pointMotion Ψ u φ c r (ζ.re, ζ.im) (fderiv ℝ χ ζ 1 • b + I * fderiv ℝ χ ζ I • b))) = 0) :
    EqOn A (fun ζ => l (ζ.re, ζ.im) (pointMotion Ψ u φ c r (ζ.re, ζ.im) b)) U := by
  have hsub : openStrip ⊆ strip := fun q hq => ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  let B : ℂ → ℝ := fun ζ => l (ζ.re, ζ.im) (pointMotion Ψ u φ c r (ζ.re, ζ.im) b)
  have hP : ContinuousOn (fun ζ : ℂ => pointMotion Ψ u φ c r (ζ.re, ζ.im)) U :=
    (contDiffOn_pointMotion h hsm hξ hφ hc).continuousOn.comp (by fun_prop) fun ζ hζ =>
      ⟨(hUq ζ hζ).1, (hUq ζ hζ).2.1⟩
  have hB1 : ContinuousOn B U :=
    ((hw.continuousOn.mono hsub).comp (by fun_prop) fun ζ hζ => (hUq ζ hζ).1).clm_apply
      (hP.clm_apply continuousOn_const)
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU hA hB1
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun ζ => A ζ - B ζ) (μ := volume)
    ((hA.sub hB1).locallyIntegrableOn hU.measurableSet) fun χ hχ hχc hχU => ?_
  · exact (ae_restrict_iff' hU.measurableSet).2 (h1.mono fun ζ hζ hζU => sub_eq_zero.1 (hζ hζU))
  have hχ' : IsPlaneTest U χ := ⟨hχ, hχc, hχU⟩
  -- the motion
  let X (q : ℝ × ℝ) : Fin g → ℂ :=
    pointMotion Ψ u φ c r q (χ (equivRealProdCLM.symm q) • b)
  have hX0 {q : ℝ × ℝ} (hq : equivRealProdCLM.symm q ∉ tsupport χ) : X =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [equivRealProdCLM.symm.continuous.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.1 hq)] with q' hq'
    simp only [X, hq', Pi.zero_apply, zero_smul, map_zero]
  have hXU {q : ℝ × ℝ} (hq : equivRealProdCLM.symm q ∈ U) :
      {q ∈ openStrip | stripForm u q ∈ onePoint φ c r g} ∈ 𝓝 q := by
    filter_upwards [equivRealProdCLM.symm.continuous.continuousAt.eventually (hU.mem_nhds hq)]
      with q' hq' using ⟨(hUq _ hq').1, (hUq _ hq').2.1⟩
  have hχe : ContDiff ℝ ∞ fun q => χ (equivRealProdCLM.symm q) • b :=
    (hχ.comp equivRealProdCLM.symm.contDiff).smul contDiff_const
  have hX : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : equivRealProdCLM.symm q ∈ tsupport χ
    · exact ((contDiffOn_pointMotion h hsm hξ hφ hc).contDiffAt (hXU (hχU hq))).clm_apply
        hχe.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hX0 hq)
  have hXs : tsupport X ⊆ equivRealProdCLM.symm ⁻¹' tsupport χ := fun q hq => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 (hX0 h) hq
  have hXc : HasCompactSupport X :=
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 hχc).of_isClosed_subset
      (isClosed_tsupport X) hXs
  have h2 := hw.integral_eq X hX hXc fun q hq => (hUq _ (hχU (hXs hq))).1
  have h3 (F : ℂ → ℝ) (hF : ∀ ζ ∉ tsupport χ, F ζ = 0) :
      ∫ q in strip, F (equivRealProdCLM.symm q) = ∫ ζ, F ζ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => hF _ fun h =>
      hq (hsub (hUq _ (hχU h)).1)]
    exact volume_preserving_equiv_real_prod.symm.integral_comp
      measurableEquivRealProd.symm.measurableEmbedding F
  have hfd (q v : ℝ × ℝ) : fderiv ℝ (fun q => χ (equivRealProdCLM.symm q) • b) q v =
      fderiv ℝ χ (equivRealProdCLM.symm q) (equivRealProdCLM.symm v) • b := by
    have h4 := ((hχ.differentiable (by simp) _).hasFDerivAt.comp q
      equivRealProdCLM.symm.hasFDerivAt).smul_const b
    exact DFunLike.congr_fun h4.fderiv v
  have hint {f : ℂ → ℝ} (hf : ContinuousOn f U) (h0 : ∀ ζ ∉ tsupport χ, f ζ = 0) :
      Integrable f := by
    have h4 : tsupport f ⊆ tsupport χ :=
      closure_minimal (fun ζ hζ => by_contra fun h => hζ (h0 ζ h)) (isClosed_tsupport χ)
    exact (hf.continuous_of_tsupport_subset hU (h4.trans hχU)).integrable_of_hasCompactSupport
      (hχc.isCompact.of_isClosed_subset (isClosed_tsupport f) h4)
  let E : ℂ → ℝ := fun ζ => w (ζ.re, ζ.im)
    (pointMotion Ψ u φ c r (ζ.re, ζ.im) (fderiv ℝ χ ζ 1 • b + I * fderiv ℝ χ ζ I • b))
  have hE0 (ζ : ℂ) (hζ : ζ ∉ tsupport χ) : E ζ = 0 := by
    simp [E, fderiv_of_notMem_tsupport ℝ hζ]
  have hχ0 (f : ℂ → ℝ) (ζ : ℂ) (hζ : ζ ∉ tsupport χ) : χ ζ * f ζ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hζ, zero_mul]
  have hEi : Integrable E := by
    have h4 (v : ℂ) : Continuous fun ζ => fderiv ℝ χ ζ v :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h5 := hw.contDiff.continuous
    exact hint (ContinuousOn.clm_apply (by fun_prop) (hP.clm_apply (by fun_prop))) hE0
  have h4 : ∫ ζ, E ζ = ∫ ζ, χ ζ * B ζ := by
    have hm : MeasurableSet strip := measurableSet_Icc.prod .univ
    rw [← h3 _ hE0, ← h3 _ (hχ0 B)]
    refine (setIntegral_congr_fun hm fun q hq => ?_).trans
      (h2.trans (setIntegral_congr_fun hm fun q hq => ?_))
    · refine congrArg (w q) ?_
      by_cases hqχ : equivRealProdCLM.symm q ∈ tsupport χ
      · obtain ⟨h4, h5, h6⟩ := hUq _ (hχU hqχ)
        refine Eq.trans ?_ (linearExpr_pointMotion h hsm hhol hξ hφ hc h4 h5 h6
          (hχe.differentiable (by simp) q)).symm
        rw [hfd, hfd]
        rfl
      · simp [linearExpr, (hX0 hqχ).fderiv_eq, (hX0 hqχ).eq_of_nhds,
          fderiv_of_notMem_tsupport ℝ hqχ]
    · exact (congrArg (l q) (map_smul (pointMotion Ψ u φ c r q) _ b)).trans (map_smul (l q) _ _)
  have hAi : Integrable fun ζ => χ ζ * A ζ := hint (hχ.continuous.continuousOn.mul hA) (hχ0 A)
  have hBi : Integrable fun ζ => χ ζ * B ζ := hint (hχ.continuous.continuousOn.mul hB1) (hχ0 B)
  have h5 : ∫ ζ in tsupport χ, (χ ζ * A ζ - E ζ) = 0 := hAw χ hχ'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by
    rw [hχ0 A ζ hζ, hE0 ζ hζ, sub_zero], integral_sub hAi hEi, h4, ← integral_sub hAi hBi] at h5
  simpa only [smul_eq_mul, mul_sub] using h5

end Disc

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- **The adjoint in the pages**: the adjoint of the linearised equation of the surface is the
adjoint of that of the disc. -/
theorem PlugField.isTupleForm_of_isDualValue (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2)) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R')
    (hσ : ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
        let p := F.pageMap (narrowPoint ε μ (ζ, s))
        p ∈ interior Ω → σ p.1 p.2 = 0 ∧
          ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2)
    {w l : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ}
    (hw : Transverse.IsAdjointTest (linearExpr Φ (complexStructurePath _) (CR.rep ξ)) w l)
    {W' N : ℝ → M → ℍ[ℝ]} (hW : IsTestField univ W') (hN : IsTestField univ N)
    (hWN : ∀ Z : Set (ℝ × M), IsClosed Z → Z ⊆ Ω →
      IsDualValue he τ v σ P B d foot (curveRegion σ d foot Z) W' N 0) {O : Set ℂ} (hO : IsOpen O)
    (hOs : ∀ ζ ∈ O, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω)
    (hOW : ∀ ζ ∈ O, F.IsTupleForm ε μ e σ Ψ u ζ (w (ζ.re, ζ.im)) fun p h => h * W' p.1 p.2) :
    ∀ ζ ∈ O, F.IsTupleForm ε μ e σ Ψ u ζ (l (ζ.re, ζ.im)) fun p h => ‖h‖ ^ 2 • N p.1 p.2 := by
  intro ζ₀ hζ₀ φ hφ c' r hc hq s G p hs b₀ h₀ w₀ hh₀ hw₀
  have hOz {ζ : ℂ} (hζ : ζ ∈ O) : (ζ.re, ζ.im) ∈ openStrip := by
    have h1 := (hOs ζ hζ).1
    have h2 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
    exact ⟨⟨by nlinarith [h1.1, hμ.1], by nlinarith [h1.2, hμ.1]⟩, mem_univ _⟩
  -- a small disc
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ ζ ∈ closedBall ζ₀ δ, ζ ∈ O ∧
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g := by
    refine nhds_basis_closedBall.eventually_iff.1 ((hO.eventually_mem hζ₀).and ?_)
    exact (contMDiffAt_stripForm hhol (hOz hζ₀).1).continuousAt.eventually
      ((isOpen_onePoint hc).mem_nhds hq)
  have hsp {ζ : ℂ} (hζ : ζ ∈ closedBall ζ₀ δ) :
      s ζ ∈ φ.target ∧ φ.symm (s ζ) ∈ points (stripForm u (ζ.re, ζ.im)) := by
    obtain ⟨t, h1, h2, h3, -⟩ := exists_points_eq_symm_coordinate (hδO ζ hζ).2
    exact ⟨h3.subst (motive := (· ∈ φ.target)) (φ.map_source h2),
      h1 ▸ Multiset.mem_cons_self _ _⟩
  obtain ⟨K, hK⟩ := F.exists_uprightDualChart hε hF ha hb hu h hhol hξ hca hz
  obtain ⟨K', hK⟩ := hK φ hφ c' r hc ({μ} ×ˢ closedBall ζ₀ δ)
    (isCompact_singleton.prod (isCompact_closedBall _ _)) (by
      rintro ⟨_, ζ⟩ ⟨rfl, hζ⟩
      obtain ⟨h1, -, h2⟩ := hOs ζ (hδO ζ hζ).1
      exact ⟨⟨hμ.1.le, hμ.2⟩, h1, (hδO ζ hζ).2, (h2 _ (hsp hζ).2).1⟩)
  obtain ⟨k, k', α, hk, hα, hk'⟩ := hK hμ.1 hS fun ζ hζ => by
    obtain ⟨h1, -, h2⟩ := hOs ζ (hδO ζ hζ.2).1
    obtain ⟨h3, h4⟩ := h2 _ (hsp hζ.2).2
    exact ⟨h4, hσ ζ h1 _ (hsp hζ.2).2 h3 h4⟩
  have hU : interior {ζ | (μ, ζ) ∈ ({μ} ×ˢ closedBall ζ₀ δ : Set (ℝ × ℂ))} = ball ζ₀ δ := by
    rw [← interior_closedBall ζ₀ hδ.ne']
    congr 1
    ext ζ
    simp
  rw [hU] at hk hα hk'
  have hδO' {ζ : ℂ} (hζ : ζ ∈ ball ζ₀ δ) := hδO ζ (ball_subset_closedBall hζ)
  have hOs' {ζ : ℂ} (hζ : ζ ∈ ball ζ₀ δ) :=
    (hOs ζ (hδO' hζ).1).2.2 _ (hsp (ball_subset_closedBall hζ)).2
  have hpc : ContinuousOn p (ball ζ₀ δ) := fun ζ hζ => by
    have h1 := (contMDiffAt_stripForm hhol (hOz (hδO' hζ).1).1).continuousAt
    have h2 : ContinuousAt s ζ := continuousAt_const.add
      (((contMDiffOn_coordinate hφ hc).continuousOn.continuousAt
        ((isOpen_onePoint hc).mem_nhds (hδO' hζ).2)).comp
          (f := fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) h1)
    have h3 := (φ.continuousAt_symm (hsp (ball_subset_closedBall hζ)).1).comp h2
    exact ((F.contMDiffAt_pageMap_narrowPoint hε (x := (ζ, φ.symm (s ζ)))
      ⟨(hOs ζ (hδO' hζ).1).1, (hOs' hζ).1⟩ fun x hx hx' => (hF x hx hx').1).continuousAt.comp
        (f := fun ζ => (ζ, φ.symm (s ζ))) (continuousAt_id.prodMk h3)).continuousWithinAt
  let ψ : ContDiffBump ζ₀ := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  have hψ (z : ℂ) : IsPlaneTest (ball ζ₀ δ) fun ζ => ψ ζ • z :=
    ⟨ψ.contDiff.smul contDiff_const, ψ.hasCompactSupport.smul_right,
      (tsupport_smul_subset_left ψ _).trans (ψ.tsupport_eq.trans_subset
        (closedBall_subset_ball (half_lt_self hδ)))⟩
  have hψ1 {ζ : ℂ} (hζ : ζ ∈ ball ζ₀ (δ / 3)) : ψ ζ = 1 :=
    ψ.one_of_mem_closedBall (ball_subset_closedBall hζ)
  have hU' : ball ζ₀ (δ / 3) ⊆ ball ζ₀ δ := ball_subset_ball (by linarith)
  have hkc (b₁ : ℂ) : ContinuousOn (fun ζ => k ζ b₁) (ball ζ₀ (δ / 3)) := by
    obtain ⟨η, _, h1, -, -, -, h2, -⟩ := hk.exists_field _ (hψ b₁)
    refine (h1.1.continuous.comp_continuousOn (hpc.mono hU')).congr fun ζ hζ => ?_
    have h3 := (h2 ζ (hU' hζ)).1
    rw [hψ1 hζ, one_smul] at h3
    exact h3.symm
  have hαc : ContinuousOn α (ball ζ₀ (δ / 3)) := by
    obtain ⟨η, h1, -, -, h2⟩ := hα.exists_normal _ (hψ 1)
    have h3 {ζ : ℂ} (hζ : ζ ∈ ball ζ₀ (δ / 3)) : ⟪η (p ζ).1 (p ζ).2, k ζ 1⟫ * α ζ = 1 := by
      rw [h2 ζ (hU' hζ), hψ1 hζ]
      simp
    exact (((h1.1.continuous.comp_continuousOn (hpc.mono hU')).inner (hkc 1)).inv₀
      fun ζ hζ => left_ne_zero_of_mul_eq_one (h3 hζ)).congr fun ζ hζ =>
        eq_inv_of_mul_eq_one_right (h3 hζ)
  have hA : ContinuousOn (fun ζ => ⟪N (p ζ).1 (p ζ).2, k ζ b₀⟫ * α ζ) (ball ζ₀ (δ / 3)) :=
    ((hN.1.continuous.comp_continuousOn (hpc.mono hU')).inner (hkc b₀)).mul hαc
  have hkey := eqOn_apply_pointMotion (b := b₀) h hsm hhol hξ hφ hc hw isOpen_ball
    (fun ζ hζ => ⟨hOz (hδO' (hU' hζ)).1, (hδO' (hU' hζ)).2, (hOs ζ (hδO' (hU' hζ)).1).2.1⟩) hA
    fun χ hχ => ?_
  · obtain ⟨h', h1, -, -, h2, h3, -⟩ := hk' ζ₀ (mem_ball_self hδ)
    obtain rfl : h₀ = h' := injective_tangentVector he
      (hh₀.symm.trans ((h2 1).trans (congrArg (tangentVector e (p ζ₀)) (by simp))))
    refine Eq.trans ?_ (hkey (mem_ball_self (by positivity)))
    show ⟪‖h₀‖ ^ 2 • N (p ζ₀).1 (p ζ₀).2, derivMap e σ (p ζ₀) w₀⟫ =
      ⟪N (p ζ₀).1 (p ζ₀).2, k ζ₀ b₀⟫ * α ζ₀
    rw [real_inner_smul_left, ← (h3 b₀).2 w₀ hw₀, h1, mul_comm]
  -- the field of the motion
  replace hχ : IsPlaneTest (ball ζ₀ δ) χ :=
    ⟨hχ.contDiff, hχ.hasCompactSupport, hχ.tsupport_subset.trans hU'⟩
  have hχb : IsPlaneTest (ball ζ₀ δ) fun ζ => χ ζ • b₀ :=
    ⟨hχ.contDiff.smul contDiff_const, hχ.hasCompactSupport.smul_right,
      (tsupport_smul_subset_left χ _).trans hχ.tsupport_subset⟩
  obtain ⟨η, w₁, h1, h2, h3, h4, h5, h6, h7⟩ := hk.exists_field _ hχb
  have hZ : IsClosed (p '' tsupport χ) :=
    (hχ.hasCompactSupport.isCompact.image_of_continuousOn (hpc.mono hχ.tsupport_subset)).isClosed
  have hZ' : p '' tsupport χ ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact interior_subset (hOs' (hχ.tsupport_subset hζ)).2
  have hχp := image_mono (f := p) (tsupport_smul_subset_left χ fun _ => b₀)
  have h8 := hWN _ hZ hZ' η w₁ h1 (h7 _ fun q _ hq _ => hχp hq) h3 h2 h4
  rw [zero_mul] at h8
  replace h8 := abs_nonpos_iff.1 h8
  rw [hα.curveIntegral_eq (fun t y => ⟪N t y, η t y⟫ - ⟪W' t y, w₁ t y⟫)
    ((hN.1.continuous.inner h1.1.continuous).sub (hW.1.continuous.inner h2.1.continuous))
    (tsupport χ) hχ.hasCompactSupport hχ.tsupport_subset fun t y h9 h10 => by
      by_contra h11
      obtain ⟨h12, h13⟩ := h6 t y h9 fun h => h11 (hχp h)
      simp [h12, h13] at h10] at h8
  refine (setIntegral_congr_fun (isClosed_tsupport χ).measurableSet fun ζ hζ => ?_).trans h8
  have hζU := hχ.tsupport_subset hζ
  obtain ⟨h9, h10⟩ := h5 ζ hζU
  obtain ⟨h', e1, -, -, e2, e3, -⟩ := hk' ζ hζU
  set y₀ : ℂ := fderiv ℝ χ ζ 1 • b₀ + I * fderiv ℝ χ ζ I • b₀ with hy₀
  have e4 : planeOperator (fun _ => .mul ℝ ℂ I) (fun _ => -.id ℝ ℂ) (fun _ => 0)
      (fun z => χ z • b₀) ζ = I * y₀ := by
    have e5 (z : ℂ) : fderiv ℝ (fun z => χ z • b₀) ζ z = fderiv ℝ χ ζ z • b₀ := DFunLike.congr_fun
      ((hχ.contDiff.differentiable (by simp) ζ).hasFDerivAt.smul_const b₀).fderiv z
    simp only [planeOperator, e5, hy₀, mul_add, ← mul_assoc, I_mul_I]
    simp
  obtain ⟨w₂, hw₂⟩ := surjective_tangentVector (he := he) (p := p ζ)
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), y₀))
  have e5 := hOW ζ (hδO' hζU).1 φ hφ c' r hc (hδO' hζU).2 (hOs' hζU).1 y₀ h' w₂
    ((e2 1).trans (congrArg (tangentVector e (p ζ)) (by simp))) hw₂.symm
  have e6 : ⟪h' * W' (p ζ).1 (p ζ).2, h' * k' ζ (I * y₀)⟫ =
      ‖h'‖ ^ 2 * ⟪W' (p ζ).1 (p ζ).2, k' ζ (I * y₀)⟫ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← mul_add,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, norm_mul,
      norm_mul, norm_mul]
    ring
  rw [(e3 y₀).1, (e3 y₀).2 w₂ hw₂.symm] at e6
  show χ ζ * (⟪N (p ζ).1 (p ζ).2, k ζ b₀⟫ * α ζ) -
      w (ζ.re, ζ.im) (pointMotion Ψ u φ c' r (ζ.re, ζ.im) y₀) =
    (⟪N (p ζ).1 (p ζ).2, η (p ζ).1 (p ζ).2⟫ - ⟪W' (p ζ).1 (p ζ).2, w₁ (p ζ).1 (p ζ).2⟫) * α ζ
  rw [← e5, h9, h10, e4, e1, map_smul, real_inner_smul_right]
  linear_combination -e6

end SeibergWitten.HeegaardPlug
