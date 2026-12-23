/-
Near a reducible pair the spinor part of the vector field on the blow-up is near to the Dirac
operator, in order zero.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.PairField
import Canon.Lemmas.MonopoleFloer.Push.SpinorCurve
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum

/-!
# The spinor part of the vector field near a reducible pair

The derivatives of tame perturbations are symmetric, so their norms in order zero are at most those
in the second order.  Hence the spinor part of the vector field on the blow-up, applied to a unit
spinor, differs in order zero from the perturbed Dirac operator at a reducible pair by at most a
multiple of the distance in the second order of the pair below the point.

## Main results

* `MonopoleFloer.exists_contDiff_familyDerivative`: the derivatives of a family of perturbations.
* `MonopoleFloer.exists_norm_spinorGradient_sub_le`: **the estimate**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields meanNorm meanNorm_le_mul meanNorm_sq meanNorm_add_le)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open SemilinearFlow (IsFormalAdjoint)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A smooth map has a Lipschitz bound at one point for all points near a compact set. -/
theorem exists_norm_sub_le_near {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : H → V} (hf : ContDiff ℝ 1 f) {S : Set H}
    (hS : IsCompact S) (x : H) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ z, (∃ y ∈ S, ‖z - y‖ < ρ) → ‖f z - f x‖ ≤ C * ‖z - x‖ := by
  obtain ⟨K, t, ht, hK⟩ := hf.contDiffAt.exists_lipschitzOnWith (x := x)
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := fun z => f z - f x)
    (hf.continuous.sub continuous_const).continuousOn
  have hU : IsOpen {z | ‖f z - f x‖ < |B| + 1} :=
    isOpen_lt (hf.continuous.sub continuous_const).norm continuous_const
  obtain ⟨ρ, hρ, hρU⟩ := hS.exists_thickening_subset_open hU fun z hz =>
    (hB z hz).trans_lt ((le_abs_self B).trans_lt (lt_add_one _))
  refine ⟨K + (|B| + 1) / δ, by positivity, ρ, hρ, fun z ⟨y, hy, hzy⟩ => ?_⟩
  rw [add_mul]
  by_cases hz : dist z x < δ
  · exact (hK.norm_sub_le (hδt hz) (hδt (Metric.mem_ball_self hδ))).trans
      (le_add_of_nonneg_right (by positivity))
  · have h1 : ‖f z - f x‖ < |B| + 1 :=
      hρU (Metric.mem_thickening_iff.2 ⟨y, hy, by rwa [dist_eq_norm]⟩)
    rw [not_lt, dist_eq_norm] at hz
    refine h1.le.trans ((?_ : _ ≤ (|B| + 1) / δ * ‖z - x‖).trans
      (le_add_of_nonneg_left (by positivity)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hz (by positivity)

variable (E : Type*) [NormedAddCommGroup E] in
/-- A smooth map has a Lipschitz bound near a compact set at a point without image under `S`, also
when a part of the image under `S` is taken away, and up to a small error when the map is changed
a little. -/
theorem exists_norm_projection_sub_le {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : H → V} (hf : ContDiff ℝ 1 f) {K : Set H}
    (hK : IsCompact K) {S : H →L[ℝ] H} {x : H} (hx : S x = 0) :
    ∃ C ≥ 0, ∀ F : E × H → V, Continuous F → (∀ z, F (0, z) = f z) → ∀ σ > 0, ∃ ρ > 0, ∀ ε w,
      ‖ε‖ < ρ → (∃ y ∈ K, ‖w - y‖ < ρ) → ∀ s ∈ Icc (0 : ℝ) 1,
        ‖F (ε, w - (1 - s) • S w) - f x‖ ≤ C * ‖w - x‖ + σ := by
  have hS0 : 0 < 1 + ‖S‖ := by positivity
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w y : H) :
      ‖w - (1 - s) • S w - (y - (1 - s) • S y)‖ ≤ (1 + ‖S‖) * ‖w - y‖ := by
    have h2 : w - (1 - s) • S w - (y - (1 - s) • S y) = w - y - (1 - s) • S (w - y) := by
      rw [map_sub, smul_sub]
      abel
    rw [h2, add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans (S.le_opNorm _)
  have hSc : IsCompact ((fun p : ℝ × H => p.2 - (1 - p.1) • S p.2) '' Icc (0 : ℝ) 1 ×ˢ K) :=
    (isCompact_Icc.prod hK).image (by fun_prop)
  obtain ⟨C, hC, ρ, hρ, hCρ⟩ := exists_norm_sub_le_near hf hSc x
  refine ⟨C * (1 + ‖S‖), by positivity, fun F hF hF0 σ hσ => ?_⟩
  have hU : IsOpen {z : E × H | ‖F z - f z.2‖ < σ} :=
    isOpen_lt (hF.sub (hf.continuous.comp continuous_snd)).norm continuous_const
  obtain ⟨δ, hδ, hδσ⟩ := ((isCompact_singleton (x := (0 : E))).prod
    hSc).exists_thickening_subset_open hU fun z hz => by
      rwa [mem_setOf_eq, ← hF0, ← mem_singleton_iff.1 hz.1, sub_self, norm_zero]
  refine ⟨min ρ δ / (1 + ‖S‖), by positivity, fun ε w hε ⟨y, hy, hwy⟩ s hs => ?_⟩
  rw [lt_div_iff₀' hS0] at hwy
  have h2 := (h1 s hs w y).trans_lt hwy
  have h3 : ‖F (ε, w - (1 - s) • S w) - f (w - (1 - s) • S w)‖ < σ := by
    refine hδσ (Metric.mem_thickening_iff.2 ⟨(0, y - (1 - s) • S y),
      ⟨mem_singleton _, ⟨(s, y), ⟨hs, hy⟩, rfl⟩⟩, ?_⟩)
    rw [dist_eq_norm, Prod.mk_sub_mk, sub_zero, Prod.norm_mk]
    exact max_lt (hε.trans_le ((div_le_self (lt_min hρ hδ).le (by linarith [norm_nonneg S])).trans
      (min_le_right _ _))) (h2.trans_le (min_le_right _ _))
  have h4 := hCρ _ ⟨_, ⟨(s, y), ⟨hs, hy⟩, rfl⟩, h2.trans_le (min_le_left _ _)⟩
  have h5 := h1 s hs w x
  rw [hx, smul_zero, sub_zero] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hC
  have h7 := norm_sub_le_norm_sub_add_norm_sub (F (ε, w - (1 - s) • S w)) (f (w - (1 - s) • S w))
    (f x)
  linarith

/-- The change of the Dirac operator with the connection and the time component is a product. -/
theorem diracOperator_add_sub {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (w w' : Extended Y) (φ : Y → ℍ[ℝ]) (y : Y) :
    diracOperator he u w.2.1 φ y + w.1 y • spinorSMul (direction he u y) Complex.I (φ y) -
      (diracOperator he u w'.2.1 φ y + w'.1 y • spinorSMul (direction he u y) Complex.I (φ y)) =
      -((extendedSection w y - extendedSection w' y).fst *
        spinorSMul (direction he u y) Complex.I (φ y)) := by
  simp only [diracOperator, SeibergWitten.dirac_eq_add he u y (w.2.1 y),
    SeibergWitten.dirac_eq_add he u y (w'.2.1 y), extendedSection_apply]
  simp [SeibergWitten.clifford, spinorSMul, sub_mul, mul_assoc]
  rw [Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul]
  abel

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (Q : TameFamily e.isFrame u E)

omit [T2Space Y] in
/-- The spinor of a section is at most the section, in the norm of `L²`. -/
theorem meanNorm_le_norm_of_snd {f : Y → ℍ[ℝ]} {v : FrameFields e.isFrame SpinorPair}
    (hf : ∀ y, f y = (v y).snd) : meanNorm e.toFun f ≤ ‖v‖ := by
  rw [FrameFields.norm_eq, ← one_mul (meanNorm e.toFun ⇑v)]
  refine meanNorm_le_mul e.isFrame v.contMDiff.continuous zero_le_one fun y => ?_
  rw [one_mul, hf]
  exact WithLp.norm_snd_le (p := 2) (α := ℍ[ℝ]) (β := ℍ[ℝ]) (v y)

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y] in
/-- The norm of the section of a spinor at a point. -/
theorem norm_extendedSection_spinor (φ : Y → ℍ[ℝ]) (y : Y) :
    ‖extendedSection (0, 0, φ) y‖ = ‖φ y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_extendedSection]
  simp

omit [T2Space Y] in
/-- The perturbation on the blow-up is near to a spinor if the derivatives between are. -/
theorem meanNorm_blownPerturbation_sub_le {p : Field Y → Field Y} (hp : IsSmoothMap p)
    {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (hr : 0 ≤ c.radius)
    (h0 : (p (c.form, 0)).2 = 0) {D : Y → ℍ[ℝ]} (hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ D) {M : ℝ}
    (hM : ∀ s ∈ Icc 0 c.radius, meanNorm e.toFun ((fieldDerivative p ![((0, c.spinor) : Field Y)]
      (c.form, s • c.spinor)).2 - D) ≤ M) :
    meanNorm e.toFun (blownPerturbation p c - D) ≤ M := by
  have hl : IsSmoothFamily fun s : ℝ => ((c.form, s • c.spinor) : Field Y) :=
    ⟨hc.1.comp contMDiff_snd, contMDiff_fst.smul (hc.2.comp contMDiff_snd)⟩
  let z : smoothPaths Y := ⟨fun s => p (c.form, s • c.spinor), hp.isSmoothFamily hl⟩
  have hz (s : ℝ) (y : Y) : ((pathVelocity z).1 s).2 y =
      (fieldDerivative p ![((0, c.spinor) : Field Y)] (c.form, s • c.spinor)).2 y := by
    have h1 := timeDeriv_shift z.1 s 0
    rw [zero_add, timeDeriv_one] at h1
    refine (congrArg (fun x : Field Y => x.2 y) h1).symm.trans ?_
    simp [fieldDerivative, z, add_comm, add_smul]
  let D' : FrameFields e.isFrame ℍ[ℝ] := .mk e.isFrame D hD
  have h1 (s : ℝ) (hs : s ∈ Icc 0 c.radius) :
      ‖spinorAt e.isFrame s (pathVelocity z) - D'‖ ≤ M := by
    rw [FrameFields.norm_eq]
    refine le_trans (le_of_eq (congrArg _ ?_)) (hM s hs)
    exact funext fun y => congrArg (· - D y) (hz s y)
  by_cases h2 : c.radius = 0
  · refine le_trans (le_of_eq (congrArg _ (congrArg (· - D) (funext fun y => ?_))))
      (hM 0 ⟨le_rfl, hr⟩)
    simp [blownPerturbation, fieldDerivative, h2]
  · have h3 (s : ℝ) : HasDerivAt (fun s => spinorAt e.isFrame s z - s • D')
        (spinorAt e.isFrame s (pathVelocity z) - D') s := by
      have h4 := ((contDiff_spinorAt e.isFrame z).differentiable (by simp) s).hasDerivAt
      rw [deriv_spinorAt] at h4
      exact (h4.fun_sub ((hasDerivAt_id' s).smul_const D')).congr_deriv (by rw [one_smul])
    have h4 := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (h3 s).hasDerivWithinAt)
      (fun s hs => h1 s (Ico_subset_Icc_self hs)) c.radius (right_mem_Icc.2 hr)
    have h5 : spinorAt e.isFrame 0 z = 0 := FrameFields.ext'
      ((congrArg (fun ψ => (p (c.form, ψ)).2) (zero_smul ℝ c.spinor)).trans h0)
    have h6 : spinorAt e.isFrame c.radius z - c.radius • D' =
        c.radius • (c.radius⁻¹ • spinorAt e.isFrame c.radius z - D') := by
      rw [smul_sub, smul_inv_smul₀ h2]
    rw [h5, zero_smul, sub_zero, sub_zero, sub_zero, h6, norm_smul, Real.norm_of_nonneg hr,
      mul_comm M] at h4
    have h7 := le_of_mul_le_mul_left h4 (hr.lt_of_ne' h2)
    rw [FrameFields.norm_eq] at h7
    refine le_trans (le_of_eq (congrArg _ (congrArg (· - D) (funext fun y => ?_)))) h7
    rw [blownPerturbation, if_pos h2]
    rfl

include hu hu0

variable (E) in
/-- **The derivatives of the perturbations of a family**, in the second order: they are a smooth
function of the parameter and the pair, and symmetric in order zero.  For the parameter zero they do
not depend on the family. -/
theorem exists_contDiff_familyDerivative
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    ∃ f : Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
          Completion (FrameFields e.isFrame SpinorPair), ContDiff ℝ ∞ f ∧
      ∀ Q : TameFamily e.isFrame u E, ∃ F : E × Completion (FrameFields e.isFrame SpinorPair) →
          Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
            Completion (FrameFields e.isFrame SpinorPair), ContDiff ℝ ∞ F ∧
        (∀ z, F (0, z) = f z) ∧ (∀ z, IsFormalAdjoint (hT.inclusion ^ 2) (F z) (F z)) ∧
        ∀ ε (w v : FrameFields e.isFrame SpinorPair), F (ε, hT.embed 2 w) (hT.embed 2 v) =
          hT.embed 2 (perturbationOperator (isTame_add hu hu0 hq (Q.isTame ε)).isSmoothMap
            (isSmoothExtended_symm w.contMDiff).2 v) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨P₀, hP₀, hP₀v, -⟩ := exists_contDiff_pairMap h hq le_rfl
  refine ⟨fderiv ℝ P₀, hP₀.fderiv_right (by simp), fun Q => ?_⟩
  obtain ⟨G, hG, hGv⟩ := exists_contDiff_familyMap h hq Q le_rfl
  have hF : ContDiff ℝ ∞ fun z => fderiv ℝ G z ∘L .inr ℝ E _ :=
    (hG.fderiv_right (by simp)).clm_comp contDiff_const
  have hGd (ε : E) (X : Completion (FrameFields e.isFrame SpinorPair)) :
      fderiv ℝ G (ε, X) ∘L .inr ℝ E _ = fderiv ℝ (fun X => G (ε, X)) X :=
    ((hG.differentiable (by simp) (ε, X)).hasFDerivAt.comp X
      (hasFDerivAt_prodMk_right ε X)).fderiv.symm
  have hGP (ε : E) {P : Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} (hPc : Continuous P)
      (hPv : ∀ v w : FrameFields e.isFrame SpinorPair,
        ⇑w = extendedSection (0, (q + Q.map ε) (extendedSection.symm ⇑v).2) →
          P (hT.embed 2 v) = hT.embed 2 w) : (fun X => G (ε, X)) = P := by
    refine (hT.denseRange_embed 2).equalizer (hG.continuous.comp (Continuous.prodMk_right ε))
      hPc (funext fun v => ?_)
    let w : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
      (w := (0, (q + Q.map ε) (extendedSection.symm ⇑v).2)) ⟨contMDiff_const, isSmoothField_apply
        (isTame_add hu hu0 hq (Q.isTame ε)).smooth (isSmoothExtended_symm v.contMDiff).2⟩)
    exact (hGv ε v w rfl).trans (hPv v w rfl).symm
  have hP (ε : E) (w v : FrameFields e.isFrame SpinorPair) :
      (fderiv ℝ G (ε, hT.embed 2 w) ∘L .inr ℝ E _) (hT.embed 2 v) =
        hT.embed 2 (perturbationOperator (isTame_add hu hu0 hq (Q.isTame ε)).isSmoothMap
          (isSmoothExtended_symm w.contMDiff).2 v) := by
    obtain ⟨P, hPc, hPv, hPd⟩ :=
      exists_contDiff_pairMap h (isTame_add hu hu0 hq (Q.isTame ε)) le_rfl
    rw [hGd, hGP ε hPc.continuous hPv]
    exact hPd w v
  refine ⟨_, hF, fun z => ?_, fun z => ?_, hP⟩
  · rw [hGd, hGP 0 hP₀.continuous fun v w hw => hP₀v v w (by rwa [map_zero, add_zero] at hw)]
  · obtain ⟨L, -, hL⟩ := (isTame_add hu hu0 hq (Q.isTame z.1)).exists_gradient
    have h1 := hF.continuous.comp (Continuous.prodMk_right z.1)
    exact .of_embed hT h1 h1 (hP z.1) (hP z.1)
      (fun x v k => isSymmetric_perturbationOperator _ _ hL v k) z.2

omit hu [T2Space Y] in
/-- The projection to the spinors in the second order. -/
theorem exists_spinorProjection (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    ∃ S : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair), ∀ v w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, 0, (extendedSection.symm ⇑v).2.2) →
        S (hT.embed 2 v) = hT.embed 2 w := by
  obtain ⟨J, hJ⟩ := exists_phaseOperator hu0 hT
  exact ⟨-(J.comp J), fun v w hw =>
    (congrArg (-·) (phase_phase hu0 hJ hw 2)).trans (neg_neg _)⟩

variable (E) in
/-- The derivatives of the perturbations near a pair without spinor are near to that at the pair, in
order zero. -/
theorem exists_norm_perturbationOperator_sub_le {K : Set (Completion (FrameFields e.isFrame
      SpinorPair))} (hK : IsCompact K) {a : Y → Fin 3 → ℝ} {x : FrameFields e.isFrame SpinorPair}
    (hx : ⇑x = extendedSection (0, a, 0)) :
    ∃ C ≥ 0, ∀ Q : TameFamily e.isFrame u E, ∀ σ > 0, ∃ ρ > 0,
      ∀ (ε : E) (w : FrameFields e.isFrame SpinorPair), ‖ε‖ < ρ →
      (∃ y ∈ K, ‖hT.embed 2 w - y‖ < ρ) → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ w' v : FrameFields e.isFrame SpinorPair,
        ⇑w' = extendedSection (0, 0, (extendedSection.symm ⇑w).2.2) →
        ‖perturbationOperator (isTame_add hu hu0 hq (Q.isTame ε)).isSmoothMap
            (isSmoothExtended_symm (w - (1 - s) • w').contMDiff).2 v -
          perturbationOperator (isTame_add hu hu0 hq (Q.isTame 0)).isSmoothMap
            (isSmoothExtended_symm x.contMDiff).2 v‖ ≤
          (C * ‖hT.embed 2 w - hT.embed 2 x‖ + σ) * ‖v‖ := by
  obtain ⟨S, hS⟩ := exists_spinorProjection hu0 hT
  obtain ⟨f, hf, h₀⟩ := exists_contDiff_familyDerivative hu hu0 hq E hT
  have hSx : S (hT.embed 2 x) = 0 := by
    rw [hS x 0 (by rw [hx, LinearEquiv.symm_apply_apply]; exact (map_zero extendedSection).symm),
      map_zero]
  obtain ⟨C, hC, h⟩ := exists_norm_projection_sub_le E (hf.of_le (by simp)) hK hSx
  refine ⟨C, hC, fun Q σ hσ => ?_⟩
  obtain ⟨F, hF, hF0, hFR, hFv⟩ := h₀ Q
  obtain ⟨ρ, hρ, h⟩ := h F hF.continuous hF0 σ hσ
  refine ⟨ρ, hρ, fun ε w hε hw s hs w' v hw' => ?_⟩
  have h1 := h ε (hT.embed 2 w) hε hw s hs
  rw [hS w w' hw', ← map_smul, ← map_sub, ← hF0] at h1
  have h2 := IsFormalAdjoint.norm_apply_le (hT.injective_inclusion_pow 2)
    ((hFR (ε, hT.embed 2 (w - (1 - s) • w'))).sub (hFR (0, hT.embed 2 x))) (hT.embed 2 v)
  rw [sub_apply, hFv, hFv, ← map_sub, inclusion_pow_embed_self, inclusion_pow_embed_self,
    Completion.norm_coe, Completion.norm_coe] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

variable (E) in
include hq in
/-- **The derivatives of the perturbations along spinors** near a reducible pair are near to that at
the pair, in order zero. -/
theorem exists_meanNorm_fieldDerivative_sub_le {K : Set (Completion (FrameFields e.isFrame
      SpinorPair))} (hK : IsCompact K) {a : Y → Fin 3 → ℝ} {x : FrameFields e.isFrame SpinorPair}
    (hx : ⇑x = extendedSection (0, a, 0)) :
    ∃ C ≥ 0, ∀ Q : TameFamily e.isFrame u E, ∀ σ > 0, ∃ ρ > 0,
      ∀ (ε : E) (w : FrameFields e.isFrame SpinorPair), ‖ε‖ < ρ →
      (∃ y ∈ K, ‖hT.embed 2 w - y‖ < ρ) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ φ : Y → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      meanNorm e.toFun ((fieldDerivative (q + Q.map ε) ![((0, φ) : Field Y)]
        ((extendedSection.symm ⇑w).2.1, s • (extendedSection.symm ⇑w).2.2)).2 -
          (fieldDerivative q ![((0, φ) : Field Y)] (a, 0)).2) ≤
        (C * ‖hT.embed 2 w - hT.embed 2 x‖ + σ) * meanNorm e.toFun φ := by
  obtain ⟨C, hC, h⟩ := exists_norm_perturbationOperator_sub_le hu hu0 hq E (hT := hT) hK hx
  refine ⟨C, hC, fun Q σ hσ => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := h Q σ hσ
  refine ⟨ρ, hρ, fun ε w hε hw s hs φ hφ => ?_⟩
  let w' : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, 0, (extendedSection.symm ⇑w).2.2))
    ⟨contMDiff_const, contMDiff_const, (isSmoothExtended_symm w.contMDiff).2.2⟩)
  let v : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, 0, φ)) ⟨contMDiff_const, contMDiff_const, hφ⟩)
  have h2 := h ε w hε hw s hs w' v rfl
  have h3 : extendedSection.symm ⇑(w - (1 - s) • w') = ((extendedSection.symm ⇑w).1,
      (extendedSection.symm ⇑w).2.1, s • (extendedSection.symm ⇑w).2.2) := by
    rw [FrameFields.coe_sub, FrameFields.coe_smul, map_sub, map_smul, FrameFields.coe_mk,
      LinearEquiv.symm_apply_apply]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp only [Prod.snd_sub, Prod.smul_snd, sub_smul, one_smul]
    abel
  have h4 : ‖v‖ ≤ meanNorm e.toFun φ := by
    rw [FrameFields.norm_eq, ← one_mul (meanNorm e.toFun φ)]
    refine meanNorm_le_mul e.isFrame hφ.continuous zero_le_one fun y => ?_
    rw [one_mul]
    exact (norm_extendedSection_spinor φ y).le
  refine (meanNorm_le_norm_of_snd fun y => ?_).trans (h2.trans
    (mul_le_mul_of_nonneg_left h4 (by positivity)))
  have h5 : (extendedSection.symm ⇑v).2 = (0, φ) :=
    congrArg Prod.snd (extendedSection.symm_apply_apply (0, 0, φ))
  have h6 : (extendedSection.symm ⇑x).2 = (a, 0) := by rw [hx, LinearEquiv.symm_apply_apply]
  change _ = (fieldDerivative (q + Q.map ε) ![(extendedSection.symm ⇑v).2]
      (extendedSection.symm ⇑(w - (1 - s) • w')).2).2 y -
    (fieldDerivative (q + Q.map 0) ![(extendedSection.symm ⇑v).2] (extendedSection.symm ⇑x).2).2 y
  rw [h3, h5, h6, map_zero, add_zero]
  rfl

variable [ConnectedSpace Y]

variable (E) in
include hq in
/-- **The spinor part of the vector field** near a reducible pair is near to the Dirac operator
there, in order zero. -/
theorem exists_norm_spinorGradient_sub_le {K : Set (Completion (FrameFields e.isFrame SpinorPair))}
    (hK : IsCompact K) {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, a, 0)) :
    ∃ C ≥ 0, ∀ Q : TameFamily e.isFrame u E, ∀ σ > 0, ∃ ρ > 0,
      ∀ (ε : E) (w : FrameFields e.isFrame SpinorPair), ‖ε‖ < ρ →
      (∃ y ∈ K, ‖hT.embed 2 w - y‖ < ρ) → ∀ (c : BlownUp Y) (η : FrameFields e.isFrame ℍ[ℝ]),
      IsConfiguration e.toFun c → (extendedSection.symm ⇑w).2 = c.blowDown →
      (∀ y, η y = spinorGradient e.isFrame u (q + Q.map ε) c y + (extendedSection.symm ⇑w).1 y •
        spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y) -
          reducibleDirac e.isFrame u q a c.spinor y) →
      ‖η‖ ≤ C * ‖hT.embed 2 w - hT.embed 2 x‖ + σ := by
  obtain ⟨C₁, hC₁, h⟩ := exists_meanNorm_fieldDerivative_sub_le hu hu0 hq E (hT := hT) hK hx
  obtain ⟨C₂, hC₂, h'⟩ := FarTopology.InstantonClosed.exists_norm_le_jetNorm (V := SpinorPair)
    e.isFrame finrank_euclideanSpace_fin
  obtain ⟨C₃, h''⟩ := (isJetScale_freeOperator hu hu0 hn hT).exists_jetNorm_le 2
  refine ⟨C₁ + C₂ * |C₃|, by positivity, fun Q σ hσ => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := h Q σ hσ
  refine ⟨ρ, hρ, fun ε w hε hw c η hc hwc hη => ?_⟩
  have hφ : meanNorm e.toFun c.spinor = 1 := by
    have h1 := (meanNorm_sq e.isFrame hc.1.2.continuous).trans hc.2.2
    exact (pow_eq_one_iff_of_nonneg ENNReal.toReal_nonneg two_ne_zero).1 h1
  have h1 (y : Y) : ‖w y - x y‖ ≤ C₂ * |C₃| * ‖hT.embed 2 w - hT.embed 2 x‖ := by
    have h2 := h'' (w - x)
    rw [map_sub] at h2
    rw [mul_assoc]
    exact (h' _ (w - x).contMDiff y).trans (mul_le_mul_of_nonneg_left (h2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₃) (norm_nonneg _))) hC₂)
  have h2 : meanNorm e.toFun (fun y => -((w y - x y).fst *
      spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y))) ≤
        C₂ * |C₃| * ‖hT.embed 2 w - hT.embed 2 x‖ := by
    rw [← mul_one (_ * _), ← hφ]
    refine meanNorm_le_mul e.isFrame hc.1.2.continuous (by positivity) fun y => ?_
    rw [norm_neg, norm_mul, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I]
    exact mul_le_mul_of_nonneg_right ((WithLp.norm_fst_le (p := 2) (α := ℍ[ℝ]) (β := ℍ[ℝ])
      (w y - x y)).trans (h1 y)) (norm_nonneg _)
  have hD := (isSmoothField_fieldDerivative hq.isSmoothMap (x := (a, 0)) (h := (0, c.spinor))
    ⟨ha, contMDiff_const⟩ ⟨contMDiff_const, hc.1.2⟩).2
  have h3 : meanNorm e.toFun (blownPerturbation (q + Q.map ε) c -
      (fieldDerivative q ![((0, c.spinor) : Field Y)] (a, 0)).2) ≤
        C₁ * ‖hT.embed 2 w - hT.embed 2 x‖ + σ := by
    have hp := isTame_add hu hu0 hq (Q.isTame ε)
    refine meanNorm_blownPerturbation_sub_le hp.isSmoothMap hc.1 hc.2.1
      (apply_snd_eq_zero hp hu0 hn hc.1.1) hD fun s hs => ?_
    have h4 := h ε w hε hw (s / c.radius) ⟨div_nonneg hs.1 hc.2.1, div_le_one_of_le₀ hs.2 hc.2.1⟩
      c.spinor hc.1.2
    have h5 : (s / c.radius) • c.blowDown.2 = s • c.spinor := by
      by_cases hr : c.radius = 0
      · have hs0 : s = 0 := le_antisymm (hr ▸ hs.2) hs.1
        simp [hs0]
      · rw [BlownUp.blowDown, smul_smul, div_mul_cancel₀ _ hr]
    rwa [hφ, mul_one, hwc, h5] at h4
  have h4 : Continuous fun y => -((w y - x y).fst *
      spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y)) :=
    (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp (w - x).contMDiff.continuous).mul
      (contMDiff_spinorSMul hn contMDiff_const hc.1.2).continuous).neg
  have h5 : ⇑η = (fun y => -((w y - x y).fst *
      spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y))) +
        (blownPerturbation (q + Q.map ε) c -
          (fieldDerivative q ![((0, c.spinor) : Field Y)] (a, 0)).2) := by
    funext y
    have h6 := diracOperator_add_sub e.isFrame u (extendedSection.symm ⇑w) (0, a, 0) c.spinor y
    rw [LinearEquiv.apply_symm_apply, ← hx, hwc] at h6
    have h7 : (fieldDerivative q ![((0, c.spinor) : Field Y)] (a, 0)).2 y =
        deriv (fun s : ℝ => (q (a, s • c.spinor)).2 y) 0 := by simp [fieldDerivative]
    rw [hη, Pi.add_apply, ← h6, Pi.sub_apply, h7, spinorGradient, reducibleDirac]
    simp only [Pi.zero_apply, zero_smul, add_zero, BlownUp.blowDown]
    abel
  have h6 := η.contMDiff.continuous.sub h4
  rw [h5, add_sub_cancel_left] at h6
  rw [FrameFields.norm_eq, h5, add_mul]
  refine (meanNorm_add_le e.isFrame h4 h6).trans ?_
  linarith

end MonopoleFloer
