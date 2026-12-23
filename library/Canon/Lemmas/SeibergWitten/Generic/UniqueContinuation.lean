/-
Unique continuation for the twisted Dirac operator of a three-manifold with a frame.
-/
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation.Basic
import Mathlib.Analysis.Convex.PathConnected
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Continuation
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.Manifold.FrameRadialGauge
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.Generic.Coefficients.Core.Basic

/-!
# Unique continuation of harmonic spinors

Read in a chart, the Dirac operator of a three-manifold with a frame is a system of Dirac type:
its symbol at a covector is Clifford multiplication by a vector, which scales all norms by the
length of the vector.  So on a connected manifold a smooth harmonic spinor that vanishes near one
point vanishes.

## Main results

* `SeibergWitten.isDiracType_cliffordInChart`: the Dirac operator in coordinates.
* `SeibergWitten.eq_zero_of_dirac_eq_zero`: unique continuation.
* `SeibergWitten.eqOn_zero_of_norm_dirac_le`: the same on a connected open set, for spinors which
  bound their image under the Dirac operator.
-/

open Set Filter Topology Module Quaternion Manifold Metric
open scoped Manifold ContDiff RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The Clifford contracted derivative of a spinor is its Dirac operator less a zeroth order
term. -/
theorem norm_sum_clifford_le_add_dirac (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    ‖∑ i, imQ (Pi.single i 1) * dψ i‖ ≤
      (∑ i, ‖imQ (Pi.single i (1 : ℝ))‖ * (‖spinCoeff he i x‖ +
        (‖frameDeriv e i (fun y => imQ (direction he u y)) x‖ + |a i|) *
          ‖imQ (direction he u x)‖)) * ‖ψ‖ + ‖dirac he u x a ψ dψ‖ := by
  set R : Fin 3 → ℍ[ℝ] := fun i => (1 / 2 : ℝ) • (spinCoeff he i x * ψ) -
    (1 / 2 : ℝ) • (ψ * frameDeriv e i (fun y => imQ (direction he u y)) x *
      imQ (direction he u x)) - (a i / 2) • (ψ * imQ (direction he u x))
  have he' : ∀ i, spinorDeriv he u x a ψ dψ i = dψ i + R i := fun i => by
    simp only [spinorDeriv, R]
    abel
  have hsum : ∑ i, imQ (Pi.single i 1) * dψ i =
      -(∑ i, imQ (Pi.single i 1) * R i) + dirac he u x a ψ dψ := by
    simp only [dirac, clifford, he', mul_add, Finset.sum_add_distrib]
    abel
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_neg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_mul_le _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_div, abs_two, abs_one, add_mul]
  have : (0 : ℝ) ≤ ‖spinCoeff he i x‖ * ‖ψ‖ := by positivity
  have : (0 : ℝ) ≤ ‖ψ‖ * ‖frameDeriv e i (fun y => imQ (direction he u y)) x‖ *
      ‖imQ (direction he u x)‖ := by positivity
  have : (0 : ℝ) ≤ |a i| * (‖ψ‖ * ‖imQ (direction he u x)‖) := by positivity
  linarith

/-- The coefficients of the Clifford contracted derivative in coordinates of a chart. -/
def cliffordInChart (p : M) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (e : Fin 3 → (x : M) → TangentSpace I x) (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ j, (frameCoordinateField p L e j y i) • ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single j 1))

/-- They are of Dirac type. -/
theorem isDiracType_cliffordInChart (he : IsLocalFrameOn I E ∞ e univ) {p : M}
    {L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)} {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hsub : ∀ y ∈ B, L.symm y ∈ (extChartAt I p).target) :
    DiracUniqueContinuation.IsDiracType (cliffordInChart p L e) B := by
  have hbs := contDiffOn_frameCoordinateField (L := L) he hsub
  refine ⟨fun i => ContDiffOn.sum fun j _ => ?_, fun y hy ξ hξ => ?_⟩
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hbs j)).smul
      contDiffOn_const).of_le (by simp)
  set c : Fin 3 → ℝ := fun j => ∑ i, ξ i * frameCoordinateField p L e j y i
  have hsym : ∀ v, DiracUniqueContinuation.symbol (cliffordInChart p L e) ξ y v = imQ c * v :=
    fun v => by
    rw [DiracUniqueContinuation.symbol_apply]
    refine Eq.trans ?_ (sum_clifford_single_smul c v)
    simp only [cliffordInChart, _root_.sum_apply, _root_.smul_apply, clifford,
      ContinuousLinearMap.mul_apply', Finset.smul_sum, smul_smul, c, Finset.sum_smul]
    exact Finset.sum_comm
  have hc : c ≠ 0 := by
    intro hc
    obtain ⟨Bb, hBb, -⟩ := exists_basis_chartVectorField he p (hsub y hy)
    set ξ' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ξ
    have hz : (innerSL ℝ ξ' ∘L (L : E →L[ℝ] EuclideanSpace ℝ (Fin 3))).toLinearMap = 0 :=
      Bb.ext fun j => by
        have := congrFun hc j
        simp only [Pi.zero_apply, c, frameCoordinateField] at this
        simp [hBb j, ξ', PiLp.inner_apply, mul_comm, ← this]
    have h2 := LinearMap.congr_fun hz (L.symm ξ')
    simp at h2
    exact hξ (by simpa [ξ'] using congrArg WithLp.ofLp h2)
  refine ⟨‖imQ c‖, norm_pos_iff.2 fun h0 => hc ?_, fun v => by rw [hsym, norm_mul]⟩
  funext j
  fin_cases j
  · simpa [imQ] using congrArg QuaternionAlgebra.imI h0
  · simpa [imQ] using congrArg QuaternionAlgebra.imJ h0
  · simpa [imQ] using congrArg QuaternionAlgebra.imK h0

omit [FiniteDimensional ℝ E] in
/-- On a spinor read in the coordinates they give its Clifford contracted derivative. -/
theorem sum_cliffordInChart_dirDeriv {p : M} {L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : L.symm y ∈ (extChartAt I p).target) {z : M → ℍ[ℝ]}
    (hz : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) z ((extChartAt I p).symm (L.symm y))) :
    ∑ i, cliffordInChart p L e i y (DiracUniqueContinuation.dirDeriv
        (fun i => EuclideanSpace.basisFun (Fin 3) ℝ i) ((z ∘ (extChartAt I p).symm) ∘ L.symm) i y) =
      ∑ j, imQ (Pi.single j 1) * frameDeriv e j z ((extChartAt I p).symm (L.symm y)) := by
  set b := fun j : Fin 3 => frameCoordinateField p L e j
  set w := (z ∘ (extChartAt I p).symm) ∘ L.symm
  have hd : ∀ j, fderiv ℝ w y (b j y) = frameDeriv e j z ((extChartAt I p).symm (L.symm y)) :=
    fun j => by
      simp only [w, L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, b,
        frameCoordinateField,
        ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
      exact fderiv_comp_extChartAt_symm_chartVectorField (e j) p hy hz
  have hexp : ∀ j, b j y = ∑ i, b j y i • (EuclideanSpace.basisFun (Fin 3) ℝ i) := fun j => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (b j y)]
    simp
  simp only [← hd, cliffordInChart, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.mul_apply', DiracUniqueContinuation.dirDeriv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [hexp j]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  rfl

/-- **Unique continuation on an open set.**  On a connected open set of a three-manifold a smooth
spinor which bounds its image under the Dirac operator of a continuous gauge field, and which
vanishes near one of the points, vanishes. -/
theorem eqOn_zero_of_norm_dirac_le (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {a : M → Fin 3 → ℝ} (ha : Continuous a) {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    {z : M → ℍ[ℝ]} (hz : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ z U) {C : ℝ}
    (h : ∀ x ∈ U, ‖dirac he u x (a x) (z x) (fun i => frameDeriv e i z x)‖ ≤ C * ‖z x‖) {x₀ : M}
    (hx₀ : x₀ ∈ U) (h0 : ∀ᶠ x in 𝓝 x₀, z x = 0) {x : M} (hx : x ∈ U) : z x = 0 := by
  set V : Set M := {x | ∀ᶠ y in 𝓝 x, z y = 0}
  refine (?_ : x ∈ V).self_of_nhds
  refine hUc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨x₀, hx₀, h0⟩
    (fun p ⟨hp, hpU⟩ => ?_) hx
  set φ := extChartAt I p
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hE])
  have hs := mem_extChartAt_source (I := I) p
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) p
  have hTU : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage hT hU
  obtain ⟨r, hr, hball'⟩ := Metric.isOpen_iff.1 (hTU.preimage L.symm.continuous) (L (φ p))
    (by
      show L.symm (L (φ p)) ∈ φ.target ∩ φ.symm ⁻¹' U
      rw [L.symm_apply_apply]
      exact ⟨φ.map_source hs, by rw [mem_preimage, φ.left_inv hs]; exact hpU⟩)
  set B := ball (L (φ p)) r
  have hball : B ⊆ L.symm ⁻¹' φ.target := fun y hy => (hball' hy).1
  set γ := cliffordInChart p L e
  have hγ : DiracUniqueContinuation.IsDiracType γ B := isDiracType_cliffordInChart he hball
  have hq : ContDiffOn ℝ ∞ (z ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.1 (hz.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left)
      inter_subset_right)
  set w : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := (z ∘ φ.symm) ∘ L.symm
  have hw : ContDiffOn ℝ 2 w B :=
    ((hq.comp L.symm.contDiff.contDiffOn hball')).of_le (WithTop.coe_le_coe.2 le_top)
  set g : M → ℝ := fun x => ∑ i, ‖imQ (Pi.single i (1 : ℝ))‖ * (‖spinCoeff he i x‖ +
    (‖frameDeriv e i (fun y => imQ (direction he u y)) x‖ + |a x i|) * ‖imQ (direction he u x)‖) +
      C
  have hg : Continuous g := by
    have hdir := contMDiff_direction he u hu.1 hu.2
    have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
      imQCLM.contMDiff.comp hdir
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((contMDiff_spinCoeff (he := he) i).continuous.norm.add
        (((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
          hN).continuous.norm.add
          ((continuous_apply i).comp ha).abs).mul hN.continuous.norm))).add continuous_const
  have hgB : ContinuousOn (fun y => g (φ.symm (L.symm y))) B :=
    hg.comp_continuousOn
      ((continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hball)
  have hle : ∀ y ∈ B, ‖∑ i, γ i y (DiracUniqueContinuation.dirDeriv
      (fun i => EuclideanSpace.basisFun (Fin 3) ℝ i) w i y)‖ ≤ g (φ.symm (L.symm y)) * ‖w y‖ := by
    intro y hy
    rw [sum_cliffordInChart_dirDeriv (hball hy)
      ((hz.contMDiffAt (hU.mem_nhds (hball' hy).2)).mdifferentiableAt (by simp))]
    exact ((norm_sum_clifford_le_add_dirac (u := u) he (φ.symm (L.symm y))
      (a (φ.symm (L.symm y))) (z (φ.symm (L.symm y))) _).trans
        (add_le_add le_rfl (h _ (hball' hy).2))).trans_eq (add_mul _ _ _).symm
  have hN : φ.source ∩ (fun x => L (φ x)) ⁻¹' B ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p)
      ((L.continuous.continuousAt.comp (continuousAt_extChartAt (I := I) p)).preimage_mem_nhds
        (ball_mem_nhds _ hr))
  obtain ⟨q, ⟨hqs, hqB⟩, hqU⟩ := mem_closure_iff_nhds.1 hp _ hN
  have hq0 : ∀ᶠ y in 𝓝 (L (φ q)), w y = 0 := by
    have hc : ContinuousAt (fun y => φ.symm (L.symm y)) (L (φ q)) :=
      ((continuousOn_extChartAt_symm p).continuousAt
        (hT.mem_nhds (φ.map_source hqs))).comp_of_eq L.symm.continuous.continuousAt (by simp)
    exact hc.eventually (p := fun x => z x = 0)
      (by simpa [φ.left_inv hqs] using (show ∀ᶠ y in 𝓝 q, z y = 0 from hqU))
  have hzero := DiracUniqueContinuation.eqOn_zero hγ
    (by rw [← OrthonormalBasis.coe_toBasis]
        exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq) isOpen_ball
    (convex_ball _ _).isPreconnected hw hgB hle hqB hq0
  filter_upwards [hN] with x hx
  simpa [w, φ.left_inv hx.1] using hzero hx.2

/-- **Unique continuation on an open set** for harmonic spinors. -/
theorem eqOn_zero_of_dirac_eq_zero (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {a : M → Fin 3 → ℝ} (ha : Continuous a) {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    {z : M → ℍ[ℝ]} (hz : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ z U)
    (h : ∀ x ∈ U, dirac he u x (a x) (z x) (fun i => frameDeriv e i z x) = 0) {x₀ : M}
    (hx₀ : x₀ ∈ U) (h0 : ∀ᶠ x in 𝓝 x₀, z x = 0) {x : M} (hx : x ∈ U) : z x = 0 :=
  eqOn_zero_of_norm_dirac_le hE he hu ha hU hUc hz (C := 0) (fun x hx => by simp [h x hx]) hx₀ h0 hx

/-- **Unique continuation.**  On a connected three-manifold a smooth spinor killed by the Dirac
operator of a continuous gauge field that vanishes near one point vanishes. -/
theorem eq_zero_of_dirac_eq_zero [PreconnectedSpace M] (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {a : M → Fin 3 → ℝ} (ha : Continuous a) {z : M → ℍ[ℝ]} (hz : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ z)
    (h : ∀ x, dirac he u x (a x) (z x) (fun i => frameDeriv e i z x) = 0) {x₀ : M}
    (h0 : ∀ᶠ x in 𝓝 x₀, z x = 0) (x : M) : z x = 0 :=
  eqOn_zero_of_dirac_eq_zero hE he hu ha isOpen_univ isPreconnected_univ hz.contMDiffOn
    (fun x _ => h x) (mem_univ x₀) h0 (mem_univ x)

end SeibergWitten
