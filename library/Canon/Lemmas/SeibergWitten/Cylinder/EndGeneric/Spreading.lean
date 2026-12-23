/-
Unique continuation modulo gauge for the linearised monopole equations.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Transport
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.Obstruction
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.RadialPrimitive

/-!
# Unique continuation modulo gauge

Let `(χ, β)` be a pair in the kernel of the linearised equations at a monopole whose spinor does
not vanish identically, with `β` closed near one point.  In radial gauge about a point near which
it is a gauge direction, the pair solves a system of Dirac type coupled with transport equations
along the rays, so it stays a gauge direction on balls about the point, and `β` is closed
everywhere.  Hence exact perturbations supported in any nonempty open set see every element of the
kernel.

## Main results

* `ConvexPrimitive.exists_radial_primitive`: primitives along rays.
* `SeibergWitten.Cylinder.frameCurl_eq_zero_of_eventually`: the one-form is closed.
* `SeibergWitten.Cylinder.eq_zero_of_orthogonal_exact_on_open`: the obstruction vanishes.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- The bound of the quadratic map, polarised. -/
theorem abs_quadraticPolar_im_le (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    |(quadraticPolar n ψ φ v).im| ≤ ‖imQ v‖ * ‖ψ‖ * ‖imQ n‖ * ‖φ‖ := by
  have h : |(spinorInner n (clifford v ψ) φ).im| ≤
      ‖clifford v ψ‖ * ‖spinorSMul n Complex.I φ‖ := by
    show |(clifford v ψ * star (spinorSMul n Complex.I φ)).re| ≤ _
    rw [← Quaternion.inner_def]
    exact abs_real_inner_le_norm _ _
  rw [spinorSMul_I, norm_neg, norm_mul,
    show ‖clifford v ψ‖ = ‖imQ v‖ * ‖ψ‖ from norm_mul _ _] at h
  rw [quadraticPolar_im, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [norm_nonneg (imQ v), norm_nonneg ψ, norm_nonneg (imQ n), norm_nonneg φ,
    mul_nonneg (mul_nonneg (norm_nonneg (imQ v)) (norm_nonneg ψ))
      (mul_nonneg (norm_nonneg (imQ n)) (norm_nonneg φ))]

namespace Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev R₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
  (hf0 : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)

include hu hf in
/-- In radial gauge about a point near which it vanishes, a pair in the kernel of the equations
vanishes on the balls about the point in the coordinates. -/
theorem eqOn_ball_zero_of_radial_gauge {p : M} {L : E ≃L[ℝ] R₃} {Ω : Set R₃} (hΩ : IsOpen Ω)
    (hsub : ∀ y ∈ Ω, L.symm y ∈ (extChartAt I p).target) {v : M → C₇}
    (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v)
    (hv0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (v x, fun i => frameDeriv e i v x))) = 0)
    {q : R₃} (hrad : ∀ y ∈ Ω, frameCoordinateForm p L e (fun x => (v x).2) y (y - q) = 0) {ρ : ℝ}
    (hρ : ball q ρ ⊆ Ω)
    (h0 : ∀ᶠ y in 𝓝 q, (v ((extChartAt I p).symm (L.symm y))).1 = 0 ∧
      frameCoordinateForm p L e (fun x => (v x).2) y = 0) :
    ∀ y ∈ ball q ρ, v ((extChartAt I p).symm (L.symm y)) = 0 := by
  set φ : R₃ → M := fun y => (extChartAt I p).symm (L.symm y)
  set χ : M → ℍ[ℝ] := fun x => (v x).1
  set β : M → Fin 3 → ℝ := fun x => (v x).2
  have hχ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ χ :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  have hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  set G : R₃ → R₃ →L[ℝ] ℝ := frameCoordinateForm p L e β
  set bas := EuclideanSpace.basisFun (Fin 3) ℝ
  set J : (R₃ →L[ℝ] ℝ) →L[ℝ] R₃ :=
    ∑ i, (ContinuousLinearMap.apply ℝ ℝ (bas i)).smulRight (bas i)
  have hJn : ∀ A : R₃ →L[ℝ] ℝ, ‖A‖ ≤ ‖J A‖ := fun A => by
    refine A.opNorm_le_bound (norm_nonneg _) fun a => ?_
    have : A a = ⟪J A, a⟫ := by
      conv_lhs => rw [← bas.sum_repr a]
      simp [J, sum_inner, real_inner_smul_left, map_sum, bas.repr_apply_apply, mul_comm]
    rw [Real.norm_eq_abs, this]
    exact abs_real_inner_le_norm _ _
  set u₁ : R₃ → ℍ[ℝ] := (χ ∘ (extChartAt I p).symm) ∘ L.symm
  set w₁ : R₃ → R₃ := fun y => J (G y)
  have hφc : ContinuousOn φ Ω :=
    (continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hsub
  have hu₁ : ContDiffOn ℝ ∞ u₁ Ω :=
    (contMDiffOn_iff_contDiffOn.1 (hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))).comp
      L.symm.contDiff.contDiffOn hsub
  have hG : ContDiffOn ℝ ∞ G Ω := contDiffOn_frameCoordinateForm he hβ hsub
  obtain ⟨fr, hfr, hfle⟩ := exists_bound_radialDeriv (p := p) (L := L) he hβ hΩ hsub hrad
  set N : M → ℍ[ℝ] := fun x => imQ (direction he u x)
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ N := imQCLM.contMDiff.comp hdir
  set gD : M → ℝ := fun x => ∑ i, ‖imQ (Pi.single i (1 : ℝ))‖ * (‖spinCoeff he i x‖ +
    (‖frameDeriv e i N x‖ + |(f x).2 i|) * ‖N x‖)
  set P : M → ℝ := fun x => ∑ k, ‖imQ (Pi.single k (1 : ℝ))‖ * ‖(f x).1‖ * ‖N x‖
  set b := frameCoordinateField p L e
  set Q : R₃ → ℝ := fun y => ∑ j, ‖b j y‖ * ‖imQ (Pi.single j (1 : ℝ))‖
  set F : R₃ → ℝ := fun y => |gD (φ y)| + Q y * (‖(f (φ y)).1‖ * ‖N (φ y)‖) +
    ‖J‖ * |fr y| * (P (φ y) + 1)
  have hgD : Continuous gD := continuous_finsetSum _ fun i _ => continuous_const.mul
    ((contMDiff_spinCoeff (he := he) i).continuous.norm.add
      (((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hN).continuous.norm.add
        ((continuous_apply i).comp (continuous_snd.comp hf.continuous)).abs).mul
          hN.continuous.norm))
  have hFc : ContinuousOn F Ω := by
    refine (((hgD.comp_continuousOn hφc).abs).add ((continuousOn_finsetSum _ fun j _ =>
      (contDiffOn_frameCoordinateField he hsub j).continuousOn.norm.mul continuousOn_const).mul
        (((continuous_fst.comp hf.continuous).norm.comp_continuousOn hφc).mul
          (hN.continuous.norm.comp_continuousOn hφc)))).add
      ((continuousOn_const.mul hfr.abs).mul (ContinuousOn.add ?_ continuousOn_const))
    exact continuousOn_finsetSum _ fun k _ => (continuousOn_const.mul
      ((continuous_fst.comp hf.continuous).norm.comp_continuousOn hφc)).mul
        (hN.continuous.norm.comp_continuousOn hφc)
  have heq := fun x => dirac_and_frameCurl_of_linearizationSymbol_eq_zero he hv (hv0 x)
  have hzero := DiracUniqueContinuation.eqOn_ball_zero_of_radial (W := R₃) bas
    (isDiracType_cliffordInChart (L := L) he hsub) hΩ
    (hu₁.of_le (WithTop.coe_le_coe.2 le_top))
    ((J.contDiff.comp_contDiffOn hG).of_le (WithTop.coe_le_coe.2 le_top))
    (w := w₁) (f := F) hFc hρ ?_ ?_ ?_
  rotate_left
  · intro y hy
    rw [sum_cliffordInChart_dirDeriv (hsub y hy) (hχ.mdifferentiableAt (by simp))]
    refine (norm_sum_clifford_le_add_dirac (u := u) he (φ y) (f (φ y)).2 (χ (φ y)) _).trans ?_
    rw [(heq (φ y)).1]
    have hβn : ‖imQ (β (φ y))‖ ≤ Q y * ‖G y‖ := by
      have hsum : imQ (β (φ y)) = ∑ j, β (φ y) j • imQ (Pi.single j (1 : ℝ)) := by
        conv_lhs => rw [pi_eq_sum_univ' (β (φ y))]
        simp only [← imQCLM_apply, map_sum, map_smul]
      rw [hsum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← frameCoordinateForm_apply_field he β (hsub y hy) j, mul_comm]
      exact (G y).le_opNorm _
    have hP : 0 ≤ ‖J‖ * |fr y| * (P (φ y) + 1) := by simp only [P]; positivity
    have h2 : ‖(1 / 2 : ℝ) • (imQ (v (φ y)).2 * ((f (φ y)).1 * imQ (direction he u (φ y))))‖ ≤
        Q y * (‖(f (φ y)).1‖ * ‖N (φ y)‖) * ‖w₁ y‖ := by
      rw [norm_smul, norm_mul (imQ _), norm_mul (f (φ y)).1]
      have hQ : 0 ≤ Q y := by simp only [Q]; positivity
      calc _ ≤ 1 * (Q y * ‖G y‖ * (‖(f (φ y)).1‖ * ‖N (φ y)‖)) :=
            mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hβn (by positivity))
              (by positivity) zero_le_one
        _ ≤ _ := by
            rw [one_mul]
            calc Q y * ‖G y‖ * (‖(f (φ y)).1‖ * ‖N (φ y)‖)
                = Q y * (‖(f (φ y)).1‖ * ‖N (φ y)‖) * ‖G y‖ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hJn _) (by positivity)
    show gD (φ y) * ‖u₁ y‖ + _ ≤ F y * (‖u₁ y‖ + ‖w₁ y‖)
    have hQ : 0 ≤ Q y * (‖(f (φ y)).1‖ * ‖N (φ y)‖) := by simp only [Q]; positivity
    simp only [F]
    nlinarith [h2, le_abs_self (gD (φ y)), abs_nonneg (gD (φ y)), norm_nonneg (u₁ y),
      norm_nonneg (w₁ y)]
  · intro y hy
    have hd : fderiv ℝ w₁ y (y - q) = J (fderiv ℝ G y (y - q)) := by
      rw [show w₁ = J ∘ G from rfl, fderiv_comp y J.differentiableAt
        ((hG.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)), J.fderiv]
      rfl
    rw [hd]
    refine (J.le_opNorm _).trans ?_
    have hS : (∑ k, |frameCurl he (fun l z => β z l) k (φ y)|) + ‖G y‖ ≤
        (P (φ y) + 1) * (‖u₁ y‖ + ‖w₁ y‖) := by
      have h1 : (∑ k, |frameCurl he (fun l z => β z l) k (φ y)|) ≤ P (φ y) * ‖u₁ y‖ := by
        simp only [P, Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [(heq (φ y)).2 k]
        exact abs_quadraticPolar_im_le _ _ _ _
      have hP : 0 ≤ P (φ y) := by simp only [P]; positivity
      nlinarith [hJn (G y), norm_nonneg (u₁ y), norm_nonneg (w₁ y)]
    calc ‖J‖ * ‖fderiv ℝ G y (y - q)‖
        ≤ ‖J‖ * (|fr y| * ((P (φ y) + 1) * (‖u₁ y‖ + ‖w₁ y‖))) :=
          mul_le_mul_of_nonneg_left ((hfle y hy).trans (mul_le_mul (le_abs_self _) hS
            (by positivity) (abs_nonneg _))) (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖J‖ * |fr y| * (P (φ y) + 1) * (‖u₁ y‖ + ‖w₁ y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
          (by simp only [Q]; positivity)) (by positivity)
  · filter_upwards [h0] with y hy
    exact ⟨hy.1, (congrArg J hy.2).trans (map_zero J)⟩
  intro y hy
  obtain ⟨h1, h2⟩ := hzero y hy
  have hG0 : G y = 0 := norm_le_zero_iff.1 ((hJn _).trans (by
    rw [show J (G y) = 0 from h2, norm_zero]))
  refine Prod.ext h1 (funext fun j => ?_)
  rw [show (v ((extChartAt I p).symm (L.symm y))).2 j = G y (b j y) from
    (frameCoordinateForm_apply_field he β (hsub y (hρ hy)) j).symm, hG0]
  rfl

variable [T2Space M]

include hu hf hf0 in
/-- **Unique continuation modulo gauge.**  A pair in the kernel of the linearised equations at a
monopole whose spinor does not vanish identically has closed one-form everywhere once it has near
one point. -/
theorem frameCurl_eq_zero_of_eventually [PreconnectedSpace M] (hE : finrank ℝ E = 3) {x₀ : M}
    (hx₀ : (f x₀).1 ≠ 0) {v : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v)
    (hv0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (v x, fun i => frameDeriv e i v x))) = 0) {x₁ : M}
    (h0 : ∀ᶠ x in 𝓝 x₁, ∀ k, frameCurl he (fun i y => (v y).2 i) k x = 0) :
    ∀ k x, frameCurl he (fun i y => (v y).2 i) k x = 0 := by
  set W : Set M := {x | ∀ᶠ y in 𝓝 x, ∀ k, frameCurl he (fun i z => (v z).2 i) k y = 0}
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds
  suffices hcl : IsClosed W by
    have huniv := IsClopen.eq_univ ⟨hcl, hW⟩ ⟨x₁, h0⟩
    exact fun k x => (huniv.symm ▸ mem_univ x : x ∈ W).self_of_nhds k
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] R₃) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hE])
  set φ := extChartAt I p
  set φ' : R₃ → M := fun y => φ.symm (L.symm y)
  set c₀ := L (φ p)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_extChartAt_target_of_boundaryless (I := I) p).preimage L.symm.continuous) c₀
    (by simp [c₀, φ])
  set S := ball c₀ R
  have hψc : ∀ x ∈ φ.source, ContinuousAt (fun x => L (φ x)) x := fun x hx =>
    L.continuous.continuousAt.comp (continuousAt_extChartAt' (I := I) hx)
  have hback : ∀ x ∈ φ.source, φ' (L (φ x)) = x := fun x hx => by simp [φ', φ.left_inv hx]
  -- a point of the set near `p` where the spinor does not vanish
  have hN : φ.source ∩ (fun x => L (φ x)) ⁻¹' ball c₀ (R / 6) ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p) ((hψc p (mem_extChartAt_source p)).preimage_mem_nhds
      (ball_mem_nhds _ (by positivity)))
  obtain ⟨N₀, hN₀, hN₀o, hpN₀⟩ := mem_nhds_iff.1 hN
  obtain ⟨q, ⟨hqN, hqW⟩, hqm⟩ :=
    (dense_mul_direction_ne_zero he hu hf hf0 hE hx₀).inter_open_nonempty
    (N₀ ∩ W) (hN₀o.inter hW) (mem_closure_iff.1 hp N₀ hN₀o hpN₀)
  obtain ⟨hqs, hqb⟩ := hN₀ hqN
  set q' := L (φ q)
  have hqS : q' ∈ S := ball_subset_ball (by linarith) hqb
  -- the gauge
  set m : M → ℍ[ℝ] := fun x => (f x).1 * imQ (direction he u x)
  set c : M → ℝ := fun x => ⟪(v x).1, m x⟫ / ⟪m x, m x⟫
  set β : M → Fin 3 → ℝ := fun x => (v x).2
  have hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  obtain ⟨k₀, hk₀, hk₀q, hk₀d⟩ := ConvexPrimitive.exists_radial_primitive
    (convex_ball c₀ R) isOpen_ball hqS
    ((contDiffOn_frameCoordinateForm he hβ fun y hy => hball hy).const_smul (-(1 / 2) : ℝ)) (-c q)
  let θ : ContDiffBump c₀ := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  classical
  set k : M → ℝ := fun x => if x ∈ φ.source then θ (L (φ x)) * k₀ (L (φ x)) else 0
  have hK : IsClosed (φ' '' closedBall c₀ (3 * R / 4)) := by
    refine ((isCompact_closedBall c₀ _).image_of_continuousOn ?_).isClosed
    exact (continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn
      fun y hy => hball (closedBall_subset_ball (by linarith) hy)
  have hk : ContMDiff I 𝓘(ℝ) ∞ k := fun x => by
    by_cases hxK : x ∈ φ' '' closedBall c₀ (3 * R / 4)
    · obtain ⟨y, hy, rfl⟩ := hxK
      have hyS : y ∈ S := closedBall_subset_ball (by linarith) hy
      have hsrc : φ' y ∈ φ.source := φ.map_target (hball hyS)
      have hval : L (φ (φ' y)) = y := by simp [φ', φ.right_inv (hball hyS)]
      have h1 : ContMDiffAt I 𝓘(ℝ, R₃) ∞ (fun x => L (φ x)) (φ' y) :=
        L.toContinuousLinearMap.contMDiff.contMDiffAt.comp _
          (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))
      have h2 : ContMDiffAt 𝓘(ℝ, R₃) 𝓘(ℝ) ∞ (fun z => θ z * k₀ z) y :=
        (θ.contDiffAt.mul (hk₀.contDiffAt (isOpen_ball.mem_nhds hyS))).contMDiffAt
      refine ((hval.symm ▸ h2).comp (φ' y) h1).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds hsrc] with z hz
      simp only [k, Function.comp_apply]
      rw [if_pos hz]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
      simp only [k]
      split_ifs with hzs
      · rw [θ.zero_of_le_dist (le_of_not_gt fun hlt => hz
          ⟨L (φ z), mem_closedBall.2 hlt.le, hback z hzs⟩), zero_mul]
      · rfl
  set Ω := ball c₀ (R / 2)
  have hΩS : Ω ⊆ S := ball_subset_ball (by linarith)
  have hsub : ∀ y ∈ Ω, L.symm y ∈ φ.target := fun y hy => hball (hΩS hy)
  have hkΩ : ∀ y ∈ Ω, k (φ' y) = k₀ y := fun y hy => by
    have hval : L (φ (φ' y)) = y := by simp [φ', φ.right_inv (hsub y hy)]
    simp only [k]
    rw [if_pos (φ.map_target (hsub y hy) : φ' y ∈ φ.source), hval]
    rw [θ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have hdk : ∀ y ∈ Ω, ∀ j, fderiv ℝ k₀ y (frameCoordinateField p L e j y) =
      frameDeriv e j k (φ' y) := fun y hy j => by
    have h2 : k₀ =ᶠ[𝓝 y] (k ∘ φ.symm) ∘ L.symm :=
      (isOpen_ball.eventually_mem hy).mono fun z hz => (hkΩ z hz).symm
    rw [h2.fderiv_eq]
    simp only [L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, frameCoordinateField,
      ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
    exact fderiv_comp_extChartAt_symm_chartVectorField (e j) p (hsub y hy)
      (hk.mdifferentiableAt (by simp))
  -- the transformed pair
  set v' : M → C₇ := fun x => v x + gaugeDirectionField he u f k x
  have hGk := contMDiff_gaugeDirectionField he hu hf hk
  have hv' : ContMDiff I 𝓘(ℝ, C₇) ∞ v' := hv.add hGk
  have hv'0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (v' x, fun i => frameDeriv e i v' x))) = 0 := fun x => by
    have hd : (fun i => frameDeriv e i v' x) =
        (fun i => frameDeriv e i v x) + fun i => frameDeriv e i (gaugeDirectionField he u f k) x :=
      funext fun i => frameDeriv_fun_add e i (hv.mdifferentiableAt (by simp))
        (hGk.mdifferentiableAt (by simp))
    rw [hd, show v' x = v x + gaugeDirectionField he u f k x from rfl, ← Prod.mk_add_mk, map_add,
      linearizationSymbol_add, map_add, hv0 x,
      tripleToPair_linearizationSymbol_gaugeDirectionField_of_monopole he hu hf (hf0 x) hk,
      add_zero]
  set G : R₃ → R₃ →L[ℝ] ℝ := frameCoordinateForm p L e β
  have hform : ∀ y ∈ Ω, frameCoordinateForm p L e (fun x => (v' x).2) y =
      G y + (2 : ℝ) • fderiv ℝ k₀ y := fun y hy =>
    eq_of_apply_frameCoordinateField he (hsub y hy) fun j => by
      rw [frameCoordinateForm_apply_field he _ (hsub y hy), add_apply, smul_apply,
        frameCoordinateForm_apply_field he β (hsub y hy), hdk y hy j]
      rfl
  -- it vanishes near the point
  have hq's : φ' q' = q := hback q hqs
  have hqΩ : q' ∈ Ω := ball_subset_ball (by linarith) hqb
  set O : Set M := W ∩ {x | m x ≠ 0}
  have hm : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ m := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf)
    (imQCLM.contMDiff.comp (contMDiff_direction he u hu.1 hu.2))
  have hO : IsOpen O := hW.inter (isOpen_ne_fun hm.continuous continuous_const)
  have hφc : ContinuousOn φ' Ω :=
    (continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hsub
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.1 (hφc.isOpen_inter_preimage isOpen_ball hO) q'
    ⟨hqΩ, by rw [mem_preimage, hq's]; exact ⟨hqW, hqm⟩⟩
  have hOc : ∀ y ∈ ball q' ρ₀, ContMDiffAt I 𝓘(ℝ) ∞ c (φ' y) ∧
      (v (φ' y)).1 = c (φ' y) • m (φ' y) ∧
      ∀ i, frameDeriv e i c (φ' y) = (1 / 2 : ℝ) * (v (φ' y)).2 i := fun y hy =>
    gaugeDirection_of_frameCurl_eq_zero he hu hf hf0 hv hv0 (hball₀ hy).2.2 (hball₀ hy).2.1
  set cc : R₃ → ℝ := (c ∘ φ.symm) ∘ L.symm
  have hccd : ∀ y ∈ ball q' ρ₀, DifferentiableAt ℝ cc y ∧
      fderiv ℝ cc y = (1 / 2 : ℝ) • G y := fun y hy => by
    have hyt := hsub y (hball₀ hy).1
    have hc : MDifferentiableAt I 𝓘(ℝ) c (φ' y) := (hOc y hy).1.mdifferentiableAt (by simp)
    have hdc : DifferentiableAt ℝ (c ∘ φ.symm) (L.symm y) := by
      rw [← mdifferentiableAt_iff_differentiableAt]
      exact MDifferentiableAt.comp (L.symm y)
        (hc : MDifferentiableAt I 𝓘(ℝ) c (φ.symm (L.symm y)))
        ((mdifferentiableOn_extChartAt_symm (I := I) (x := p)).mdifferentiableAt
          ((isOpen_extChartAt_target_of_boundaryless p).mem_nhds hyt))
    refine ⟨hdc.comp y L.symm.differentiableAt, eq_of_apply_frameCoordinateField he hyt fun j => ?_⟩
    rw [smul_apply, frameCoordinateForm_apply_field he β hyt, smul_eq_mul, ← (hOc y hy).2.2 j]
    simp only [cc, L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, frameCoordinateField,
      ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
    exact fderiv_comp_extChartAt_symm_chartVectorField (e j) p hyt hc
  have hcst : ∀ y ∈ ball q' ρ₀, k₀ y = -cc y := fun y hy => by
    set s : ℝ → ℝ := fun σ => k₀ (q' + σ • (y - q')) + cc (q' + σ • (y - q'))
    have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, q' + σ • (y - q') ∈ ball q' ρ₀ := fun σ hσ =>
      (convex_ball q' ρ₀).add_smul_sub_mem (mem_ball_self hρ₀) hy hσ
    have hd : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt s
        (fderiv ℝ k₀ (q' + σ • (y - q')) (y - q') +
          fderiv ℝ cc (q' + σ • (y - q')) (y - q')) σ := fun σ hσ => by
      have hline : HasDerivAt (fun σ : ℝ => q' + σ • (y - q')) (y - q') σ := by
        simpa using ((hasDerivAt_id σ).smul_const (y - q')).const_add q'
      have hk' : DifferentiableAt ℝ k₀ (q' + σ • (y - q')) :=
        (hk₀.contDiffAt (isOpen_ball.mem_nhds (hΩS (hball₀ (hmem σ hσ)).1))).differentiableAt
          (by simp)
      exact (hk'.hasFDerivAt.comp_hasDerivAt σ hline).add
        ((hccd _ (hmem σ hσ)).1.hasFDerivAt.comp_hasDerivAt σ hline)
    obtain ⟨σ, hσ, hsl⟩ := exists_hasDerivAt_eq_slope s _ zero_lt_one
      (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
      fun σ hσ => hd σ (Ioo_subset_Icc_self hσ)
    have hz := hk₀d _ (hΩS (hball₀ (hmem σ (Ioo_subset_Icc_self hσ))).1)
    rw [add_sub_cancel_left, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_right_inj' hσ.1.ne'] at hz
    rw [hz, (hccd _ (hmem σ (Ioo_subset_Icc_self hσ))).2] at hsl
    simp only [smul_apply, smul_eq_mul, s, one_smul, zero_smul, add_zero,
      add_sub_cancel, sub_zero, div_one] at hsl
    have hcq : cc q' = c q := congrArg c hq's
    linarith
  have hev : ∀ᶠ y in 𝓝 q', (v' (φ' y)).1 = 0 ∧
      frameCoordinateForm p L e (fun x => (v' x).2) y = 0 := by
    filter_upwards [ball_mem_nhds q' hρ₀] with y hy
    obtain ⟨hyΩ, -⟩ := hball₀ hy
    refine ⟨?_, ?_⟩
    · show (v (φ' y)).1 + k (φ' y) • m (φ' y) = 0
      rw [(hOc y hy).2.1, hkΩ y hyΩ, hcst y hy, ← add_smul]
      exact smul_eq_zero.2 (Or.inl (add_neg_cancel _))
    · have hd : fderiv ℝ k₀ y = -fderiv ℝ cc y := by
        rw [(show k₀ =ᶠ[𝓝 y] fun z => -cc z from
          (isOpen_ball.eventually_mem hy).mono hcst).fderiv_eq, fderiv_fun_neg]
      rw [hform y hyΩ, hd, (hccd y hy).2, smul_neg, smul_smul]
      norm_num
  -- and on a ball around it which contains `p`
  have hρΩ : ball q' (R / 4) ⊆ Ω := ball_subset_ball' (by
    rw [mem_preimage, mem_ball] at hqb
    linarith)
  have hzero := eqOn_ball_zero_of_radial_gauge he hu hf isOpen_ball hsub hv' hv'0 (q := q')
    (fun y hy => by
      rw [hform y hy, add_apply, smul_apply, hk₀d y (hΩS hy)]
      simp only [smul_apply, smul_eq_mul]
      ring) hρΩ hev
  -- so the one-form is exact near `p`
  show ∀ᶠ x in 𝓝 p, ∀ l, frameCurl he (fun i z => (v z).2 i) l x = 0
  have hN₁ : φ.source ∩ (fun x => L (φ x)) ⁻¹' ball q' (R / 4) ∈ 𝓝 p := by
    refine inter_mem (extChartAt_source_mem_nhds p)
      ((hψc p (mem_extChartAt_source p)).preimage_mem_nhds (isOpen_ball.mem_nhds ?_))
    rw [mem_preimage, mem_ball, dist_comm] at hqb
    rw [mem_ball]
    exact hqb.trans (by linarith)
  filter_upwards [eventually_eventually_nhds.2 hN₁] with x hx l
  have hg : ContMDiff I 𝓘(ℝ) ∞ fun z => (-2 : ℝ) * k z :=
    ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hk
  have hloc : ∀ i, (fun z => (v z).2 i) =ᶠ[𝓝 x] frameDeriv e i fun z => (-2 : ℝ) * k z :=
    fun i => hx.mono fun z hz => by
      obtain ⟨hzs, hzb⟩ := hz
      have h := congrArg (fun w : C₇ => w.2 i) (hzero _ hzb)
      have hb : (extChartAt I p).symm (L.symm (L (φ z))) = z := hback z hzs
      simp only [hb, v', gaugeDirectionField, Prod.snd_add, Pi.add_apply, Prod.snd_zero,
        Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [show frameDeriv e i (fun z => (-2 : ℝ) * k z) z = (-2 : ℝ) * frameDeriv e i k z from
        frameDeriv_clm_apply e i ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (hk.mdifferentiableAt (by simp))]
      linarith
  rw [frameCurl_congr he hloc l]
  exact frameCurl_frameDeriv he hg l x

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M]
  {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτc : ∀ T, IsCompact {x | τ x ≤ T}) {B : ℝ}
  (hB : ∀ x i, |frameDeriv e i τ x| ≤ B)

include hu hf hf0 hτ hτc hB in
/-- **The obstruction of perturbations supported in an open set.**  A square integrable smooth
kernel element of the linearised operator at a monopole with spinor bounded away from zero on the
end, orthogonal to the exact perturbations with compact support in one nonempty open set,
vanishes. -/
theorem eq_zero_of_orthogonal_exact_on_open [PreconnectedSpace M] (hE : finrank ℝ E = 3) {x₀ : M}
    (hx₀ : (f x₀).1 ≠ 0) {δ T : ℝ} (hδ : 0 < δ) (hend : ∀ x, T ≤ τ x → δ ≤ ‖(f x).1‖) {U : Set M}
    (hU : IsOpen U) (hUne : U.Nonempty) {v : M → V₈} (hv : ContMDiff I 𝓘(ℝ, V₈) ∞ v)
    (hv2 : MemLp v 2 (frameVolume e)) (hT : ∀ x, linearizedValue he u f v x = 0)
    (horth : ∀ c : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c → HasCompactSupport c →
      tsupport c ⊆ U →
      ∫ x, ∑ k, (v x).2.1 k * frameCurl he (fun i y => c y i) k x ∂frameVolume e = 0) :
    v = 0 := by
  set q : M → C₇ := fun x => tripleToPair (v x)
  have hq : ContMDiff I 𝓘(ℝ, C₇) ∞ q := tripleToPair.contMDiff.comp hv
  have hg0 := function_eq_zero_of_linearizedValue_eq_zero he hu hf hf0 hτ hτc hB hx₀ hv hv2 hT
  have hvp : v = fun x => pairToTriple (q x) := funext fun x => by simp [q, ← hg0 x]
  have hq0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (q x, fun i => frameDeriv e i q x))) = 0 := fun x => by
    rw [← linearizedValue_pairToTriple he f hq x, ← hvp, hT x, map_zero]
  set β : M → Fin 3 → ℝ := fun x => (v x).2.1
  have hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hq
  obtain ⟨x₁, hx₁⟩ := hUne
  have hnear := frameCurl_eq_zero_of_orthogonal_exact_on_open he hβ hU horth
  have hclosed := frameCurl_eq_zero_of_eventually he hu hf hf0 hE hx₀ hq hq0
    ((hU.eventually_mem hx₁).mono fun y hy k => hnear k y hy)
  refine eq_zero_of_linearizedValue_eq_zero_of_orthogonal_exact he hu hf hf0 hτ hτc hB hE hx₀ hδ
    hend hv hv2 hT fun c hc hcs => ?_
  rw [integral_sum_mul_frameCurl_of_hasCompactSupport he hβ hc hcs]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => Finset.sum_eq_zero fun k _ => ?_)
  rw [show frameCurl he (fun i y => β y i) k x = 0 from hclosed k x]
  simp

end Cylinder

end SeibergWitten
