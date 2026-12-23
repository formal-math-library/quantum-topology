/-
Pull-back of weak derivatives from the half-turn manifold to the three-torus.
-/
import Canon.Lemmas.Manifold.HalfTurnDescent
import Canon.Lemmas.Manifold.TorusCoefficients

/-!
# Lifting from the half-turn manifold to the three-torus

The three-torus is a double cover of the half-turn manifold.  A function on the half-turn
manifold with weak derivatives along the twisted frame pulls back to a function on the torus
with weak derivatives along the coordinate fields, and the pull-back is invariant under the
half turn, which restricts its Fourier coefficients.

## Main results

* `Manifold.HalfTurn.isWeakFrameDeriv_torusFrame_comp_mk`: if `f` has the weak derivatives `g i`
  along the twisted frame, then `f ∘ mk` has the weak derivative `∑ i, R i m • g i ∘ mk` along
  the `m`-th coordinate field of the torus, for the rotation `R`.
* `Manifold.HalfTurn.cosCoeff_single_eq_zero_of_comp_halfTurn`: a function on the torus that is
  invariant under the half turn has no Fourier coefficients with frequency `(k, 0, 0)`, `k` odd.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace HalfTurn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [CompleteSpace V]

/-- The lifted fields applied to `R i m * w`, summed over `i`, give the `m`-th derivative of
`w`: the rows of the rotation are orthonormal and the lifted fields are divergence free. -/
theorem sum_torusTwistDeriv_torusTwist_mul {w : FlatTorus 3 → ℝ}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w) (m : Fin 3) (q : FlatTorus 3) :
    ∑ i, torusTwistDeriv i (fun q' => torusTwist q' i m * w q') q =
      frameDeriv FlatTorus.torusFrame m w q := by
  have hCS := Real.sin_sq_add_cos_sq (2 * Real.pi * FlatTorus.lift q 0)
  simp only [torusTwistDeriv, frameDeriv_mul_of_contMDiff (contMDiff_torusTwist _ m) hw,
    frameDeriv_torusTwist, smul_eq_mul, Fin.sum_univ_three]
  simp only [torusTwist, twistMatrix, twistDeriv]
  fin_cases m
  · simp
  · simp
    linear_combination frameDeriv FlatTorus.torusFrame 1 w q * hCS
  · simp
    linear_combination frameDeriv FlatTorus.torusFrame 2 w q * hCS

omit [CompleteSpace V] in
/-- Against a pull-back from the half-turn manifold, a weight on the torus integrates like its
mean over the fibres. -/
theorem integral_half_add_halfTurn_smul_comp_mk {u : FlatTorus 3 → ℝ} (hu : Continuous u)
    {G : HalfTurn → V} (hG : LocallyIntegrable (G ∘ mk) (FlatTorus.haar 3)) :
    ∫ q, ((1 / 2 : ℝ) • (u q + u (FlatTorus.halfTurn q))) • G (mk q) ∂FlatTorus.haar 3 =
      ∫ q, u q • G (mk q) ∂FlatTorus.haar 3 := by
  have i1 : Integrable (fun q => u q • G (mk q)) (FlatTorus.haar 3) :=
    hG.integrable_smul_left_of_hasCompactSupport hu (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun q => u (FlatTorus.halfTurn q) • G (mk q)) (FlatTorus.haar 3) :=
    hG.integrable_smul_left_of_hasCompactSupport (hu.comp FlatTorus.continuous_halfTurn)
      (HasCompactSupport.of_compactSpace _)
  have e : ∫ q, u (FlatTorus.halfTurn q) • G (mk q) ∂FlatTorus.haar 3 =
      ∫ q, u q • G (mk q) ∂FlatTorus.haar 3 := by
    have h := integral_comp_halfTurn (fun q => u q • G (mk q))
    simpa only [mk_halfTurn] using h
  have e0 : (fun q => ((1 / 2 : ℝ) • (u q + u (FlatTorus.halfTurn q))) • G (mk q)) =
      fun q => (1 / 2 : ℝ) • (u q • G (mk q) + u (FlatTorus.halfTurn q) • G (mk q)) := by
    funext q
    rw [smul_assoc, add_smul]
  rw [e0, integral_smul, integral_add i1 i2, e, ← two_smul ℝ, smul_smul]
  norm_num

/-- Integration by parts on the torus along a lifted field of the twisted frame, for the
pull-backs of a function on the half-turn manifold and of its weak derivative. -/
theorem integral_smul_comp_mk_eq_neg_torusTwistDeriv
    {hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ}
    {f g : HalfTurn → V} (hf : LocallyIntegrable (f ∘ mk) (FlatTorus.haar 3))
    (hg : LocallyIntegrable (g ∘ mk) (FlatTorus.haar 3)) {i : Fin 3}
    (h : IsWeakFrameDeriv hframe i f g) {u : FlatTorus 3 → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u) :
    ∫ q, u q • g (mk q) ∂FlatTorus.haar 3 =
      -∫ q, torusTwistDeriv i u q • f (mk q) ∂FlatTorus.haar 3 := by
  obtain ⟨-, -, h3⟩ := h (fiberAvg u) (contMDiff_fiberAvg hu) (HasCompactSupport.of_compactSpace _)
  simp only [frameDivergence_frame, zero_mul, add_zero] at h3
  have e1 := integral_comp_mk (fun Q => fiberAvg u Q • g Q)
  have e2 := integral_comp_mk (fun Q => frameDeriv frame i (fiberAvg u) Q • f Q)
  simp only [fiberAvg_mk, frameDeriv_frame_mk, torusTwistDeriv_fiberAvg_comp_mk hu] at e1 e2
  rw [integral_half_add_halfTurn_smul_comp_mk hu.continuous hg] at e1
  rw [integral_half_add_halfTurn_smul_comp_mk (continuous_torusTwistDeriv i hu) hf] at e2
  rw [e1, e2, h3, smul_neg]

/-- **Pull-back of weak derivatives.**  If `f` on the half-turn manifold has the weak
derivatives `g i` along the twisted frame, then `f ∘ mk` has, along the `m`-th coordinate field
of the torus, the weak derivative `∑ i, R i m • g i ∘ mk`, for the rotation `R`. -/
theorem isWeakFrameDeriv_torusFrame_comp_mk
    {hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ}
    {f : HalfTurn → V} {g : Fin 3 → HalfTurn → V}
    (hf : MemLp f 2 (frameVolume frame)) (hg : ∀ i, MemLp (g i) 2 (frameVolume frame))
    (h : ∀ i, IsWeakFrameDeriv hframe i f (g i)) (m : Fin 3) :
    IsWeakFrameDeriv (FlatTorus.isLocalFrameOn_torusFrame (d := 3)) m (f ∘ mk)
      (fun q => ∑ i, torusTwist q i m • g i (mk q)) := by
  intro w hw _
  have hfL : LocallyIntegrable (f ∘ mk) (FlatTorus.haar 3) :=
    ((memLp_comp_mk_iff 2).2 hf).locallyIntegrable one_le_two
  have hgL : ∀ i, LocallyIntegrable (g i ∘ mk) (FlatTorus.haar 3) :=
    fun i => ((memLp_comp_mk_iff 2).2 (hg i)).locallyIntegrable one_le_two
  have hwi : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q => torusTwist q i m * w q :=
    fun i => (contMDiff_torusTwist i m).mul hw
  have i1 : ∀ i, Integrable (fun q => (torusTwist q i m * w q) • g i (mk q))
      (FlatTorus.haar 3) :=
    fun i => (hgL i).integrable_smul_left_of_hasCompactSupport (hwi i).continuous
      (HasCompactSupport.of_compactSpace _)
  have i2 : ∀ i, Integrable (fun q =>
      torusTwistDeriv i (fun q' => torusTwist q' i m * w q') q • f (mk q)) (FlatTorus.haar 3) :=
    fun i => hfL.integrable_smul_left_of_hasCompactSupport
      (continuous_torusTwistDeriv i (hwi i)) (HasCompactSupport.of_compactSpace _)
  have e1 : (fun q => w q • ∑ i, torusTwist q i m • g i (mk q)) =
      fun q => ∑ i, (torusTwist q i m * w q) • g i (mk q) := by
    funext q
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  have e2 : (fun q => frameDeriv FlatTorus.torusFrame m w q • (f ∘ mk) q) =
      fun q => ∑ i, torusTwistDeriv i (fun q' => torusTwist q' i m * w q') q • f (mk q) := by
    funext q
    rw [← Finset.sum_smul, sum_torusTwistDeriv_torusTwist_mul hw]
    rfl
  simp only [FlatTorus.frameVolume_torusFrame_eq_haar, FlatTorus.frameDivergence_torusFrame,
    zero_mul, add_zero]
  rw [e1, e2]
  refine ⟨integrable_finsetSum _ fun i _ => i1 i, integrable_finsetSum _ fun i _ => i2 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    integral_smul_comp_mk_eq_neg_torusTwistDeriv hfL (hgL i) (h i) (hwi i)

omit [CompleteSpace V] in
/-- The half turn changes the sign of the character with frequency `(k, 0, 0)`, `k` odd. -/
theorem torusPhase_single_halfTurn {k : ℤ} (hk : Odd k) (q : FlatTorus 3) :
    FlatTorus.torusPhase (Pi.single 0 k) (FlatTorus.halfTurn q) =
      -FlatTorus.torusPhase (Pi.single 0 k) q := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  obtain ⟨j, rfl⟩ := hk
  have e : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ l, (((Pi.single 0 (2 * j + 1) : Fin 3 → ℤ) l : ℤ) : ℂ) * (x l : ℂ) =
        ((2 * j + 1 : ℤ) : ℂ) * (x 0 : ℂ) := by
    intro x
    simp [Fin.sum_univ_three]
  have e' : 2 * (Real.pi : ℂ) * Complex.I * (((2 * j + 1 : ℤ) : ℂ) * ((z 0 + 1 / 2 : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * (((2 * j + 1 : ℤ) : ℂ) * (z 0 : ℂ)) +
        (Real.pi * Complex.I + j * (2 * Real.pi * Complex.I)) := by
    push_cast
    ring
  rw [← proj_screw, FlatTorus.torusPhase_proj, FlatTorus.torusPhase_proj, e, e, screw_apply,
    if_pos rfl, e', Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I]
  ring

omit [CompleteSpace V] in
/-- A function on the torus that is invariant under the half turn has no Fourier coefficients
with frequency `(k, 0, 0)`, `k` odd. -/
theorem cosCoeff_single_eq_zero_of_comp_halfTurn {F : FlatTorus 3 → V}
    (hF : ∀ q, F (FlatTorus.halfTurn q) = F q) {k : ℤ} (hk : Odd k) :
    FlatTorus.cosCoeff (Pi.single 0 k) F = 0 ∧ FlatTorus.sinCoeff (Pi.single 0 k) F = 0 := by
  have key : ∀ c : V, -c = c → c = 0 := by
    intro c hc
    have h2 : (2 : ℝ) • c = 0 := by
      rw [two_smul]
      exact (congrArg (fun x => x + c) hc.symm).trans (neg_add_cancel c)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  constructor
  · have h := integral_comp_halfTurn
      (fun q => (FlatTorus.torusPhase (Pi.single 0 k) q).re • F q)
    simp only [torusPhase_single_halfTurn hk, hF, Complex.neg_re, neg_smul, integral_neg] at h
    exact key _ h
  · have h := integral_comp_halfTurn
      (fun q => (FlatTorus.torusPhase (Pi.single 0 k) q).im • F q)
    simp only [torusPhase_single_halfTurn hk, hF, Complex.neg_im, neg_smul, integral_neg] at h
    exact key _ h

end HalfTurn

end Manifold
