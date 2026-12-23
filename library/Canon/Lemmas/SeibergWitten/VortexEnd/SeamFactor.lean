/-
Holomorphic sections in flat tubes as normal coordinates of their zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalFactor
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOfSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeSection

/-!
# Normal coordinates in flat tubes

In the flat coordinates of a linear tube we consider a section that is given by a holomorphic
function. Near its zeros it has a multiple that agrees with a given normal section up to terms of
third order. The factor is a formula in the derivatives of the section.

## Main definition

* `SeibergWitten.VortexEnd.flatFactor`: the factor.

## Main result

* `SeibergWitten.VortexEnd.isBigO_flatFactor`
-/

open Asymptotics Complex Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Topology
open Set hiding unit
open scoped ComplexConjugate ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The factor does not see phases of the second variable. -/
theorem normalFactor_phase {z : ℂ} (hz : ‖z‖ = 1) (g a b p q r : ℂ) :
    normalFactor g a (z * b) p (z * q) (z ^ 2 * r) = normalFactor g a b p q r := by
  have h1 : z * conj z = 1 := by simp [mul_conj', hz]
  have h2 : p * conj a ^ 2 + 2 * (z * q * (conj a * conj (z * b))) + z ^ 2 * r * conj (z * b) ^ 2 =
      p * conj a ^ 2 + 2 * (q * (conj a * conj b)) + r * conj b ^ 2 := by
    rw [map_mul]
    linear_combination (2 * q * conj a * conj b + r * conj b ^ 2 * (z * conj z + 1)) * h1
  rw [normalFactor, normalFactor, h2, norm_mul, hz, one_mul]

/-- The frame of the product in the flat coordinates of a tube. -/
def flatUnit (ν t : ℝ) : Fin 4 → ℂ × ℂ :=
  ![(1, 0), (I, 0), (0, exp (-(ν * t * I))), (0, exp (-(ν * t * I)) * I)]

/-- The flat coordinates are smooth. -/
theorem contDiff_flatPoint (ν ρ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => flatPoint ν ρ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.2.1 : ℂ) :=
    ofRealCLM.contDiff.comp contDiff_snd.fst
  exact (equivRealProdCLM.symm.contDiff.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
    ((contDiff_const.mul ((contDiff_const.mul h1).mul contDiff_const).neg.cexp).mul
      contDiff_snd.snd)

/-- The point of the tube with given flat coordinates, and the time. -/
def tubePoint (ν : ℝ) (c : ℂ × ℂ) : ℝ × ℝ × ℂ := (c.1.re, c.1.im, exp (ν * c.1.im * I) * c.2)

theorem contDiff_tubePoint (ν : ℝ) : ContDiff ℝ ∞ (tubePoint ν) := by
  have h3 : ContDiff ℝ ∞ fun c : ℂ × ℂ => (c.1.im : ℂ) :=
    (ofRealCLM.comp imCLM).contDiff.comp contDiff_fst
  exact (reCLM.contDiff.comp contDiff_fst).prodMk ((imCLM.contDiff.comp contDiff_fst).prodMk
    (((contDiff_const.mul h3).mul contDiff_const).cexp.mul contDiff_snd))

theorem flatPoint_tubePoint (ν : ℝ) (c : ℂ × ℂ) :
    flatPoint ν 1 (tubePoint ν c).1 (tubePoint ν c).2 = c := by
  refine Prod.ext (Complex.ext (by simp [flatPoint, tubePoint]) (by simp [flatPoint, tubePoint])) ?_
  simp [flatPoint, tubePoint, ← mul_assoc, ← exp_add]

theorem tubePoint_flatPoint (ν : ℝ) (q : ℝ × ℝ × ℂ) : tubePoint ν (flatPoint ν 1 q.1 q.2) = q := by
  refine Prod.ext (by simp [flatPoint, tubePoint]) (Prod.ext (by simp [flatPoint, tubePoint]) ?_)
  simp [flatPoint, tubePoint, ← mul_assoc, ← exp_add]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν s : ℝ}
  {p : ℝ × ℂ}

/-- Derivatives in the flat coordinates of a tube. -/
theorem pathDeriv_flat (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : ℂ →L[ℝ] W) {f : ℝ → Y → W} {h : ℂ × ℂ → ℂ} {l : ℝ}
    (hh : DifferentiableAt ℝ h (flatPoint ν 1 s p))
    (hf : ∀ᶠ q in 𝓝 (s, p), f q.1 (T q.2) = L (exp (l * q.2.1 * I) * h (flatPoint ν 1 q.1 q.2)))
    (k : Fin 4) : pathDeriv e f s (T p) (unit k) = L (exp (l * p.1 * I) *
      (fderiv ℝ h (flatPoint ν 1 s p) (flatUnit ν p.1 k) +
        (unit k).imI * l * I * h (flatPoint ν 1 s p))) := by
  obtain ⟨h1, h2⟩ := fderiv_phase_mul l hh
  have h3 : (fun q : ℝ × ℝ × ℂ => f q.1 (T q.2)) =ᶠ[𝓝 (s, p)]
    fun q => L (exp (l * q.2.1 * I) * h (flatPoint ν 1 q.1 q.2)) := hf
  have h4 := L.hasFDerivAt.comp (s, p) h1.hasFDerivAt
  have h5 := h4.differentiableAt.congr_of_eventuallyEq h3
  have h6 (d : ℝ × ℝ × ℂ) :=
    congrArg (fun L : ℝ × ℝ × ℂ →L[ℝ] W => L d) (h3.fderiv_eq.trans h4.fderiv)
  simp only [ContinuousLinearMap.comp_apply, h2] at h6
  have f1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
  have f2 : (⟨0, 1⟩ : ℂ) = I := rfl
  have f3 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  induction k using Fin.cases with
  | zero =>
    rw [pathDeriv_unit_zero, deriv_eq_fderiv h5, h6]
    simp [flatUnit, unit, f1]
  | succ k =>
    rw [pathDeriv_unit_succ, frameDeriv_eq_fderiv he hp h5, h6]
    fin_cases k <;>
      simp [flatUnit, unit, LinearTube.field, flow, hν, f2, f3, mul_comm I (ν : ℂ), add_comm]

/-- The factor that makes a section with the value `g` in a flat tube a normal coordinate of its
zeros. -/
def flatFactor (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (g : ℝ → Y → ℂ) (s : ℝ) (y : Y) : ℂ :=
  normalFactor (g s y) (pathDerivs e g [0] s y) (pathDerivs e g [2] s y) (pathDerivs e g [0, 0] s y)
    (pathDerivs e g [0, 2] s y) (pathDerivs e g [2, 2] s y)

section Factor

variable {g : ℝ → Y → ℂ} {x : ℝ × Y} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => g p.1 p.2)
  (h : pathDerivs e g [0] x.1 x.2 ≠ 0 ∨ pathDerivs e g [2] x.1 x.2 ≠ 0)

include he hg h

/-- The factor is smooth. -/
theorem contMDiffAt_flatFactor : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
    (fun x : ℝ × Y => flatFactor e g x.1 x.2) x := by
  have h1 (l : List (Fin 4)) := contMDiff_pathDerivs he hg l
  exact (contDiffAt_normalFactor (j := (g x.1 x.2, pathDerivs e g [0] x.1 x.2,
    pathDerivs e g [2] x.1 x.2, pathDerivs e g [0, 0] x.1 x.2, pathDerivs e g [0, 2] x.1 x.2,
    pathDerivs e g [2, 2] x.1 x.2)) h).contMDiffAt.comp x (hg.prodMk_space ((h1 _).prodMk_space
      ((h1 _).prodMk_space ((h1 _).prodMk_space ((h1 _).prodMk_space (h1 _)))))).contMDiffAt

/-- At the zeros the factor is a positive number, up to terms of first order. -/
theorem isBigO_im_flatFactor : (g x.1 x.2 = 0 → 0 < (flatFactor e g x.1 x.2).re) ∧
    (fun x : ℝ × Y => (flatFactor e g x.1 x.2).im) =O[𝓝 x] fun x => ‖g x.1 x.2‖ := by
  have h1 (l : List (Fin 4)) := (contMDiff_pathDerivs he hg l).continuous
  have h2 : 0 < ‖pathDerivs e g [0] x.1 x.2‖ ^ 2 + ‖pathDerivs e g [2] x.1 x.2‖ ^ 2 := by
    rcases h with h | h <;> have := norm_pos_iff.2 h <;> positivity
  constructor
  · intro h0
    rw [flatFactor, normalFactor, h0]
    simpa using Real.sqrt_pos.2 h2
  · obtain ⟨A, hA⟩ : ∃ A : ℝ × Y → ℝ, A = fun x =>
      ‖pathDerivs e g [0] x.1 x.2‖ ^ 2 + ‖pathDerivs e g [2] x.1 x.2‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ × Y → ℂ, B = fun x =>
      pathDerivs e g [0, 0] x.1 x.2 * conj (pathDerivs e g [0] x.1 x.2) ^ 2 +
        2 * (pathDerivs e g [0, 2] x.1 x.2 * (conj (pathDerivs e g [0] x.1 x.2) *
          conj (pathDerivs e g [2] x.1 x.2))) +
        pathDerivs e g [2, 2] x.1 x.2 * conj (pathDerivs e g [2] x.1 x.2) ^ 2 := ⟨_, rfl⟩
    have hAc : Continuous A := by
      rw [hA]
      exact ((h1 _).norm.pow 2).add ((h1 _).norm.pow 2)
    have hBc : Continuous B := by
      rw [hB]
      have h3 (l : List (Fin 4)) := continuous_conj.comp (h1 l)
      exact (((h1 _).mul ((h3 _).pow 2)).add (continuous_const.mul ((h1 _).mul
        ((h3 _).mul (h3 _))))).add ((h1 _).mul ((h3 _).pow 2))
    have h4 (x : ℝ × Y) : (flatFactor e g x.1 x.2).im =
        (√(A x))⁻¹ * (2 * A x ^ 2)⁻¹ * (conj (g x.1 x.2 * B x)).im := by
      rw [flatFactor, normalFactor, hA, hB, im_ofReal_mul, add_im, one_im, zero_add, im_mul_ofReal]
      ring
    have h5 : 0 < A x := by rwa [hA]
    have h6 : ContinuousAt (fun x => (√(A x))⁻¹ * (2 * A x ^ 2)⁻¹ * ‖B x‖) x :=
      ((hAc.continuousAt.sqrt.inv₀ (Real.sqrt_pos.2 h5).ne').mul
        ((continuousAt_const.mul (hAc.continuousAt.pow 2)).inv₀
          (mul_pos two_pos (pow_pos h5 2)).ne')).mul hBc.continuousAt.norm
    have h7 := (h6.isBigO_one ℝ).mul (isBigO_refl (fun x : ℝ × Y => ‖g x.1 x.2‖) (𝓝 x))
    simp only [one_mul] at h7
    refine IsBigO.trans (.of_bound 1 (.of_forall fun x => ?_)) h7
    rw [h4, one_mul, mul_assoc _ ‖B x‖, norm_mul, norm_mul _ (‖B x‖ * _)]
    gcongr
    refine (abs_im_le_norm _).trans_eq ?_
    rw [RCLike.norm_conj, norm_mul, mul_comm, Real.norm_of_nonneg (by positivity)]

end Factor

/-- The factor in the flat coordinates. -/
theorem flatFactor_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius) {g : ℝ → Y → ℂ}
    {G : ℂ × ℂ → ℂ} (hG : ∀ᶠ c in 𝓝 (flatPoint ν 1 s p), ContDiffAt ℂ ∞ G c)
    (hg : ∀ᶠ q in 𝓝 (s, p), g q.1 (T q.2) = G (flatPoint ν 1 q.1 q.2)) :
    (pathDerivs e g [0] s (T p) = 0 ↔ fderiv ℂ G (flatPoint ν 1 s p) (1, 0) = 0) ∧
      (pathDerivs e g [2] s (T p) = 0 ↔ fderiv ℂ G (flatPoint ν 1 s p) (0, 1) = 0) ∧
      flatFactor e g s (T p) = planeFactor G (flatPoint ν 1 s p) := by
  have hL (L : ℂ × ℂ →L[ℂ] ℂ) (z : ℂ) : L (0, z) = z * L (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have key {g : ℝ → Y → ℂ} {G : ℂ × ℂ → ℂ} {l : ℝ} {q : ℝ × ℝ × ℂ} (hq : ‖q.2.2‖ < T.radius)
      (hG : DifferentiableAt ℂ G (flatPoint ν 1 q.1 q.2)) (hg : ∀ᶠ x in 𝓝 q,
        g x.1 (T x.2) = exp (l * x.2.1 * I) * G (flatPoint ν 1 x.1 x.2)) :
      pathDeriv e g q.1 (T q.2) (unit 0) =
          exp (l * q.2.1 * I) * fderiv ℂ G (flatPoint ν 1 q.1 q.2) (1, 0) ∧
        pathDeriv e g q.1 (T q.2) (unit 2) =
          exp ((l - ν : ℝ) * q.2.1 * I) * fderiv ℂ G (flatPoint ν 1 q.1 q.2) (0, 1) := by
    have h5 := pathDeriv_flat he hν hq (.id ℝ ℂ) (hG.restrictScalars ℝ) hg
    rw [(hG.hasFDerivAt.restrictScalars ℝ).fderiv] at h5
    constructor
    · simpa [flatUnit, unit] using h5 0
    · have h7 := h5 2
      simp only [flatUnit, unit, Matrix.cons_val, ContinuousLinearMap.coe_restrictScalars',
        hL _ (exp _), ContinuousLinearMap.id_apply] at h7
      refine h7.trans ?_
      rw [ofReal_zero, zero_mul, zero_mul, zero_mul, add_zero, ← mul_assoc, ← exp_add]
      push_cast
      ring_nf
  have h1 : ∀ᶠ q in 𝓝 (s, p), pathDerivs e g [0] q.1 (T q.2) =
      exp ((0 : ℝ) * q.2.1 * I) * fderiv ℂ G (flatPoint ν 1 q.1 q.2) (1, 0) ∧
      pathDerivs e g [2] q.1 (T q.2) =
        exp ((0 - ν : ℝ) * q.2.1 * I) * fderiv ℂ G (flatPoint ν 1 q.1 q.2) (0, 1) := by
    filter_upwards [eventually_eventually_nhds.2 hg,
      (contDiff_flatPoint ν 1).continuous.continuousAt.eventually hG,
      (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt continuousAt_const hp]
      with q h2 h3 h4
    exact key (g := g) h4 (h3.differentiableAt (by simp)) (by simpa using h2)
  have h2 : DifferentiableAt ℂ (fderiv ℂ G) (flatPoint ν 1 s p) :=
    (hG.self_of_nhds.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have h3 (w : ℂ × ℂ) (w' : ℂ × ℂ) : fderiv ℂ (fun c => fderiv ℂ G c w) (flatPoint ν 1 s p) w' =
      fderiv ℂ (fderiv ℂ G) (flatPoint ν 1 s p) w' w := by
    rw [fderiv_clm_apply h2 (differentiableAt_const w)]
    simp
  obtain ⟨h4, -⟩ := key (q := (s, p)) hp (h2.clm_apply (differentiableAt_const (1, 0)))
    (h1.mono fun q hq => hq.1)
  obtain ⟨h5, h6⟩ := key (q := (s, p)) hp (h2.clm_apply (differentiableAt_const (0, 1)))
    (h1.mono fun q hq => hq.2)
  obtain ⟨h7, h8⟩ := h1.self_of_nhds
  rw [h3] at h4 h5 h6
  refine ⟨by simp [h7], by simp [h8], ?_⟩
  have h9 : g s (T p) = G (flatPoint ν 1 s p) := hg.self_of_nhds
  have e1 (t : ℝ) : exp ((t : ℝ) * p.1 * I) = exp ((t * p.1 : ℝ) * I) := by rw [ofReal_mul]
  have e2 : exp (((0 - ν - ν) * p.1 : ℝ) * I) = exp (((0 - ν) * p.1 : ℝ) * I) ^ 2 := by
    rw [← exp_nat_mul]
    push_cast
    ring_nf
  simp only [e1, e2, zero_mul, ofReal_zero, exp_zero, one_mul] at h4 h5 h6 h7 h8
  rw [planeFactor, ← normalFactor_phase (norm_exp_ofReal_mul_I ((0 - ν) * p.1)), ← h4, ← h5, ← h6,
    ← h7, ← h8, ← h9]
  rfl

/-- Sums of squares of the components of a linear map do not depend on the frame. -/
theorem sum_flatUnit_sq (ν t : ℝ) (L : ℂ × ℂ →L[ℝ] ℝ) :
    ∑ k, L (flatUnit ν t k) ^ 2 = ∑ k, L (planeUnit k) ^ 2 := by
  have h1 (z : ℂ) : L (0, z) = z.re * L (0, 1) + z.im * L (0, I) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext (by simp) ?_
    simp [re_add_im]
  have h2 : (exp (-(ν * t * I))).re ^ 2 + (exp (-(ν * t * I))).im ^ 2 = 1 := by
    have h3 : ‖exp (-(ν * t * I))‖ = 1 := by
      rw [← neg_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
    have h4 := Complex.sq_norm (exp (-(ν * t * I)))
    rw [h3, normSq_apply] at h4
    linarith
  simp only [Fin.sum_univ_four, flatUnit, planeUnit, Matrix.cons_val, h1 (exp _), h1 (exp _ * I)]
  simp
  linear_combination (L (0, 1) ^ 2 + L (0, I) ^ 2) * h2

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The size of normal vectors. -/
theorem norm_normalVector_sq (σ : ℝ → Y → ℍ[ℝ]) (s : ℝ) (y : Y) (w : ℍ[ℝ]) :
    ‖normalVector e σ s y w‖ ^ 2 = ∑ k, ⟪pathDeriv e σ s y (unit k), w⟫ ^ 2 := by
  have h1 (a : Fin 4 → ℝ) : ‖∑ k, a k • unit k‖ ^ 2 = ∑ k, a k ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [Fin.sum_univ_four, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul]
    simp [unit]
  exact h1 _

/-- **Normal coordinates in flat tubes.** A section that is given by a holomorphic function has a
multiple that agrees with a normal section up to terms of third order. -/
theorem isBigO_flatFactor {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {b₀ : Y → Fin 3 → ℝ}
    (hT : ∀ t, T.IsAdapted he u (v t) b₀)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius) {g : ℝ → Y → ℂ}
    {G : ℂ × ℂ → ℂ} (hG : ∀ᶠ c in 𝓝 (flatPoint ν 1 s p), ContDiffAt ℂ ∞ G c)
    (hg : ∀ᶠ q in 𝓝 (s, p), g q.1 (T q.2) = G (flatPoint ν 1 q.1 q.2)) (h0 : g s (T p) = 0)
    {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ s y, imQ (v s y) * σ s y = σ s y * imQ (direction he u y)) {C d : ℝ} (hd : 0 < d)
    (h1 : ∀ᶠ x in 𝓝 (s, T p), ∃ f ∈ Icc d C,
      ‖σ x.1 x.2 - f • orbitSpinor (g x.1 x.2)‖ ≤ C * ‖g x.1 x.2‖ ^ 2)
    (h2 : ∀ᶠ x in 𝓝 (s, T p), ∀ w, imQ (v x.1 x.2) * w = w * imQ (direction he u x.2) →
      |‖normalVector e σ x.1 x.2 w‖ ^ 2 - ‖w‖ ^ 2| ≤ C * ‖σ x.1 x.2‖ ^ 2 * ‖w‖ ^ 2) :
    (pathDerivs e g [0] s (T p) ≠ 0 ∨ pathDerivs e g [2] s (T p) ≠ 0) ∧
      (fun x : ℝ × Y => orbitSpinor (flatFactor e g x.1 x.2 * g x.1 x.2) - σ x.1 x.2)
        =O[𝓝 (s, T p)] (fun x => ‖g x.1 x.2‖ ^ 2) ∧
      ∀ k, (fun x : ℝ × Y => pathDeriv e (fun s y => orbitSpinor (flatFactor e g s y * g s y) -
        σ s y) x.1 x.2 (unit k)) =O[𝓝 (s, T p)] fun x => ‖g x.1 x.2‖ ^ 2 := by
  obtain ⟨J, hJ⟩ : ∃ J, J = tubePoint ν := ⟨_, rfl⟩
  have hJs : ContDiff ℝ ∞ J := hJ ▸ contDiff_tubePoint ν
  have hJ1 (c : ℂ × ℂ) : flatPoint ν 1 (J c).1 (J c).2 = c := hJ ▸ flatPoint_tubePoint ν c
  have hJ2 (q : ℝ × ℝ × ℂ) : J (flatPoint ν 1 q.1 q.2) = q := hJ ▸ tubePoint_flatPoint ν q
  have hJc : Tendsto J (𝓝 (flatPoint ν 1 s p)) (𝓝 (s, p)) := by
    simpa only [ContinuousAt, hJ2 (s, p)] using
      hJs.continuous.continuousAt (x := flatPoint ν 1 s p)
  have hTc {q : ℝ × ℝ × ℂ} (hq : ‖q.2.2‖ < T.radius) {R : ℝ × Y → Prop}
      (h : ∀ᶠ x in 𝓝 (q.1, T q.2), R x) : ∀ᶠ x in 𝓝 q, R (x.1, T x.2) :=
    (contMDiffAt_tube T hq).continuousAt.eventually h
  have hr : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖q.2.2‖ < T.radius :=
    (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt continuousAt_const hp
  have hσ1 (q : ℝ × ℝ × ℂ) (hq : ‖q.2.2‖ < T.radius) :
      orbitSpinor (firstValue (σ q.1 (T q.2))) = σ q.1 (T q.2) :=
    orbitSpinor_firstValue (by rw [← (hT q.1).field_eq _ hq, ← (hT q.1).direction_eq _ hq, hσv])
  have hfirst (z : ℂ) : firstValue (orbitSpinor z) = z := by
    rw [firstValue_apply]
    exact Complex.ext rfl (neg_neg _)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ × ℂ → ℂ, Ψ = fun c => firstValue (σ (J c).1 (T (J c).2)) := ⟨_, rfl⟩
  have hΨs (c : ℂ × ℂ) (hc : ‖(J c).2.2‖ < T.radius) : ContDiffAt ℝ ∞ Ψ c := by
    have h3 := ((hσ.contMDiffAt.comp (J c) (contMDiffAt_tube T hc)).contDiffAt).comp c
      hJs.contDiffAt
    rw [hΨ]
    exact firstValue.contDiff.contDiffAt.comp c h3
  have hA : ∀ᶠ c in 𝓝 (flatPoint ν 1 s p), ∃ f ∈ Icc d C, ‖Ψ c - f • G c‖ ≤ C * ‖G c‖ ^ 2 := by
    filter_upwards [hJc.eventually (hTc hp h1), hJc.eventually hg] with c ⟨f, hf, h3⟩ h4
    rw [hJ1] at h4
    refine ⟨f, hf, le_trans ?_ (h3.trans_eq (by rw [h4]))⟩
    have h5 := (norm_values_le (φ := σ (J c).1 (T (J c).2) - f • orbitSpinor (G c))).1
    rw [map_sub, map_smul, hfirst] at h5
    rw [hΨ, h4]
    exact h5
  have hD (q : ℝ × ℝ × ℂ) (hq : ‖q.2.2‖ < T.radius) (k : Fin 4) :
      firstValue (pathDeriv e σ q.1 (T q.2) (unit k)) =
        fderiv ℝ Ψ (flatPoint ν 1 q.1 q.2) (flatUnit ν q.2.1 k) := by
    have h3 := pathDeriv_comp (e := e) (t := q.1) (y := T q.2) (g := firstValue)
      ((hσ _).mdifferentiableAt (by simp)) firstValue.differentiableAt (unit k)
    rw [firstValue.fderiv] at h3
    rw [← h3]
    have h4 := pathDeriv_flat (l := 0) (s := q.1) (p := q.2) he hν hq (.id ℝ ℂ)
      ((hΨs _ (by rwa [hJ2])).differentiableAt (by simp)) (f := fun s y => firstValue (σ s y))
      (.of_forall fun x => by simp [hΨ, hJ2]) k
    simpa using h4
  have hB : ∀ᶠ c in 𝓝 (flatPoint ν 1 s p), ∀ ζ : ℂ,
      |∑ k, (conj ζ * fderiv ℝ Ψ c (planeUnit k)).re ^ 2 - ‖ζ‖ ^ 2| ≤ C * ‖Ψ c‖ ^ 2 * ‖ζ‖ ^ 2 := by
    filter_upwards [hJc.eventually (hTc hp h2), hJc.eventually hr] with c h3 h4 ζ
    have h5 := h3 (orbitSpinor ζ) (by
      rw [(hT _).field_eq _ h4, (hT 0).direction_eq _ h4, imQ_mul_orbitSpinor])
    have h6 (φ : ℍ[ℝ]) : ⟪φ, orbitSpinor ζ⟫ = (conj ζ * firstValue φ).re := by
      rw [firstValue_apply, Quaternion.inner_def]
      simp [orbitSpinor_components]
      ring
    have h7 := sum_flatUnit_sq ν (J c).2.1
      (reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj ζ) ∘L fderiv ℝ Ψ c)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', reCLM_apply] at h7
    rw [norm_normalVector_sq] at h5
    simp only [h6, hD _ h4, hJ1, h7, norm_orbitSpinor] at h5
    rwa [← hσ1 _ h4, norm_orbitSpinor,
      show firstValue (σ (J c).1 (T (J c).2)) = Ψ c by rw [hΨ]] at h5
  obtain ⟨h3, h4, h5⟩ := isBigO_planeFactor_mul_sub hd hG (hΨs _ (by rwa [hJ2 (s, p)]))
    (hg.self_of_nhds.symm.trans h0) hA hB
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℍ[ℝ], ∀ z, L z = orbitSpinor z := by
    refine ⟨reCLM.smulRight (orbitSpinor 1) + imCLM.smulRight (orbitSpinor I), fun z => ?_⟩
    ext <;> simp [orbitSpinor_components]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℂ × ℂ → ℂ, Δ = fun c => planeFactor G c * G c - Ψ c := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ → Y → ℍ[ℝ],
    S = fun s y => orbitSpinor (flatFactor e g s y * g s y) - σ s y := ⟨_, rfl⟩
  rw [← hΔ] at h4 h5
  have hc : Tendsto (fun q : ℝ × ℝ × ℂ => flatPoint ν 1 q.1 q.2) (𝓝 (s, p))
    (𝓝 (flatPoint ν 1 s p)) := (contDiff_flatPoint ν 1).continuous.tendsto (s, p)
  have h6 : ∀ᶠ q in 𝓝 (s, p), S q.1 (T q.2) = L (Δ (flatPoint ν 1 q.1 q.2)) := by
    filter_upwards [hr, hc.eventually (eventually_eventually_nhds.2 hG),
      eventually_eventually_nhds.2 hg] with q h6 h7 h8
    rw [hS, hΔ]
    simp only [(flatFactor_eq (s := q.1) (p := q.2) he hν h6 h7 h8).2.2, h8.self_of_nhds]
    rw [map_sub, hL, hL, hΨ]
    simp only [hJ2]
    rw [hσ1 q h6]
  have h7 : ContDiffAt ℝ ∞ Δ (flatPoint ν 1 s p) := by
    rw [hΔ]
    exact ((contDiffAt_planeFactor hG.self_of_nhds h3).mul
      (hG.self_of_nhds.restrict_scalars ℝ)).sub (hΨs _ (by rwa [hJ2 (s, p)]))
  obtain ⟨h8, h9, -⟩ := flatFactor_eq he hν hp hG hg
  have h10 (k : Fin 4) : ∀ᶠ q in 𝓝 (s, p), pathDeriv e S q.1 (T q.2) (unit k) =
      L (fderiv ℝ Δ (flatPoint ν 1 q.1 q.2) (flatUnit ν q.2.1 k)) := by
    filter_upwards [hr, eventually_eventually_nhds.2 h6, hc.eventually
      ((contDiffAt_infty.1 h7 1).eventually (by simp))] with q hq h10 h11
    simpa using pathDeriv_flat (l := 0) (s := q.1) (p := q.2) he hν hq L
      (h11.differentiableAt one_ne_zero) (by simpa using h10) k
  rw [← hS]
  refine ⟨by rwa [Ne, Ne, h8, h9], ?_, fun k => ?_⟩
  · obtain ⟨C', hC'⟩ := h4.bound
    refine .of_bound C' ?_
    filter_upwards [eventually_exists_tube (he := he) T hp (h6.and ((hc.eventually hC').and hg))]
      with x ⟨q, ⟨h11, h12, h13⟩, _, hx⟩
    rw [← norm_orbitSpinor, ← hL, ← h11, ← h13, hS] at h12
    rwa [← hx]
  · obtain ⟨C', hC'⟩ := h5.bound
    refine .of_bound C' ?_
    filter_upwards [eventually_exists_tube (he := he) T hp ((h10 k).and ((hc.eventually hC').and
      hg))] with x ⟨q, ⟨h11, h12, h13⟩, _, hx⟩
    rw [← hx, h13, h11, hL, norm_orbitSpinor]
    refine le_trans ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right
      (norm_nonneg _) ?_)) h12
    have h14 : ‖exp (-(ν * q.1 * I))‖ = 1 := by
      rw [← neg_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
    fin_cases k <;> simp [flatUnit, Prod.norm_def, h14]

end SeibergWitten.VortexEnd
