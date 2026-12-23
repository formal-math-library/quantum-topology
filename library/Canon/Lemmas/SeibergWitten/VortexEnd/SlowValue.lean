/-
Slow variations of vortices, and slow values of the linearised equations, in a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LineDerivative
import Canon.Lemmas.SeibergWitten.VortexEnd.Slope
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePath
import Canon.Lemmas.SeibergWitten.VortexSurface.Parity
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Slow values in a tube

A variation of a vortex in a tube is slow along a complex line if two functions of the flat
coordinates determine it. The slow part of the linearised Seiberg-Witten equations contains the
derivatives of these functions along the line, up to terms of lower order.

## Main results

* `SeibergWitten.VortexEnd.eq_of_slowPart`: slow variations.
* `SeibergWitten.VortexEnd.norm_alongDeriv_le_slowValue`: derivatives along complex lines.
* `SeibergWitten.VortexEnd.norm_fibreDeriv_le_pathDeriv`: derivatives along the fibres.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine SeibergWitten.VortexSurface SeibergWitten.LargeField Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Slow variations of a vortex along a complex line. -/
theorem eq_of_slowPart {w : ℂ} {x y : EuclideanSpace ℂ (Fin 2)}
    (h : slowPart ![1, 0, 0] (slopePlane w) ![-1, 0, 0] (pairValue x y) = pairValue x y) :
    y 0 = -(conj w * x 0) ∧ y 1 = 0 := by
  have h1 : alphaPart (slopePlane w) ![1, 0, 0] (pairValue x y).fst = (pairValue x y).fst :=
    congrArg (fun V : SpinorPair => V.fst) h
  have h2 : alphaPart ![1, 0, 0] ![-1, 0, 0] (pairValue x y).snd = (pairValue x y).snd :=
    congrArg (fun V : SpinorPair => V.snd) h
  have h3 := congrArg QuaternionAlgebra.re h1
  have h4 := congrArg QuaternionAlgebra.imI h1
  have h5 := congrArg QuaternionAlgebra.re h2
  have h6 := congrArg QuaternionAlgebra.imI h2
  have h7 : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  simp [alphaPart, pairValue_components, slopePlane, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    at h3 h4 h5 h6
  field_simp at h3 h4
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith

/-- The parts of a value that belong to the derivatives along a complex line. -/
theorem norm_le_slowValue {w : ℂ} (hw : ‖w‖ ≤ 1) (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖x 0‖ ≤ ‖slowValue ![1, 0, 0] (slopePlane w) ![-1, 0, 0] (pairValue x y)‖ ∧
      ‖x 1 + conj w * y 1‖ ≤
        2 * ‖slowValue ![1, 0, 0] (slopePlane w) ![-1, 0, 0] (pairValue x y)‖ := by
  set U := slowValue ![1, 0, 0] (slopePlane w) ![-1, 0, 0] (pairValue x y) with hU
  have h1 : U.fst = betaPart ![1, 0, 0] ![1, 0, 0] (pairValue x y).fst := rfl
  have h2 : U.snd = betaPart (slopePlane w) ![-1, 0, 0] (pairValue x y).snd := rfl
  have h3 (q : ℍ[ℝ]) : ‖(⟨q.imJ, -q.imK⟩ : ℂ)‖ ≤ ‖q‖ ∧ ‖(⟨q.re, q.imI⟩ : ℂ)‖ ≤ ‖q‖ := by
    have h4 : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg q)
    · rw [← normSq_eq_norm_sq, normSq_apply, h4]
      nlinarith
    · rw [← normSq_eq_norm_sq, normSq_apply, h4]
      nlinarith
  have h4 : ‖U.fst‖ ≤ ‖U‖ ∧ ‖U.snd‖ ≤ ‖U‖ :=
    ⟨WithLp.norm_fst_le _ U, WithLp.norm_snd_le _ U⟩
  constructor
  · refine le_trans (le_of_eq ?_) ((h3 U.fst).1.trans h4.1)
    rw [← RCLike.norm_conj, ← norm_neg]
    congr 1
    apply Complex.ext
    · simp [h1, betaPart, pairValue_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    · simp [h1, betaPart, pairValue_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
  · have h5 : x 1 + conj w * y 1 =
        ⟨U.snd.imJ, -U.snd.imK⟩ + conj w * ⟨U.snd.re, U.snd.imI⟩ := by
      have h6 : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
      have h7 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [← normSq_eq_norm_sq, normSq_apply]
      apply Complex.ext
      · simp [h2, betaPart, pairValue_components, slopePlane, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        field_simp
        rw [h7]
        ring
      · simp [h2, betaPart, pairValue_components, slopePlane, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        field_simp
        rw [h7]
        ring
    rw [h5, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ((h3 U.snd).1.trans h4.2) ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ((h3 U.snd).2.trans h4.2)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}
  {ν s : ℝ} {p : ℝ × ℂ} {V : ℝ → Y → SpinorPair} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The linearised equations and their adjoint differ by the derivative in the time. -/
theorem pathHessian_one_eq (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y =
      pathHessian he u (-1) (fun _ _ => 0) (fun _ _ => 0) V t y +
        (2 : ℝ) • pathDeriv e V t y (unit 0) := by
  have h1 (W : SpinorPair) : pathSymbol 1 (unit 0) W =
      pathSymbol (-1) (unit 0) W + (2 : ℝ) • W := by
    refine pair_ext ?_ ?_
    · simp [pathSymbol, unit]
      module
    · simp [pathSymbol, unit]
      module
  have h2 (k : Fin 3) (W : SpinorPair) :
      pathSymbol 1 (unit k.succ) W = pathSymbol (-1) (unit k.succ) W := by
    have h3 : (unit k.succ).re = 0 := by fin_cases k <;> rfl
    simp [pathSymbol, h3]
  have h3 (W : SpinorPair) : fieldTerm 1 (direction he u y) 0 0 W =
      fieldTerm (-1) (direction he u y) 0 0 W := by simp [fieldTerm]
  simp only [pathHessian, Fin.sum_univ_succ (n := 3), h1, h2, h3]
  abel

/-- The antilinear part of a real linear function. -/
theorem apply_mul_add_I_mul (f : ℂ →L[ℝ] ℂ) (c w : ℂ) :
    f (c * w) + I * f (I * (c * w)) = conj c * (f w + I * f (I * w)) := by
  have h (z : ℂ) : f z = z.re * f 1 + z.im * f I := by
    conv_lhs => rw [← re_add_im z, ← mul_one (z.re : ℂ), ← real_smul, ← real_smul, map_add,
      map_smul, map_smul, real_smul, real_smul]
  rw [h (c * w), h (I * (c * w)), h w, h (I * w)]
  apply Complex.ext <;> simp <;> ring

/-- The linearised equations at zero, for fields in flat coordinates. -/
theorem exists_pathHessian_eq (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) (hp : ‖p.2‖ < T.radius)
    (hV : ∀ᶠ q in 𝓝 (s, p), V q.1 (T q.2) = tubeField ν 0 1 x y q.1 q.2)
    (hx : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2) (flatPoint ν 1 s p))
    (hy : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2) (flatPoint ν 1 s p))
    (hy1 : (fun c : ℂ × ℂ => y c.1 c.2 1) =ᶠ[𝓝 (flatPoint ν 1 s p)] 0) :
    ∃ X Y : EuclideanSpace ℂ (Fin 2),
      pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V s (T p) = pairValue X Y ∧
      let c := flatPoint ν 1 s p
      let E := exp (ν * p.1 * I)
      X 0 = E * (fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (1, 0) +
              I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (I, 0) -
            (fderiv ℝ (fun c : ℂ × ℂ => y c.1 c.2 0) c (0, 1) +
              I * fderiv ℝ (fun c : ℂ × ℂ => y c.1 c.2 0) c (0, I))) ∧
        X 1 = fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (1, 0) +
            I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (I, 0) - ν / 2 * x c.1 c.2 1 ∧
        Y 1 = E * (fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (0, 1) +
          I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (0, I)) := by
  obtain ⟨h1, h2⟩ := fderiv_tubeField (k := 0) hx hy
  have hV' : (fun q : ℝ × ℝ × ℂ => V q.1 (T q.2)) =ᶠ[𝓝 (s, p)]
    fun q => tubeField ν 0 1 x y q.1 q.2 := hV
  have h3 := hV'.fderiv_eq (𝕜 := ℝ)
  have h4 := h1.congr_of_eventuallyEq hV'
  have h5 : VortexSurface.pathDeriv e V s (T p) (unit 0) = deriv (fun s => V s (T p)) s := by
    simp [VortexSurface.pathDeriv, unit]
  have hx' (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) (flatPoint ν 1 s p) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp _ hx
  have hy' (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2 i) (flatPoint ν 1 s p) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp _ hy
  have h6 (d : ℂ × ℂ) : fderiv ℝ (fun c : ℂ × ℂ => y c.1 c.2 1) (flatPoint ν 1 s p) d = 0 := by
    rw [hy1.fderiv_eq]
    simp
  have h7 : y (flatPoint ν 1 s p).1 (flatPoint ν 1 s p).2 1 = 0 := hy1.self_of_nhds
  have e1 : exp (ν * p.1 * I) * exp (-(ν * p.1 * I)) = 1 := by rw [← exp_add]; simp
  have e4 : conj (exp (-(ν * p.1 * I))) = exp (ν * p.1 * I) := by
    rw [← exp_conj]
    simp
  have h8 := pathHessian_one_eq (he := he) (u := u) V s (T p)
  rw [h5, deriv_eq_fderiv h4, pathHessian_pairValue hT hn hp h4 (β := 0)
      (by ext <;> simp [orbitSpinor_components]) hV.self_of_nhds (by rw [h3, h2])
      (fun k => by rw [h3, h2]), h3, h2, ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _),
      ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, pairEquiv_apply] at h8
  have f1 : (⟨1, 0⟩ : ℂ) = 1 := rfl
  have f2 : (⟨0, 1⟩ : ℂ) = I := rfl
  have f3 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  refine ⟨_, _, h8, ?_, ?_, ?_⟩
  all_goals
    clear h8
    simp only [h6]
    simp only [fderiv_prod_apply (hx' _), fderiv_prod_apply (hy' _), LinearTube.field, hν, hμ, flow]
    simp [f1, f2, f3, h7, e4]
    have e7 := I_mul_I
    clear h1 h2 h3 h4 h5 h6 hx' hy' hV' hV hx hy hν hμ hT hn hp hy1 e1 e4 f1 f2 f3
    grind

/-- The components of a pair. -/
theorem norm_le_norm_pairValue (x y : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    ‖x i‖ ≤ ‖pairValue x y‖ := by
  refine (PiLp.norm_apply_le x i).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [norm_pairValue_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The derivatives along complex lines, in a tube. -/
theorem norm_alongDeriv_le_slowValue (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) (hp : ‖p.2‖ < T.radius)
    (hV : ∀ᶠ q in 𝓝 (s, p), V q.1 (T q.2) = tubeField ν 0 1 x y q.1 q.2)
    (hx : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2) (flatPoint ν 1 s p))
    (hy : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2) (flatPoint ν 1 s p)) {σ : ℂ × ℂ → ℂ}
    {K : ℝ} (hσ : DifferentiableAt ℝ σ (flatPoint ν 1 s p)) (hσ1 : ‖σ (flatPoint ν 1 s p)‖ ≤ 1)
    (hK : ‖fderiv ℝ σ (flatPoint ν 1 s p)‖ ≤ K)
    (hxy : ∀ᶠ c : ℂ × ℂ in 𝓝 (flatPoint ν 1 s p),
      y c.1 c.2 0 = -(conj (σ c) * x c.1 c.2 0) ∧ y c.1 c.2 1 = 0) (i : Fin 2) :
    ‖alongDeriv σ (fun c => x c.1 c.2 i) 1 (flatPoint ν 1 s p) +
        I * alongDeriv σ (fun c => x c.1 c.2 i) I (flatPoint ν 1 s p)‖ ≤
      2 * ‖slowValue ![1, 0, 0] (slopePlane (exp (ν * p.1 * I) * σ (flatPoint ν 1 s p))) ![-1, 0, 0]
        (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V s (T p))‖ +
        (2 * K + |ν|) * ‖V s (T p)‖ := by
  obtain ⟨X, Z, h1, h2, h3, h4⟩ := exists_pathHessian_eq hT hn hν hμ hp hV hx hy
    (hxy.mono fun c hc => hc.2)
  have hE : ‖exp (ν * p.1 * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have hV' : ∀ i, ‖x (flatPoint ν 1 s p).1 (flatPoint ν 1 s p).2 i‖ ≤ ‖V s (T p)‖ := fun i => by
    refine (PiLp.norm_apply_le _ i).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [show V s (T p) = _ from hV.self_of_nhds, norm_tubeField_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hx' (i : Fin 2) : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) (flatPoint ν 1 s p) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp _ hx
  have h5 := norm_le_slowValue (w := exp (ν * p.1 * I) * σ (flatPoint ν 1 s p))
    (by rwa [norm_mul, hE, one_mul]) X Z
  rw [← h1] at h5
  set U := ‖slowValue ![1, 0, 0] (slopePlane (exp (ν * p.1 * I) * σ (flatPoint ν 1 s p)))
    ![-1, 0, 0] (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V s (T p))‖ with hU
  set c := flatPoint ν 1 s p with hc
  have h6 (i : Fin 2) : alongDeriv σ (fun c => x c.1 c.2 i) 1 c +
      I * alongDeriv σ (fun c => x c.1 c.2 i) I c =
      fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) c (1, 0) +
        I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) c (I, 0) +
        conj (σ c) * (fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) c (0, 1) +
          I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) c (0, I)) := by
    have h7 (v : ℂ) : fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) c (v, v * σ c) =
        fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) c (v, 0) +
          fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) c (0, v * σ c) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h8 := apply_mul_add_I_mul (fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 i) c ∘L
      ContinuousLinearMap.inr ℝ ℂ ℂ) (σ c) 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, mul_one] at h8
    rw [← h8]
    simp only [alongDeriv, h7]
    rw [one_mul]
    ring
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hν0 := abs_nonneg ν
  have hV0 := norm_nonneg (V s (T p))
  have hU0 : 0 ≤ U := norm_nonneg _
  have hE2 : conj (exp (ν * p.1 * I)) * exp (ν * p.1 * I) = 1 := by
    rw [conj_mul', hE]
    simp
  rw [h6]
  fin_cases i
  · have h7 (w : ℂ) : fderiv ℝ (fun c : ℂ × ℂ => y c.1 c.2 0) c (0, w) =
        -(conj (σ c) * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (0, w) +
          x c.1 c.2 0 * conj (fderiv ℝ σ c (0, w))) := by
      have h8 : (fun c : ℂ × ℂ => y c.1 c.2 0) =ᶠ[𝓝 c] fun c => -(conj (σ c) * x c.1 c.2 0) :=
        hxy.mono fun c hc => hc.1
      have h9 := ((conjCLE.hasFDerivAt.comp c hσ.hasFDerivAt).fun_mul (hx' 0).hasFDerivAt).fun_neg
      exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L (0, w)) (h8.fderiv_eq.trans h9.fderiv)
    have h8 : fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (1, 0) +
        I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (I, 0) +
        conj (σ c) * (fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (0, 1) +
          I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (0, I)) =
        conj (exp (ν * p.1 * I)) * X 0 - x c.1 c.2 0 * (conj (fderiv ℝ σ c (0, 1)) +
          I * conj (fderiv ℝ σ c (0, I))) := by
      rw [h2, h7, h7]
      linear_combination -(fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (1, 0) +
        I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (I, 0) +
        (conj (σ c) * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (0, 1) +
          x c.1 c.2 0 * conj (fderiv ℝ σ c (0, 1)) + I * (conj (σ c) *
            fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 0) c (0, I) +
              x c.1 c.2 0 * conj (fderiv ℝ σ c (0, I))))) * hE2
    have h9 (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ σ c (0, w)‖ ≤ K := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Prod.norm_mk, hw, norm_zero, max_eq_right zero_le_one, mul_one]
      exact hK
    refine (congrArg norm h8).trans_le ((norm_sub_le _ _).trans ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, hE, one_mul]
    have h10 : ‖conj (fderiv ℝ σ c (0, 1)) + I * conj (fderiv ℝ σ c (0, I))‖ ≤ 2 * K := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, RCLike.norm_conj, RCLike.norm_conj]
      linarith [h9 1 (by simp), h9 I (by simp)]
    have h11 := mul_le_mul (hV' 0) h10 (norm_nonneg _) hV0
    nlinarith [h5.1]
  · have h8 : fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (1, 0) +
        I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (I, 0) +
        conj (σ c) * (fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (0, 1) +
          I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (0, I)) =
        X 1 + conj (exp (ν * p.1 * I) * σ c) * Z 1 + ν / 2 * x c.1 c.2 1 := by
      rw [h3, h4, map_mul]
      linear_combination -(conj (σ c) * (fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (0, 1) +
          I * fderiv ℝ (fun c : ℂ × ℂ => x c.1 c.2 1) c (0, I))) * hE2
    refine (congrArg norm h8).trans_le ((norm_add_le _ _).trans ?_)
    have h9 : ‖(ν / 2 * x c.1 c.2 1 : ℂ)‖ ≤ |ν| * ‖V s (T p)‖ := by
      rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
      exact mul_le_mul (by linarith) (hV' 1) (norm_nonneg _) hν0
    nlinarith [h5.2]

/-- The derivatives along the fibres of a tube. -/
theorem norm_fibreDeriv_le_pathDeriv
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (hp : ‖p.2‖ < T.radius)
    (hV : ∀ᶠ q in 𝓝 (s, p), V q.1 (T q.2) = tubeField ν 0 1 x y q.1 q.2)
    (hx : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2) (flatPoint ν 1 s p))
    (hy : DifferentiableAt ℝ (fun c : ℂ × ℂ => y c.1 c.2) (flatPoint ν 1 s p)) (i : Fin 2) :
    ‖fibreDeriv (fun c => x c.1 c.2 i) (flatPoint ν 1 s p)‖ ≤
      ‖VortexSurface.pathDeriv e V s (T p) (unit 2)‖ +
        ‖VortexSurface.pathDeriv e V s (T p) (unit 3)‖ := by
  obtain ⟨h1, h2⟩ := fderiv_tubeField (k := 0) hx hy
  have hV' : (fun q : ℝ × ℝ × ℂ => V q.1 (T q.2)) =ᶠ[𝓝 (s, p)]
    fun q => tubeField ν 0 1 x y q.1 q.2 := hV
  have h3 := frameDeriv_eq_fderiv he hp (h1.congr_of_eventuallyEq hV')
  have hE (t : ℝ) : ‖exp (t * p.1 * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have h4 (w : ℂ) (k : Fin 3) (hk : T.field k p = (0, w)) :
      ‖fibreDeriv (fun c => x c.1 c.2 i) (flatPoint ν 1 s p) (exp (-(ν * p.1 * I)) * w)‖ ≤
        ‖VortexSurface.pathDeriv e V s (T p) (unit k.succ)‖ := by
    rw [pathDeriv_unit_succ, h3, hV'.fderiv_eq, hk, h2]
    refine le_trans (le_of_eq ?_) (norm_le_norm_pairValue _ _ i)
    have h5 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    fin_cases i
    · simp [fibreDeriv, h5, hE]
    · simp [fibreDeriv, h5]
  have h5 := h4 1 1 rfl
  have h6 := h4 I 2 rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  set L := fibreDeriv (fun c => x c.1 c.2 i) (flatPoint ν 1 s p) with hL
  set G := exp (-(ν * p.1 * I)) with hG
  have h7 : ‖G‖ = 1 := by rw [hG, ← neg_mul, ← neg_mul, ← ofReal_neg, hE]
  have h8 : w = (conj G * w).re • (G * 1) + (conj G * w).im • (G * I) := by
    have h9 : G * conj G = 1 := by rw [mul_conj', h7]; simp
    calc w = G * (conj G * w) := by rw [← mul_assoc, h9, one_mul]
      _ = _ := by
        conv_lhs => rw [← re_add_im (conj G * w)]
        rw [real_smul, real_smul]
        ring
  have h9 : ‖conj G * w‖ = ‖w‖ := by rw [norm_mul, RCLike.norm_conj, h7, one_mul]
  have h10 := h9 ▸ abs_re_le_norm (conj G * w)
  have h11 := h9 ▸ abs_im_le_norm (conj G * w)
  rw [h8, map_add, map_smul, map_smul, ← h8]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_comm ‖VortexSurface.pathDeriv _ _ _ _ _‖,
    mul_comm ‖VortexSurface.pathDeriv _ _ _ _ (unit 3)‖]
  exact add_le_add (mul_le_mul h10 h5 (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul h11 h6 (norm_nonneg _) (norm_nonneg _))

end SeibergWitten.VortexEnd
