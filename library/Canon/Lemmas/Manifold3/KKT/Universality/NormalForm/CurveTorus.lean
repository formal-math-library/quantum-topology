/-
The integrals of a propagator over tori of two curves in a ball.
-/
import Canon.Clasper.GraphRealisation
import Canon.Lemmas.Analysis.GaussLinking.HopfValue
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.FloerAnalysis.CR.GLPath
import Canon.Lemmas.Jacobi.Invariance.Closed
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Correction
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.DiagonalLimit

/-!
# A propagator on the torus of two curves

The integral of a propagator over the torus of a curve in a ball and a curve outside the ball
vanishes, as the first curve contracts in the ball away from the point at infinity.  Over the
torus of the two circles of a positive Hopf link in a ball it is one: shrunk towards a point, they
see only the boundary value on the diagonal, the Gauss kernel in the frame.

## Main definitions and results

* `Manifold3.KKT.NormalForm.hopfTurn b`: a circle of the Hopf link, with parameter in turns.
* `Manifold3.KKT.NormalForm.torusIntegral_eq_zero_of_contract`: the curve outside the ball.
* `Manifold3.KKT.NormalForm.torusIntegral_hopfTurn`: the Hopf link.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Manifold

/-- The model space. -/
private abbrev Space₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A circle of the Hopf link, with parameter in turns. -/
def hopfTurn (b : Bool) (u : ℝ) : Space₃ := Clasper.hopfCircle b 1 (2 * π * u)

/-- The coordinates as a triple. -/
def triple : Space₃ →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod
    ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))

theorem triple_apply (v : Space₃) : triple v = (v 0, v 1, v 2) := rfl

theorem contDiff_hopfTurn (b : Bool) : ContDiff ℝ ∞ (hopfTurn b) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  cases b <;> fin_cases i <;> simp [hopfTurn, Clasper.hopfCircle] <;> fun_prop

theorem hopfTurn_add_one (b : Bool) (u : ℝ) : hopfTurn b (u + 1) = hopfTurn b u := by
  cases b <;> simp [hopfTurn, Clasper.hopfCircle, mul_add]

/-- The two circles are disjoint. -/
theorem hopfTurn_ne (u v : ℝ) : hopfTurn false u ≠ hopfTurn true v := fun h => by
  have h' := congrArg triple h
  simp only [triple_apply, hopfTurn, Clasper.hopfCircle, Bool.false_eq_true, if_false,
    if_true] at h'
  refine GaussLinking.hopf_ne (2 * π * u) (-(2 * π * v)) ?_
  simpa [Real.cos_neg, Real.sin_neg] using h'

/-- The circles and their velocities are bounded, and they keep a positive distance. -/
theorem exists_hopfTurn_bounds (c : Space₃) : ∃ R m : ℝ, 0 < m ∧
    (∀ b u, ‖hopfTurn b u - c‖ ≤ R) ∧
    (∀ b, ∀ u ∈ Icc (0 : ℝ) 1, ‖deriv (hopfTurn b) u‖ ≤ R) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, m ≤ ‖hopfTurn true v - hopfTurn false u‖ := by
  have h : ∀ b, ∃ R, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖hopfTurn b u - c‖ ≤ R ∧ ‖deriv (hopfTurn b) u‖ ≤ R := fun b => by
    obtain ⟨R₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((contDiff_hopfTurn b).continuous.sub continuous_const).continuousOn (s := Icc (0 : ℝ) 1))
    obtain ⟨R₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((contDiff_hopfTurn b).continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1))
    exact ⟨max R₁ R₂, fun u hu => ⟨(h₁ u hu).trans (le_max_left _ _),
      (h₂ u hu).trans (le_max_right _ _)⟩⟩
  choose R hR using h
  have hb : ∀ b, R b ≤ max (R false) (R true) := fun b => by
    cases b
    exacts [le_max_left _ _, le_max_right _ _]
  obtain ⟨d, hd⟩ : ∃ d : ℝ × ℝ → ℝ, d = fun q => ‖hopfTurn true q.2 - hopfTurn false q.1‖ :=
    ⟨_, rfl⟩
  have hdc : Continuous d := by
    rw [hd]
    exact (((contDiff_hopfTurn true).continuous.comp continuous_snd).sub
      ((contDiff_hopfTurn false).continuous.comp continuous_fst)).norm
  obtain ⟨q, -, hqm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 zero_le_one))
    (hdc.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  refine ⟨max (R false) (R true), d q, ?_, fun b u => ?_, fun b u hu => (hR b u hu).2.trans (hb b),
    fun u hu v hv => ?_⟩
  · rw [hd]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hopfTurn_ne q.1 q.2).symm)
  · have hp : Function.Periodic (hopfTurn b) 1 := hopfTurn_add_one b
    have hper : hopfTurn b (u - ⌊u⌋ * (1 : ℝ)) = hopfTurn b u := hp.sub_int_mul_eq ⌊u⌋
    rw [mul_one, ← Int.fract] at hper
    rw [← hper]
    exact (hR b (Int.fract u) ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩).1.trans (hb b)
  · have h := hqm (⟨hu, hv⟩ : (u, v) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    rw [hd] at h
    rw [hd]
    exact h

/-- The solid angle form is the Gauss kernel. -/
theorem solidAngleForm_eq_gaussIntegrand (y a b : Space₃) :
    solidAngleForm y ![a, b] =
      (4 * π)⁻¹ * GaussLinking.gaussIntegrand (triple a) (triple b) (triple y) := by
  show (4 * π * ‖y‖ ^ 3)⁻¹ * spaceVolume ![y, a, b] = _
  rw [Jacobi.Convergence.spaceVolume_eq_tripleDet, GaussLinking.gaussIntegrand,
    EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [GaussLinking.dot3, GaussLinking.det3, Jacobi.Convergence.tripleDet, triple_apply,
    Real.norm_eq_abs, sq_abs]
  rw [div_eq_mul_inv, mul_inv]
  ring_nf

/-- **The Hopf link in linear coordinates**: the direction between the circles covers the sphere
once. -/
theorem integral_solidAngleForm_hopfTurn (A : Space₃ →L[ℝ] Space₃)
    (hA : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, solidAngleForm (A (hopfTurn true v - hopfTurn false u))
      ![A (-deriv (hopfTurn false) u), A (deriv (hopfTurn true) v)] = 1 := by
  set B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap with hB
  obtain ⟨P, hP, hPd, hP0, hP1⟩ := FloerAnalysis.exists_smooth_path_of_det_pos hA
  let c : Bool → ℝ → ℝ → ℝ × ℝ × ℝ := fun b s u =>
    triple (WithLp.toLp 2 (Matrix.mulVec (P s) (WithLp.ofLp (hopfTurn b u))))
  have hc : ∀ b, ContDiff ℝ 2 fun p : ℝ × ℝ => c b p.1 p.2 := fun b =>
    triple.contDiff.comp (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => by
      simp only [Matrix.mulVec, dotProduct]
      exact ContDiff.sum fun j _ => (((hP i j).of_le (by decide)).comp contDiff_fst).mul
        (((contDiff_apply ℝ ℝ j).comp (PiLp.contDiff_ofLp.comp
          ((contDiff_hopfTurn b).of_le (by decide)))).comp contDiff_snd)))
  have hne : ∀ s u v, c false s u ≠ c true s v := fun s u v h => hopfTurn_ne u v <| by
    have h' : WithLp.toLp 2 (Matrix.mulVec (P s) (WithLp.ofLp (hopfTurn false u))) =
        WithLp.toLp 2 (Matrix.mulVec (P s) (WithLp.ofLp (hopfTurn true v))) := by
      ext i
      simp only [c, triple_apply, Prod.mk.injEq] at h
      fin_cases i
      exacts [h.1, h.2.1, h.2.2]
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero (hPd s).ne'
      (v := WithLp.ofLp (hopfTurn false u) - WithLp.ofLp (hopfTurn true v))
      (by rw [Matrix.mulVec_sub, sub_eq_zero]; exact congrArg WithLp.ofLp h')
    exact WithLp.ofLp_injective 2 (sub_eq_zero.1 h2)
  have key := GaussLinking.gaussLinking_eq_of_smooth_family (T := 1) (g₁ := c false)
    (g₂ := c true) (hc false) (hc true) (fun s u => by simp only [c, hopfTurn_add_one])
    (fun s u => by simp only [c, hopfTurn_add_one]) hne 1 0
  have h1 : ∀ b, c b 1 = fun u => triple (A (hopfTurn b u)) := fun b => funext fun u => by
    have := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap (hopfTurn b u)
    simp only [← hB] at this
    simp only [c, hP1 1 le_rfl]
    refine congrArg triple ?_
    ext i
    exact (congrFun this i :)
  have h0 : ∀ b, c b 0 = fun u => triple (hopfTurn b u) := fun b => funext fun u => by
    simp [c, hP0 0 le_rfl]
  rw [h1, h1, h0, h0] at key
  have hval : GaussLinking.gaussLinking 1 (fun u => triple (hopfTurn false u))
      (fun u => triple (hopfTurn true u)) = 4 * π := by
    set f : ℝ → ℝ × ℝ × ℝ := fun s => (Real.cos s, Real.sin s, 0)
    set g : ℝ → ℝ × ℝ × ℝ := fun t => (1 + Real.cos t, 0, Real.sin t)
    have hf : (fun u => triple (hopfTurn false u)) = fun u => f (2 * π * u) := by
      funext u; simp [triple_apply, hopfTurn, Clasper.hopfCircle, f]
    have hg : (fun u => triple (hopfTurn true u)) = fun u => (fun t => g (-t)) (2 * π * u) := by
      funext u; simp [triple_apply, hopfTurn, Clasper.hopfCircle, g]
    have h := GaussLinking.gaussLinking_comp_mul_left
      (show (2 * π) ≠ 0 by positivity) (2 * π) f
      (fun t => g (-t))
    rw [div_self (by positivity)] at h
    rw [hf, hg, h, GaussLinking.gaussLinking_comp_neg_right f
      (fun t => by simp [g, Real.cos_add_two_pi, Real.sin_add_two_pi]),
      GaussLinking.gaussLinking_hopf_eq, neg_neg]
  rw [hval, GaussLinking.gaussLinking] at key
  have hd : ∀ b u, deriv (fun u => triple (A (hopfTurn b u))) u =
      triple (A (deriv (hopfTurn b) u)) := fun b u =>
    (((triple.comp A).hasFDerivAt).comp_hasDerivAt u
      (((contDiff_hopfTurn b).differentiable (by simp) u).hasDerivAt)).deriv
  simp only [hd] at key
  have hodd : ∀ a b d : ℝ × ℝ × ℝ,
      GaussLinking.gaussIntegrand (-a) b (-d) = GaussLinking.gaussIntegrand a b d := fun a b d => by
    simp only [GaussLinking.gaussIntegrand, GaussLinking.det3, GaussLinking.dot3, Prod.fst_neg,
      Prod.snd_neg]
    ring_nf
  calc ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, _ = (4 * π)⁻¹ * ∫ u in (0 : ℝ)..1,
        ∫ v in (0 : ℝ)..1, GaussLinking.gaussIntegrand (triple (A (deriv (hopfTurn false) u)))
          (triple (A (deriv (hopfTurn true) v)))
          (triple (A (hopfTurn false u)) - triple (A (hopfTurn true v))) := by
        simp only [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ =>
          intervalIntegral.integral_congr fun v _ => ?_
        show solidAngleForm _ _ = _
        rw [solidAngleForm_eq_gaussIntegrand, map_neg, map_neg, map_sub, map_sub,
          ← hodd _ _ (triple (A (hopfTurn false u)) - triple (A (hopfTurn true v))), neg_sub]
    _ = 1 := by rw [key, inv_mul_cancel₀ (by positivity)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {e : Space₃ → M} {r : ℝ}
  {τ : (p : M) → Space₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {φ : Space₃ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a curve in the ball. -/
theorem mfderiv_comp_curve {y : ℝ → Space₃} {u : ℝ} {y' : Space₃} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hy : HasDerivAt y y' u) :
    mfderiv 𝓘(ℝ) (𝓡 3) (fun u => φ (y u)) u (1 : ℝ) = mfderiv (𝓡 3) (𝓡 3) φ (y u) y' := by
  have h := ((hφ (y u)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
    hy.hasFDerivAt.hasMFDerivAt
  erw [h.mfderiv]
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) φ (y u)) (one_smul ℝ y')

omit [IsManifold (𝓡 3) ∞ M] in
/-- The integrand over the torus of two curves. -/
theorem pullback_curveTorus {a b : ℝ → M} (ha : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ a)
    (hb : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ b) (u v : ℝ) :
    Manifold.pullback 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (a q.1, b q.2)) η (u, v)
        ![(1, 0), (0, 1)] =
      η (a u, b v) ![(mfderiv 𝓘(ℝ) (𝓡 3) a u (1 : ℝ), 0),
        (0, mfderiv 𝓘(ℝ) (𝓡 3) b v (1 : ℝ))] := by
  have hD := (((ha u).mdifferentiableAt (by simp)).hasMFDerivAt.comp (u, v)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((u, v) : ℝ × ℝ))).hasMFDerivAt).prodMk
    (((hb v).mdifferentiableAt (by simp)).hasMFDerivAt.comp (u, v)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := ((u, v) : ℝ × ℝ))).hasMFDerivAt)
  rw [Manifold.pullback_apply]
  erw [hD.mfderiv]
  refine congrArg (η (a u, b v)) (funext fun i => ?_)
  fin_cases i
  · exact Prod.ext rfl (map_zero (show ℝ →L[ℝ] Space₃ from mfderiv 𝓘(ℝ) (𝓡 3) b v))
  · exact Prod.ext (map_zero (show ℝ →L[ℝ] Space₃ from mfderiv 𝓘(ℝ) (𝓡 3) a u)) rfl

variable [T2Space M]

/-- **A curve that contracts away from the other**: the integral over the torus of a curve in a
ball, contracting in the ball away from the point at infinity, and a curve outside the ball
vanishes. -/
theorem torusIntegral_eq_zero_of_contract (hη : IsPropagator o e r τ η)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) {α : ℝ → Space₃} (hα : ContDiff ℝ ∞ α)
    (hαp : ∀ u, α (u + 1) = α u) {β : ℝ → M} (hβ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ β)
    (hβp : ∀ v, β (v + 1) = β v) (hβr : ∀ v, β v ∉ range φ) (hβe : ∀ v, β v ≠ e 0) {c : Space₃}
    (hseg : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, φ (c + t • (α u - c)) ≠ e 0) :
    torusIntegral ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (φ (α q.1), β q.2)) η = 0 := by
  have hρ : ∀ s, 1 - Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one s),
      sub_le_self _ (Real.smoothTransition.nonneg s)⟩
  let T : ℝ → ℝ × ℝ → M × M := fun s q =>
    (φ (c + (1 - Real.smoothTransition s) • (α q.1 - c)), β q.2)
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) ∞
      fun q : ℝ × ℝ × ℝ => T q.1 q.2 :=
    (hφ.comp (contDiff_const.add (((contDiff_const.sub
      ((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst))).smul
      ((hα.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_const))).contMDiff).prodMk
      (hβ.comp (contDiff_snd.comp contDiff_snd).contMDiff)
  have hmem : ∀ s p, T s p ∈ finitePairs e := fun s p =>
    ⟨fun h => hβr p.2 ⟨_, h⟩, hseg _ _ (hρ s), hβe _⟩
  have h0 : T 0 = fun q => (φ (α q.1), β q.2) := funext fun q => by simp [T]
  have h1 : T 1 = fun q => (φ c, β q.2) := funext fun q => by simp [T]
  rw [← h0, torusIntegral_eq_of_homotopy hT hmem hη.isSmoothFormOn
    (fun p hp => hη.2.2.1 p hp.1 hp.2.1 hp.2.2)
    (fun s u v => by simp [T, hαp]) (fun s u v => by simp [T, hβp]) 0 1, h1, Manifold.torusIntegral]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u _ =>
    (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v _ => ?_).trans
      intervalIntegral.integral_zero).trans intervalIntegral.integral_zero
  refine (pullback_curveTorus (η := η) (a := fun _ => φ c) contMDiff_const hβ u v).trans ?_
  exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2)
    (Prod.ext (by rw [mfderiv_const]; rfl) rfl)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem pairValue_smul_left (x₀ : M) (t : ℝ) (z z' a b : Space₃) :
    pairValue η x₀ z z' (t • a) b = t * pairValue η x₀ z z' a b := by
  set g := (show (Space₃ × Space₃) [⋀^Fin 2]→L[ℝ] ℝ from
    η ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm z'))
  show g ![(mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm z (t • a), 0), _] = t * g ![_, _]
  refine Eq.trans (congrArg g ?_) ((g.toAlternatingMap.map_vecCons_smul _ t _).trans
    (smul_eq_mul ..))
  funext i
  fin_cases i
  · exact Prod.ext (map_smul _ _ _) (smul_zero _).symm
  · rfl

/-- A circle of the Hopf link scaled by `ρ` towards `c`. -/
def scaledTurn (c : Space₃) (b : Bool) (ρ u : ℝ) : Space₃ := c + ρ • (hopfTurn b u - c)

theorem hasDerivAt_scaledTurn (c : Space₃) (b : Bool) (ρ u : ℝ) :
    HasDerivAt (scaledTurn c b ρ) (ρ • deriv (hopfTurn b) u) u :=
  ((((contDiff_hopfTurn b).differentiable (by simp) u).hasDerivAt.sub_const c).const_smul
    ρ).const_add c

theorem contDiff_scaledTurn (c : Space₃) (b : Bool) (ρ : ℝ) : ContDiff ℝ ∞ (scaledTurn c b ρ) :=
  contDiff_const.add (((contDiff_hopfTurn b).sub contDiff_const).const_smul ρ)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The scaled circles do not meet. -/
theorem scaledTurn_ne {c : Space₃} {ρ : ℝ} (hρ : ρ ≠ 0) (u v : ℝ) :
    scaledTurn c false ρ u ≠ scaledTurn c true ρ v := fun h =>
  hopfTurn_ne u v (sub_left_injective (smul_right_injective Space₃ hρ (add_right_injective c h)))

/-- The map of the ball in the chart at the image of `c`. -/
def coord (φ : Space₃ → M) (c p : Space₃) : Space₃ := extChartAt (𝓡 3) (φ c) (φ p)

omit [T2Space M] in
theorem contDiffAt_coord (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) {c p : Space₃}
    (hp : φ p ∈ (extChartAt (𝓡 3) (φ c)).source) : ContDiffAt ℝ ∞ (coord φ c) p :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (by
    rwa [← extChartAt_source (𝓡 3)])).comp p (hφ p))

omit [T2Space M] in
/-- The derivative of the map of the ball through the chart. -/
theorem mfderiv_eq_coord (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) {c p : Space₃}
    (hp : φ p ∈ (extChartAt (𝓡 3) (φ c)).source) (w : Space₃) :
    mfderiv (𝓡 3) (𝓡 3) φ p w = mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (φ c)).symm
      (coord φ c p) (fderiv ℝ (coord φ c) p w) := by
  have hev : (fun p => (extChartAt (𝓡 3) (φ c)).symm (coord φ c p)) =ᶠ[𝓝 p] φ :=
    eventually_of_mem (((isOpen_extChartAt_source (φ c)).preimage hφ.continuous).mem_nhds hp)
      fun z hz => (extChartAt (𝓡 3) (φ c)).left_inv hz
  have hd := (((contMDiffOn_extChartAt_symm (n := ∞) (φ c)).contMDiffAt
    ((isOpen_extChartAt_target (φ c)).mem_nhds
      ((extChartAt (𝓡 3) (φ c)).map_source hp))).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((contDiffAt_coord hφ hp).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h := hd.mfderiv.symm.trans hev.mfderiv_eq
  exact (congrArg (fun D : Space₃ →L[ℝ] Space₃ => D w) h.symm :)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- At the centre the derivative in the chart is the derivative of the map. -/
theorem fderiv_coord_self (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (c : Space₃) (w : Space₃) :
    fderiv ℝ (coord φ c) c w = mfderiv (𝓡 3) (𝓡 3) φ c w := by
  rw [((hφ c).mdifferentiableAt (by simp)).mfderiv]
  simp [writtenInExtChartAt, Function.comp_def]
  rfl

/-- The derivative at the centre in the coordinates of the frame. -/
def framedDerivative (τ : (p : M) → Space₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (φ : Space₃ → M)
    (c : Space₃) : Space₃ →L[ℝ] Space₃ :=
  (frameCoordinates τ (φ c)).comp (fderiv ℝ (coord φ c) c)

omit [T2Space M] in
/-- It has positive determinant. -/
theorem det_framedDerivative_pos (hη : IsPropagator o e r τ η) (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    {c : Space₃} (hφo : (Orientation.euclidean 3).PreservesAt o φ c) (hc : φ c ≠ e 0) :
    0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (framedDerivative τ φ c).toLinearMap).det := by
  obtain ⟨D, hD, hDo⟩ := hφo
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  set e₂ : Fin 3 ≃ Fin (Module.finrank ℝ Space₃) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  let D' : Space₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) (φ c) := D
  let T : Space₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) (φ c) := τ (φ c)
  have h1 : (((b.reindex e₂).map D').reindex (finCongr D'.finrank_eq)).orientation =
      ((b.reindex e₂).map T).orientation := by
    rw [Module.Basis.orientation_reindex, Module.Basis.orientation_map,
      Module.Basis.orientation_map, Module.Basis.orientation_reindex]
    exact hDo.trans (hη.1.2.2.2.2.1 (φ c) hc).symm
  have h2 := (Module.Basis.orientation_eq_iff_det_pos _ _).1 h1.symm
  rw [Module.Basis.det_map, Module.Basis.det_reindex, Module.Basis.det_apply] at h2
  refine h2.trans_eq (congrArg Matrix.det ?_)
  ext i j
  rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  refine congrArg (fun x => b.repr x i) ?_
  show T.symm ((((b.reindex e₂).map D').reindex (finCongr D'.finrank_eq)) (e₂ j)) =
    T.symm (fderiv ℝ (coord φ c) c (b j))
  erw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
    fderiv_coord_self hφ c]
  rw [finCongr_symm]
  exact congrArg T.symm (hD (b j))

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A map of positive determinant is injective. -/
theorem eq_zero_of_det_pos {A : Space₃ →L[ℝ] Space₃}
    (hA : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det) {w : Space₃} (hw : A w = 0) :
    w = 0 := by
  have h := Matrix.eq_zero_of_mulVec_eq_zero hA.ne'
    (v := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr w : Fin 3 → ℝ))
    (by rw [LinearMap.toMatrix_mulVec_repr, show A.toLinearMap w = A w from rfl, hw, map_zero]
        rfl)
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr.injective
    (Finsupp.ext fun i => by simpa using congrFun h i)

/-- The integrand of the torus of the scaled circles, read in the chart. -/
def scaledIntegrand (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (φ : Space₃ → M) (c : Space₃) (ρ u v : ℝ) : ℝ :=
  pairValue η (φ c) (coord φ c (scaledTurn c false ρ u)) (coord φ c (scaledTurn c true ρ v))
    (fderiv ℝ (coord φ c) (scaledTurn c false ρ u) (ρ • deriv (hopfTurn false) u))
    (fderiv ℝ (coord φ c) (scaledTurn c true ρ v) (ρ • deriv (hopfTurn true) v))

omit [T2Space M] in
theorem pullback_scaledTurn (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) {c : Space₃} {ρ : ℝ}
    (hs : ∀ b u, φ (scaledTurn c b ρ u) ∈ (extChartAt (𝓡 3) (φ c)).source) (u v : ℝ) :
    Manifold.pullback 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3))
      (fun q : ℝ × ℝ => (φ (scaledTurn c false ρ q.1), φ (scaledTurn c true ρ q.2))) η (u, v)
        ![(1, 0), (0, 1)] = scaledIntegrand η φ c ρ u v := by
  rw [pullback_curveTorus (a := fun u => φ (scaledTurn c false ρ u))
      (b := fun v => φ (scaledTurn c true ρ v)) (hφ.comp (contDiff_scaledTurn c false ρ).contMDiff)
      (hφ.comp (contDiff_scaledTurn c true ρ).contMDiff),
    mfderiv_comp_curve hφ (hasDerivAt_scaledTurn c false ρ u),
    mfderiv_comp_curve hφ (hasDerivAt_scaledTurn c true ρ v), mfderiv_eq_coord hφ (hs false u),
    mfderiv_eq_coord hφ (hs true v)]
  show η (φ _, φ _) _ = η ((extChartAt (𝓡 3) (φ c)).symm (extChartAt (𝓡 3) (φ c) (φ _)),
    (extChartAt (𝓡 3) (φ c)).symm (extChartAt (𝓡 3) (φ c) (φ _))) _
  rw [(extChartAt (𝓡 3) (φ c)).left_inv (hs false u),
    (extChartAt (𝓡 3) (φ c)).left_inv (hs true v)]
  rfl

/-- The limit of the integrand. -/
theorem tendsto_scaledIntegrand (hη : IsPropagator o e r τ η) (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    {c : Space₃} (hφo : (Orientation.euclidean 3).PreservesAt o φ c) (hc : φ c ≠ e 0) (u v : ℝ) :
    Tendsto (fun ρ => scaledIntegrand η φ c ρ u v) (𝓝[>] 0)
      (𝓝 (solidAngleForm (framedDerivative τ φ c (hopfTurn true v - hopfTurn false u))
        ![framedDerivative τ φ c (-deriv (hopfTurn false) u),
          framedDerivative τ φ c (deriv (hopfTurn true) v)])) := by
  have hg : ContDiffAt ℝ ∞ (coord φ c) c := contDiffAt_coord hφ (mem_extChartAt_source (φ c))
  set L := fderiv ℝ (coord φ c) c with hL
  have hray : ∀ b u, Tendsto (fun ρ => scaledTurn c b ρ u) (𝓝[>] 0) (𝓝 c) := fun b u => by
    have h : Continuous fun ρ : ℝ => scaledTurn c b ρ u :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [scaledTurn] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hslope : ∀ b u, Tendsto (fun ρ => ρ⁻¹ • (coord φ c (scaledTurn c b ρ u) - coord φ c c))
      (𝓝[>] 0) (𝓝 (L (hopfTurn b u - c))) := fun b u => by
    have h2 : HasDerivAt (fun ρ : ℝ => scaledTurn c b ρ u) (hopfTurn b u - c) 0 := by
      simpa [scaledTurn] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (hopfTurn b u - c)).const_add c
    have h1 : HasDerivAt (fun ρ : ℝ => coord φ c (scaledTurn c b ρ u)) (L (hopfTurn b u - c)) 0 :=
      (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp [scaledTurn])
    simpa [scaledTurn] using h1.tendsto_slope_zero_right
  have hD : ∀ b u, Tendsto (fun ρ => fderiv ℝ (coord φ c) (scaledTurn c b ρ u)
      (deriv (hopfTurn b) u)) (𝓝[>] 0) (𝓝 (L (deriv (hopfTurn b) u))) := fun b u =>
    (ContinuousLinearMap.apply ℝ Space₃ (deriv (hopfTurn b) u)).continuous.continuousAt.tendsto.comp
      ((hg.continuousAt_fderiv (by simp)).tendsto.comp (hray b u))
  have hz : Tendsto (fun ρ => coord φ c (scaledTurn c false ρ u)) (𝓝[>] 0)
      (𝓝 (extChartAt (𝓡 3) (φ c) (φ c))) := hg.continuousAt.tendsto.comp (hray false u)
  have hv : Tendsto (fun ρ => ρ⁻¹ • (coord φ c (scaledTurn c true ρ v) -
      coord φ c (scaledTurn c false ρ u))) (𝓝[>] 0)
      (𝓝 (L (hopfTurn true v - hopfTurn false u))) := by
    have h := (hslope true v).sub (hslope false u)
    rw [← map_sub, sub_sub_sub_cancel_right] at h
    refine h.congr fun ρ => ?_
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hv0 : L (hopfTurn true v - hopfTurn false u) ≠ 0 := fun h =>
    sub_ne_zero.2 (hopfTurn_ne u v).symm (eq_zero_of_det_pos (det_framedDerivative_pos hη hφ hφo hc)
      (by rw [framedDerivative, ContinuousLinearMap.comp_apply, h, map_zero]))
  have hb : Tendsto (fun ρ => ρ⁻¹ • fderiv ℝ (coord φ c) (scaledTurn c true ρ v)
      (ρ • deriv (hopfTurn true) v)) (𝓝[>] 0) (𝓝 (L (deriv (hopfTurn true) v))) := by
    refine (hD true v).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [map_smul, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hval := hη.tendsto_pairValue hc tendsto_id hz hv hv0 (hD false u) hb
  rw [map_neg] at hval
  simp only [framedDerivative, ContinuousLinearMap.comp_apply, map_neg, ← hL]
  refine hval.congr fun ρ => ?_
  show ρ * _ = scaledIntegrand η φ c ρ u v
  rw [← pairValue_smul_left]
  simp only [scaledIntegrand, map_smul]

/-- Near the centre the scaled circles stay in the chart and the integrand is bounded. -/
theorem exists_scaledIntegrand_le (hη : IsPropagator o e r τ η) (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    {c : Space₃} (hφo : (Orientation.euclidean 3).PreservesAt o φ c) (hc : φ c ≠ e 0) :
    ∃ K : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioc (0 : ℝ) 1 ∧
      (∀ b u, φ (scaledTurn c b ρ u) ∈ (extChartAt (𝓡 3) (φ c)).source) ∧
      ∀ u ∈ uIoc (0 : ℝ) 1, ∀ v ∈ uIoc (0 : ℝ) 1, ‖scaledIntegrand η φ c ρ u v‖ ≤ K := by
  have hg : ContDiffAt ℝ ∞ (coord φ c) c := contDiffAt_coord hφ (mem_extChartAt_source (φ c))
  set L := fderiv ℝ (coord φ c) c with hL
  obtain ⟨ρ₁, C, hρ₁, hC⟩ := hη.exists_pairValue_le hc
  have hLinj : ∀ w, L w = 0 → w = 0 := fun w hw =>
    eq_zero_of_det_pos (det_framedDerivative_pos hη hφ hφo hc)
      (by rw [framedDerivative, ContinuousLinearMap.comp_apply, ← hL, hw, map_zero])
  obtain ⟨κ, hκ, hκL⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ w, κ * ‖w‖ ≤ ‖L w‖ := by
    obtain ⟨K, hK0, hK⟩ := L.toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot'.2 hLinj)
    refine ⟨(K : ℝ)⁻¹, by positivity, fun w => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    simpa using hK.le_mul_dist w 0
  obtain ⟨R, m, hm, hR, hR', hmd⟩ := exists_hopfTurn_bounds c
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ p ∈ Metric.ball c δ, ∀ p' ∈ Metric.ball c δ,
      φ p ∈ (extChartAt (𝓡 3) (φ c)).source ∧
      coord φ c p ∈ Metric.closedBall (extChartAt (𝓡 3) (φ c) (φ c)) ρ₁ ∧
        ‖fderiv ℝ (coord φ c) p‖ ≤ ‖L‖ + 1 ∧
        κ / 2 * ‖p' - p‖ ≤ ‖coord φ c p' - coord φ c p‖ := by
    have h1 : ∀ᶠ q : Space₃ × Space₃ in 𝓝 (c, c),
        ‖coord φ c q.1 - coord φ c q.2 - L (q.1 - q.2)‖ ≤ κ / 2 * ‖q.1 - q.2‖ :=
      (hg.hasStrictFDerivAt (by simp)).isLittleO.def (by positivity)
    have h2 : ∀ᶠ p in 𝓝 c, φ p ∈ (extChartAt (𝓡 3) (φ c)).source ∧
        coord φ c p ∈ Metric.closedBall (extChartAt (𝓡 3) (φ c) (φ c)) ρ₁ ∧
        ‖fderiv ℝ (coord φ c) p‖ ≤ ‖L‖ + 1 :=
      (((isOpen_extChartAt_source (φ c)).preimage hφ.continuous).eventually_mem
        (mem_extChartAt_source (φ c))).and ((hg.continuousAt.eventually_mem
          (Metric.closedBall_mem_nhds (coord φ c c) hρ₁)).and
        ((hg.continuousAt_fderiv (by simp)).norm.eventually_mem
          (Iic_mem_nhds (lt_add_one ‖L‖))))
    obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨δ₂, hδ₂, h2'⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp p' hp' => ?_⟩
    have hp1 := Metric.mem_ball.1 hp
    have hp2 := Metric.mem_ball.1 hp'
    obtain ⟨a, b, d⟩ := h2' (hp1.trans_le (min_le_right _ _))
    refine ⟨a, b, d, ?_⟩
    have h := h1' (y := (p', p)) (by
      rw [Prod.dist_eq]
      exact max_lt (hp2.trans_le (min_le_left _ _)) (hp1.trans_le (min_le_left _ _)))
    simp only at h
    have h' := (hκL (p' - p)).trans (norm_le_insert' (L (p' - p)) (coord φ c p' - coord φ c p))
    rw [norm_sub_rev (L _) _] at h'
    linarith
  refine ⟨C * ((‖L‖ + 1) * R) ^ 2 / (κ / 2 * m) ^ 2, ?_⟩
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * R < δ :=
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simpa using hδ))
  filter_upwards [hsmall, Ioc_mem_nhdsGT zero_lt_one] with ρ hρR hρ
  have hb : ∀ b u, scaledTurn c b ρ u ∈ Metric.ball c δ := fun b u => by
    rw [mem_ball_iff_norm, show scaledTurn c b ρ u - c = ρ • (hopfTurn b u - c) from
      add_sub_cancel_left _ _, norm_smul, Real.norm_of_nonneg hρ.1.le]
    exact (mul_le_mul_of_nonneg_left (hR b u) hρ.1.le).trans_lt hρR
  refine ⟨hρ, fun b u => (hball _ (hb b u) _ (hb b u)).1, fun u hu v hv => ?_⟩
  rw [uIoc_of_le zero_le_one] at hu hv
  obtain ⟨-, hz, hD, hlow⟩ := hball _ (hb false u) _ (hb true v)
  obtain ⟨-, hz', hD', -⟩ := hball _ (hb true v) _ (hb false u)
  have hρ0 := hρ.1
  have hlow' : κ / 2 * m * ρ ≤
      ‖coord φ c (scaledTurn c true ρ v) - coord φ c (scaledTurn c false ρ u)‖ := by
    refine le_trans ?_ hlow
    rw [show scaledTurn c true ρ v - scaledTurn c false ρ u =
        ρ • (hopfTurn true v - hopfTurn false u) by simp only [scaledTurn]; module,
      norm_smul, Real.norm_of_nonneg hρ0.le, mul_assoc, mul_comm m]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hmd u (Ioc_subset_Icc_self hu) v (Ioc_subset_Icc_self hv)) hρ0.le) (by positivity)
  have hpos : 0 < ‖coord φ c (scaledTurn c true ρ v) - coord φ c (scaledTurn c false ρ u)‖ :=
    lt_of_lt_of_le (by positivity) hlow'
  have hAB : ∀ b w, w ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ (coord φ c) (scaledTurn c b ρ w)‖ ≤ ‖L‖ + 1 →
      ‖fderiv ℝ (coord φ c) (scaledTurn c b ρ w) (ρ • deriv (hopfTurn b) w)‖ ≤
        (‖L‖ + 1) * R * ρ := fun b w hw hn => by
    refine ((fderiv ℝ (coord φ c) _).le_opNorm _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    exact (mul_le_mul hn (mul_le_mul_of_nonneg_left (hR' b w hw) hρ0.le) (by positivity)
      (by positivity)).trans_eq (by ring)
  have hC0 := hC _ hz _ hz' fun h => by simp [h] at hpos
  have hCn : 0 ≤ C := by
    have h := hC0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [show ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space₃)‖ = 1 by simp, mul_one,
      mul_one] at h
    exact le_of_not_gt fun h' =>
      absurd ((abs_nonneg _).trans h) (not_le.2 (div_neg_of_neg_of_pos h' (pow_pos hpos 2)))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR false 0)
  have h1 := mul_le_mul (hAB false u (Ioc_subset_Icc_self hu) hD)
    (hAB true v (Ioc_subset_Icc_self hv) hD') (norm_nonneg _) (by positivity)
  refine (Real.norm_eq_abs _).trans_le ((hC0 _ _).trans ?_)
  calc C * (_ * _) / _ ≤ C * ((‖L‖ + 1) * R * ρ * ((‖L‖ + 1) * R * ρ)) / (κ / 2 * m * ρ) ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hCn)
          (pow_pos (by positivity) 2) (pow_le_pow_left₀ (by positivity) hlow' 2)
    _ = _ := by field_simp

/-- The integral does not depend on the scale. -/
theorem torusIntegral_scaledTurn (hη : IsPropagator o e r τ η) (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hφi : Function.Injective φ) {c : Space₃}
    (hseg : ∀ b u, ∀ t ∈ Icc (0 : ℝ) 1, φ (c + t • (hopfTurn b u - c)) ≠ e 0) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    Manifold.torusIntegral ((𝓡 3).prod (𝓡 3))
      (fun q : ℝ × ℝ => (φ (scaledTurn c false ρ q.1), φ (scaledTurn c true ρ q.2))) η =
    Manifold.torusIntegral ((𝓡 3).prod (𝓡 3))
      (fun q : ℝ × ℝ => (φ (hopfTurn false q.1), φ (hopfTurn true q.2))) η := by
  let s₀ : ℝ → ℝ := fun s => 1 + Real.smoothTransition s * (ρ - 1)
  have hs : ∀ s, s₀ s ∈ Ioc (0 : ℝ) 1 := fun s => by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    have h3 := hρ.1
    have h4 := hρ.2
    constructor <;> simp only [s₀] <;> nlinarith
  let T : ℝ → ℝ × ℝ → M × M := fun s q =>
    (φ (scaledTurn c false (s₀ s) q.1), φ (scaledTurn c true (s₀ s) q.2))
  have hs₀ : ContDiff ℝ ∞ s₀ :=
    contDiff_const.add ((Real.smoothTransition.contDiff (n := ⊤)).mul contDiff_const)
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) ∞
      fun q : ℝ × ℝ × ℝ => T q.1 q.2 :=
    (hφ.comp (contDiff_const.add ((hs₀.comp contDiff_fst).smul (((contDiff_hopfTurn false).comp
      (contDiff_fst.comp contDiff_snd)).sub contDiff_const))).contMDiff).prodMk
    (hφ.comp (contDiff_const.add ((hs₀.comp contDiff_fst).smul (((contDiff_hopfTurn true).comp
      (contDiff_snd.comp contDiff_snd)).sub contDiff_const))).contMDiff)
  have hmem : ∀ s p, T s p ∈ finitePairs e := fun s p =>
    ⟨fun h => scaledTurn_ne (hs s).1.ne' _ _ (hφi h),
      hseg _ _ _ (Ioc_subset_Icc_self (hs s)), hseg _ _ _ (Ioc_subset_Icc_self (hs s))⟩
  have h0 : T 0 = fun q => (φ (hopfTurn false q.1), φ (hopfTurn true q.2)) :=
    funext fun q => by simp [T, scaledTurn, s₀]
  have h1 : T 1 = fun q => (φ (scaledTurn c false ρ q.1), φ (scaledTurn c true ρ q.2)) :=
    funext fun q => by simp [T, scaledTurn, s₀]
  rw [← h0, ← h1]
  exact torusIntegral_eq_of_homotopy hT hmem hη.isSmoothFormOn
    (fun p hp => hη.2.2.1 p hp.1 hp.2.1 hp.2.2)
    (fun s u v => by simp [T, scaledTurn, hopfTurn_add_one])
    (fun s u v => by simp [T, scaledTurn, hopfTurn_add_one]) 1 0

/-- **The Hopf link in a ball**: the integral over the torus of its two circles is one. -/
theorem torusIntegral_hopfTurn (hη : IsPropagator o e r τ η) (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hφi : Function.Injective φ) {c : Space₃} (hφo : (Orientation.euclidean 3).PreservesAt o φ c)
    (hseg : ∀ b u, ∀ t ∈ Icc (0 : ℝ) 1, φ (c + t • (hopfTurn b u - c)) ≠ e 0) :
    Manifold.torusIntegral ((𝓡 3).prod (𝓡 3))
      (fun q : ℝ × ℝ => (φ (hopfTurn false q.1), φ (hopfTurn true q.2))) η = 1 := by
  have hc : φ c ≠ e 0 := by simpa using hseg false 0 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨K, hK⟩ := exists_scaledIntegrand_le hη hφ hφo hc
  have hcont : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Continuous fun q : ℝ × ℝ => scaledIntegrand η φ c ρ q.1 q.2 := by
    filter_upwards [hK] with ρ ⟨hρ, h, _⟩
    have hT : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) ∞
        fun q : ℝ × ℝ => (φ (scaledTurn c false ρ q.1), φ (scaledTurn c true ρ q.2)) :=
      (hφ.comp ((contDiff_scaledTurn c false ρ).comp contDiff_fst).contMDiff).prodMk
        (hφ.comp ((contDiff_scaledTurn c true ρ).comp contDiff_snd).contMDiff)
    have hmem : ∀ q : ℝ × ℝ, (φ (scaledTurn c false ρ q.1), φ (scaledTurn c true ρ q.2)) ∈
        finitePairs e := fun q =>
      ⟨fun h => scaledTurn_ne hρ.1.ne' _ _ (hφi h), hseg _ _ _ (Ioc_subset_Icc_self hρ),
        hseg _ _ _ (Ioc_subset_Icc_self hρ)⟩
    exact ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
      ![((1 : ℝ), (0 : ℝ)), (0, 1)]).continuous.comp
      (hη.isSmoothFormOn.contDiff_pullback hT hmem).continuous).congr
        fun q => pullback_scaledTurn hφ h q.1 q.2
  have hinner : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ u ∈ uIoc (0 : ℝ) 1,
      ‖∫ v in (0 : ℝ)..1, scaledIntegrand η φ c ρ u v‖ ≤ K := by
    filter_upwards [hK] with ρ hρ u hu
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (hρ.2.2 u hu)
  have hout : Tendsto (fun ρ => ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      scaledIntegrand η φ c ρ u v) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        solidAngleForm (framedDerivative τ φ c (hopfTurn true v - hopfTurn false u))
          ![framedDerivative τ φ c (-deriv (hopfTurn false) u),
            framedDerivative τ φ c (deriv (hopfTurn true) v)])) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (hcont.mono fun ρ h => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u v => scaledIntegrand η φ c ρ u v) h 0 1).aestronglyMeasurable)
      (hinner.mono fun ρ hρ => Eventually.of_forall hρ) intervalIntegrable_const
      (Eventually.of_forall fun u hu => ?_)
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (hcont.mono fun ρ h => (h.comp (Continuous.prodMk_right u)).aestronglyMeasurable)
      (hK.mono fun ρ hρ => Eventually.of_forall (hρ.2.2 u hu)) intervalIntegrable_const
      (Eventually.of_forall fun v _ => tendsto_scaledIntegrand hη hφ hφo hc u v)
  rw [integral_solidAngleForm_hopfTurn _ (det_framedDerivative_pos hη hφ hφo hc)] at hout
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hout
  filter_upwards [hK] with ρ ⟨hρ, h, _⟩
  rw [← torusIntegral_scaledTurn hη hφ hφi hseg hρ]
  exact intervalIntegral.integral_congr fun u _ =>
    intervalIntegral.integral_congr fun v _ => pullback_scaledTurn hφ h u v

end Manifold3.KKT.NormalForm

end
