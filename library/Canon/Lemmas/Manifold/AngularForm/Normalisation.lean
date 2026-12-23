/-
The angular form has integral one over a small sphere.
-/
import Canon.Lemmas.Manifold.AngularForm.Forms
import Canon.Lemmas.Manifold.AngularForm.SphereIntegral

/-!
# The normalisation of the angular form

At radius zero the polar extension, pulled back to the unit sphere of a tangent space by the
differential of the immersion, is the radial integral of a density of total integral one times the
volume form of the sphere.  So its integral is the sign of the chart.

## Main results

* `AngularForm.Data.integral_polar_sphere`: the integral.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

namespace Data

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ} (D : Data I M N)

/-- The density on the tangent space at a point. -/
def density (y : M) (b : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ x, weight D.g (D.jet y) (derivAt I D.e y b) x

theorem density_eq (y : M) (b : EuclideanSpace ℝ (Fin (n + 1))) :
    D.density y b = thomValue D.g (D.jet y) (derivAt I D.e y b)
      (fun i => (0, derivAt I D.e y (stdBasis (n + 1) i))) := by
  rw [show (fun i => ((0 : EuclideanSpace ℝ (Fin (n + 1))), derivAt I D.e y (stdBasis (n + 1) i))) =
    fun i => (0, (D.jet y).1 (stdBasis (n + 1) i)) from rfl,
    thomValue_vertical D.contDiff_g D.support_g (δ := D.jet y) (D.derivAt_mem_immersive y),
    detForm_apply, Basis.det_self, mul_one]
  rfl

theorem continuous_density (y : M) : Continuous (D.density y) := by
  have h : ContinuousOn (fun p : Jet (n + 1) N × EuclideanSpace ℝ (Fin N) => thomValue D.g p.1 p.2)
      (thomDomain (n + 1) N) := (contDiffOn_thomValue D.contDiff_g D.support_g).continuousOn
  have h' : Continuous fun b => thomValue D.g (D.jet y) (derivAt I D.e y b) :=
    h.comp_continuous (f := fun b => (D.jet y, derivAt I D.e y b))
      (continuous_const.prodMk (derivAt I D.e y).continuous) fun _ => D.derivAt_mem_immersive y
  simp only [funext (D.density_eq y)]
  exact (ContinuousAlternatingMap.apply ℝ
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) ℝ fun i =>
      ((0 : EuclideanSpace ℝ (Fin (n + 1))), derivAt I D.e y (stdBasis (n + 1) i))).continuous.comp
    h'

theorem hasCompactSupport_density (y : M) : HasCompactSupport (D.density y) := by
  set A := derivAt I D.e y
  refine HasCompactSupport.intro (isCompact_closedBall 0
    (‖leftInv A‖ * (D.ε + ‖D.proj y (D.s y)‖))) fun b hb => by_contra fun h => hb ?_
  have h1 : thomValue D.g (D.jet y) (A b) ≠ 0 := fun h0 => h (by
    rw [D.density_eq, h0]
    rfl)
  have h2 := thomValue_ne_zero D.support_g (δ := D.jet y) (D.derivAt_mem_immersive y) h1
  rw [show rangeProj (D.jet y).1 (A b) = A b from
    rangeProj_apply_self (D.derivAt_mem_immersive y) b] at h2
  have h3 : ‖A b‖ ≤ D.ε + ‖D.proj y (D.s y)‖ := by
    have := norm_le_insert' (A b) (D.proj y (D.s y))
    have h2' : ‖A b - D.proj y (D.s y)‖ ≤ D.ε := h2
    linarith
  rw [mem_closedBall_zero_iff]
  calc ‖b‖ = ‖leftInv A (A b)‖ := by rw [leftInv_apply_self (D.derivAt_mem_immersive y)]
    _ ≤ ‖leftInv A‖ * ‖A b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖leftInv A‖ * (D.ε + ‖D.proj y (D.s y)‖) :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

theorem toCentre_self (y : M) :
    toCentre I y y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.ext fun _ => tangentCoordChange_self (I := I) (mem_extChartAt_source y)

theorem signIn_self (y : M) : D.signIn y (extChartAt I y y) = D.chartSign y := by
  rw [signIn, (extChartAt I y).left_inv (mem_extChartAt_source y), toCentre_self]
  simp

theorem jetIn_self (y : M) : D.jetIn y (extChartAt I y y) = D.jet y := by
  have h := (extChartAt I y).left_inv (mem_extChartAt_source (I := I) y)
  rw [D.jetIn_eq_precomp (mem_extChartAt_target y)
    (T := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (by rw [h, toCentre_self]; rfl), h]
  rfl

/-- The polar extension at radius zero, on tangent motions. -/
theorem polar_zero_apply (y : M) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (η : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    D.polar y ((0 : ℝ), extChartAt I y y, derivAt I D.e y v)
        (fun i => ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (n + 1))), derivAt I D.e y (η i))) =
      D.chartSign y * ((∫ ρ in Ioi (0 : ℝ), ρ ^ n * D.density y (ρ • v)) *
        (stdBasis (n + 1)).det (Fin.cons v η)) := by
  set A := derivAt I D.e y
  set δ := D.jet y
  have hne : D.proj y (A v) ≠ 0 := by
    rw [D.proj_mfderiv]
    exact (map_ne_zero_iff A (D.injective_mfderiv y)).2 hv
  rw [polar, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, D.signIn_self, smul_eq_mul, polarLocal,
    show jetField (extChartAt I y).target (D.derivIn y) (D.transIn y) (extChartAt I y y) = δ from
      D.jetIn_self y]
  refine congrArg (D.chartSign y * ·) ?_
  have hk : Continuous fun ρ => radialKernel (thomValue D.g δ) (A v) ρ := by
    have h := (contDiffOn_radialKernel (E := (EuclideanSpace ℝ (Fin (n + 1))))
        (Φ := fun p => thomValue D.g p.1 p.2)
      (O := angularDomain (n + 1) N)
      (contDiffOn_thomValue D.contDiff_g D.support_g) fun p hp _ => hp.1).continuousOn
    have h' := h.comp_continuous (f := fun ρ : ℝ => (ρ, (δ, A v)))
      (continuous_id.prodMk continuous_const) fun ρ => ⟨mem_univ _, D.mem_angularDomain hne⟩
    exact h'
  have hint : IntegrableOn (radialKernel (thomValue D.g δ) (A v)) (Ioi (0 : ℝ)) :=
    (integrable_radialKernel hk fun ρ hρ =>
      thomValue_smul_eq_zero D.support_g (D.mem_angularDomain hne) hρ).integrableOn
  have happ := (ContinuousAlternatingMap.apply ℝ
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) ℝ
    fun i => ((0 : EuclideanSpace ℝ (Fin (n + 1))), A (η i))).integral_comp_comm hint
  refine happ.symm.trans ?_
  rw [← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  show radialKernel (thomValue D.g δ) (A v) ρ (fun i =>
      ((0 : EuclideanSpace ℝ (Fin (n + 1))), A (η i))) = _
  rw [radialKernel_apply]
  have hcons : (Fin.cons ((0 : EuclideanSpace ℝ (Fin (n + 1))), A v) fun i =>
      ((0 : EuclideanSpace ℝ (Fin (n + 1))), ρ • A (η i))) =
      fun i => ((0 : EuclideanSpace ℝ (Fin (n + 1))),
        δ.1 ((Fin.cons v fun i => ρ • η i : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [δ, Data.jet, A]
    · simp [δ, Data.jet, A]
  rw [hcons, thomValue_vertical D.contDiff_g D.support_g (δ := δ) (D.derivAt_mem_immersive y),
    detForm_apply]
  have hdet : (stdBasis (n + 1)).det (Fin.cons v fun i => ρ • η i) =
      ρ ^ n * (stdBasis (n + 1)).det (Fin.cons v η) := by
    have h : (Fin.cons v fun i => ρ • η i : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
        fun i => (Fin.cons 1 fun _ => ρ : Fin (n + 1) → ℝ) i •
          (Fin.cons v η : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [h, AlternatingMap.map_smul_univ, Fin.prod_univ_succ]
    simp
  rw [hdet, density, map_smul]
  ring

/-- **The normalisation**: the integral over the unit sphere of a tangent space of the polar
extension at radius zero is the sign of the chart. -/
theorem integral_polar_sphere (y : M) :
    Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)))
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          ((0 : ℝ), extChartAt I y y, derivAt I D.e y (v : EuclideanSpace ℝ (Fin (n + 1)))))
        (D.polar y)) =
      D.chartSign y := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  set A := derivAt I D.e y
  set f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ ×
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) :=
    fun v => ((0 : ℝ), extChartAt I y y, A (v : EuclideanSpace ℝ (Fin (n + 1)))) with hf
  have hdf : ∀ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (η : EuclideanSpace ℝ (Fin n)),
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))) f v η :
          ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N))) =
        ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (n + 1))), A (mvfderiv (𝓡 n) Subtype.val v η)) :=
      fun v η => by
    set g : EuclideanSpace ℝ (Fin (n + 1)) →
        ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) :=
      fun w => ((0 : ℝ), extChartAt I y y, A w)
    have hg : HasFDerivAt g ((0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).prod
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).prod A))
            (v : EuclideanSpace ℝ (Fin (n + 1))) :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk A.hasFDerivAt)
    have h := HasMFDerivAt.comp v hg.hasMFDerivAt
      (((contMDiff_coe_sphere (n := n) (m := ∞)) v).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show f = g ∘ Subtype.val from rfl, h.mfderiv]
    rfl
  have hb : ∀ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (η : Fin n → TangentSpace (𝓡 n) v),
      Manifold.pullback (𝓡 n) 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)))
          f (D.polar y) v η =
        (∫ ρ in Ioi (0 : ℝ), ρ ^ n * (D.chartSign y * D.density y
            (ρ • (v : EuclideanSpace ℝ (Fin (n + 1)))))) *
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
            (Fin.cons (v : EuclideanSpace ℝ (Fin (n + 1))) fun i => mvfderiv (𝓡 n) Subtype.val v
                (η i)) := fun v η => by
    have hv : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h => by
      have := norm_eq_of_mem_sphere v
      rw [h, norm_zero] at this
      exact zero_ne_one this
    refine (congrArg (D.polar y (f v)) (funext fun i => hdf v (η i))).trans ?_
    rw [hf, D.polar_zero_apply y hv, ← mul_assoc, ← integral_const_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ => by ring
  rw [integral_sphere_radial (h := fun b => D.chartSign y * D.density y b)
    (continuous_const.mul (D.continuous_density y)) (D.hasCompactSupport_density y).mul_left hb,
    integral_const_mul]
  have h := integral_density D.contDiff_g D.support_g (δ := D.jet y) (D.derivAt_mem_immersive y)
  rw [show ∫ b, D.density y b = ∫ x, D.g x from h, D.integral_g, mul_one]

end Data

end AngularForm
