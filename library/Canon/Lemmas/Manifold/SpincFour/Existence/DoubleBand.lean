/-
The metric of a square-root double and the band map to the tangent spaces of the base.
-/
import Canon.Lemmas.Analysis.NormalInterpolation
import Canon.Lemmas.Manifold.SpincFour.Existence.FoldData
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap

/-!
# The band of a square-root double

On the double `t² = f` of a Riemannian four-manifold the projection degenerates on `t = 0`.  With
the gradient `G` of `f` and a cut-off `β` the map `v ↦ dπ v + a dt(v) G`, where
`a = 2 (√(t² + β t) - t) / |G|²`, is invertible for `-δ < t`; it is `dπ` for `δ / 2 ≤ t` and `dπ`
followed by the reflection in `G` for `t ≤ -δ / 2`.  It is an isometry for the metric
`π* g + 4 β(t) / |G|² dt²`.

## Main definitions and results

* `Manifold.SpincStructureFour.Existence.FoldData.bandMap`: the map.
* `Manifold.SpincStructureFour.Existence.FoldData.exists_metric`: the metric.
* `Manifold.SpincStructureFour.Existence.FoldData.isPositiveBasis_bandMap`: off `t = 0` the map
  preserves orientation.
-/

open Bundle Matrix Module Set Function
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace Manifold.SpincStructureFour.Existence.FoldData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡
    4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡 4)
      x)}
  {f : M → ℝ} {c : ℝ} (D : FoldData g f c) (h : RegularZero 4 f)

/-- The rounded absolute value of the height. -/
def rounded (y : h.Double) : ℝ := √(h.height y ^ 2 + D.bump (h.height y))

/-- The squared length of the gradient under a point. -/
def gradSq (y : h.Double) : ℝ := g.inner (h.proj y) (D.grad (h.proj y)) (D.grad (h.proj y))

/-- The coefficient of the band map. -/
def stretch (y : h.Double) : ℝ := 2 * (D.rounded h y - h.height y) / D.gradSq h y

/-- The coefficient of `dt²` in the metric. -/
def foldWeight (y : h.Double) : ℝ := 4 * D.bump (h.height y) / D.gradSq h y

/-- The band map. -/
def bandMap (y : h.Double) : TangentSpace (𝓡 4) y →ₗ[ℝ] TangentSpace (𝓡 4) (h.proj y) :=
  (mfderiv (𝓡 4) (𝓡 4) h.proj y).toLinearMap +
    (D.stretch h y • (mvfderiv (𝓡 4) h.height y).toLinearMap).smulRight (D.grad (h.proj y))

/-- The value of the band map. -/
theorem bandMap_apply (y : h.Double) (v : TangentSpace (𝓡 4) y) :
    D.bandMap h y v = mfderiv (𝓡 4) (𝓡 4) h.proj y v +
      (D.stretch h y * mvfderiv (𝓡 4) h.height y v) • D.grad (h.proj y) :=
  rfl

/-- The bilinear form of the metric. -/
def foldForm (y : h.Double) (v w : TangentSpace (𝓡 4) y) : ℝ :=
  g.inner (h.proj y) (mfderiv (𝓡 4) (𝓡 4) h.proj y v) (mfderiv (𝓡 4) (𝓡 4) h.proj y w) +
    D.foldWeight h y * (mvfderiv (𝓡 4) h.height y v * mvfderiv (𝓡 4) h.height y w)

omit g D in
/-- The differential of `f ∘ π = t²`. -/
theorem mvfderiv_proj (y : h.Double) (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) f (h.proj y) (mfderiv (𝓡 4) (𝓡 4) h.proj y v) =
      2 * h.height y * mvfderiv (𝓡 4) h.height y v := by
  have ht : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) h.height y :=
    h.contMDiff_height.mdifferentiableAt (by simp)
  have hc := mvfderiv_comp y (h.contMDiff.mdifferentiableAt (by simp))
    (h.contMDiff_proj.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 4) (𝓡 4) h.proj y)
  have h1 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun z => h.height z ^ 2) y _ :=
    (hasDerivAt_pow 2 (h.height y)).hasFDerivAt.hasMFDerivAt.comp y ht.hasMFDerivAt
  have he : f ∘ h.proj = fun z => h.height z ^ 2 := funext fun z => (h.height_sq z).symm
  rw [he] at hc
  have h2 := congrArg (fun L => L v) hc
  rw [mvfderiv, h1.mfderiv] at h2
  refine Eq.trans (h2.symm.trans ?_) (rfl : (2 * h.height y * mvfderiv (𝓡 4) h.height y v) = _)
  change (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h.height y v) *
    (((2 : ℕ) : ℝ) * h.height y ^ (2 - 1)) = _
  simp only [mvfderiv, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
  exact mul_comm (G := ℝ) _ _

/-- The rounded height is positive. -/
theorem rounded_arg_pos (y : h.Double) : 0 < h.height y ^ 2 + D.bump (h.height y) := by
  rcases eq_or_ne (h.height y) 0 with h0 | h0
  · rw [h0]
    simpa using D.bump_zero_pos
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (D.bump_nonneg _)

/-- Outside half of the band the rounded height is the absolute value. -/
theorem rounded_eq_abs {y : h.Double} (hy : D.width / 2 ≤ |h.height y|) :
    D.rounded h y = |h.height y| := by
  rw [rounded, D.bump_eq_zero _ hy, add_zero, Real.sqrt_sq_eq_abs]

/-- The gradient does not vanish on the band. -/
theorem gradSq_pos {y : h.Double} (hy : |h.height y| < D.width) : 0 < D.gradSq h y :=
  D.grad_pos _ (h.height_sq y ▸ sq_nonneg _)
    (h.height_sq y ▸ sq_lt_sq' (abs_lt.1 hy).1 (abs_lt.1 hy).2)

/-- Above half of the band the band map is the differential of the projection. -/
theorem stretch_eq_zero {y : h.Double} (hy : D.width / 2 ≤ h.height y) : D.stretch h y = 0 := by
  have h0 : 0 ≤ h.height y := le_trans (by linarith [D.width_pos]) hy
  rw [stretch, D.rounded_eq_abs h (hy.trans (le_abs_self _)), abs_of_nonneg h0, sub_self, mul_zero,
    zero_div]

/-- Below half of the band the band map is the differential of the projection reflected. -/
theorem bandMap_of_le {y : h.Double} (hy : h.height y ≤ -(D.width / 2))
    (v : TangentSpace (𝓡 4) y) :
    D.bandMap h y v = mfderiv (𝓡 4) (𝓡 4) h.proj y v -
      (2 * g.inner (h.proj y) (D.grad (h.proj y)) (mfderiv (𝓡 4) (𝓡 4) h.proj y v) /
        D.gradSq h y) • D.grad (h.proj y) := by
  have h0 : h.height y ≤ 0 := le_trans hy (by linarith [D.width_pos])
  rw [bandMap_apply, D.inner_grad, mvfderiv_proj, sub_eq_add_neg, ← neg_smul, stretch,
    D.rounded_eq_abs h (le_trans (by linarith) (neg_le_abs _)), abs_of_nonpos h0]
  congr 2
  ring

/-- **The band map is isometric.** -/
theorem inner_bandMap (y : h.Double) (v w : TangentSpace (𝓡 4) y) :
    g.inner (h.proj y) (D.bandMap h y v) (D.bandMap h y w) = D.foldForm h y v w := by
  have hs : D.rounded h y ^ 2 = h.height y ^ 2 + D.bump (h.height y) :=
    Real.sq_sqrt (D.rounded_arg_pos h y).le
  have hGw := D.inner_grad (h.proj y) (mfderiv (𝓡 4) (𝓡 4) h.proj y w)
  have hGv := (g.symm (h.proj y) _ _).trans
    (D.inner_grad (h.proj y) (mfderiv (𝓡 4) (𝓡 4) h.proj y v))
  rw [mvfderiv_proj] at hGw hGv
  simp only [bandMap_apply, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    hGw, hGv, foldForm, foldWeight, stretch]
  rw [show g.inner (h.proj y) (D.grad (h.proj y)) (D.grad (h.proj y)) = D.gradSq h y from rfl]
  rcases eq_or_ne (D.gradSq h y) 0 with h0 | h0
  · simp [h0]
  · field_simp
    linear_combination (4 * mvfderiv (𝓡 4) h.height y v * mvfderiv (𝓡 4) h.height y w) * hs

/-- The metric form is positive. -/
theorem foldForm_pos (y : h.Double) {v : TangentSpace (𝓡 4) y} (hv : v ≠ 0) :
    0 < D.foldForm h y v v := by
  have hw : 0 ≤ D.foldWeight h y := by
    refine div_nonneg (mul_nonneg zero_le_four (D.bump_nonneg _)) ?_
    rw [gradSq]
    rcases eq_or_ne (D.grad (h.proj y)) 0 with h0 | h0
    · simp [h0]
    · exact (g.pos _ _ h0).le
  by_cases hp : mfderiv (𝓡 4) (𝓡 4) h.proj y v = 0
  · have hτ : mvfderiv (𝓡 4) h.height y v ≠ 0 := fun h0 => hv
      (h.injective_mfderiv_incl y ((h.mfderiv_incl_apply y v).trans
        (((Prod.ext hp h0) : _ = ((0 : (EuclideanSpace ℝ (Fin 4))), (0 : ℝ))).trans (map_zero
            _).symm)))
    have ht : h.height y = 0 := by
      have h2 := mvfderiv_proj h y v
      rw [hp, map_zero] at h2
      simpa [hτ] using h2.symm
    have hwp : 0 < D.foldWeight h y := by
      refine div_pos (mul_pos zero_lt_four ?_) (D.gradSq_pos h ?_)
      · rw [ht]; exact D.bump_zero_pos
      · rw [ht, abs_zero]; exact D.width_pos
    rw [foldForm, hp]
    simpa using mul_pos hwp (mul_self_pos.2 hτ)
  · exact add_pos_of_pos_of_nonneg (g.pos _ _ hp)
      (mul_nonneg hw (mul_self_nonneg _))

/-- The band map is injective. -/
theorem injective_bandMap (y : h.Double) : Injective (D.bandMap h y) :=
  (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra hne
    have hpos := D.foldForm_pos h y hne
    rw [← inner_bandMap, hv, map_zero] at hpos
    exact lt_irrefl 0 hpos

/-- The squared length of the gradient is smooth. -/
theorem contMDiff_gradSq : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (D.gradSq h) := by
  let : RiemannianBundle (fun y : M => TangentSpace (𝓡 4) y) := ⟨g.toRiemannianMetric⟩
  exact (D.contMDiff_grad.inner_bundle D.contMDiff_grad).comp h.contMDiff_proj

/-- The weight of `dt²` is smooth. -/
theorem contMDiff_foldWeight : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (D.foldWeight h) := fun y => by
  by_cases hy : |h.height y| < D.width
  · exact ((contMDiff_const.mul (D.contDiff_bump.contMDiff.comp h.contMDiff_height)) y).div₀
      (D.contMDiff_gradSq h y) (D.gradSq_pos h hy).ne'
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(h.contMDiff_height.continuous.abs).continuousAt.eventually
      (lt_mem_nhds (show D.width / 2 < |h.height y| by linarith [D.width_pos]))] with z hz
    simp [foldWeight, D.bump_eq_zero _ hz.le]

/-- The coefficient of the band map is smooth for `-δ < t`. -/
theorem contMDiffAt_stretch {y : h.Double} (hy : -D.width < h.height y) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (D.stretch h) y := by
  by_cases hy' : h.height y < D.width
  · have hr : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (D.rounded h) y :=
      ((Real.contDiffAt_sqrt (D.rounded_arg_pos h y).ne').comp (h.height y)
        ((contDiff_id.pow 2).add D.contDiff_bump).contDiffAt).comp_contMDiffAt
          (h.contMDiff_height y)
    exact ((contMDiffAt_const.mul (hr.sub (h.contMDiff_height y)))).div₀
      (D.contMDiff_gradSq h y) (D.gradSq_pos h (abs_lt.2 ⟨hy, hy'⟩)).ne'
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h.contMDiff_height.continuous.continuousAt.eventually
      (lt_mem_nhds (show D.width / 2 < h.height y by linarith [D.width_pos]))] with z hz
    exact D.stretch_eq_zero h hz.le

/-- **The metric of the double.** -/
theorem exists_metric :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun y : h.Double =>
        TangentSpace (𝓡 4) y),
      ∀ y v w, g'.inner y v w = D.foldForm h y v w := by
  let P : (y : h.Double) → (EuclideanSpace ℝ (Fin 4)) →L[ℝ] (EuclideanSpace ℝ (Fin 4)) := fun y =>
      mfderiv (𝓡 4) (𝓡 4) h.proj y
  let T : (y : h.Double) → (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ := fun y => mvfderiv (𝓡 4) h.height y
  let B : h.Double → (EuclideanSpace ℝ (Fin 4)) →L[ℝ] (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ := fun y =>
      g.inner (h.proj y)
  let G₀ : (y : h.Double) → (EuclideanSpace ℝ (Fin 4)) →L[ℝ] (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
      fun y => (B y).bilinearComp (P y) (P y)
  let G : (y : h.Double) → (EuclideanSpace ℝ (Fin 4)) →L[ℝ] (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
      fun y =>
    G₀ y + D.foldWeight h y • (T y).smulRight (T y)
  have hG : ∀ y v w, G y v w = D.foldForm h y v w := fun y v w => rfl
  have hsmooth : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 4)) h.Double, ∀ z ∈ e.target,
      ContDiffAt ℝ ∞ (chartMetric (E := (EuclideanSpace ℝ (Fin 4))) (M := h.Double) G e) z := by
    intro e he z hz
    have hsymm : ∀ᶠ x in 𝓝 z, ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm x :=
      Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun x hx =>
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
          (e.open_target.mem_nhds hx)
    obtain ⟨hτ, hp⟩ := Riemannian.pullsBackNear_chartMetric_comap (E := (EuclideanSpace ℝ (Fin 4)))
        (N := h.Double) G₀
      g.inner he (chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) (h.proj (e.symm z))) hz
          (mem_chart_source _ _) isOpen_univ
      (mem_univ _) h.contMDiff_proj.contMDiffOn fun x _ v w => rfl
    have h₀ : ContDiffAt ℝ ∞ (chartMetric G₀ e) z := Riemannian.contDiffAt_of_pullsBackNear hτ
      ((Riemannian.contDiffOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin 4))
          _)).contDiffAt
        ((chartAt (EuclideanSpace ℝ (Fin 4)) (h.proj (e.symm z))).open_target.mem_nhds
          ((chartAt (EuclideanSpace ℝ (Fin 4)) _).map_source (mem_chart_source _ _)))) hp
    have hμ : ContDiffAt ℝ ∞ (fun x => D.foldWeight h (e.symm x)) z :=
      contMDiffAt_iff_contDiffAt.1 (((D.contMDiff_foldWeight h) _).comp z hsymm.self_of_nhds)
    have ht : ContDiffAt ℝ ∞ (fderiv ℝ (h.height ∘ e.symm)) z :=
      (contMDiffAt_iff_contDiffAt.1
        ((h.contMDiff_height _).comp z hsymm.self_of_nhds)).fderiv_right (m := ∞) (by simp)
    refine Riemannian.contDiffAt_clm_apply fun u => Riemannian.contDiffAt_clm_apply fun v => ?_
    refine (((h₀.clm_apply (g := fun _ => u) contDiffAt_const).clm_apply (g := fun _ => v)
        contDiffAt_const).add
      (hμ.mul ((ht.clm_apply (g := fun _ => u) contDiffAt_const).mul
        (ht.clm_apply (g := fun _ => v) contDiffAt_const)))).congr_of_eventuallyEq ?_
    filter_upwards [hsymm] with x hx
    have hc : fderiv ℝ (h.height ∘ e.symm) x =
        (T (e.symm x)).comp (mfderiv (𝓡 4) (𝓡 4) e.symm x) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp x (h.contMDiff_height.mdifferentiableAt (by simp))
        (hx.mdifferentiableAt (by simp))]
      rfl
    rw [hc]
    rfl
  obtain ⟨g', hg'⟩ := Riemannian.exists_metric_of_form (E := (EuclideanSpace ℝ (Fin 4))) (N :=
      h.Double) G
    (fun y v w => by
      show D.foldForm h y v w = D.foldForm h y w v
      rw [foldForm, foldForm, g.symm (h.proj y)]
      ring)
    (fun y v hv => D.foldForm_pos h y hv)
    hsmooth
  exact ⟨g', fun y v w => (hg' y v w).trans (hG y v w)⟩

/-- **Off `t = 0` the band map preserves orientation.** -/
theorem isPositiveBasis_bandMap {o : Orientation (𝓡 4) M} {R : Orientation (𝓡 4) h.Double}
    (hup : ∀ y, 0 < h.height y → R.PreservesAt o h.proj y)
    (hdown : ∀ y, h.height y < 0 → R.PreservesAt (-o) h.proj y)
    {y : h.Double} (hy : h.height y ≠ 0) (hy' : -D.width < h.height y)
    {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) y)} (hb : IsPositiveBasis R b)
    {b' : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (h.proj y))}
    (hb' : ∀ k, b' k = D.bandMap h y (b k)) : IsPositiveBasis o b' := by
  let A : TangentSpace (𝓡 4) y ≃ₗ[ℝ] TangentSpace (𝓡 4) (h.proj y) :=
    (show (EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)) from LinearEquiv.ofBijective
      (show (EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)) from (mfderiv (𝓡 4) (𝓡 4)
          h.proj y).toLinearMap)
      ⟨h.injective_mfderiv_proj hy, LinearMap.injective_iff_surjective.1
        (h.injective_mfderiv_proj hy)⟩)
  have hA : ∀ v, A v = mfderiv (𝓡 4) (𝓡 4) h.proj y v := fun v => rfl
  -- the image under the projection
  have himage : ∀ o' : Orientation (𝓡 4) M, R.PreservesAt o' h.proj y →
      IsPositiveBasis o' (b.map A) := by
    rintro o' ⟨B, hB, hBo⟩
    obtain rfl : B = A := LinearEquiv.ext fun v => hB v
    unfold IsPositiveBasis at hb ⊢
    rw [← hBo, ← hb]
    simp only [← Basis.orientation_map]
    rfl
  let u : TangentSpace (𝓡 4) (h.proj y) →ₗ[ℝ] ℝ :=
    (D.stretch h y • (mvfderiv (𝓡 4) h.height y).toLinearMap) ∘ₗ A.symm.toLinearMap
  have hdet : (b.map A).det b' = 1 + u (D.grad (h.proj y)) := by
    have : Module.Finite ℝ (TangentSpace (𝓡 4) (h.proj y)) :=
      inferInstanceAs (Module.Finite ℝ (EuclideanSpace ℝ (Fin 4)))
    rw [← LinearMap.det_id_add_smulRight u (D.grad (h.proj y)),
      show (⇑b' : Fin 4 → _) = ⇑((LinearMap.id : TangentSpace (𝓡 4) (h.proj y) →ₗ[ℝ] _) +
          u.smulRight (D.grad (h.proj y))) ∘ ⇑(b.map A)
        from funext fun k => by
          rw [hb', bandMap_apply, Function.comp_apply, Basis.map_apply]
          simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, u,
            LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
            LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
          rw [hA],
      Basis.det_comp, Basis.det_self, mul_one]
  have hval : 1 + u (D.grad (h.proj y)) = D.rounded h y / h.height y := by
    obtain ⟨w, hw⟩ := A.surjective (D.grad (h.proj y))
    have h2 := mvfderiv_proj h y w
    rw [← hA, hw, ← D.inner_grad] at h2
    change D.gradSq h y = _ at h2
    have hu : u (D.grad (h.proj y)) = D.stretch h y * mvfderiv (𝓡 4) h.height y w := by
      simp only [u, ← hw, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
    rw [hu, stretch]
    rcases eq_or_ne (D.gradSq h y) 0 with h0 | h0
    · have : D.width ≤ h.height y := by
        by_contra hlt
        exact (D.gradSq_pos h (abs_lt.2 ⟨hy', not_le.1 hlt⟩)).ne' h0
      rw [D.rounded_eq_abs h (le_trans (by linarith [D.width_pos]) (le_abs_self _)),
        abs_of_pos (lt_of_lt_of_le D.width_pos this), sub_self, mul_zero, zero_div, zero_mul,
        add_zero, div_self hy]
    · have hτ : mvfderiv (𝓡 4) h.height y w = D.gradSq h y / (2 * h.height y) := by
        rw [h2]; field_simp
      rw [hτ]
      field_simp
      ring
  have hr : 0 < D.rounded h y := Real.sqrt_pos.2 (D.rounded_arg_pos h y)
  rcases lt_or_gt_of_ne hy with hn | hq
  · have hneg := himage (-o) (hdown y hn)
    have hlt : (b.map A).det b' < 0 := by
      rw [hdet, hval]
      exact div_neg_of_pos_of_neg hr hn
    unfold IsPositiveBasis at hneg ⊢
    rcases Basis.orientation_eq_or_eq_neg (b.map A) b'.orientation with he | he
    · exfalso
      exact absurd ((Basis.orientation_eq_iff_det_pos (b.map A) b').1 he.symm) hlt.not_gt
    · have he' := congrArg (_root_.Orientation.reindex ℝ (TangentSpace (𝓡 4) (h.proj y))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)) he
      rw [_root_.Orientation.reindex_neg, ← Basis.orientation_reindex,
        ← Basis.orientation_reindex, hneg] at he'
      rw [he']
      exact neg_neg (o.toFun (h.proj y))
  · have hpos : IsPositiveBasis o (b.map A) := himage o (hup y hq)
    refine (isPositiveBasis_iff hpos).2 ((Basis.orientation_eq_iff_det_pos (b.map A) b').2 ?_).symm
    rw [hdet, hval]
    exact div_pos hr hq

end Manifold.SpincStructureFour.Existence.FoldData
