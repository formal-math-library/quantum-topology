/-
The differential data of a projection read in a parametrisation of the surface.
-/
import Canon.SurfaceKnot.StateSum
import Canon.Lemmas.SurfaceKnot.Coordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The projection in a parametrisation

The differential data of the projection of a surface-knot at a point are defined in the chart at
that point.  Here they are read off from any map `Ψ` of the plane to the surface that is smooth at
`q` and has injective differential there.

## Main results

* `SurfaceKnot.shadowDeriv_comp_chartDeriv`, `SurfaceKnot.shadowHessian_comp_chartDeriv`: the
  first and second derivative.
* `SurfaceKnot.normal_eq_smul_cross₃`: the normal.
* `SurfaceKnot.exists_curve_nearby`: nearby points as the images of curves.
* `SurfaceKnot.injective_shadowDeriv_iff`, `SurfaceKnot.isWhitneyUmbrella_of_parametrisation`:
  immersion and umbrellas.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
  [CompactSpace M] [T2Space M] (K : SurfaceKnot M)

/-- A map of the plane to a surface in the chart at the image of a point. -/
def chartRead (Ψ : ℝ × ℝ → M) (q : ℝ × ℝ) : ℝ × ℝ → E2 := extChartAt (𝓡 2) (Ψ q) ∘ Ψ

/-- The differential of a map of the plane to a surface in the chart at the image of the point. -/
def chartDeriv (Ψ : ℝ × ℝ → M) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] E2 := fderiv ℝ (chartRead Ψ q) q

/-- The determinant of a linear map of the plane to the model plane. -/
def planeDet (T : ℝ × ℝ →L[ℝ] E2) : ℝ := T (1, 0) 0 * T (0, 1) 1 - T (1, 0) 1 * T (0, 1) 0

variable {Ψ : ℝ × ℝ → M} {q : ℝ × ℝ}

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] in
theorem contDiffAt_chartRead (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ q) :
    ContDiffAt ℝ ∞ (chartRead Ψ q) q :=
  contMDiffAt_iff_contDiffAt.1 (contMDiffAt_extChartAt.comp q hΨ)

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] in
theorem hasFDerivAt_chartRead (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ q) :
    HasFDerivAt (chartRead Ψ q) (chartDeriv Ψ q) q :=
  ((contDiffAt_chartRead hΨ).differentiableAt (by simp)).hasFDerivAt

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] in
theorem mfderiv_eq_chartDeriv (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ q) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) Ψ q : ℝ × ℝ →L[ℝ] E2) = chartDeriv Ψ q := by
  simp [mfderiv, hΨ.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0), writtenInExtChartAt,
    Function.comp_def, chartDeriv, chartRead]
  rfl

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] in
/-- Near the point the parametrised map is the chart map of the parametrisation. -/
theorem eventually_comp_eq {β : Type*} (f : M → β) (hΨ : ContinuousAt Ψ q) :
    f ∘ Ψ =ᶠ[𝓝 q] (f ∘ (extChartAt (𝓡 2) (Ψ q)).symm) ∘ chartRead Ψ q := by
  filter_upwards [hΨ.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 2) (Ψ q))] with x hx
  simp only [Function.comp_apply, chartRead, (extChartAt (𝓡 2) (Ψ q)).left_inv hx]

theorem contDiffAt_localShadow (a : M) :
    ContDiffAt ℝ ∞ (K.localShadow a) (extChartAt (𝓡 2) a a) := by
  have h : ContDiffOn ℝ ∞ (K.toFun ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a).target :=
    (K.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  have := (projection.contDiff.comp_contDiffOn h).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a))
  exact this

variable (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ q)
include hΨ

theorem hasFDerivAt_shadow_comp :
    HasFDerivAt (K.shadow ∘ Ψ) ((K.shadowDeriv (Ψ q)).comp (chartDeriv Ψ q)) q := by
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (eventually_comp_eq K.shadow hΨ.continuousAt)
  exact ((K.contDiffAt_localShadow (Ψ q)).differentiableAt (by simp)).hasFDerivAt.comp q
    (hasFDerivAt_chartRead hΨ)

/-- The differential of the projection in a parametrisation. -/
theorem shadowDeriv_comp_chartDeriv :
    (K.shadowDeriv (Ψ q)).comp (chartDeriv Ψ q) = fderiv ℝ (K.shadow ∘ Ψ) q :=
  (K.hasFDerivAt_shadow_comp hΨ).fderiv.symm

theorem shadowDeriv_chartDeriv_apply (x : ℝ × ℝ) :
    K.shadowDeriv (Ψ q) (chartDeriv Ψ q x) = fderiv ℝ (K.shadow ∘ Ψ) q x := by
  rw [← K.shadowDeriv_comp_chartDeriv hΨ]
  rfl

/-- The second differential of the projection in a parametrisation, up to the image of the
first. -/
theorem shadowHessian_comp_chartDeriv (x y : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (K.shadow ∘ Ψ)) q x y =
      K.shadowHessian (Ψ q) (chartDeriv Ψ q x) (chartDeriv Ψ q y) +
        K.shadowDeriv (Ψ q) (fderiv ℝ (fderiv ℝ (chartRead Ψ q)) q x y) := by
  set g := K.localShadow (Ψ q) with hg
  set h := chartRead Ψ q with hh
  have hhs := contDiffAt_chartRead hΨ
  have hgs : ContDiffAt ℝ ∞ g (h q) := K.contDiffAt_localShadow (Ψ q)
  have hev : fderiv ℝ (K.shadow ∘ Ψ) =ᶠ[𝓝 q] fun p => (fderiv ℝ g (h p)).comp (fderiv ℝ h p) := by
    filter_upwards [(eventually_comp_eq K.shadow hΨ.continuousAt).eventuallyEq_nhds,
      (hhs.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      hhs.continuousAt.eventually
        ((hgs.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).eventually (by simp))]
      with p hp hp' hp''
    rw [hp.fderiv_eq]
    exact fderiv_comp p (hp''.differentiableAt (by simp)) (hp'.differentiableAt (by simp))
  have h1 : HasFDerivAt (fun p => fderiv ℝ g (h p))
      ((fderiv ℝ (fderiv ℝ g) (h q)).comp (fderiv ℝ h q)) q :=
    (((hgs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).comp q
      (hhs.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) q) q :=
    ((hhs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  rw [hev.fderiv_eq, (h1.clm_comp h2).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]
  rfl

omit hΨ in
theorem planeDet_ne_zero {T : ℝ × ℝ →L[ℝ] E2} (hT : Function.Injective T) : planeDet T ≠ 0 := by
  intro h
  have h0 : ∀ p r : ℝ, p * T (1, 0) 0 + r * T (0, 1) 0 = 0 → p * T (1, 0) 1 + r * T (0, 1) 1 = 0 →
      p = 0 ∧ r = 0 := fun p r h1 h2 => by
    have : T (p, r) = 0 := by
      rw [show ((p, r) : ℝ × ℝ) = p • ((1 : ℝ), (0 : ℝ)) + r • ((0 : ℝ), (1 : ℝ)) by simp, map_add,
        map_smul, map_smul]
      ext i
      fin_cases i <;> simp [h1, h2]
    exact Prod.mk_eq_zero.1 (hT (this.trans (map_zero T).symm))
  simp only [planeDet] at h
  obtain ⟨a, b⟩ := h0 (T (0, 1) 1) (-T (1, 0) 1) (by linarith) (by ring)
  obtain ⟨c, d⟩ := h0 (T (0, 1) 0) (-T (1, 0) 0) (by ring) (by linarith)
  exact one_ne_zero (h0 1 0 (by simp [neg_eq_zero.1 d]) (by simp [neg_eq_zero.1 b])).1

omit hΨ in
theorem bijective_of_injective {T : ℝ × ℝ →L[ℝ] E2} (hT : Function.Injective T) :
    Function.Bijective T :=
  ⟨hT, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (T : ℝ × ℝ →ₗ[ℝ] E2))
    (by simp)).1 hT⟩

open Classical in
/-- The sign that says whether the coordinates of the chart at the point are positive. -/
def chartSign (a : M) : ℝ :=
  if _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a) (finCongr finrank_euclideanSpace_fin)
      (K.orientation.toFun a) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  then 1 else -1

omit hΨ in
theorem normal_eq_chartSign_smul (a : M) :
    K.normal a = K.chartSign a • cross₃ (K.shadowDeriv a (EuclideanSpace.single 0 1))
      (K.shadowDeriv a (EuclideanSpace.single 1 1)) := rfl

/-- The normal in a parametrisation: the cross product of the partial derivatives, with the sign
of the chart and of the change of coordinates. -/
theorem normal_eq_smul_cross₃ (hT : Function.Injective (chartDeriv Ψ q)) :
    K.normal (Ψ q) = (K.chartSign (Ψ q) / planeDet (chartDeriv Ψ q)) •
      cross₃ (fderiv ℝ (K.shadow ∘ Ψ) q (1, 0)) (fderiv ℝ (K.shadow ∘ Ψ) q (0, 1)) := by
  have hd := planeDet_ne_zero hT
  set T := chartDeriv Ψ q
  have key : ∀ x, fderiv ℝ (K.shadow ∘ Ψ) q x =
      T x 0 • K.shadowDeriv (Ψ q) (EuclideanSpace.single 0 1) +
        T x 1 • K.shadowDeriv (Ψ q) (EuclideanSpace.single 1 1) := fun x => by
    rw [← K.shadowDeriv_chartDeriv_apply hΨ x, ← map_smul, ← map_smul, ← map_add,
      ← E2.eq_sum_single]
  rw [key, key, cross₃_combination, normal_eq_chartSign_smul, smul_smul,
    show planeDet T = T (1, 0) 0 * T (0, 1) 1 - T (1, 0) 1 * T (0, 1) 0 from rfl] at *
  rw [div_mul_cancel₀ _ hd]

/-- The projection is an immersion exactly where the parametrised projection is one. -/
theorem injective_shadowDeriv_iff (hT : Function.Injective (chartDeriv Ψ q)) :
    Function.Injective (K.shadowDeriv (Ψ q)) ↔
      Function.Injective (fderiv ℝ (K.shadow ∘ Ψ) q) := by
  rw [← K.shadowDeriv_comp_chartDeriv hΨ, ContinuousLinearMap.coe_comp]
  exact (Function.Injective.of_comp_iff' _ (bijective_of_injective hT)).symm

/-- An umbrella of the parametrised projection is one of the projection. -/
theorem isWhitneyUmbrella_of_parametrisation (x y : ℝ × ℝ)
    (hx : fderiv ℝ (K.shadow ∘ Ψ) q x = 0)
    (hli : ∀ a b : ℝ, LinearIndependent ℝ ![fderiv ℝ (K.shadow ∘ Ψ) q y,
      fderiv ℝ (fderiv ℝ (K.shadow ∘ Ψ)) q x x + a • fderiv ℝ (K.shadow ∘ Ψ) q y,
      fderiv ℝ (fderiv ℝ (K.shadow ∘ Ψ)) q x y + b • fderiv ℝ (K.shadow ∘ Ψ) q y])
    (hxy : ∀ z : E2, ∃ r s : ℝ, z = chartDeriv Ψ q (r • x + s • y)) :
    K.IsWhitneyUmbrella (Ψ q) := by
  set D := K.shadowDeriv (Ψ q)
  set T := chartDeriv Ψ q
  have hD : ∀ z, D (T z) = fderiv ℝ (K.shadow ∘ Ψ) q z := K.shadowDeriv_chartDeriv_apply hΨ
  have key : ∀ w, ∃ a : ℝ, D w = a • fderiv ℝ (K.shadow ∘ Ψ) q y := fun w => by
    obtain ⟨r, s, rfl⟩ := hxy w
    exact ⟨s, by rw [hD, map_add, map_smul, map_smul, hx, smul_zero, zero_add]⟩
  obtain ⟨a, ha⟩ := key (fderiv ℝ (fderiv ℝ (chartRead Ψ q)) q x x)
  obtain ⟨b, hb⟩ := key (fderiv ℝ (fderiv ℝ (chartRead Ψ q)) q x y)
  refine ⟨T x, T y, (hD x).trans hx, ?_⟩
  rw [hD y]
  have h1 := K.shadowHessian_comp_chartDeriv hΨ x x
  have h2 := K.shadowHessian_comp_chartDeriv hΨ x y
  have e1 : K.shadowHessian (Ψ q) (T x) (T x) = fderiv ℝ (fderiv ℝ (K.shadow ∘ Ψ)) q x x +
      (-a) • fderiv ℝ (K.shadow ∘ Ψ) q y := by
    rw [h1, show D _ = _ from ha, neg_smul]; abel
  have e2 : K.shadowHessian (Ψ q) (T x) (T y) = fderiv ℝ (fderiv ℝ (K.shadow ∘ Ψ)) q x y +
      (-b) • fderiv ℝ (K.shadow ∘ Ψ) q y := by
    rw [h2, show D _ = _ from hb, neg_smul]; abel
  rw [e1, e2]
  exact hli _ _

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] in
/-- Short straight segments in the chart at a point are images of curves in the plane. -/
theorem exists_curve_nearby (hT : Function.Injective (chartDeriv Ψ q)) (x : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧ HasDerivAt γ x 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), nearby (Ψ q) (chartDeriv Ψ q x) s = Ψ (γ s) := by
  set T : (ℝ × ℝ) ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective (chartDeriv Ψ q : ℝ × ℝ →ₗ[ℝ] E2)
      (bijective_of_injective hT)).toContinuousLinearEquiv with hTdef
  have hh : HasStrictFDerivAt (chartRead Ψ q) (T : ℝ × ℝ →L[ℝ] E2) q :=
    (contDiffAt_chartRead hΨ).hasStrictFDerivAt' ((hasFDerivAt_chartRead hΨ).congr_fderiv rfl)
      (by simp)
  set g := hh.localInverse (chartRead Ψ q) T q with hgdef
  set c := chartRead Ψ q q with hc
  have hline : HasDerivAt (fun s : ℝ => c + s • T x) (T x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T x)).const_add c
  have hg0 : g c = q := hh.localInverse_apply_image
  have hg : HasFDerivAt g (T.symm : E2 →L[ℝ] ℝ × ℝ) (c + (0 : ℝ) • T x) := by
    simpa using hh.to_localInverse.hasFDerivAt
  refine ⟨fun s => g (c + s • T x), by simp [hg0],
    (hg.comp_hasDerivAt (0 : ℝ) hline).congr_deriv (T.symm_apply_apply x), ?_⟩
  have hlim : Tendsto (fun s : ℝ => c + s • T x) (𝓝 0) (𝓝 c) := by
    have := hline.continuousAt.tendsto
    simpa using this
  have hsrc : ∀ᶠ s : ℝ in 𝓝 0, Ψ (g (c + s • T x)) ∈ (extChartAt (𝓡 2) (Ψ q)).source :=
    (hΨ.continuousAt.tendsto.comp (hh.localInverse_tendsto.comp hlim)).eventually
      (extChartAt_source_mem_nhds (I := 𝓡 2) (Ψ q))
  filter_upwards [hlim.eventually hh.eventually_right_inverse, hsrc] with s hs hs'
  have h := (extChartAt (𝓡 2) (Ψ q)).left_inv hs'
  rw [show extChartAt (𝓡 2) (Ψ q) (Ψ (g (c + s • T x))) = c + s • T x from hs] at h
  exact h

end SurfaceKnot
