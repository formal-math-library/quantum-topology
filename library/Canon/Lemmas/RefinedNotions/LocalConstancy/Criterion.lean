import Canon.FieldTheory.BV.ObservablesAlgebra
import Canon.FieldTheory.TranslationAction
import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Canon.Lemmas.FieldTheory.BV.CEDifferential
import Canon.Lemmas.FieldTheory.BV.Euclidean.Estimate

/-!
# Observables on a smaller ball up to exact ones

If the classical observables are locally constant on balls, a closed observable on a ball is, up to
an exact one, an observable on a given smaller ball; and an observable on the smaller ball tends to
zero on smooth arrays that tend to zero there with all derivatives.

## Main results

* `RefinedNotions.LocalConstancy.tendsto_apply`: the limit.
* `RefinedNotions.LocalConstancy.exists_eq_add_ceDifferential`: the observable on the smaller ball.
-/

open BVTheory PrefactorizationAlgebra Filter Set Metric TopologicalSpace
open scoped Topology

noncomputable section

namespace RefinedNotions.LocalConstancy

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- A functional with support in the power of a compact subset of an open set tends to zero on
smooth arrays that tend to zero there with all derivatives. -/
theorem tendsto_apply {k : ℕ} {F : Functional E k} (hF : IsDistribution F)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hFU : HasCompactSupportIn F U)
    {σ : ℕ → Kernel E k} (hσ : ∀ j, IsSmoothKernel (σ j))
    (hlim : ∀ L ⊆ univ.pi fun _ => U, IsCompact L → ∀ i,
      TendstoUniformlyOn (fun j x => iteratedFDeriv ℝ i (σ j) x) 0 atTop L) :
    Tendsto (fun j => F (σ j)) atTop (𝓝 0) := by
  obtain ⟨C, hCU, hC, hFC⟩ := hFU
  obtain ⟨L, hL, hLU, N, K, hK, hb⟩ := hF.exists_bound
    ((isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport F) hFC)
    (isOpen_set_pi finite_univ fun _ _ => hU) (hFC.trans (pi_mono fun _ _ => hCU))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h : ∀ᶠ j in atTop, ∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i (σ j) x‖ ≤ ε / (2 * (K + 1)) := by
    have hδ : 0 < ε / (2 * (K + 1)) := by positivity
    simp only [← Finset.mem_range_succ_iff]
    refine (Finset.eventually_all _).2 fun i _ => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim L hLU hL i) _ hδ] with j hj x hx
    have := hj x hx
    rw [Pi.zero_apply, dist_zero_left] at this
    exact this.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  refine ⟨N₀, fun j hj => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  refine (hb (σ j) (hσ j) _ (by positivity) (hN₀ j hj)).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- If classical observables are locally constant on balls, every closed observable on a ball is, up
to an exact one, an observable on a given smaller ball. -/
theorem exists_eq_add_ceDifferential {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}
    {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} (hF : T.IsObservablesAlgebra F e)
    (hloc : F.IsLocallyConstantOnBalls) {c c' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : ball c r ⊆ ball c' r') {q p : ℤ} (hq : q + 1 = p) {O : Jet T.bundle}
    (hO : IsClassicalObservable (ball c' r') p O) (hdO : T.ceDifferential O = 0) :
    ∃ O' P, IsClassicalObservable (ball c r) p O' ∧ IsClassicalObservable (ball c' r') q P ∧
      O = O' + T.ceDifferential P := by
  subst hq
  obtain ⟨y, rfl⟩ := (hF.range_eq ⟨_, isOpen_ball⟩ _).superset hO
  obtain ⟨x', y', -, hxy⟩ := (CochainComplex.quasiIso_iff_relativeBoundary _).1
    (hloc c c' r r' hr hr' h) q _ _ _ rfl rfl rfl 0 y (map_zero _) (by
      rw [map_zero, zero_add]
      exact hF.injective _ _ ((hF.map_d _ _ _).trans (hdO.trans (map_zero _).symm)))
  refine ⟨_, _, (hF.range_eq ⟨_, isOpen_ball⟩ _).subset ⟨x', rfl⟩,
    (hF.range_eq ⟨_, isOpen_ball⟩ q).subset ⟨y', rfl⟩, ?_⟩
  rw [← hxy, map_add]
  exact congrArg₂ (· + ·) (hF.map_extend _ _ x') (hF.map_d _ _ y')

end RefinedNotions.LocalConstancy
