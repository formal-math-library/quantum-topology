/-
The derivatives of the scalar curvature of kappa solutions, bounded through compactness.
-/
import Canon.Lemmas.Riemannian.Global.Scaling
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Harnack.KappaSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Precompactness
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.Harnack

/-!
# Derivative bounds of three-dimensional kappa solutions

Up to parabolic scaling and a shift of time the scalar curvature at a given point of space-time is
one, and then by precompactness its gradient and its rate of change range over a bounded set.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_scal_eq_one`: the normalising solution, with
  the gradient and rate of change of its scalar curvature.
* `Riemannian.KappaSolutions.exists_derivative_bounds`: `|∇R|² ≤ C R³` and `|∂R/∂t| ≤ C R²`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

namespace Riemannian.KappaSolutions

/-- **Normalisation.** With `c = R(x, t)` the solution `c g(t + ·/c)` has scalar curvature one at
`(x, 0)`, and there `|∇R|²` and `∂R/∂t` are those of `g` at `(x, t)` divided by `c³` and `c²`. -/
theorem IsKappaSolution.exists_scal_eq_one {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
    [BorelSpace M] {κ : ℝ}
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} (h : IsKappaSolution κ g) {t : ℝ} (ht : t ≤ 0) {x : M}
    {c : ℝ} (hc : 0 < c) (hx : Global.scal (g t) x = c) :
    ∃ h' : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      IsKappaSolution κ h' ∧ Global.scal (h' 0) x = 1 ∧
      Global.gradInner (h' 0) (Global.scal (h' 0)) (Global.scal (h' 0)) x =
        Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) x / c ^ 3 ∧
      Global.lap (h' 0) (Global.scal (h' 0)) x + 2 * Global.ricNormSq (h' 0) x =
        (Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x) / c ^ 2 := by
  set g' := fun s => g (s + t)
  have hg' : IsKappaSolution κ g' := h.comp_add ht
  have h0 : g' 0 = g t := by simp only [g', zero_add]
  have hscal : ∀ s, Global.scal (scaleMetric (g' (s / c)) c) =
      fun y => c⁻¹ * Global.scal (g' (s / c)) y := fun s =>
    funext fun y => Global.scal_scaleMetric hc y
  refine ⟨fun s => scaleMetric (g' (s / c)) c, hg'.rescale hc, ?_, ?_, ?_⟩
  · rw [hscal, zero_div, h0]
    simp [hx, hc.ne']
  · have hscal₀ := hscal 0
    simp only [zero_div, h0] at hscal₀ ⊢
    rw [Global.gradInner_scaleMetric _ hc, hscal₀,
      Global.gradInner_const_mul_self _ (Global.contMDiff_scal (g t))]
    field_simp
  · have hd := ((hg'.flow.hasDerivWithinAt_scal (mem_Iic.2 le_rfl) x).comp_of_eq (0 : ℝ)
      ((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).div_const c)
      (fun s hs => mem_Iic.2 (div_nonpos_of_nonpos_of_nonneg hs hc.le)) (by simp)).const_mul c⁻¹
    have hr := (hg'.rescale hc).flow.hasDerivWithinAt_scal (mem_Iic.2 le_rfl) x
    simp only [hscal] at hr ⊢
    have := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hr hd
    simp only [zero_div, h0] at this ⊢
    rw [this]
    ring

/-- **Derivative bounds.** If pointed kappa solutions are precompact then for one constant
`|∇R|² ≤ C R³` and `|∂R/∂t| ≤ C R²` on every oriented connected one of dimension three. -/
theorem exists_derivative_bounds {κ : ℝ} (hpre : HasPrecompactness.{u} κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)),
      IsKappaSolution κ g → Manifold.IsOrientableB (𝓡 3) M → ∀ t ≤ 0, ∀ x,
        Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) x ≤
            C * Global.scal (g t) x ^ 3 ∧
          |Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x| ≤
            C * Global.scal (g t) x ^ 2 := by
  by_contra! hno
  choose M iT iT2 iC iCh iM iMS iB g hg hor t ht x hbad using
    fun k : ℕ => hno (k + 1) (by positivity)
  have hR : ∀ k, 0 < Global.scal (g k (t k)) (x k) := fun k => (hg k).scal_pos_of_le_three le_rfl
    (ht k) (x k)
  choose g' hg' h1 hgrad hrate using fun k => (hg k).exists_scal_eq_one (ht k) (hR k) rfl
  obtain ⟨φ, H, _, _, _, _, _, _, _, h, p, F, hφ, -, -, hF⟩ := hpre M g' x hg' hor h1
  have hbase : ∀ᶠ i in atTop, F i p = x (φ i) := hF.base
  have e1 := (hF.tendsto_gradInner_scal p).congr' (hbase.mono fun i hi => by rw [hi])
  have e2 := (hF.tendsto_lap_scal_add p).congr' (hbase.mono fun i hi => by rw [hi])
  obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ i in atTop,
      Global.gradInner (g' (φ i) 0) (Global.scal (g' (φ i) 0)) (Global.scal (g' (φ i) 0))
          (x (φ i)) ≤ a ∧
        |Global.lap (g' (φ i) 0) (Global.scal (g' (φ i) 0)) (x (φ i)) +
          2 * Global.ricNormSq (g' (φ i) 0) (x (φ i))| ≤ a :=
    ⟨_, (e1.eventually (Iic_mem_nhds ((le_max_left _ _).trans_lt (lt_add_one (max _ _))))).and
      (e2.abs.eventually (Iic_mem_nhds ((le_max_right _ _).trans_lt (lt_add_one (max _ _)))))⟩
  obtain ⟨i, hi, hia⟩ := (ha.and (eventually_ge_atTop ⌈a⌉₊)).exists
  have hk : a ≤ ((φ i : ℕ) : ℝ) + 1 :=
    (Nat.le_ceil a).trans ((Nat.cast_le.2 (hia.trans hφ.le_apply)).trans (le_add_of_nonneg_right
      zero_le_one))
  rw [hgrad, hrate, div_le_iff₀ (pow_pos (hR _) 3), abs_div,
    abs_of_pos (pow_pos (hR _) 2), div_le_iff₀ (pow_pos (hR _) 2)] at hi
  exact (hbad (φ i) (hi.1.trans (mul_le_mul_of_nonneg_right hk (pow_nonneg (hR _).le 3)))).not_ge
    (hi.2.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _)))

end Riemannian.KappaSolutions
