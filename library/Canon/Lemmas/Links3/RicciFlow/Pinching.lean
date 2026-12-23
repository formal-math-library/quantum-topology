/-
Hamilton–Ivey pinching in terms of the Ricci tensor.
-/
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Published3.RicciFlow.Pinching

/-!
# Pinching in terms of the Ricci tensor

In dimension three `-2 K` of a plane is the number `2 Ric(w, w) / g(w, w) - R` of its normal `w`.

* `Published3.RicciFlow.hamiltonIveyBound_eq`: the lower bound.
* `Published3.RicciFlow.isPinchedAt_iff`, `isPinched_iff`: the pinching of
  `Published3.RicciFlow.IsPinched` in terms of these numbers.
-/

open scoped Manifold ContDiff
open Bundle Module Riemannian.Coord

namespace Published3.RicciFlow

open _root_.Riemannian (IsMetricOn sectionalCurvature)
open _root_.Riemannian.HamiltonIvey (defect)

/-- The lower bound for the scalar curvature. -/
theorem hamiltonIveyBound_eq : hamiltonIveyBound = _root_.Riemannian.HamiltonIvey.bound := rfl

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3} {t : ℝ}

/-- The normal of a plane gives its sectional curvature. -/
private theorem exists_defect_eq (hg : IsMetricOn g U) (hy : y ∈ U) {u v : Space 3}
    (huv : LinearIndependent ℝ ![u, v]) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ defect g y w = -2 * sectionalCurvature g y u v := by
  obtain ⟨p, q, hp, hq, hpq, hsame⟩ := hg.exists_orthonormal_pair hy huv
  rw [← hsame g U hg hy]
  have h3 : finrank ℝ (Space 3) = 3 := by simp
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (g y p : Space 3 →L[ℝ] ℝ).toLinearMap.prod (g y q : Space 3 →L[ℝ] ℝ).toLinearMap)
      (by simp [h3]))
  obtain ⟨hpr, hqr⟩ : g y p r = 0 ∧ g y q r = 0 := by simpa [Prod.ext_iff] using hr
  have hli : LinearIndependent ℝ ![p, q, r] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun x => g y x p) hc
    have h1 := congrArg (fun x => g y x q) hc
    have h2 := congrArg (fun x => g y x r) hc
    simp [Fin.sum_univ_three, hp, hq, hpq, hpr, hqr, hg.symm y q p, hg.symm y r p, hg.symm y r q,
      (hg.pos y hy r hr0).ne'] at h0 h1 h2
    fin_cases i <;> assumption
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h3]) with hb
  have hbo : ∀ i j, i ≠ j → g y (b i) (b j) = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [hb] at hij ⊢ <;>
      simp [hpq, hpr, hqr, hg.symm y q p, hg.symm y r p, hg.symm y r q]
  refine ⟨fun i => b 2 i, fun h0 => hr0 (by ext i; simpa [hb] using congrFun h0 i), ?_⟩
  rw [_root_.Riemannian.HamiltonIvey.defect_eq hg hy b hbo]
  simp [hb]

/-- Pinching at a point in terms of the Ricci tensor. -/
theorem isPinchedAt_iff (hg : IsMetricOn g U) (hy : y ∈ U) :
    IsPinchedAt g t y ↔ _root_.Riemannian.HamiltonIvey.IsPinchedIn g y t := by
  rw [IsPinchedAt, _root_.Riemannian.HamiltonIvey.IsPinchedIn, hamiltonIveyBound_eq,
    ← scal_eq_scalarCurvature hg hy, one_div]
  refine and_congr_right fun _ => ⟨fun h w hw hX => ?_, fun h u v huv hX => ?_⟩
  · obtain ⟨b, hb, hbo⟩ := _root_.Riemannian.HamiltonIvey.exists_orthogonal_basis_last hg hy
      (v := WithLp.toLp 2 w) fun h0 => hw (by simpa using h0)
    have hdef := _root_.Riemannian.HamiltonIvey.defect_eq hg hy b hbo
    rw [hb] at hdef
    change defect g y w = _ at hdef
    rw [hdef] at hX ⊢
    exact h _ _ (_root_.Riemannian.HamiltonIvey.linearIndependent_pair b) hX
  · obtain ⟨w, hw, he⟩ := exists_defect_eq hg hy huv
    rw [← he] at hX ⊢
    exact h w hw hX

/-- Pinching of a Riemannian metric in terms of the Ricci tensor. -/
theorem isPinched_iff {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)} :
    IsPinched h t ↔ _root_.Riemannian.HamiltonIvey.IsPinched h t := by
  have key (x : M) := isPinchedAt_iff (t := t)
    (_root_.Riemannian.isMetricOn_chartMetric h (chart_mem_atlas (Space 3) x))
    ((chartAt (Space 3) x).map_source (mem_chart_source _ x))
  exact ⟨fun hp => _root_.Riemannian.HamiltonIvey.isPinched_of_chart fun x =>
      ⟨chartAt (Space 3) x, chart_mem_atlas _ x, mem_chart_source _ x, (key x).1 (hp x)⟩,
    fun hp x => (key x).2 (hp.isPinchedIn (chart_mem_atlas _ x) (mem_chart_source _ x))⟩

end Published3.RicciFlow
