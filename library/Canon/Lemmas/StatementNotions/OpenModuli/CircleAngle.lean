/-
Angles of families of maps to the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Topology.Homotopy.Lifting

/-!
# Angles of families of maps to the circle

A smooth family over a vector space of maps to the circle, one member of which is constant, has a
smooth angle.

## Main results

* `StatementNotions.OpenModuli.contMDiff_of_circleExp`, `StatementNotions.OpenModuli.exists_angle`.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z]

/-- A continuous angle of a smooth map to the circle is smooth. -/
theorem contMDiff_of_circleExp {u : Z → ℝ} (hu : Continuous u)
    (h : ContMDiff J (𝓡 1) ∞ fun z => Circle.exp (u z)) : ContMDiff J 𝓘(ℝ) ∞ u := fun z => by
  have hz := isLocalDiffeomorph_circleExp (n := ∞) (u z)
  refine (hz.localInverse_contMDiffAt.comp z (h z)).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuousAt.preimage_mem_nhds
    (hz.localInverse.open_target.mem_nhds hz.localInverse_mem_target)] with z' hz'
  exact (hz.localInverse_left_inv hz').symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A family of maps to the circle which begins with the constant map has an angle which begins
with zero; the angle vanishes at the points that the family never moves. -/
theorem exists_angle {r : P × Z → Circle} (hr : ContMDiff (𝓘(ℝ, P).prod J) (𝓡 1) ∞ r) {p₀ : P}
    (h0 : ∀ z, r (p₀, z) = 1) :
    ∃ u : P × Z → ℝ, ContMDiff (𝓘(ℝ, P).prod J) 𝓘(ℝ) ∞ u ∧ (∀ w, Circle.exp (u w) = r w) ∧
      (∀ z, u (p₀, z) = 0) ∧ ∀ z, (∀ p, r (p, z) = 1) → ∀ p, u (p, z) = 0 := by
  have hc := Circle.isCoveringMap_exp
  let h : C(unitInterval × (P × Z), Circle) :=
    ⟨fun a => r (p₀ + (a.1 : ℝ) • (a.2.1 - p₀), a.2.2), hr.continuous.comp (by fun_prop)⟩
  let f : C(P × Z, ℝ) := ⟨fun _ => 0, continuous_const⟩
  have hh : ∀ a, h (0, a) = Circle.exp (f a) := fun a => by
    show r (p₀ + ((0 : unitInterval) : ℝ) • (a.1 - p₀), a.2) = Circle.exp 0
    simp [h0]
  set L := hc.liftHomotopy h f hh with hL
  have hLlift : ∀ a, Circle.exp (L a) = h a := fun a => congrFun (hc.liftHomotopy_lifts h f hh) a
  have hL0 : ∀ w, L (0, w) = 0 := fun w => hc.liftHomotopy_zero h f hh w
  have hconst : ∀ w : P × Z, (∀ s : unitInterval, h (s, w) = 1) → L (1, w) = 0 := fun w hw => by
    have hcont : Continuous fun s : unitInterval => L (s, w) :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    have h1 : (fun s : unitInterval => L (s, w)) = fun _ => 0 :=
      hc.eq_of_comp_eq hcont continuous_const (funext fun s => by
        show Circle.exp (L (s, w)) = Circle.exp 0
        rw [hLlift, hw, Circle.exp_zero]) 0 (hL0 w)
    exact congrFun h1 1
  have hexp : ∀ w, Circle.exp (L (1, w)) = r w := fun w => by
    rw [hLlift]
    show r (p₀ + ((1 : unitInterval) : ℝ) • (w.1 - p₀), w.2) = r w
    simp
  refine ⟨fun w => L (1, w), contMDiff_of_circleExp
    (L.continuous.comp (continuous_const.prodMk continuous_id)) (by rwa [funext hexp]), hexp,
    fun z => hconst _ fun s => ?_, fun z hz p => hconst _ fun s => hz _⟩
  show r (p₀ + (s : ℝ) • (p₀ - p₀), z) = 1
  simp [h0]

end StatementNotions.OpenModuli
