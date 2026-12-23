/-
Lemmas only: the areas of the components of a curve.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass

/-!
# The areas of the components

The areas of the components of a curve add up to its area
(`SkeinsOnBranes.NodalMap.area_eq_finsum_componentArea`).  So a curve whose components have area at
least `ħ` has area at least `ħ` times their number (`SkeinsOnBranes.NodalMap.card_mul_le_area`).
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {u : NodalMap E X}

open Classical in
/-- The pulled back form, replaced by zero off a clopen set, is continuous in charts. -/
theorem continuousInCharts_ite {D : Set u.carrier} (hD : IsClopen D) :
    Manifold.ContinuousInCharts (𝓡∂ 2) fun q =>
      if q ∈ D then Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun q else 0 := by
  have hσ := ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback
    u.contMDiff_toFun).continuousInCharts
  intro c v x hx
  by_cases h : x ∈ D
  · refine (hσ c v x hx).congr_of_eventuallyEq ?_ (by simp only [if_pos h]; rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.isOpen.mem_nhds h)] with y hy
    rw [if_pos hy]
    rfl
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (by simp only [if_neg h]; rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.compl.isOpen.mem_nhds h)] with y hy
    rw [if_neg hy]
    rfl

/-- **The area of a curve is the sum of the areas of its components**, each named by a point on
it. -/
theorem NodalMap.area_eq_finsum_componentArea {p : ConnectedComponents u.carrier → u.carrier}
    (hp : ∀ k, (p k : ConnectedComponents u.carrier) = k) :
    u.area σ = ∑ᶠ k, u.componentArea σ (p k) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  cases nonempty_fintype (ConnectedComponents u.carrier)
  let a : Set (ConnectedComponents u.carrier) → ℝ := fun T =>
    Manifold.integral (𝓡∂ 2) u.orientation fun q => if (q : ConnectedComponents u.carrier) ∈ T then
      Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun q else 0
  have hD : ∀ T : Set (ConnectedComponents u.carrier),
      IsClopen ((↑) ⁻¹' T : Set u.carrier) := fun T =>
    (isClopen_discrete T).preimage ConnectedComponents.continuous_coe
  have hadd : ∀ T T', Disjoint T T' → a (T ∪ T') = a T + a T' := fun T T' hT => by
    refine Eq.trans ?_ (Manifold.integral_add_of_continuousInCharts (𝓡∂ 2) u.orientation
      (continuousInCharts_ite (hD T)) (continuousInCharts_ite (hD T'))
      finrank_euclideanSpace_fin.symm)
    refine congrArg (Manifold.integral (𝓡∂ 2) u.orientation) (funext fun q => ?_)
    by_cases h : (q : ConnectedComponents u.carrier) ∈ T
    · simp [h, disjoint_left.1 hT h]
    · simp [h]
  have hone : ∀ k, a {k} = u.componentArea σ (p k) := fun k => by
    refine congrArg (Manifold.integral (𝓡∂ 2) u.orientation) (funext fun q => ?_)
    have hq : (q : ConnectedComponents u.carrier) = k ↔ q ∈ connectedComponent (p k) := by
      rw [← ConnectedComponents.coe_eq_coe', hp]
    simp only [mem_singleton_iff, hq]
  have ha : ∀ T : Finset (ConnectedComponents u.carrier),
      a T = ∑ k ∈ T, u.componentArea σ (p k) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have := hadd ∅ ∅ (disjoint_empty _)
      rw [union_self] at this
      rw [Finset.coe_empty, Finset.sum_empty]
      linarith
    | insert k T hk ih =>
      rw [Finset.coe_insert, insert_eq, hadd _ _ (disjoint_singleton_left.2 hk), hone, ih,
        Finset.sum_insert hk]
  rw [finsum_eq_sum_of_fintype, ← ha]
  simp [a, NodalMap.area]

/-- **A curve whose components have area at least `ħ` has area at least `ħ` times their number.** -/
theorem NodalMap.card_mul_le_area {ħ : ℝ} (h : ∀ p, ħ ≤ u.componentArea σ p) :
    Nat.card (ConnectedComponents u.carrier) * ħ ≤ u.area σ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  cases nonempty_fintype (ConnectedComponents u.carrier)
  obtain ⟨p, hp⟩ := (ConnectedComponents.surjective_coe (α := u.carrier)).hasRightInverse
  rw [area_eq_finsum_componentArea hp, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun k _ => h (p k)

/-- A curve with a point, whose components have area at least `ħ`, has area at least `ħ`. -/
theorem NodalMap.le_area [Nonempty u.carrier] {ħ : ℝ} (hħ : 0 ≤ ħ)
    (h : ∀ p, ħ ≤ u.componentArea σ p) : ħ ≤ u.area σ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  have hc : 1 ≤ Nat.card (ConnectedComponents u.carrier) := Nat.card_pos
  exact (le_mul_of_one_le_left hħ (by exact_mod_cast hc)).trans (card_mul_le_area h)

end SkeinsOnBranes
