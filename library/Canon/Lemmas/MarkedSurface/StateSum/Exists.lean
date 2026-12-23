/-
The value of curve diagrams along the relations of the skein algebra is a state sum.
-/
import Canon.Lemmas.MarkedSurface.StateSum.ValueSphere
import Canon.Lemmas.MarkedSurface.StateSum.ValueUnique

/-!
# Existence of a state sum

Every curve diagram has a value along the relations of the skein algebra, and only one, as long
as no loop bounds both a disc without marked points and a disc with exactly one marked point.
The function `MarkedSurface.stateValue` which picks the value of each diagram therefore
satisfies every relation of a state sum.  On a marked surface such a loop exists only on a
component that is a sphere with exactly one marked point.

## Main results

* `MarkedSurface.stateValue_eq_of_isStateValue`: the chosen value of a diagram is its value.
* `MarkedSurface.isStateSum_stateValue`: the chosen values form a state sum.
* `MarkedSurface.IsLoopRemoval.false_of_empty_of_singleton`: on a marked surface no component of
  which is a sphere with exactly one marked point, no loop is removed both with a disc without
  marked points and with a disc with exactly one marked point.
* `MarkedSurface.exists_isStateSum`: such a marked surface has a state sum.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- The chosen value of a curve diagram is any of its values, when values are unique: when no
loop is removed from a curve diagram both with a disc without marked points and with a disc with
exactly one marked point. -/
theorem stateValue_eq_of_isStateValue (hM : IsClosed M)
    (hclash : ∀ (K K' : Set S) (p : S), IsCurveDiagram M K → IsCurveDiagram M K' →
      IsLoopRemoval M K K' ∅ → IsLoopRemoval M K K' {p} → False)
    {K : Set S} {v : StateModule M} (h : IsStateValue M K v) : stateValue M K = v :=
  IsStateValue.unique hM hclash (isStateValue_stateValue h) h

/-- **The values of the curve diagrams form a state sum**, on a Hausdorff space with a closed
set of marked points on which no loop is removed from a curve diagram both with a disc without
marked points and with a disc with exactly one marked point: every relation of a state sum is
one of the rules by which values are made, read for the unique value. -/
theorem isStateSum_stateValue (hM : IsClosed M)
    (hclash : ∀ (K K' : Set S) (p : S), IsCurveDiagram M K → IsCurveDiagram M K' →
      IsLoopRemoval M K K' ∅ → IsLoopRemoval M K K' {p} → False) :
    IsStateSum M (stateValue M) where
  isotopy K K' hK hK' hKK' := by
    obtain ⟨v, hv⟩ := hK.exists_isStateValue hM
    rw [stateValue_eq_of_isStateValue hM hclash hv,
      stateValue_eq_of_isStateValue hM hclash (hv.of_ambientIsotopic hKK')]
  resolution K K₁ K₂ p hK hK₁ hK₂ h := by
    obtain ⟨v₁, hv₁⟩ := hK₁.exists_isStateValue hM
    obtain ⟨v₂, hv₂⟩ := hK₂.exists_isStateValue hM
    rw [stateValue_eq_of_isStateValue hM hclash hv₁,
      stateValue_eq_of_isStateValue hM hclash hv₂,
      stateValue_eq_of_isStateValue hM hclash (IsStateValue.resolution hK hK₁ hK₂ h hv₁ hv₂)]
  loop K K' hK hK' h := by
    obtain ⟨v, hv⟩ := hK'.exists_isStateValue hM
    rw [stateValue_eq_of_isStateValue hM hclash hv,
      stateValue_eq_of_isStateValue hM hclash (IsStateValue.loop hK hK' h hv)]
  puncture K K' p hK hK' h := by
    obtain ⟨v, hv⟩ := hK'.exists_isStateValue hM
    rw [stateValue_eq_of_isStateValue hM hclash hv,
      stateValue_eq_of_isStateValue hM hclash (IsStateValue.puncture hK hK' h hv)]
  monogon K hK h := stateValue_eq_of_isStateValue hM hclash (IsStateValue.monogon hK h)
  irreducible K h := stateValue_eq_of_isStateValue hM hclash (IsStateValue.irreducible h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- On a marked surface no connected component of which is a sphere with exactly one marked
point, a loop of a curve diagram is not removed both with a disc without marked points and with
a disc with exactly one marked point: the two discs would make up such a sphere. -/
theorem IsLoopRemoval.false_of_empty_of_singleton (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    {K K' : Set S} {p : S} (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K')
    (h : IsLoopRemoval M K K' ∅) (h' : IsLoopRemoval M K K' {p}) : False := by
  obtain ⟨B₁, h₁, -, hM₁, -, hC⟩ := h.exists_isDisk_planarAt hK hK'
  obtain ⟨B₂, h₂, -, hM₂, -, -⟩ := h'.exists_isDisk_planarAt hK hK'
  obtain ⟨x, hx, hcard⟩ := h₁.exists_sphere_of_inter_marked hSM h₂ hC hM₁ hM₂
  exact hS x hx hcard

/-- **A marked surface has a state sum**, if none of its connected components is a sphere with
exactly one marked point: the values of the curve diagrams along the relations of the skein
algebra. -/
theorem exists_isStateSum (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃ N : Set S → StateModule M, IsStateSum M N :=
  ⟨stateValue M, isStateSum_stateValue hSM.finite.isClosed fun _ _ _ hK hK' h h' =>
    h.false_of_empty_of_singleton hSM hS hK hK' h'⟩

end MarkedSurface
