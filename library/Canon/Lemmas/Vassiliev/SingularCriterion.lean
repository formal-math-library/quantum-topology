/-
Vassiliev invariants of knots by one positive resolution of every singular knot.
-/
import Canon.Lemmas.Vassiliev.ResolutionSum

/-!
# A criterion for Vassiliev invariants of knots

An isotopy invariant of knots in `ℝ³` is a Vassiliev invariant of order at most `d` as soon as
every singular knot with more than `d` double points has one positive complete resolution over
which the alternating sum of the invariant vanishes: the alternating sums over all complete
resolutions of a singular knot vanish together.
-/

open scoped Manifold

namespace Knot.Link

/-- An isotopy invariant of knots in `ℝ³` whose alternating sum vanishes over one positive
complete resolution of every singular knot with more than `d` double points is a Vassiliev
invariant of order at most `d`. -/
theorem isVassilievOfOrderLE_of_exists_isPositiveResolution {A : Type*} [AddCommGroup A] (d : ℕ)
    (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (hv : ∀ L L', L.IsotopicB L' → v L = v L')
    (h : ∀ (k : ℕ)
      (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
      d < k → ∃ T, K.IsPositiveResolution T ∧ ∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0) :
    Knot.Link.IsVassilievOfOrderLE d v := by
  refine ⟨hv, fun k K T hk hT => ?_⟩
  obtain ⟨T₀, ⟨F, hF, -, hc⟩, h0⟩ := h k K hk
  exact Vassiliev.sum_resolution_eq_zero_of_sum_resolution_eq_zero K ⟨F, hF, hc⟩ hT v hv h0

end Knot.Link
