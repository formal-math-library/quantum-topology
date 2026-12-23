/-
Part of a normal curve with edge numbers in the cone of a pants pattern has edge numbers in the
cone.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeInstance
import Canon.Lemmas.Surface.NormalCurve.SubCurve

/-!
# The cone of a pants pattern and parts of normal curves

The cone of a pants pattern `Q` (`Surface.PantsPattern.coneVectors`) consists of the edge
numbers which are sums of corner numbers vanishing at the corner `1` of every hole triangle.
The corner numbers of a part of a subset in normal position are at most those of the subset
(`Surface.IdealTriangulation.IsNormalCurve.cornerNumbers_le_of_subset`), so the cone is closed
under passing to a part: removing components of a normal curve of the cone, for instance the
components which bound discs, gives a normal curve of the cone.

## Main results

* `Surface.IdealTriangulation.IsNormalCurve.mem_coneVectors_of_subset`: a subset in normal
  position inside a subset in normal position with edge numbers in the cone has edge numbers in
  the cone.
-/

open scoped Manifold ContDiff
open Set Sum

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {P Γ : Type*}

/-- **The cone is closed under passing to a part.**  Let `lam` be a smooth ideal triangulation
with the side labelling of a pants pattern `Q`, and `C₀ ⊆ C` subsets in normal position with
the edge numbers `k₀` and `k`.  If `k` lies in the cone of `Q`, then so does `k₀`. -/
theorem IsNormalCurve.mem_coneVectors_of_subset {o : Manifold.Orientation (𝓡∂ 2) S}
    {lam : IdealTriangulation S (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (h : lam.IsSmooth (𝓡∂ 2) o) {Q : PantsPattern P Γ} (hside : lam.side = Q.side)
    {C C₀ : Set S} {k k₀ : Γ ⊕ P × Fin 3 × Bool → ℤ} (hC : lam.IsNormalCurve C k)
    (hk : k ∈ Q.coneVectors) (hC₀ : lam.IsNormalCurve C₀ k₀) (hsub : C₀ ⊆ C) :
    k₀ ∈ Q.coneVectors := by
  obtain ⟨x, hx, hcone⟩ := hk
  obtain ⟨x₀, hx₀⟩ := hC₀.exists_cornerNumbers h
  refine ⟨x₀, by rw [← hside]; exact hx₀, fun p j => Nat.le_zero.1 ?_⟩
  rw [← hcone p j]
  exact hC.cornerNumbers_le_of_subset h (by rw [hside]; exact hx) hC₀ hx₀ hsub (p, inr j) 1

end IdealTriangulation

end Surface
