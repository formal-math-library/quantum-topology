/-
Formal suspensions whose space is a wedge of spheres.
-/
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.Topology.FormalSuspensionCohomology

/-!
# Formal suspensions of wedges of spheres

Let `(Y, n)` be a formal suspension whose space `Y` is, by a homeomorphism that keeps the base
points, the wedge of spheres of dimension `m` over a set `X`. Then `(Y, n)` is stably homotopy
equivalent to the formal suspension `(X₊, n + m)` of the discrete space `X` with a disjoint
base point, and its reduced cohomology is the cohomology of the wedge, shifted by `n`. For a
set `X` with one element this is the coefficient module in degree `n + m` and zero in the
other degrees.

## Main results

* `Topology.FormalSuspension.stablyEquivalent_of_homeomorph_wedge`: the stable homotopy type.
* `Topology.FormalSuspension.nonempty_reducedCohomology_of_homeomorph_wedge`: the reduced
  cohomology.
* `Topology.FormalSuspension.nonempty_reducedCohomology_of_homeomorph_sphere`,
  `Topology.FormalSuspension.subsingleton_reducedCohomology_of_homeomorph_sphere`: the reduced
  cohomology for one sphere.
-/

universe u v w

open CategoryTheory Topology AlgebraicTopology

namespace Topology

namespace FormalSuspension

variable {X : Type u} {m : ℕ} (E : FormalSuspension.{u})
  (e : BoxMap.Wedge X m ≃ₜ E.space.right) (he : e BoxMap.Wedge.base = E.space.pt)

include he

/-- A formal suspension `(Y, n)` whose space `Y` is a wedge of spheres of dimension `m` over a
set `X`, by a homeomorphism that keeps the base points, is stably homotopy equivalent to
the formal suspension `(X₊, n + m)` of the discrete space `X` with a disjoint base point. -/
theorem stablyEquivalent_of_homeomorph_wedge :
    E.StablyEquivalent ⟨BoxMap.Wedge.pointed X 0, E.degree + m⟩ := by
  have h₁ : E.StablyEquivalent ⟨BoxMap.Wedge.pointed X m, E.degree⟩ :=
    stablyEquivalent_of_basedHomotopyEquiv rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_symm
        (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he))
  have h₂ : StablyEquivalent (⟨BoxMap.Wedge.pointed X m, E.degree⟩ : FormalSuspension)
      ⟨(PointedTopCat.iteratedSuspension m).obj (BoxMap.Wedge.pointed X 0), E.degree⟩ :=
    stablyEquivalent_of_basedHomotopyEquiv rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_symm
        (BoxMap.Wedge.nonempty_basedHomotopyEquiv_iteratedSuspension X m))
  exact (h₁.trans h₂).trans
    (stablyEquivalent_iteratedSuspension (BoxMap.Wedge.pointed X 0) m E.degree)

variable (S : Type w) [CommRing S] (A : Type v) [AddCommGroup A] [Module S A]

/-- The reduced cohomology in degree `j + n` of a formal suspension `(Y, n)` whose space is a
wedge of spheres is the cohomology of the wedge, relative to its base point, in degree `j`. -/
theorem nonempty_reducedCohomology_of_homeomorph_wedge {i : ℤ} {j : ℕ}
    (hj : (j : ℤ) + E.degree = i) :
    Nonempty (E.reducedCohomology S A i ≃ₗ[S]
      relativeCohomology S (BoxMap.Wedge X m) A {(BoxMap.Wedge.base : BoxMap.Wedge X m)} j) := by
  obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := S) (A := A)
    (ContinuousMap.nonempty_basedHomotopyEquiv_symm
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he)) j
  exact ⟨(reducedCohomologyEquiv S A E hj).trans e'.symm⟩

/-- The reduced cohomology of a formal suspension `(Y, n)` whose space is one sphere of
dimension `m` is the coefficient module in degree `n + m`. -/
theorem nonempty_reducedCohomology_of_homeomorph_sphere [Unique X] {i : ℤ}
    (hi : i = E.degree + m) : Nonempty (E.reducedCohomology S A i ≃ₗ[S] A) := by
  obtain ⟨e₁⟩ := nonempty_reducedCohomology_of_homeomorph_wedge E e he S A (i := i) (j := m)
    (by rw [hi, add_comm])
  obtain ⟨e₂⟩ := BoxMap.Wedge.nonempty_relativeCohomology_linearEquiv_of_unique S A X m
  exact ⟨e₁.trans e₂⟩

/-- The reduced cohomology of a formal suspension `(Y, n)` whose space is one sphere of
dimension `m` vanishes in every degree other than `n + m`. -/
theorem subsingleton_reducedCohomology_of_homeomorph_sphere [Unique X] {i : ℤ}
    (hi : i ≠ E.degree + m) : Subsingleton (E.reducedCohomology S A i) := by
  by_cases h : E.degree ≤ i
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) + E.degree = i := ⟨(i - E.degree).toNat, by omega⟩
    obtain ⟨e₁⟩ := nonempty_reducedCohomology_of_homeomorph_wedge E e he S A hj
    have := BoxMap.Wedge.subsingleton_relativeCohomology_of_unique S A X (k := m) (m := j)
      (by omega)
    exact e₁.toEquiv.subsingleton
  · exact subsingleton_reducedCohomology S A E (lt_of_not_ge h)

end FormalSuspension

end Topology
