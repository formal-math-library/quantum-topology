/-
The chains of spheres, from an octagonal sphere where nothing else is left to crush.
-/
import Canon.Lemmas.NormalSurfaces.Descent.OctagonPairs
import Canon.Lemmas.NormalSurfaces.OctagonSubdivision.Sphere
import Canon.NormalSurfaces.Certificate.Proofs.SphereChains

/-!
# The octagon step

A component with one vertex and no normal sphere but the link has an octagonal almost normal
sphere, by the theory of such components.  Its coordinates, extended by zeros, give an extreme
crushing sphere of the gluing or of one subdivision, and either lowers the tetrahedra outside
pairs.

Route: Thompson's octagonal sphere, made normal by cutting its tetrahedron into eight, in the
descent of Schleimer's certificate.

## Main results

* `NormalSurfaces.exists_octagon_descent`: the step in such a component.
* `NormalSurfaces.exists_sphereChain`: every union of spheres has a short chain.

This file contains lemmas and auxiliary definitions only.
-/

open Metric TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- **An octagonal sphere in a component without pairs gives a step down**: an extreme crushing
sphere without squares in pairs, or one on a subdivision. -/
theorem exists_octagon_descent (hM : TopManifold.IsClosedManifold 3 g.space)
    (hS : IsSphereUnion g.space) {r : Fin n}
    (hN : ∀ S : Set (componentGluing g r).space, (componentGluing g r).IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ∃ v, (componentGluing g r).IsVertexLink v S)
    (hO : ∃ S : Set (componentGluing g r).space,
      (componentGluing g r).IsOctagonalAlmostNormalSurface S ∧
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hP : ∀ t, InComponent g r t → ¬IsPairTetrahedron g t) :
    (∃ y, IsExtremeSolution g.matchingEquations y ∧ IsCrushingSphere g y ∧
      ∀ t, IsPairTetrahedron g t → squareTypes y t = none) ∨
    ∃ t π z, IsExtremeSolution (octagonSubdivision g t π).matchingEquations z ∧
      IsCrushingSphere (octagonSubdivision g t π) z ∧
      pairMeasure (crushed (octagonSubdivision g t π) z) + 1 ≤ pairMeasure g := by
  have hMr := isClosedManifold_componentGluing g hM r
  have hrev := (componentGluing g r).hasNoReversedEdge_of_isClosedManifold hMr
  obtain ⟨x, ⟨hx, hc, ho, hχ⟩, hi⟩ :=
    ((componentGluing g r).isCellDictionary hrev).exists_indecomposable_of_sphere hrev hN hO
  have hne : ∀ v, x ≠ (componentGluing g r).linkCoordinates v := fun v e => by
    simp [e, octagonCount, linkCoordinates] at ho
  have hlink := exists_corner_extendFromComponent (exists_corner_of_indecomposable hi hc hne)
  set X := extendFromComponent g r x with hXdef
  have hpair : ∀ t, IsPairTetrahedron g t → squareTypes X t = none := fun t ht =>
    squareTypes_eq_none_iff.2 fun k => extendFromComponent_of_not (fun h => hP t h ht) _
  by_cases hcrush : ∃ y, IsExtremeSolution g.matchingEquations y ∧ (∀ i, y i ≠ 0 → X i ≠ 0) ∧
      IsCrushingSphere g y
  · obtain ⟨y, hy, hsupp, hcr⟩ := hcrush
    exact Or.inl ⟨y, hy, hcr, fun t ht => squareTypes_eq_none_iff.2 fun k => by_contra fun e =>
      hsupp _ e (squareTypes_eq_none_iff.1 (hpair t ht) k)⟩
  push Not at hcrush
  have hXo : ∑ t, (X (t, 7) + X (t, 8) + X (t, 9)) = 1 :=
    (octagonCount_extendFromComponent (g := g) (r := r) (x := x)).trans ho
  obtain ⟨t₀, m, hm, hXm⟩ : ∃ t m, 7 ≤ (m : Fin 10).val ∧ X (t, m) ≠ 0 := by
    by_contra h
    push Not at h
    simp [h _ 7 (by decide), h _ 8 (by decide), h _ 9 (by decide)] at hXo
  have hrest : ∀ t, t ≠ t₀ → ∀ k : Fin 10, 7 ≤ k.val → X (t, k) = 0 := fun t ht k hk => by
    have hle : (X (t, 7) + X (t, 8) + X (t, 9)) + (X (t₀, 7) + X (t₀, 8) + X (t₀, 9)) ≤ 1 := by
      rw [← hXo, ← Finset.sum_pair (f := fun s => X (s, 7) + X (s, 8) + X (s, 9)) ht]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    obtain rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 := by omega
    all_goals (obtain rfl | rfl | rfl : m = 7 ∨ m = 8 ∨ m = 9 := by omega) <;> omega
  obtain ⟨π, rfl⟩ := exists_octagonType_eq hm
  have hin : InComponent g r t₀ := by_contra fun h => hXm (extendFromComponent_of_not h _)
  obtain ⟨φ⟩ := nonempty_octagonSubdivision_space_homeomorph g t₀ π
  obtain ⟨z, hz, hcr, hsupp, hsq⟩ := exists_crushingSphere_octagonSubdivision g
    (hasSigns_of_isSphereUnion hM hS) (fun _ => isExactCocycle_of_isSphereUnion hM hS)
    (fun _ => isExactCocycle_of_isSphereUnion (hM.of_homeomorph φ) (hS.of_homeomorph φ))
    (solvesAll_extendFromComponent hx) (isCompatible_extendFromComponent hc) hXm hrest
    (hasEulerCharacteristic_extendFromComponent hx hχ) two_pos hlink hcrush
  exact Or.inr ⟨t₀, π, z, hz, hcr,
    pairMeasure_crushed_octagon_lt (hP t₀ hin) hpair hsupp hsq⟩

/-- **Every union of spheres has a chain of at most twice as many steps as tetrahedra.** -/
theorem exists_sphereChain (hstep : IsSoundStep)
    (hoct : ∀ {k : ℕ} (c : TetrahedralGluing (Fin k)) [ConnectedSpace c.space],
      TopManifold.IsClosedManifold 3 c.space → Nonempty (TopManifold.Orientation 3 c.space) →
      (∀ S : Set c.space, c.IsNormalSurface S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, c.IsVertexLink v S) →
      (∀ p q : Fin k × Fin 4, c.vertex p.1 p.2 = c.vertex q.1 q.2) →
      Nonempty (c.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      ∃ S : Set c.space, c.IsOctagonalAlmostNormalSurface S ∧
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (g : TetrahedralGluing (Fin n)) (hM : TopManifold.IsClosedManifold 3 g.space)
    (hS : IsSphereUnion g.space) :
    ∃ k, k ≤ 2 * n ∧ HasSphereChain k g := by
  obtain ⟨k, hk, hchain⟩ := exists_sphereChain_of_octagonStep hstep (fun j h r hM hS h1 hN hP => by
    have hMr := isClosedManifold_componentGluing h hM r
    have := connectedSpace_componentGluing h r
    have hsr := (hasSigns_componentGluing h (hasSigns_of_isSphereUnion hM hS) r).choose_spec
    exact exists_octagon_descent hM hS hN (hoct _ hMr
      (nonempty_orientation_of_isSigning hMr hsr) hN h1
      ((isSphereUnion_iff_componentGluing h).1 hS r)) hP) g hM hS
  refine ⟨k, hk.trans (Nat.mul_le_mul_left 2 ?_), hchain⟩
  exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le

end NormalSurfaces
