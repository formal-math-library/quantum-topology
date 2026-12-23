/-
The chain of an oriented triangulation with a simplex that is a face of no other simplex is not
a boundary.
-/
import Canon.Lemmas.Triangulation.FundamentalCycleClass
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# The chain of an oriented triangulation is not a boundary

The fundamental class of an oriented triangulation is the class of the cycle `∑ sign Δ • Δ`.
If the triangulation has a simplex of the dimension of the orientation that is a face of no
other simplex, this class restricts to a generator of the local homology at an interior point of
that simplex, an infinite cyclic group; so the class is not zero and the cycle is not a
boundary.  For a triangulated closed manifold this says that its fundamental class is not zero.

## Main results

* `TriangulationB.fundamentalClass_eq_zero_of_boundary_eq`: the fundamental class vanishes when
  the chain of the oriented triangulation is a boundary.
* `TriangulationB.Orientation.singularChainBoundary_ne_singularChain`: the chain of an oriented
  triangulation with a simplex that is a face of no other simplex is not a boundary.
* `TriangulationB.simplexBoundaryB.singularChainBoundary_ne_singularChain`: the chain of an
  orientation of the boundary of a simplex, a triangulated sphere, is not a boundary.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The fundamental class of an oriented triangulation whose chain is a boundary is zero. -/
theorem fundamentalClass_eq_zero_of_boundary_eq (o : T.Orientation d)
    (b : singularChain X (d + 1))
    (hb : singularChainBoundary X (d + 1) b = o.singularChain) : T.fundamentalClass o = 0 := by
  rw [fundamentalClass_eq_cycleClass]
  have hd : ((singularChainComplexB ℤ X).d (d + 1) d).hom
      ((singularChainLinearEquivFinsupp ℤ X (d + 1)).symm b) =
      ∑ᶠ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
        singularChainComplexB.ofSimplex ℤ d s.toSingular := by
    apply (singularChainLinearEquivFinsupp ℤ X d).injective
    have h1 := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) d)
      ((singularChainLinearEquivFinsupp ℤ X (d + 1)).symm b)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    rw [← h1, hb, o.singularChainLinearEquivFinsupp_finsum]
  have h := cycleClass_d ℤ d ((singularChainLinearEquivFinsupp ℤ X (d + 1)).symm b)
  rw [hd] at h
  exact h

/-- **The chain of an oriented triangulation is not a boundary** when the triangulation has a
simplex of the dimension of the orientation that is a face of no other simplex: at an interior
point of that simplex the fundamental class restricts to a generator of the local homology,
which is infinite cyclic. -/
theorem Orientation.singularChainBoundary_ne_singularChain (o : T.Orientation (d + 1))
    (s : T.Simplex (d + 1)) (hs : ∀ t ∈ T.complex.faces, s.1 ⊆ t → t = s.1)
    (b : AlgebraicTopology.singularChain X (d + 2)) :
    singularChainBoundary X (d + 2) b ≠ o.singularChain := fun hb => by
  obtain ⟨p, hp, hbij⟩ := Simplex.exists_bijective_smul_ofSimplex d
  have hz : @Eq ((singularChainComplexB ℤ X).homology (d + 1)) (T.fundamentalClass o) 0 :=
    fundamentalClass_eq_zero_of_boundary_eq o b hb
  have h0 := fromAbsolute_fundamentalClass o s p hp
  rw [hz, map_zero, map_zero] at h0
  have h1 : ((o.sign s : ℤˣ) : ℤ) = 0 :=
    (hbij T s hs).1 ((h0.symm).trans (zero_smul ℤ _).symm)
  exact Units.ne_zero _ h1

/-- A simplex of the boundary of the simplex with the vertices `0, …, n + 1` that contains all
vertices but one consists of these vertices: the simplices of the top dimension are faces of
no other simplex. -/
theorem simplexBoundaryB.eq_of_facet_subset {n : ℕ} (a : Fin (n + 2)) {t : Finset (Fin (n + 2))}
    (ht : t ∈ (AbstractSimplicialComplex.simplexBoundaryB n).faces)
    (hst : (simplexBoundaryB.facet a).1 ⊆ t) : t = (simplexBoundaryB.facet a).1 := by
  have ha : a ∉ t := fun ha =>
    (AbstractSimplicialComplex.mem_faces_simplexBoundary.1 ht).2
      (Finset.eq_univ_iff_forall.2 fun x => by
        by_cases hx : x = a
        · exact hx ▸ ha
        · exact hst (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩))
  exact Finset.Subset.antisymm
    (fun x hx => Finset.mem_erase.2 ⟨fun h => ha (h ▸ hx), Finset.mem_univ x⟩) hst

/-- **The cycle of a triangulated sphere is not a boundary**: for every orientation of the
boundary of the `(n + 2)`-simplex, a sphere of dimension `n + 1`, the chain `∑ sign Δ • Δ` is
not the boundary of a singular chain. -/
theorem simplexBoundaryB.singularChainBoundary_ne_singularChain {n : ℕ}
    (o : (TriangulationB.simplexBoundaryB (n + 1)).Orientation (n + 1))
    (b : AlgebraicTopology.singularChain
      (AbstractSimplicialComplex.simplexBoundaryB (n + 1)).stdRealization (n + 2)) :
    singularChainBoundary (AbstractSimplicialComplex.simplexBoundaryB (n + 1)).stdRealization
      (n + 2) b ≠ o.singularChain :=
  o.singularChainBoundary_ne_singularChain (simplexBoundaryB.facet 0)
    (fun _ ht hst => simplexBoundaryB.eq_of_facet_subset 0 ht hst) b

end TriangulationB
