/-
The Klein bottle is a closed surface without an orientation.
-/
import Canon.Lemmas.CircleFibration.SolidKleinBottle
import Canon.Lemmas.SingularHomology.UniverseCongr
import Canon.Lemmas.TopManifold.FundamentalClassClosed
import Canon.Lemmas.Topology.MappingTorus.Quotient

/-!
# The Klein bottle is not orientable

The top homology class of a closed oriented manifold restricts to a generator of the local homology
at every point, so a closed manifold without top homology has no orientation.  The second homology
of the Klein bottle, the mapping torus of the inversion of the circle, vanishes.

## Main results

* `TopManifold.isEmpty_rOrientation_of_subsingleton_homology`: a closed manifold whose top homology
  vanishes is not orientable.
* `TopManifold.isTopologicalManifold_kleinBottle`, `TopManifold.exists_chart_kleinBottle`: the Klein
  bottle is a surface without boundary.
* `TopManifold.isEmpty_rOrientation_kleinBottle`: the Klein bottle is not orientable.
-/

open AlgebraicTopology Set

namespace TopManifold

/-- A compact manifold whose integral homology vanishes in the degree of its dimension has no
orientation, provided that one of its points has a neighbourhood homeomorphic to an open subset of
Euclidean space. -/
theorem isEmpty_rOrientation_of_subsingleton_homology {M : Type} [TopologicalSpace M]
    [CompactSpace M] {n : ℕ} (hM : IsTopologicalManifold (n + 1) M)
    (h : Subsingleton ((singularChainComplexB ℤ M).homology (n + 1)))
    (hx : ∃ (x : M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))),
      x ∈ e.source) :
    IsEmpty (ROrientation ℤ (n + 1) M) := ⟨fun μ => by
  have := hM.t2Space
  obtain ⟨z, hz⟩ := exists_homology_fromAbsolute_eq hM μ
  obtain ⟨x, e, hxe⟩ := hx
  have : Subsingleton (singularHomology ℤ (n + 1) M) := h
  have hs : Subsingleton ((singularChainComplexB ℤ (univ : Set M)).homology (n + 1)) :=
    (singularHomologyCongr ℤ (Homeomorph.Set.univ M) (n + 1)).toEquiv.subsingleton
  have h0 : (μ.toFun x).val = 0 := by rw [← hz x, Subsingleton.elim z 0, map_zero]
  obtain ⟨ν, hν⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e hxe
    finrank_euclideanSpace_fin
  have hspan := (μ.toFun x).span_eq_top
  rw [h0, Submodule.span_zero_singleton] at hspan
  have hν0 : ν = 0 := (Submodule.mem_bot ℤ).1 (hspan ▸ Submodule.mem_top)
  exact zero_ne_one (hν.1 (a₁ := (0 : ℤ)) (a₂ := 1) (by simp [hν0]))⟩

/-- Every point of the Klein bottle has a neighbourhood homeomorphic to an open subset of the
plane. -/
theorem exists_chart_kleinBottle (y : MappingTorusB (Homeomorph.inv Circle)) :
    ∃ e : OpenPartialHomeomorph (MappingTorusB (Homeomorph.inv Circle)) (EuclideanSpace ℝ (Fin 2)),
      y ∈ e.source := by
  obtain ⟨a, rfl⟩ := MappingTorusB.mk_surjective (Homeomorph.inv Circle) y
  obtain ⟨e, ha, he⟩ := MappingTorusB.isLocalHomeomorph_mk (Homeomorph.inv Circle) a
  obtain ⟨φ, hφ⟩ := exists_chart_prod (k := 1) (m := 1) (exists_chart_circle a.1)
    (Real.exists_chart_euclideanSpace a.2)
  refine ⟨e.symm.trans φ, ?_⟩
  rw [he, OpenPartialHomeomorph.trans_source]
  exact ⟨e.map_source ha, by rwa [mem_preimage, e.left_inv ha]⟩

/-- The Klein bottle is a surface without boundary. -/
theorem isTopologicalManifold_kleinBottle :
    IsTopologicalManifold 2 (MappingTorusB (Homeomorph.inv Circle)) :=
  ⟨inferInstance, inferInstance, fun y => Or.inl (exists_chart_kleinBottle y)⟩

/-- The Klein bottle is not orientable: its second homology vanishes. -/
theorem isEmpty_rOrientation_kleinBottle :
    IsEmpty (ROrientation ℤ 2 (MappingTorusB (Homeomorph.inv Circle))) :=
  isEmpty_rOrientation_of_subsingleton_homology isTopologicalManifold_kleinBottle
    (MappingTorusB.isPresentation_mk _).subsingleton_homology_two_of_inv_circle
    ⟨_, exists_chart_kleinBottle (MappingTorusB.mk _ (1, 0))⟩

end TopManifold
