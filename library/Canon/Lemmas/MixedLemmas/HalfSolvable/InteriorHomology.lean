/-
The homology of the interior of a topological manifold with boundary.
-/
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.ZeroSetPairing
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorPush
import Canon.TopManifold.Orientation

/-!
# The interior of a manifold has its homology

The inclusion of the interior of a topological manifold with boundary, compact or not, is
bijective on integral homology, as compact subsets are pushed off the boundary.

## Main results

* `MixedLemmas.bijective_homologyMap_manifoldInterior`
-/

open AlgebraicTopology CategoryTheory Set SingularHomology Topology TopManifold
open scoped unitInterval

namespace MixedLemmas

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]

/-- The interior is the complement of the boundary. -/
private theorem mem_manifoldInterior_iff {x : X} :
    x ∈ manifoldInterior n X ↔ x ∉ boundary n X :=
  ⟨fun h => h, fun h _ => h⟩

/-- **The interior of a manifold has its homology**, whether or not the manifold is compact. -/
theorem bijective_homologyMap_manifoldInterior (hX : IsTopologicalManifold n X) (k : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(manifoldInterior n X), X)))).hom := by
  have := hX.2.1
  have := locallyCompactSpace_of_isTopologicalManifold hX
  set F := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let i : C(↥(manifoldInterior n X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro α hα
    let U : {V : Set X // IsOpen V ∧ ∃ L, IsCompact L ∧ V ⊆ L} → Set X := fun V =>
      manifoldInterior n X ∪ V.1
    have hN : IsOpen (manifoldInterior n X) := by
      rw [show manifoldInterior n X = (boundary n X)ᶜ from
        Set.ext fun x => mem_manifoldInterior_iff]
      exact (isClosed_boundary_of_forall_exists_chart
        fun x => hX.exists_halfSpace_chart x).isOpen_compl
    have hUN : ⋃ V, U V = univ := eq_univ_of_forall fun x => by
      obtain ⟨L, hL, hxL⟩ := exists_compact_mem_nhds x
      exact mem_iUnion.2 ⟨⟨interior L, isOpen_interior, L, hL, interior_subset⟩,
        Or.inr (mem_interior_iff_mem_nhds.2 hxL)⟩
    have hN0 : manifoldInterior n X ⊆ U ⟨∅, isOpen_empty, ∅, isCompact_empty, Subset.rfl⟩ :=
      subset_union_left
    let j : C(X, ↥(⋃ V, U V)) := ⟨fun x => ⟨x, hUN ▸ mem_univ x⟩, by fun_prop⟩
    obtain ⟨⟨V, hV, L, hL, hVL⟩, hNV, h0⟩ := exists_map_subspaceInclusion_eq_zero (R := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) U
      (fun V V' => ⟨⟨V.1 ∪ V'.1, V.2.1.union V'.2.1, by
          obtain ⟨L, hL, hVL⟩ := V.2.2
          obtain ⟨L', hL', hVL'⟩ := V'.2.2
          exact ⟨L ∪ L', hL.union hL', union_subset_union hVL hVL'⟩⟩,
        union_subset_union_right _ subset_union_left,
        union_subset_union_right _ subset_union_right⟩)
      (fun V => hN.union V.2.1) hN0 k α (by
        have e := congrArg (fun f => f.hom α) (F.map_comp (TopCat.ofHom i) (TopCat.ofHom j))
        exact e.trans ((congrArg (F.map (TopCat.ofHom j)).hom hα).trans (map_zero _)))
    obtain ⟨G, hG0, hG1, hG2⟩ := exists_push_off_boundary_of_isCompact hX hL
    let r : C(↥(manifoldInterior n X ∪ V), ↥(manifoldInterior n X)) :=
      ⟨fun z => ⟨G (z, 1), mem_manifoldInterior_iff.2 (z.2.elim
        (fun h => hG1 z (mem_manifoldInterior_iff.1 h) 1) fun h => hG2 z (hVL h))⟩, by fun_prop⟩
    have h : (ContinuousMap.id ↥(manifoldInterior n X)).Homotopic
        (r.comp ⟨fun z => ⟨z.1, Or.inl z.2⟩, by fun_prop⟩) :=
      ⟨{ toFun := fun p => ⟨G (p.2, p.1), mem_manifoldInterior_iff.2
           (hG1 p.2 (mem_manifoldInterior_iff.1 p.2.2) p.1)⟩
         continuous_toFun := by fun_prop
         map_zero_left := fun z => Subtype.ext (hG0 z)
         map_one_left := fun _ => rfl }⟩
    have e := singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) k
      (f := 𝟙 (TopCat.of ↥(manifoldInterior n X)))
      (g := subspaceInclusion hNV ≫ TopCat.ofHom r) h
    have e' := congrArg (fun f => f.hom α) ((F.map_id _).symm.trans (e.trans (F.map_comp _ _)))
    exact e'.trans ((congrArg (F.map (TopCat.ofHom r)).hom h0).trans (map_zero _))
  · intro x
    obtain ⟨C, hC, w, rfl⟩ := ZeroSetChart.exists_isCompact_homologyMap_eq ℤ k x
    obtain ⟨G, h0, h1, h2⟩ := exists_push_off_boundary_of_isCompact hX hC
    let r : C(C, ↥(manifoldInterior n X)) :=
      ⟨fun z => ⟨G (z, 1), mem_manifoldInterior_iff.2 (h2 z z.2)⟩, by fun_prop⟩
    refine ⟨(F.map (TopCat.ofHom r)).hom w, ?_⟩
    have h : (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).Homotopic (i.comp r) :=
      ⟨{ toFun := fun p => G (p.2, p.1)
         map_zero_left := fun z => h0 z
         map_one_left := fun _ => rfl }⟩
    have e := singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) k
      (f := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (g := TopCat.ofHom r ≫ TopCat.ofHom i) h
    exact (congrArg (fun f => f.hom w) (e.trans (F.map_comp _ _))).symm

end MixedLemmas
