/-
Manifold structures for a pseudogroup are the same as maximal atlases.
-/
import Canon.Lemmas.Topology.Pseudogroup.Foliation

/-!
# Manifold structures and maximal atlases

* `Topology.Pseudogroup.Atlas.toManifold_eq_toManifold_iff`: two atlases define the same structure
  if and only if their union is an atlas.
* `Topology.Pseudogroup.Manifold.bijOn_charts`: sending a structure to the set of its charts is a
  bijection onto the maximal atlases.
-/

open Set

namespace Topology.Pseudogroup

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] {G : Pseudogroup H}

/-- **Equality of manifold structures.** Two atlases define the same structure if and only if their
union is again an atlas. -/
theorem Atlas.toManifold_eq_toManifold_iff {A B : G.Atlas X} :
    A.toManifold = B.toManifold ↔ ∃ C : G.Atlas X, C.charts = A.charts ∪ B.charts := by
  constructor
  · intro h
    have hAB : A.Compatible B := (compatible_equivalence G X).eqvGen_iff.1
      (Quot.eqvGen_exact (congrArg Manifold.atlasClass h))
    refine ⟨⟨A.charts ∪ B.charts, fun x => ?_, hAB⟩, rfl⟩
    obtain ⟨φ, hφ, hx⟩ := A.2.1 x
    exact ⟨φ, Or.inl hφ, hx⟩
  · rintro ⟨C, hC⟩
    have hAB : A.Compatible B := fun φ hφ ψ hψ => C.2.2 φ (hC.ge hφ) ψ (hC.ge hψ)
    exact congrArg (Manifold.mk _ _) (Quot.sound hAB)

/-- **Manifold structures are maximal atlases.** Sending a structure to the set of its charts is a
bijection from the `G`-manifold structures on a Hausdorff, second countable space onto the maximal
`G`-atlases. -/
theorem Manifold.bijOn_charts :
    BijOn (fun F : G.Manifold X => F.charts) univ {C | Maximal (fun C =>
      (∀ x, ∃ φ ∈ C, x ∈ φ.source) ∧ ∀ φ ∈ C, ∀ ψ ∈ C, φ.symm.trans ψ ∈ G) C} := by
  refine ⟨fun F _ => ⟨⟨F.exists_mem_charts, fun φ hφ ψ hψ => F.symm_trans_mem hφ hψ⟩,
    fun C hC hF φ hφ => ?_⟩, fun F _ F' _ h => ?_, fun C hC => ?_⟩
  · obtain ⟨A, hA⟩ := Quot.exists_rep F.atlasClass
    refine ⟨⟨C, hC⟩, (Quot.sound fun ψ hψ χ hχ => ?_).trans hA, hφ⟩
    have hs : C ∪ A.charts ⊆ C := union_subset le_rfl fun ψ hψ => hF ⟨A, hA, hψ⟩
    exact hC.2 ψ (hs hψ) χ (hs hχ)
  · obtain ⟨_, _, A⟩ := F
    obtain ⟨_, _, B⟩ := F'
    obtain ⟨A, rfl⟩ := Quot.exists_rep A
    obtain ⟨B, rfl⟩ := Quot.exists_rep B
    have hs : A.charts ∪ B.charts ⊆ B.toManifold.charts :=
      union_subset (fun ψ hψ => h.le ⟨A, rfl, hψ⟩) B.charts_subset_charts_toManifold
    exact congrArg (Manifold.mk _ _) (Quot.sound fun ψ hψ χ hχ =>
      B.toManifold.symm_trans_mem (hs hψ) (hs hχ))
  · let A : G.Atlas X := ⟨C, hC.1⟩
    exact ⟨A.toManifold, mem_univ _, Subset.antisymm (hC.2 ⟨A.toManifold.exists_mem_charts,
      fun _ hφ _ hψ => A.toManifold.symm_trans_mem hφ hψ⟩ A.charts_subset_charts_toManifold)
      A.charts_subset_charts_toManifold⟩

end Topology.Pseudogroup
