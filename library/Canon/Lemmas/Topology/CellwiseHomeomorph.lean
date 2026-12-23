/-
Homeomorphisms defined cell by cell.
-/
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Topology.LocallyFinite

/-!
# Homeomorphisms defined cell by cell

A space is covered by a locally finite family of closed cells, and each cell is given a
self-homeomorphism, two of them agreeing where their cells meet.  These fit together to a
homeomorphism of the space.  A homeomorphism of the boundary of a cell extends over the cell by
coning, so a map given on the two-dimensional skeleton of a triangulation spreads over its
tetrahedra.

## Main results

* `Homeomorph.exists_homeomorph_of_locallyFinite`: the maps of the cells fit together.
* `Homeomorph.exists_homeomorph_extend_of_ball`: a map of the boundary of a cell extends over it.
-/

open Set Metric Topology

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

/-- Self-homeomorphisms of the members of a locally finite closed cover, agreeing with their
inverses on the overlaps, fit together to a homeomorphism of the whole space. -/
theorem exists_homeomorph_of_locallyFinite {ι : Type*} {C : ι → Set X} (hC : LocallyFinite C)
    (hclosed : ∀ i, IsClosed (C i)) (hcov : ∀ x, ∃ i, x ∈ C i) (h : ∀ i, C i ≃ₜ C i)
    (hagree : ∀ i j x (hi : x ∈ C i) (hj : x ∈ C j),
      (h i ⟨x, hi⟩ : X) = h j ⟨x, hj⟩)
    (hagree' : ∀ i j x (hi : x ∈ C i) (hj : x ∈ C j),
      ((h i).symm ⟨x, hi⟩ : X) = (h j).symm ⟨x, hj⟩) :
    ∃ H : X ≃ₜ X, ∀ i (x : C i), H x = h i x ∧ H.symm x = (h i).symm x := by
  choose k hk using hcov
  have key : ∀ g : ∀ i, C i ≃ₜ C i,
      (∀ i j x (hi : x ∈ C i) (hj : x ∈ C j), (g i ⟨x, hi⟩ : X) = g j ⟨x, hj⟩) →
      Continuous fun x => (g (k x) ⟨x, hk x⟩ : X) := by
    intro g hg
    refine hC.continuous (iUnion_eq_univ_iff.2 fun x => ⟨k x, hk x⟩) hclosed fun i => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (g i).continuous).congr fun x => hg i _ _ x.2 (hk _)
  refine ⟨⟨⟨fun x => h (k x) ⟨x, hk x⟩, fun x => (h (k x)).symm ⟨x, hk x⟩, fun x => ?_,
    fun x => ?_⟩, key h hagree, key (fun i => (h i).symm) hagree'⟩,
    fun i x => ⟨hagree _ i _ (hk _) x.2, hagree' _ i _ (hk _) x.2⟩⟩
  · exact (hagree' _ (k x) _ (hk _) (h (k x) ⟨x, hk x⟩).2).trans
      (congrArg Subtype.val ((h (k x)).symm_apply_apply ⟨x, hk x⟩))
  · exact (hagree _ (k x) _ (hk _) ((h (k x)).symm ⟨x, hk x⟩).2).trans
      (congrArg Subtype.val ((h (k x)).apply_symm_apply ⟨x, hk x⟩))

/-- A self-homeomorphism of the boundary sphere of a closed cell extends over the cell. -/
theorem exists_homeomorph_extend_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set X} (e : closedBall (0 : E) 1 ≃ₜ C) {B : Set X}
    (hB : ∀ x, (e x : X) ∈ B ↔ (x : E) ∈ sphere (0 : E) 1) (hBC : B ⊆ C) (f : B ≃ₜ B) :
    ∃ F : C ≃ₜ C, ∀ b : B, (F ⟨b, hBC b.2⟩ : X) = f b := by
  have hmem : ∀ b : B, ((e.symm ⟨b, hBC b.2⟩ : closedBall (0 : E) 1) : E) ∈ sphere (0 : E) 1 :=
    fun b => (hB _).1 (by simp)
  let φ : sphere (0 : E) 1 ≃ₜ B :=
    { toFun := fun x => ⟨e ⟨x, sphere_subset_closedBall x.2⟩, (hB _).2 x.2⟩
      invFun := fun b => ⟨e.symm ⟨b, hBC b.2⟩, hmem b⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let g : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 := φ.trans (f.trans φ.symm)
  refine ⟨e.symm.trans ((radialExtensionClosedBall g).trans e), fun b => ?_⟩
  have h1 : radialExtensionClosedBall g (e.symm ⟨b, hBC b.2⟩) =
      ⟨g (φ.symm b), sphere_subset_closedBall (g (φ.symm b)).2⟩ :=
    Subtype.ext (radialExtension_of_mem_sphere g (φ.symm b))
  have h2 : φ (g (φ.symm b)) = f b := by simp [g]
  change (e (radialExtensionClosedBall g (e.symm ⟨b, hBC b.2⟩)) : X) = f b
  rw [h1]
  exact congrArg Subtype.val h2

end Homeomorph
