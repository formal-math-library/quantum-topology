/-
Tubes and results of surgery for a realisation of a trivalent graph.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.Atlas
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.MemberTurn
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Model

/-!
# The solid tori of a realisation

The regions covered by the atlases of the members of a realisation are disjoint, so the solid tori
of these atlases carry all the surgeries along subfamilies.

## Main result

* `Manifold3.KKT.RealisationAtlas.exists_manifolds`: the results of the surgeries.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Clasper NormalForm

/-- The model space. -/
private abbrev Space₃ : Type := EuclideanSpace ℝ (Fin 3)

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
  {S : Fin m → GraphClasper o (∅ : Set M)}

namespace RealisationAtlas

variable (R : RealisationAtlas D S)

/-- The region covered by the charts of a member. -/
def nbhd (v : Fin m) : Set M := ⋃ c, R.χ v c '' chartDomain c

/-- The solid tori of a member, the disc coordinate compressed. -/
def tube (v : Fin m) (y : Fin (S v).numEdges × Bool) : ℝ × ℂ → M :=
  placeTube (R.χ v) discCompress ((R.ends v).symm y)

/-- The planar chart of a member. -/
def chart (v : Fin m) : ℝ × ℂ → M :=
  planeMap (R.ends v) (fun _ => false) (R.χ v) (R.node v) (R.leafAt v)

/-- A member has no other node. -/
theorem node_eq (v : Fin m) (n : Fin (S v).numNodes) : n = R.node v := by
  have h := (R.isYGraph v).1
  exact Fin.ext (by have := n.isLt; have := (R.node v).isLt; omega)

include R in
/-- A member has no disk-leaf. -/
theorem numDiskLeaves_eq_zero (v : Fin m) : (S v).numDiskLeaves = 0 := (R.isYGraph v).2.2.1

/-- Near the unit disc the solid tori are the standard ones in the star charts. -/
theorem tube_ends (v : Fin m) (x : Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕
    Fin (S v).numNodes × Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    R.tube v (R.ends v x) (t, w) =
      R.χ v (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  rw [tube, Equiv.symm_apply_apply]
  exact placeTube_of_norm_le_one (R.χ v) isDiscCompression_discCompress x t hw

theorem isSurgeryTube (v : Fin m) : (S v).IsSurgeryTube (R.nbhd v) (R.tube v) :=
  ⟨R.ends v, fun _ => false, R.χ v, R.isAtlas v, rfl, fun x t _ hw => R.tube_ends v x t hw⟩

theorem isMemberSupport (v : Fin m) :
    IsMemberSupport (S v) (R.nbhd v) (R.tube v) (atlasSupport (R.χ v)) :=
  ⟨R.ends v, fun _ => false, R.χ v, R.isAtlas v, rfl, fun x t _ hw => R.tube_ends v x t hw, rfl⟩

theorem isOpen_nbhd (v : Fin m) : IsOpen (R.nbhd v) := (R.isAtlas v).isOpen_iUnion_image

theorem disjoint_nbhd : Pairwise fun v w => Disjoint (R.nbhd v) (R.nbhd w) := R.disjoint

theorem tube_mem_nbhd (v : Fin m) (y : Fin (S v).numEdges × Bool) (p : ℝ × ℂ) :
    R.tube v y p ∈ R.nbhd v :=
  mem_iUnion.2 ⟨_, mem_image_of_mem _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two _ p.1
    (isDiscCompression_discCompress.2.2.1 p.2))⟩

theorem mapsTo_chart (v : Fin m) : MapsTo (R.chart v) planeModel (R.nbhd v) := fun _ hp =>
  planeMap_mem_iUnion (R.isAtlas v) (fun i => R.slot v i (R.node v)) hp

theorem disjoint_chart {v w : Fin m} (h : v ≠ w) :
    Disjoint (R.chart v '' planeModel) (R.chart w '' planeModel) :=
  (R.disjoint_nbhd h).mono (R.mapsTo_chart v).image_subset (R.mapsTo_chart w).image_subset

end RealisationAtlas

end General

/-- **The results of the surgeries** along the subfamilies of a realisation in the sphere, by the
solid tori of its atlases, are integral homology spheres. -/
theorem RealisationAtlas.exists_manifolds {M : BordismB.ClosedOrientedManifold 3} {m : ℕ}
    {D : Jacobi.Diagram (Fin m) Empty}
    {S : Fin m → GraphClasper M.orientation (∅ : Set M.carrier)}
    (h : M.orientation.Diffeomorphic (Manifold.sphereOrientation 3)) (R : RealisationAtlas D S) :
    ∃ W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3,
      (∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier) ∧
      ∀ s : Finset (Fin m), IsTubeSurgery M.orientation
        (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => R.tube p.1 p.2) (W s).orientation := by
  choose W hW using fun s : Finset (Fin m) => GraphClasper.exists_isTubeSurgery_sigma M
    (U := fun i : s => R.nbhd i) (κ := fun (i : s) => R.tube i)
    (fun i j hij => R.disjoint_nbhd fun e => hij (Subtype.ext e))
    (fun i => R.tube_mem_nbhd i) fun i => (R.isAtlas i).exists_tube isDiscCompression_discCompress
  exact ⟨W, fun s => (yEquivalent_isTubeSurgery_subfamily
    (fun i => ⟨R.isYGraph i, R.isSurgeryTube i⟩) R.disjoint_nbhd hW s
    ).isIntegralHomologySphere_iff.1 (isIntegralHomologySphere_of_diffeomorphic_sphere h), hW⟩

end Manifold3.KKT

end
