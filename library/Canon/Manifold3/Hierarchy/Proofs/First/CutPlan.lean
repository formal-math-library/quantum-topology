/-
The cut along a flat witness of a list, followed by a plan.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Canon.Manifold3.Hierarchy.Proofs.Bounded
import Canon.Manifold3.Hierarchy.Proofs.First.CutPieces
import Canon.Manifold3.Hierarchy.Proofs.First.EdgeSides
import Canon.Manifold3.Hierarchy.Proofs.StageSound
import Canon.Manifold3.Hierarchy.Proofs.WitnessInjective
import Canon.Manifold3.TopologicalHaken.Proofs.Ball
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.Tower

/-!
# The cut along a flat witness

The ball is no Haken manifold, and what is left of a Haken manifold after a cut along a flat
connected witness has boundary in every component, so it has a plan.

## Main results

* `NormalSurfaces.Haken.Hierarchy.not_isTopologicalHaken_of_homeomorph_closedBall`.
* `NormalSurfaces.Haken.Hierarchy.hasPlan_cutList`.
-/

open Set Metric Topology NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- A ball is not Haken. -/
theorem not_isTopologicalHaken_of_homeomorph_closedBall {M : Type} [TopologicalSpace M]
    (e : M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : ¬ IsTopologicalHaken M := by
  rintro ⟨hc, hcon, hM, ho, hi, S, hS⟩
  have hinj := isPi1Injective_of_isWitness hM hS
  obtain ⟨hp, h2, -, -, -, -, ⟨x, hx⟩, hsph, -, hdisc, -⟩ := hS
  exact not_isPi1Haken_of_homeomorph_closedBall e ⟨hc, hcon, hM, ho, hi, connectedComponentIn S x,
    isConnected_connectedComponentIn_iff.2 hx, hp.connectedComponentIn x,
    h2.connectedComponentIn hp x, hsph x hx, hinj.connectedComponentIn x,
    fun hd => hdisc x hx ⟨hd.1, hd.2.isIsotopicIntoBoundary fun y hy =>
      ((hp.connectedComponentIn x).mem_boundary_subtype_iff y).1 hy⟩⟩

variable {test : ℕ × List (List ℕ) → List ℕ → Bool} {d : ℕ × List (List ℕ)}

/-- **What is left after a flat connected witness has a plan.** -/
theorem hasPlan_cutList (hexact : IsExactTest test) (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    [ConnectedSpace (tetrahedraSpace d)] (hi : Manifold3.IsIrreducible (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    (hw : IsTopologicalHaken.IsWitness (flatSet V y)) (hconn : IsConnected (flatSet V y)) :
    test d (coordinateList y) = true ∧
      HasPlan (IsStageStep test) (tetrahedraSpace (cutList d (coordinateList y))) := by
  refine ⟨hexact _ _ ⟨hd, hX, hi, V, y, flatSet V y, hlab, hy, rfl, ?_, hw, hconn⟩, ?_⟩
  · ext p
    simp only [flatSet, mem_image, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨t, z, hz, hp⟩, rfl⟩
      exact ⟨t, z, hz, hp⟩
    · rintro ⟨t, z, hz, rfl⟩
      obtain ⟨V', hlab', -, -, -, hsp⟩ := exists_memberLabels hd
      obtain rfl : V' = V := funext fun t => funext fun b =>
        Fin.ext ((hlab' t b).symm.trans (hlab t b))
      exact ⟨⟨placeMap V' t z, (hsp _).2 ⟨t, z, rfl⟩⟩, ⟨t, z, hz, rfl⟩, rfl⟩
  obtain ⟨ν, hν⟩ := exists_isEdgeSideChoice_of_isTwoSided hd hlab hy hw.2.1
  obtain ⟨-, -, -, -, -, C, hC, hcut, hval⟩ := exists_flatStage hd hX hlab hy hν
  rw [← hC] at hw hconn
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  obtain ⟨hZo, hZi, hZb⟩ := stage_of_cut hX hi hconn hw hcut
  obtain ⟨e⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hlab hy
  set Z := (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ
  let f : tetrahedraSpace (cutList d (coordinateList y)) ≃ₜ Z :=
    e.trans ((Homeomorph.setCongr hval.symm).trans (IsEmbedding.subtypeVal.homeomorphImage Z).symm)
  have : CompactSpace (tetrahedraSpace (cutList d (coordinateList y))) :=
    compactSpace_tetrahedraSpace
  have := f.compactSpace
  refine (hasPlan_of_bounded hexact hZo hZi fun z => ?_).of_homeomorph f.symm
  rw [(TopManifold.IsTopologicalManifold.ofOther hZo.1).boundary_eq_other]
  exact hZb z

end NormalSurfaces.Haken.Hierarchy
