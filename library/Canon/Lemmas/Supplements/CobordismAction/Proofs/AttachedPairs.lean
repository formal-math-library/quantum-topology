import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedCells

/-!
# The two boxes of a cancelling pair as attached cells

In the configuration of a cancelling pair the old data carry the unit of an adjunction.  A theory
extends over the upper left box, an arrow into a composite with a right adjoint, exactly when it
extends over the long box, the arrow out of the composite with the left adjoint.  So a diagram
arises by attaching the one exactly when it arises by attaching the other.

## Main results

* `CobordismSingularities.areAttached_upperLeft_iff_long`: the two boxes.
-/

open CategoryTheory HigherCat
open CobordismLow.Local
open CobordismGeneral.Generation (cubeIndex cubeRegion cubeOld cubeOld_le cubeCell_le
  cubeOld_le_long cubeLong_le upperLeftCube longCube isLocal_cubeCell exists_isPushout_cubeCell
  exists_isPushout_cubeLong)
open CobordismGeneral.Values (boundaryUnitClasses extendsOver_pair_boundary)

noncomputable section

namespace CobordismSingularities

variable {m : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 2)} {S S' : Diagram (m + 2)}
  {J : Type} {r : S ⟶ S'} [Mono r] {a : J → ((part (cubeRegion m)).toDiagram ⟶ S')}

/-- **The two boxes of a cancelling pair.**  When all theories on `S` have a unit among the old data
of the configurations `a j`, these attach their upper left boxes exactly when they attach their long
boxes. -/
theorem areAttached_upperLeft_iff_long (hC : IsSymmetricMonoidalComplete C)
    {s : J → ((part (cubeOld m)).toDiagram ⟶ S)}
    (hs : ∀ j, s j ≫ r = Sub.homOfLE (part_mono ((cubeOld_le m).trans (cubeCell_le m))) ≫ a j)
    (hT : ∀ j, classesOver (s j) (boundaryUnitClasses hC) = Set.univ)
    {u l : corep (Index.mk 1 (cubeIndex (m + 2))) ⟶ (part (cubeRegion m)).toDiagram}
    (hu : u ≫ (part (cubeRegion m)).ι = upperLeftCube m)
    (hl : l ≫ (part (cubeRegion m)).ι = longCube m) :
    AreAttached C r (part (boundary 1 (cubeIndex (m + 2)))).ι (fun j => u ≫ a j) ↔
      AreAttached C r (part (boundary 1 (cubeIndex (m + 2)))).ι fun j => l ≫ a j := by
  have hC' := isTarget_of_isSymmetricMonoidalComplete hC
  obtain ⟨p, c, -, hc, sq⟩ := exists_isPushout_cubeCell m
  obtain ⟨p', c', -, hc', sq'⟩ := exists_isPushout_cubeLong m
  obtain rfl : c ≫ Sub.homOfLE (part_mono (cubeCell_le m)) = u :=
    (cancel_mono (part (cubeRegion m)).ι).1 (hc.trans hu.symm)
  obtain rfl : c' ≫ Sub.homOfLE (part_mono (cubeLong_le m)) = l :=
    (cancel_mono (part (cubeRegion m)).ι).1 (hc'.trans hl.symm)
  simp only [Category.assoc]
  exact (areAttached_iff_of_extendsOver hC' sq (Sub.homOfLE_comp _ _)
    (.of_isLocal hC' (isLocal_cubeCell m)) hs hT).symm.trans
    (areAttached_iff_of_extendsOver hC' sq' (Sub.homOfLE_comp _ _)
      (extendsOver_pair_boundary hC) hs hT)

end CobordismSingularities

end
