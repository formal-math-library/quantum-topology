import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.AlgebraPaths
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Rows
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridDiagram
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPoint

/-!
# Algebras in `Pr` with the diagrams of joined grids are homotopic

Over one point every morphism of grids has an inverse up to icons, so its values are equivalences
of the diagrams of the two grids in `Pr`.

## Main results

* `PrTensor.π₀_mk_eq_of_gridHom`: two points of a `Γ`-object of algebras with the diagrams of two
  grids over one point are homotopic if there is a morphism between the grids.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat HigherCat HigherCat.Bridge
open ComparisonTheorems.TCPresentation (IsAlgRowsEmbedding rows rowsProj)
open CobordismLow.DualLink (IsComponentInclusion)
open BraidedDualizability.BrTensModel
open PrTensor.AlgebraPoints (algebraDiagram algebraIndex isCellInclusion_zero π₀_mk_eq_of_trans)

namespace PrTensor

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (2 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 2}

/-- Two algebras in `Pr` with the diagrams of two grids over one point are homotopic if there is a
morphism between the grids. -/
theorem π₀_mk_eq_of_gridHom (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
    {y y' : ((Y.obj (1 : ℕ)).obj (op (Canon.MultiSimplex.zero 4))) _⦋0⦌}
    {m b : ℕ} {L L' : GridData k m (Fin (0 + 1)) (Fin (b + 1))} (F : GridHom L L')
    {Q : NDelta.over.{w + 2} (algebraIndex (n := 2) (Canon.MultiSimplex.zero 4)) ⟶
      nerve (GridPlace.{w + 2} m 0 b)}
    (h : algebraDiagram (K := Canon.MultiSimplex.zero 4) (ι.app (1 : ℕ)) (Iso.refl _)
      (Iso.refl ⦋0⦌) y = familyDiagram Q L)
    (h' : algebraDiagram (K := Canon.MultiSimplex.zero 4) (ι.app (1 : ℕ)) (Iso.refl _)
      (Iso.refl ⦋0⦌) y' = familyDiagram Q L') :
    SSet.π₀.mk y = SSet.π₀.mk y' := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have := F.isEquivalence_box
  have e : 𝟙 (Y.obj (1 : ℕ)) ≫ ι.app (1 : ℕ) = ι.app (1 : ℕ) := Category.id_comp _
  rw [← e] at h h'
  exact π₀_mk_eq_of_trans (PrOp2.isSymmetricMonoidal_rowsProj k) hι (j := 𝟙 _)
    (fun K => .of_isIso (𝟙 _))
    (isCellInclusion_zero _) (Iso.refl _) (Iso.refl _) rfl h h'
      (σ := (familyTrans Q L L').obj F) (fun s => isUnitArrow_familyTrans Q F s)
        fun i hi => absurd rfl hi

end PrTensor
