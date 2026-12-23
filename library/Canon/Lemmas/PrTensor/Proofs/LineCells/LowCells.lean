/-
The objects and the 1-morphisms of the Morita category of presentable tensor categories.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraSegal.AlgebraDiagrams
import Canon.Lemmas.PrTensor.Proofs.GridCells.UnitTransformations
import Canon.Lemmas.PrTensor.Proofs.LineCells.BimoduleEnds
import Canon.Lemmas.PrTensor.Proofs.LineCells.MorphismDiagrams
import Canon.Lemmas.PrTensor.Proofs.LineCells.SegalReadings
import Canon.Lemmas.PrTensor.Proofs.LineReadings.LevelReading
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Transformations
import Canon.Lemmas.PrTensor.Proofs.PlaneReadings.Equivalence
import Canon.PrTensor.Presentation.Proofs.Model.LevelOne

/-!
# The objects are tensor categories and the 1-morphisms are bimodule categories

Every object of the Morita category of algebras in the 2-category of finite families of locally
presentable linear categories lies in the component of the objects whose diagram is that of a
presentable tensor category.  Every 1-morphism between two of these lies in the component of the
1-morphisms whose diagram is that of a bimodule category.

## Main results

* `PrTensor.exists_tensorCat_of_object`: the objects.
* `PrTensor.exists_bimodule_of_morphism`: the 1-morphisms.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat HigherCat HigherCat.Bridge
open BraidedDualizability.TensModel
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open Canon.MultiSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion)
open ComparisonTheorems.TCPresentation.Diagrams (isoApp)
open ComparisonTheorems.TCPresentation.Points (chainPlaces)
open PrTensor.AlgebraPoints
open Supplements (HasInverse)

namespace PrTensor

variable {k : Type w} [Field k]

/-- The diagram of a collage is written by this collage. -/
def collageReading {a : ℕ} (B : Collage k (Fin (a + 1))) :
    PointReading B (levelDiagram (chainPlaces.{w + 2} a) (LevelData.ofCollage B)).as :=
  levelReading (𝟙 (FinPtd.ofGamma.obj (1 : ℕ))) (LevelData.ofCollage B)

/-- Segal diagrams that are written by the same collage are joined by a transformation whose 1-cells
are equivalences over identities. -/
theorem IsSegalDiagram.exists_trans_of_readings {a : ℕ}
    {A A' : Diagrams (chainShape.{w + 2} a) (PrOp2.{w} k)} (hA : IsSegalDiagram A.as)
    (hA' : IsSegalDiagram A'.as) {B : Collage k (Fin (a + 1))} (ρ : PointReading B A.as)
    (ρ' : PointReading B A'.as) :
    ∃ σ : A ⟶ A', KeepsIndices σ ∧ ∀ s, HasInverse (σ.app s) := by
  obtain ⟨σ, τ, hσ, -, ⟨η⟩, ⟨ε⟩⟩ := ρ.exists_equivalence ρ' (hA.sameIndices hA')
  exact ⟨σ, hσ, fun s => ⟨τ.app s, ⟨isoApp η s⟩, ⟨isoApp ε s⟩⟩⟩

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 1}
  (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
  {X : Canon.MultiSimplicialSpace.{w + 2} 3} {j : X ⟶ Y.obj (1 : ℕ)}

include hι

/-- The diagrams of objects satisfy the Segal condition. -/
theorem isSegalDiagram_tensorDiagram (x : X.Object) :
    IsSegalDiagram (tensorDiagram (j ≫ ι.app (1 : ℕ)) x).as :=
  isSegalDiagram_algebraDiagram hι j _ _ _

/-- The diagrams of 1-morphisms satisfy the Segal condition. -/
theorem isSegalDiagram_bimoduleDiagram {x y : X.Object} (z : (Hom x y).Object) :
    IsSegalDiagram (bimoduleDiagram (j ≫ ι.app (1 : ℕ)) z).as :=
  isSegalDiagram_algebraDiagram hι j _ _ _

variable (hj : ∀ K, IsComponentInclusion (j.app K))

include hj

/-- **The objects are presentable tensor categories**: every object lies in the component of the
objects whose diagram is that of some tensor category. -/
theorem exists_tensorCat_of_object (z : X.Object) :
    ∃ C : Canon.TensorCat.{w, w, w + 1} k, ∀ x : X.Object,
      tensorDiagram (j ≫ ι.app (1 : ℕ)) x =
          levelDiagram (chainPlaces 0) (LevelData.ofCollage (TensorCat.collage C)) →
        SSet.π₀.mk x = SSet.π₀.mk z := by
  have h (x : X.Object) := isSegalDiagram_tensorDiagram hι (j := j) x
  obtain ⟨C, ⟨ρ⟩⟩ := (h z).exists_tensorReading
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨σ, hσ, hσ'⟩ := (h x).exists_trans_of_readings (h z)
    (hx ▸ collageReading (TensorCat.collage C)) ρ
  exact π₀_mk_eq_of_trans (PrOp2.isSymmetricMonoidal_rowsProj k) hι hj
    (isCellInclusion_zero X) _ _ rfl rfl rfl
      (fun s => isUnitArrow_of_hasInverse (hσ' s) (hσ s)) fun _ h => absurd rfl h

/-- **The 1-morphisms are bimodule categories**: every 1-morphism between objects whose diagrams are
those of tensor categories lies in the component of the 1-morphisms whose diagram is that of some
bimodule category over these. -/
theorem exists_bimodule_of_morphism
    (h : ∀ {C D : Canon.TensorCat.{w, w, w + 1} k} (M : Canon.TensorCatBimodule C D),
      ∃ (x y : X.Object) (z : (Hom x y).Object), bimoduleDiagram (j ≫ ι.app (1 : ℕ)) z =
        levelDiagram (chainPlaces 1) (TensorCatBimodule.moritaLevel M).1)
    {x y : X.Object} {C D : Canon.TensorCat.{w, w, w + 1} k}
    (hx : tensorDiagram (j ≫ ι.app (1 : ℕ)) x =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage (TensorCat.collage C)))
    (hy : tensorDiagram (j ≫ ι.app (1 : ℕ)) y =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage (TensorCat.collage D)))
    (z : (Hom x y).Object) : ∃ M : Canon.TensorCatBimodule C D, ∀ z' : (Hom x y).Object,
      bimoduleDiagram (j ≫ ι.app (1 : ℕ)) z' =
          levelDiagram (chainPlaces 1) (TensorCatBimodule.moritaLevel M).1 →
        SSet.π₀.mk z' = SSet.π₀.mk z := by
  have hz {x y : X.Object} (z : (Hom x y).Object) := isSegalDiagram_bimoduleDiagram hι (j := j) z
  obtain ⟨C₀, D₀, M₀, ⟨ρ⟩⟩ := (hz z).exists_bimoduleReading
  obtain ⟨x₀, y₀, z₀, h₀⟩ := h M₀
  obtain ⟨σ, hσ, hσ'⟩ := (h₀ ▸ hz z₀ : IsSegalDiagram (levelDiagram (chainPlaces.{w + 2} 1)
    (TensorCatBimodule.moritaLevel M₀).1).as).exists_trans_of_readings (hz z)
      (collageReading (TensorCatBimodule.collage M₀)) ρ
  obtain ⟨M, τ, hτ, hτ', hi⟩ := exists_bimodule_of_ends M₀
    ((restrictObj_bimoduleDiagram _ z 1).trans hx) ((restrictObj_bimoduleDiagram _ z 0).trans hy)
      hσ hσ'
  exact ⟨M, fun z' hz' => π₀_mk_bimodule_eq (PrOp2.isSymmetricMonoidal_rowsProj k) hι hj hz' rfl
    (fun s => isUnitArrow_of_hasInverse (hτ' s) (hτ s)) hi⟩

end PrTensor
