/-
1-morphisms between finite tensor categories are finite bimodule categories.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.EdgeDiagrams
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.StartDiagrams
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.BimoduleExtensions
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ConstantChains

/-!
# The 1-morphisms between finite tensor categories

Every 1-morphism of the part on the finite tensor categories between the images of two of these is
homotopic to the image of a finite bimodule category.

## Main results

* `Supplements.WritesStrings.startDiagram_obj`, `startDiagram_bimodule`: the diagrams of the
  images of finite tensor categories and of finite bimodule categories.
* `Supplements.WritesStrings.exists_bimodule`: the 1-morphisms are finite bimodule categories.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Bicategory HigherCat HigherCat.Bridge Published2.DuskinNerve
open CartesianMonoidalCategory (fst)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points
open ComparisonTheorems.TCPresentation.Diagrams (restrictMap)
open BraidedDualizability.BrTensModel.Small (UTrans)
open Canon.GammaSpace Canon.MultiSimplicialSpace

namespace Supplements

variable {k : Type w} [Field k]

/-- A transformation by equivalences over identities is one by equivalences that keep the indices,
at the start of the maps and of the chains. -/
theorem exists_startTrans {K : Fin (1 + 1 + 1) → SimplexCategory}
    {D D' : Diagram (cellShape.{w + 2} K) (Chains (RexOp.{w} k) (K 2))}
    {σ : Diagrams.mk D ⟶ Diagrams.mk D'} (hσ : ∀ s, IsUnitCell (σ.app s)) :
    ∃ τ : startDiagram D ⟶ startDiagram D', KeepsIndices τ ∧ ∀ s, HasInverse (τ.app s) :=
  ⟨Chains.evalMap 0 (restrictMap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0)) σ),
    fun _ => index_of_isUnitCell (hσ _), fun _ =>
      (hasInverse_of_isEquivalenceEdge (hσ _).1).obj 0⟩

/-- A transformation of diagrams of 1-cells by equivalences that keep the indices is one of the
diagrams of chains by equivalences over identities.  If the former is an identity at the ends up to
isomorphism, then so is the latter. -/
theorem exists_trans_of_low {X Y : Diagrams (chainShape.{w + 2} 1) (RexOp.{w} k)}
    {D D' : Diagram (cellShape.{w + 2} oneIndex) (Chains (RexOp.{w} k) ⦋0⦌)}
    (hX : (Chains.constDiagram ⦋0⦌ X.as).comap (fst _ Δ[0]) = D)
    (hY : (Chains.constDiagram ⦋0⦌ Y.as).comap (fst _ Δ[0]) = D') {ψ : X ⟶ Y} (hψ : KeepsIndices ψ)
    (hψ' : ∀ s, HasInverse (ψ.app s))
    (h : ∀ p, ∃ h, Nonempty (restrictMap (endMap p) ψ ≅ eqToHom h)) :
    ∃ σ : Diagrams.mk D ⟶ Diagrams.mk D', (∀ s, IsUnitCell (σ.app s)) ∧
      ∀ p : Fin 2, ∃ h, Nonempty (restrictMap (cellShapeMap (endIndex p)) σ ≅ eqToHom h) := by
  subst hX hY
  exact ⟨highTrans ψ, fun _ => (hψ' _).isUnitCell fun i => hψ _ i, fun p =>
    exists_restrictMap_highTrans_iso (CartesianMonoidalCategory.tensorHom_fst _ _) (h p)⟩

namespace WritesStrings

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι)
  {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)} (hU : WritesStrings ι U)
  [PerfectField k] (C D : Canon.FiniteTensorCat.{w, w, w + 1} k)

/-- The diagram at the start of the image of a finite tensor category. -/
theorem startDiagram_obj :
    startDiagram (partDiagram ι (tensorPart.inclusion ι) (K := Canon.MultiSimplex.zero 3)
        ((hU.cellImages hι).1 C)) =
      levelDiagram (chainPlaces 0) (Canon.LevelData.ofCollage C.collage) :=
  startDiagram_partDiagram hι hU (K := Canon.MultiSimplex.zero 3)
    ((normalMoritaCellData k).cells.anchor.obj C)

/-- The diagram at the start of the image of a finite bimodule category. -/
theorem startDiagram_bimodule {C D : Canon.FiniteTensorCat.{w, w, w + 1} k}
    (M : Canon.FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    startDiagram (partDiagram ι (tensorPart.inclusion ι) (K := oneIndex)
        (((hU.cellImages hι).2 C D).1 M).1) =
      levelDiagram (chainPlaces 1) M.moritaLevel.1 :=
  startDiagram_partDiagram hι hU (K := oneIndex)
    ((normalMoritaCellData k).cells.anchor.bimodule M).1

/-- Every 1-morphism of the part between finite tensor categories is homotopic to a finite bimodule
category. -/
theorem exists_bimodule (z : (((toGammaSpace (tensorPart ι)).level 1).Hom
      ((hU.cellImages hι).1 C) ((hU.cellImages hι).1 D)).Object) :
    ∃ M, SSet.π₀.mk (((hU.cellImages hι).2 C D).1 M) = SSet.π₀.mk z := by
  obtain ⟨C', D', M, ⟨e⟩⟩ := exists_edge_bimodule hι hU.writesLevels z.1
  obtain ⟨σ', hσ'⟩ := exists_trans_of_edge hι (i := tensorPart.inclusion ι) (K := oneIndex) e
  obtain ⟨σ, hσ⟩ := exists_startTrans (K := oneIndex) hσ'
  have hz (p : Fin 2) := startDiagram_end (ι := ι) (tensorPart.inclusion ι) z p
  obtain ⟨N, hN⟩ := exists_bimodule_trans M (startDiagram_bimodule hι hU M)
    ((hz 1).trans (startDiagram_obj hι hU C)) ((hz 0).trans (startDiagram_obj hι hU D)) hσ.1 hσ.2
  obtain ⟨ψ, hψ, hψ', h⟩ := hN _ (startDiagram_bimodule hι hU N)
  obtain ⟨τ, hτ, hτ'⟩ := exists_trans_of_low (comap_fst_lowDiagram _) (comap_fst_lowDiagram _)
    hψ hψ' h
  exact ⟨N, π₀_mk_hom_eq_of_trans hι (isComponentInclusion_tensorPart ι (1 : ℕ)) hτ hτ'⟩

end WritesStrings

end Supplements
