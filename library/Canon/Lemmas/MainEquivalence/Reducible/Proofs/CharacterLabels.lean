import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RestrictedSheaves
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.GraphTelescope
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.GraphLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.GraphWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UniversalLabels
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# Functors that agree on words, and labels that move with a character

Let `χ` be a character of a reductive group, and let the inverse of `χ` be a label that may move.
If two homological functors on its local systems agree on words, they agree on products of labels
`E W ⊗ χ^* N` that move.

## Main result

* `SatakeTheory.MainEquivalence.AgreeOnWords.agreeOnLabels_twisted`
-/

noncomputable section

universe t u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory BraidRep SatakeTheory SatakeTheory.CoarseFunctor Limits FDComod
  HopfAlgebra _root_.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : point k ⟶ schemeDeRham X} {L : Type u} [CommRing L] [HopfAlgebra k L]
  [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)] {BM : Prestack k}
  {ηM : classifyingPoints k L ⟶ BM.obj} {𝒲 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲]

/-- **Functors that agree on words** agree on products of labels that move with a character. -/
theorem AgreeOnWords.agreeOnLabels_twisted (hL : HopfAlgebra.IsReductive k L)
    (hηM : IsClassifyingStack k L ηM) {G : _} (hG : IsRealisation ηM G)
    {E : 𝒲 ⥤ FDComod.{u, u} k L} [E.Monoidal] {χ : AddMonoidAlgebra k ℤ →ₐc[k] L}
    (hχ : E.essImage ((corestrict χ.toCoalgHom).obj
      (characterObj (.single (-1) 1) (AddMonoidAlgebra.isGroupLikeElem_single_one _))))
    {F F' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤ AddCommGrpCat.{t}}
    [F.IsHomological] [F'.IsHomological]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F']
    (h : AgreeOnWords x hG.sheaves E (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F')) :
    AgreeOnLabels (insertTwisted E χ x hG.sheaves) (ofSheafColours _ ⋙ F)
      (ofSheafColours _ ⋙ F') := by
  have := quasicategory_dgAlgebra k
  obtain ⟨B₂, η₂, -, hη₂, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k ℤ)
    (isEquivalence_toAnimated k)
  obtain ⟨G₂, hG₂⟩ := exists_isRealisation hη₂
  obtain ⟨q, hq⟩ := LanglandsTheory.exists_inducedMap hηM hη₂ χ
  -- the three stacks of local systems
  have h₂ := isReductive_addMonoidAlgebra k ℤ
  obtain ⟨hP, _⟩ := isReductive_tensorProduct hL h₂
  have : Algebra.Smooth k L := hL.1
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := h₂.1
  have : Algebra.Smooth k (TensorProduct k L (AddMonoidAlgebra k ℤ)) := hP.1
  have hBM : IsPerfectArtinStack (localSystems X BM) := isPerfectArtinStack_localSystems hL hηM
  have hB₂ : IsPerfectArtinStack (localSystems X B₂) := isPerfectArtinStack_localSystems h₂ hη₂
  have hBP : IsPerfectArtinStack (localSystems X (prod BM B₂)) :=
    isPerfectArtinStack_localSystems hP (isClassifyingStack_productClassifyingMap hηM hη₂)
  -- the functions on the graph
  let D := LanglandsSpectral.colourPullback (localSystemsMap X (prod.lift (𝟙 BM) q))
  obtain ⟨-, -, -, hD⟩ := exists_pushforward_perfect (isCoCartesianFamily_moduleFamilyProj k)
    (localSystemsMap X (prod.lift (𝟙 BM) q)) hBM hBP
  have : D.IsLeftAdjoint := hD
  have hβ := isDirectImage_counit (CategoryTheory.Adjunction.ofIsLeftAdjoint D) (𝟙_ _)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X (prod BM B₂)))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  obtain ⟨ρ, _⟩ := IsRealisation.exists_sheaves_iso hq hG₂ hG
  obtain ⟨W, hW⟩ := hχ
  obtain ⟨T⟩ := exists_graphTelescope x hL hηM hη₂ hG hG₂ hq hW (isUniversalArrowTo_integralUnit
    (exteriorValues hG.sheaves hG₂.sheaves) (E.prod (𝟭 _)) (W, weightLine k 1)) hβ
  exact AgreeOnLabels.of_graph (prod.lift_fst _ _) (prod.lift_snd _ _) ρ (h.agreeOnLabels_graph hBM
    hB₂ hBP (prod.lift_fst _ _) ⟨‹_›, ‹_›⟩ ⟨‹_›, ‹_›⟩ hβ (J := (W, weightLine k 1)) T)

end SatakeTheory.MainEquivalence

end
