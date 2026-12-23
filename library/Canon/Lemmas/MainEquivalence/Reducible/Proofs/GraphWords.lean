import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.VacuumValues
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.ColourTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.AgreeingTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AgreeingTuples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.BraidedProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DirectImageWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExactProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PerfectImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SectionImages
import Canon.Lemmas.MainEquivalence.Reducible.TupleActions
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedExterior

/-!
# Functors that agree on words, on a graph

Let two homological functors on local systems with values in `B` agree on words.  So do their
composites with the direct image from local systems with values in `B × B₂`, and these agree on all
products of labels.  If the functions on a section `d : B ⟶ B × B₂` are the telescope of a label
that begins to move, the functors agree on labels after pullback along `d`.

## Main result

* `SatakeTheory.MainEquivalence.AgreeOnWords.agreeOnLabels_graph`
-/

noncomputable section

universe t u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor Limits
  _root_.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B B₂ : Prestack k} {𝒱 𝒱₂ 𝒲 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] [BraidedCategory 𝒱] [Category* 𝒱₂] [MonoidalCategory 𝒱₂]
  [BraidedCategory 𝒱₂] [Category* 𝒲] [MonoidalCategory 𝒲]
  {V : 𝒱 ⥤ sheafColours B} [V.Braided] {V₂ : 𝒱₂ ⥤ sheafColours B₂} [V₂.Braided]
  {E : 𝒲 ⥤ 𝒱} [E.Monoidal]

/-- Functors that agree on words agree on all products of labels of a product, after direct
images. -/
private theorem AgreeOnWords.agreeOnLabels_prod (hB₂ : IsPerfectArtinStack (localSystems X B₂))
    {R : _} (a : LanglandsSpectral.colourPullback (localSystemsMap X (prod.fst B B₂)) ⊣ R)
    {𝒰 : Type*} [Category* 𝒰] {F F' : sheafColours (localSystems X B) ⥤ 𝒰}
    (h : AgreeOnWords x V E F F') :
    AgreeOnLabels (insertLabels x (exteriorValues V V₂) (E.prod (𝟭 𝒱₂))) (R ⋙ F) (R ⋙ F') := by
  let := pairBraiding 𝒱 𝒱₂
  let : (exteriorValues V V₂).Braided := Functor.prodTensorBraided _ _
  let : (exteriorValues V V₂ ⋙ LanglandsSpectral.colourPullback
    (evaluationAt x (prod B B₂))).Braided := inferInstance
  have h₁ := (h.directImage x V₂ (𝟭 𝒱₂) hB₂ a).agreeOnTuples
  exact AgreeOnTuples.agreeOnLabels (Ψ := exteriorValues V V₂ ⋙ LanglandsSpectral.colourPullback
    (evaluationAt x (prod B B₂))) h₁

/-- **Functors that agree on words** agree on labels after pullback along a graph. -/
theorem AgreeOnWords.agreeOnLabels_graph (hB : IsPerfectArtinStack (localSystems X B))
    (hB₂ : IsPerfectArtinStack (localSystems X B₂))
    (hP : IsPerfectArtinStack (localSystems X (prod B B₂))) {d : B ⟶ prod B B₂}
    (hd : d ≫ prod.fst B B₂ = 𝟙 B)
    {F F' : StableHomotopy (isStableCategory_qcoh (localSystems X B)) ⥤ AddCommGrpCat.{t}}
    (hF : F.IsHomological ∧ ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) F)
    (hF' : F'.IsHomological ∧ ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) F')
    {A : sheafColours (localSystems X (prod B B₂))}
    {β : (LanglandsSpectral.colourPullback (localSystemsMap X d)).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X d) β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X (prod B B₂))))]
    {J : 𝒲 × 𝒱₂} (T : LabelTelescope.{u} (Ψ := exteriorValues V V₂ ⋙
      LanglandsSpectral.colourPullback (evaluationAt x (prod B B₂))) (J := (E.prod (𝟭 _)).obj J)
        ((insertLabels x (exteriorValues V V₂) (E.prod (𝟭 _))).app J) (ofSheafColours _)
          ((ofSheafColours _).obj A))
    (h : AgreeOnWords x V E (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F')) :
    AgreeOnLabels (insertLabels x (exteriorValues V V₂) (E.prod (𝟭 _)))
      (LanglandsSpectral.colourPullback (localSystemsMap X d) ⋙ ofSheafColours _ ⋙ F)
      (LanglandsSpectral.colourPullback (localSystemsMap X d) ⋙ ofSheafColours _ ⋙ F') := by
  have := quasicategory_dgAlgebra k
  obtain ⟨R, a, -⟩ := exists_colourPullback_adjunction _
    (hasPerfectFibres_localSystemsMap_fst (V := B) hB₂)
  obtain ⟨R', ⟨a'⟩, ⟨i⟩⟩ := exists_inverseImage_adjunction a
  have hs : localSystemsMap X d ≫ localSystemsMap X (prod.fst B B₂) = 𝟙 _ := by
    rw [← localSystemsMap_comp, hd, localSystemsMap_id]
  obtain ⟨j⟩ := hβ.nonempty_tensorLeft_comp_iso hB hP hs a
  have h₂ := (h.agreeOnLabels_prod (V₂ := V₂) hB₂ a).of_iso (Functor.isoWhiskerRight i.symm F)
    (Functor.isoWhiskerRight i.symm F')
  obtain ⟨_, h₃⟩ := isHomological_directImage_comp hP hB a' hF
  obtain ⟨_, h₄⟩ := isHomological_directImage_comp hP hB a' hF'
  have hℕ : HasColimitsOfShape (Discrete ℕ)
      (StableHomotopy (isStableCategory_qcoh (localSystems X (prod B B₂)))) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have h₅ (E : StableHomotopy (isStableCategory_qcoh (localSystems X (prod B B₂))) ⥤
      AddCommGrpCat.{t}) (hE : ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) E) :
      Limits.PreservesColimitsOfShape (Discrete ℕ) E :=
    have := hE (ULift ℕ)
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) E
  have := h₃ (ULift ℕ)
  have := h₄ (ULift ℕ)
  have := h₅ _ h₃
  have := h₅ _ h₄
  have := (isEquivalence_and_additive_ofSheafColours (isCoCartesianFamily_moduleFamilyProj k)
    (localSystems X (prod B B₂))).1
  have h₆ := T.agreeOnLabels (R' ⋙ F) (R' ⋙ F') (fun n hn M => @isIso_nsmul_id k _ _ _
    (inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_qcoh
      (localSystems X (prod B B₂)))))) n hn M) exists_tensorRight_functor h₂
  let e (G : StableHomotopy (isStableCategory_qcoh (localSystems X B)) ⥤ AddCommGrpCat.{t}) :
      tensorLeft A ⋙ ofSheafColours _ ⋙ R' ⋙ G ≅
        LanglandsSpectral.colourPullback (localSystemsMap X d) ⋙ ofSheafColours _ ⋙ G :=
    Functor.isoWhiskerLeft (tensorLeft A) (Functor.isoWhiskerRight i G) ≪≫
      Functor.isoWhiskerRight j (ofSheafColours _ ⋙ G)
  exact h₆.of_iso (e F) (e F')

end SatakeTheory.MainEquivalence

end
