/-
Associativity isomorphisms of the products that a lift presents on its values.
-/
import Canon.Lemmas.CategoricalGroup.Obstruction
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.AssociatorNaturality
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.Lemmas.TensorCat.GradedExtension.DefectOfRealisation
import Canon.Lemmas.TensorCat.InducedFunctorComp

/-!
# Associativity isomorphisms over a lift

The tensorators of a lift `T` carry the products of the presentation to composites with values
`T (g h)`. Coherence of `T` makes their associativity equivalence isomorphic to the identity.

* `TensorCat.BrauerPicardPresentation.nonempty_assocIso_liftComposite`: there are associativity
  isomorphisms between the composites of a lift.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup

open GradedExtension.Realisation (liftComposite tensoratorTo isInduced_liftComposite)

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]

/-- The tensorators of a lift are associative. -/
theorem tensoratorTo_assoc (T : MonoidalFunctor (Discrete G) P) {g h l gh hl m : G}
    (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m) (q' : g * hl = m) :
    (α_ (T.obj ⟨g⟩) (T.obj ⟨h⟩) (T.obj ⟨l⟩)).hom ≫
        (𝟙 (T.obj ⟨g⟩) ⊗ₘ tensoratorTo T q) ≫ tensoratorTo T q' =
      (tensoratorTo T p ⊗ₘ 𝟙 (T.obj ⟨l⟩)) ≫ tensoratorTo T p' := by
  rw [id_tensorHom, tensorHom_id]
  exact compTo_assoc (functorFamily T) (discrepancy_functorFamily T) p q p' q'

namespace BrauerPicardPresentation

variable (S : BrauerPicardPresentation k C P) (T : MonoidalFunctor (Discrete G) P)

/-- The two bracketings of the composites presented on the values of a lift are related by an
associativity isomorphism. -/
theorem nonempty_assocIso_liftComposite {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
    (p' : gh * l = m) (q' : g * hl = m) :
    Nonempty (BimodClass.AssocIso (liftComposite S T p) (liftComposite S T p')
      (liftComposite S T q) (liftComposite S T q')) := by
  obtain ⟨a', -, ha', -, -⟩ := FinBimodCat.Composite.exists_isAssociator (liftComposite S T p)
    (liftComposite S T p') (liftComposite S T q) (liftComposite S T q')
  obtain ⟨i₁⟩ := S.map_id (T.obj ⟨l⟩)
  obtain ⟨i₂⟩ := S.map_id (T.obj ⟨g⟩)
  have h₁ : (S.tensor (T.obj ⟨g⟩ ⊗ T.obj ⟨h⟩) (T.obj ⟨l⟩)).IsInduced (liftComposite S T p')
      (S.map (tensoratorTo T p)) (𝟙 _)
      (S.map (tensoratorTo T p ⊗ₘ 𝟙 (T.obj ⟨l⟩)) ≫ S.map (tensoratorTo T p')) :=
    IsInducedFunctor.congr (liftComposite S T p').isBimoduleBalanced
      (Bicategory.rightUnitor (S.map (tensoratorTo T p)))
      (Bicategory.rightUnitor (S.map (𝟙 (T.obj ⟨l⟩))) ≪≫ i₁)
      (IsInducedFunctor.comp (S.map_tensor (tensoratorTo T p) (𝟙 (T.obj ⟨l⟩)))
        (isInduced_liftComposite p'))
  have h₂ : (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩ ⊗ T.obj ⟨l⟩)).IsInduced (liftComposite S T q')
      (𝟙 _) (S.map (tensoratorTo T q))
      (S.map (𝟙 (T.obj ⟨g⟩) ⊗ₘ tensoratorTo T q) ≫ S.map (tensoratorTo T q')) :=
    IsInducedFunctor.congr (liftComposite S T q').isBimoduleBalanced
      (Bicategory.rightUnitor (S.map (𝟙 (T.obj ⟨g⟩))) ≪≫ i₂)
      (Bicategory.rightUnitor (S.map (tensoratorTo T q)))
      (IsInducedFunctor.comp (S.map_tensor (𝟙 (T.obj ⟨g⟩)) (tensoratorTo T q))
        (isInduced_liftComposite q'))
  obtain ⟨e⟩ := FinBimodCat.Composite.IsAssociator.nonempty_iso_comp
    (S.map_associator (T.obj ⟨g⟩) (T.obj ⟨h⟩) (T.obj ⟨l⟩)) ha' (isInduced_liftComposite p) h₁
    (isInduced_liftComposite q) h₂
  let f := (tensoratorTo T p ⊗ₘ 𝟙 (T.obj ⟨l⟩)) ≫ tensoratorTo T p'
  obtain ⟨c₁⟩ := S.map_comp (tensoratorTo T p ⊗ₘ 𝟙 (T.obj ⟨l⟩)) (tensoratorTo T p')
  obtain ⟨c₂⟩ := S.map_comp (α_ (T.obj ⟨g⟩) (T.obj ⟨h⟩) (T.obj ⟨l⟩)).hom
    ((𝟙 (T.obj ⟨g⟩) ⊗ₘ tensoratorTo T q) ≫ tensoratorTo T q')
  obtain ⟨c₃⟩ := S.map_comp (𝟙 (T.obj ⟨g⟩) ⊗ₘ tensoratorTo T q) (tensoratorTo T q')
  let u : S.map f ≫ a' ≅ S.map f :=
    Bicategory.whiskerRightIso c₁ _ ≪≫ e ≪≫ Bicategory.whiskerLeftIso _ c₃.symm ≪≫ c₂.symm ≪≫
      eqToIso (congrArg S.map (tensoratorTo_assoc T p q p' q'))
  obtain ⟨J, -, ⟨η⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence (S.map f) (S.map_isEquiv f).2
  exact BimodClass.nonempty_assocIso ha' ((Bicategory.leftUnitor a').symm ≪≫
    Bicategory.whiskerRightIso η.symm a' ≪≫ Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso J u ≪≫ η)

end BrauerPicardPresentation

end TensorCat

end
