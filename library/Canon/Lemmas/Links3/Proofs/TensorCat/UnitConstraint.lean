import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.RightZigzag
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.InducedFunctorCongr

/-!
# Unit constraints of composites of bimodule categories

A bimodule category is its own composite with a regular one, presented by the action. Every other
presentation that is a unit constraint differs from this one by an isomorphism of presentations,
so that a functor induced between composites can be taken relative to the action.

## Main results

* `Published3.Links.BimoduleAdjunction.isInducedFunctor_of_source`,
  `Published3.Links.BimoduleAdjunction.isInducedFunctor_of_target`: being induced does not change
  when the presentations are replaced by isomorphic ones.
* `Published3.Links.BimoduleAdjunction.isInducedFunctor_ofLeftAction`,
  `Published3.Links.BimoduleAdjunction.isInducedFunctor_ofRightAction`: a unit constraint is
  isomorphic to the presentation by the action.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace Published3.Links.BimoduleAdjunction

variable {k : Type u} [Field k] {A B C : TensCat k}

section Composition

variable {M M' : BimodCatB A B} {N N' : BimodCatB B C} {P P' : BimodCatB A C}
  {c c₂ : BimodCatB.Composite M N P} {c' c₂' : BimodCatB.Composite M' N' P'}
  {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}

/-- An isomorphism of presentations can be put before an induced functor. -/
theorem isInducedFunctor_of_source (h₀ : BimodCatB.IsInducedFunctor c₂ c (𝟙 M) (𝟙 N) (𝟙 P))
    (h : BimodCatB.IsInducedFunctor c c' F G H) : BimodCatB.IsInducedFunctor c₂ c' F G H :=
  TensorCat.IsInducedFunctor.of_iso (TensorCat.BimoduleFunctor.leftUnitor H.toBimoduleFunctor)
    (TensorCat.IsInducedFunctor.congr c'.bimoduleStructure.2
      (TensorCat.BimoduleFunctor.leftUnitor F.toBimoduleFunctor)
      (TensorCat.BimoduleFunctor.leftUnitor G.toBimoduleFunctor)
      (TensorCat.IsInducedFunctor.comp h₀ h))

/-- An isomorphism of presentations can be put after an induced functor. -/
theorem isInducedFunctor_of_target
    (h₀ : BimodCatB.IsInducedFunctor c' c₂' (𝟙 M') (𝟙 N') (𝟙 P'))
    (h : BimodCatB.IsInducedFunctor c c' F G H) : BimodCatB.IsInducedFunctor c c₂' F G H :=
  TensorCat.IsInducedFunctor.of_iso (TensorCat.BimoduleFunctor.rightUnitor H.toBimoduleFunctor)
    (TensorCat.IsInducedFunctor.congr c₂'.bimoduleStructure.2
      (TensorCat.BimoduleFunctor.rightUnitor F.toBimoduleFunctor)
      (TensorCat.BimoduleFunctor.rightUnitor G.toBimoduleFunctor)
      (TensorCat.IsInducedFunctor.comp h h₀))

/-- An isomorphism of presentations can be inverted. -/
theorem isInducedFunctor_id_symm (h : BimodCatB.IsInducedFunctor c c₂ (𝟙 M) (𝟙 N) (𝟙 P)) :
    BimodCatB.IsInducedFunctor c₂ c (𝟙 M) (𝟙 N) (𝟙 P) := by
  obtain ⟨H, hH⟩ := PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c₂ c (𝟙 M) (𝟙 N)
  obtain ⟨e⟩ := nonempty_iso_of_inducedFunctor (isInducedFunctor_of_target h hH)
    (show BimodCatB.IsInducedFunctor c₂ c₂ (𝟙 M) (𝟙 N) (𝟙 P) from
      TensorCat.isInducedFunctor_id c₂.functor)
  exact TensorCat.IsInducedFunctor.of_iso ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩ hH

end Composition

variable {M : BimodCatB A B}

/-- A left unit constraint is the presentation by the left action. -/
theorem isInducedFunctor_ofLeftAction {l : BimodCatB.Composite (BimodCatB.regular A) M M}
    (hl : IsLeftUnitBimodComposite l) :
    BimodCatB.IsInducedFunctor l (BimodCatB.Composite.ofLeftAction M) (𝟙 (BimodCatB.regular A))
      (𝟙 M) (𝟙 M) := by
  obtain ⟨e, e₁, e₂, e₃, e₄⟩ := hl
  refine ⟨e, fun {a a' m m'} f g => ?_, fun a a' m => ?_, fun a' a m => ?_, fun a m b => ?_⟩
  · refine (Category.assoc _ _ _).trans ((e₁ f g).trans ?_)
    exact congrArg ((e a m).hom ≫ ·) (MonoidalLeftAction.actionHom_def f g)
  · change (l.functor.balancing a a' m).hom ≫ (e a (a' ⊙ₗ m)).hom ≫ a ⊴ₗ 𝟙 (a' ⊙ₗ m) =
      (e (a ⊗ a') m).hom ≫ 𝟙 (a ⊗ a') ⊵ₗ m ≫ (αₗ a a' m).hom
    simpa using e₂ a a' m
  · change (l.leftLinear m).δₗ a' a ≫ 𝟙 _ ≫ a' ⊴ₗ (e a m).hom =
      (e (a' ⊗ a) m).hom ≫ 𝟙 (a' ⊗ a) ⊵ₗ m ≫ (αₗ a' a m).hom
    simpa using e₃ a' a m
  · change δᵣ (l.functor.functor.obj a) m b ≫ 𝟙 _ ≫ (e a m).hom ⊵ᵣ b =
      (e a (m ⊙ᵣ b)).hom ≫ a ⊴ₗ 𝟙 (m ⊙ᵣ b) ≫
        (TensorCat.BimoduleCategory.middleAssocIso a m b).inv
    simpa using e₄ a m b

/-- A right unit constraint is the presentation by the right action. -/
theorem isInducedFunctor_ofRightAction {r : BimodCatB.Composite M (BimodCatB.regular B) M}
    (hr : IsRightUnitBimodComposite r) :
    BimodCatB.IsInducedFunctor r (BimodCatB.Composite.ofRightAction M) (𝟙 M)
      (𝟙 (BimodCatB.regular B)) (𝟙 M) := by
  obtain ⟨e, e₁, e₂, e₃, e₄⟩ := hr
  refine ⟨e, fun {m m' b b'} f g => ?_, fun m b b' => ?_, fun a m b => ?_, fun m b b' => ?_⟩
  · refine (Category.assoc _ _ _).trans ((e₁ f g).trans ?_)
    exact congrArg ((e m b).hom ≫ ·) (MonoidalRightAction.actionHom_def f g)
  · change (r.functor.balancing m b b').hom ≫ (e m (b ⊗ b')).hom ≫ m ⊴ᵣ 𝟙 (b ⊗ b') =
      (e (m ⊙ᵣ b) b').hom ≫ 𝟙 (m ⊙ᵣ b) ⊵ᵣ b' ≫ (αᵣ m b b').inv
    simpa using e₂ m b b'
  · change δₗ (r.functor.functor.flip.obj b) a m ≫ 𝟙 _ ≫ a ⊴ₗ (e m b).hom =
      (e (a ⊙ₗ m) b).hom ≫ 𝟙 (a ⊙ₗ m) ⊵ᵣ b ≫
        (TensorCat.BimoduleCategory.middleAssocIso a m b).hom
    simpa using e₃ a m b
  · change δᵣ (r.functor.functor.obj m) b b' ≫ 𝟙 _ ≫ (e m b).hom ⊵ᵣ b' =
      (e m (b ⊗ b')).hom ≫ m ⊴ᵣ 𝟙 (b ⊗ b') ≫ (αᵣ m b b').hom
    simpa using e₄ m b b'

end Published3.Links.BimoduleAdjunction
