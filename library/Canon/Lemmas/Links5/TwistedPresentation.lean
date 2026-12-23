/-
Presentations of the representations of a commutative group as a composite of themselves with
themselves, with lineators twisted by a group element.
-/
import Canon.Lemmas.BraidedDualizability.TwistedUnitComposite
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.PrTensor.InducedFunctor

/-!
# Twisted presentations

For a commutative group `G`, the tensor product presents the regular centered bimodule category of
the representations of `G` as the composite of itself with itself. It still does if the left or the
right lineators of the tensor product are twisted by the action of an element `g` of `G`. The
identity functors then induce the identity functor with lineators twisted by `g`.

* `Published5Lemmas.repTensor k G`: the presentation by the tensor product.
* `Published5Lemmas.twistedLeft k g`, `Published5Lemmas.twistedRight k g`: the twisted
  presentations.
* `Published5Lemmas.isInducedFunctor_twistedLeft`,
  `Published5Lemmas.isInducedFunctor_twistedRight`: the functors that the identities induce.
-/

namespace Published5Lemmas

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas BraidedDualizability

open Functor.LaxLeftLinear Functor.OplaxRightLinear

universe u

variable (k : Type u) [Field k] {G : Type} [CommGroup G] (g : G)

/-- The regular centered bimodule category of the representations of `G`, over the vector spaces. -/
noncomputable abbrev repRegular (G : Type) [CommGroup G] :
    CenteredBimod (repVectCentralAlg k G) (repVectCentralAlg k G) :=
  CenteredBimod.regular (repVectCentralAlg k G)

/-- The tensor product of representations of `G`, as a presentation of the regular centered bimodule
category as a composite with itself. -/
noncomputable abbrev repTensor (G : Type) [CommGroup G] :
    CenteredBimod.Composite (repRegular k G) (repRegular k G) (repRegular k G) :=
  CenteredBimod.Composite.ofLeftAction (repRegular k G)

/-- The inverse of the action of `g` is the identity on the values of the central functor. -/
theorem actionCentralAut_inv_app_repVectCentralAlg
    (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier) :
    (actionCentralAut (ModuleCat.{u} k) g).inv.app
      ((repVectCentralAlg k G).functor.obj p).1 = 𝟙 _ := by
  have h := (actionCentralAut (ModuleCat.{u} k) g).hom_inv_id_app
    ((repVectCentralAlg k G).functor.obj p).1
  rwa [actionCentralAut_hom_app_repVectCentralAlg, Category.id_comp] at h

/-- The tensor product of representations of `G`, with left lineators twisted by the action of `g`,
as a presentation of the regular centered bimodule category as a composite with itself. -/
noncomputable def twistedLeft :
    CenteredBimod.Composite (repRegular k G) (repRegular k G) (repRegular k G) :=
  CenteredBimod.Composite.ofCenteringEq
    (@twistedUnitComposite k _ (repBrTensCat k G) (actionCentralAut (ModuleCat.{u} k) g)
      (isMonoidal_actionCentralAut g))
    fun p c m => by
      refine ((CenteredBimod.Composite.ofLeftAction (repRegular k G)).centering_eq p c m).trans
        (congrArg (· ≫ _) ?_)
      have h : ∀ x y z : Action (ModuleCat.{u} k) G, ∀ t : x ⟶ x, t = 𝟙 x →
          (α_ x y z).inv = (α_ x y z).inv ≫ (t ▷ y) ▷ z := by
        rintro x y z t rfl
        simp
      exact h _ c m _ (actionCentralAut_inv_app_repVectCentralAlg k g p)

/-- The tensor product of representations of `G`, with right lineators twisted by the action of
`g`, as a presentation of the regular centered bimodule category as a composite with itself. -/
noncomputable def twistedRight :
    CenteredBimod.Composite (repRegular k G) (repRegular k G) (repRegular k G) :=
  CenteredBimod.Composite.ofCenteringEq
    (@twistedRightUnitComposite k _ (repBrTensCat k G) (actionCentralAut (ModuleCat.{u} k) g)
      (isMonoidal_actionCentralAut g))
    fun p c m => by
      refine ((CenteredBimod.Composite.ofRightAction (repRegular k G)).centering_eq p c m).trans
        (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) ?_)
      have h : ∀ x y z : Action (ModuleCat.{u} k) G, ∀ t : z ⟶ z, t = 𝟙 z →
          (α_ x y z).inv = x ◁ (y ◁ t) ≫ (α_ x y z).inv := by
        rintro x y z t rfl
        simp
      exact h c m _ _ (actionCentralAut_hom_app_repVectCentralAlg k g p)

/-- The identity functors induce, from the tensor product to the presentation with twisted left
lineators, the identity functor with left lineator twisted by the action of `g`. -/
theorem isInducedFunctor_twistedLeft :
    CenteredBimod.IsInducedFunctor (repTensor k G) (twistedLeft k g) (𝟙 _) (𝟙 _)
      (repVectTwistedIdHom k g) := by
  refine ⟨fun m n => Iso.refl _, fun f g => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun (m b n : Action (ModuleCat.{u} k) G) => ?_, fun (a m n : Action (ModuleCat.{u} k) G) => ?_,
    fun (m n x : Action (ModuleCat.{u} k) G) => ?_⟩
  · change (α_ m b n).hom ≫ 𝟙 _ ≫ m ◁ 𝟙 (b ⊗ n) = 𝟙 _ ≫ 𝟙 (m ⊗ b) ▷ n ≫ (α_ m b n).hom
    simp
  · change (α_ a m n).hom ≫ (actionCentralAut (ModuleCat.{u} k) g).hom.app a ▷ (m ⊗ n) ≫
        a ◁ 𝟙 (m ⊗ n) = 𝟙 _ ≫ 𝟙 (a ⊗ m) ▷ n ≫
      ((actionCentralAut (ModuleCat.{u} k) g).hom.app a ▷ m) ▷ n ≫ (α_ a m n).hom
    simp
  · change (α_ m n x).inv ≫ 𝟙 _ ≫ 𝟙 (m ⊗ n) ▷ x = 𝟙 _ ≫ m ◁ 𝟙 (n ⊗ x) ≫ (α_ m n x).inv
    simp

/-- The identity functors induce, from the tensor product to the presentation with twisted right
lineators, the identity functor with right lineator twisted by the action of `g`. -/
theorem isInducedFunctor_twistedRight :
    CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofRightAction (repRegular k G))
      (twistedRight k g) (𝟙 _) (𝟙 _) (repVectTwistedIdHomRight k g) := by
  refine ⟨fun m n => Iso.refl _, fun f g => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun (m b n : Action (ModuleCat.{u} k) G) => ?_, fun (a m n : Action (ModuleCat.{u} k) G) => ?_,
    fun (m n x : Action (ModuleCat.{u} k) G) => ?_⟩
  · change (α_ m b n).hom ≫ 𝟙 _ ≫ m ◁ 𝟙 (b ⊗ n) = 𝟙 _ ≫ 𝟙 (m ⊗ b) ▷ n ≫ (α_ m b n).hom
    simp
  · change (α_ a m n).hom ≫ 𝟙 _ ≫ a ◁ 𝟙 (m ⊗ n) = 𝟙 _ ≫ 𝟙 (a ⊗ m) ▷ n ≫ (α_ a m n).hom
    simp
  · change (α_ m n x).inv ≫ (m ⊗ n) ◁ (actionCentralAut (ModuleCat.{u} k) g).hom.app x ≫
        𝟙 (m ⊗ n) ▷ x = 𝟙 _ ≫ m ◁ 𝟙 (n ⊗ x) ≫
      m ◁ (n ◁ (actionCentralAut (ModuleCat.{u} k) g).hom.app x) ≫ (α_ m n x).inv
    simp

end Published5Lemmas
