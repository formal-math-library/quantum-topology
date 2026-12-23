import Canon.Lemmas.Links.Proofs.TensorCat.GaugeTransform
import Canon.Lemmas.Links3.Proofs.TensorCat.DeformationEquivalence
import Canon.Other.Proofs.Lemmas.Category.Rigidity.SeriesTransport

/-!
# Transport of formal deformations

The proof of the rigidity of fusion categories transports a formal deformation along a natural
family of automorphisms of the tensor products that are the identity modulo the parameter. The
transport is the official gauge transform `Published.TensorCat.FormalGauge.transform` by the
inverses of this family and the identity of the unit object.

## Main definition

* `Published3.Links.GaugeTransform.gauge`: the gauge transformation of a natural family.

## Main result

* `Published3.Links.GaugeTransform.transport_eq`: the transport is the gauge transform.
-/

universe v u

open CategoryTheory MonoidalCategory
open Canon.FormalSeriesCat (coeff IsNaturalFamily)

namespace Published3.Links.GaugeTransform

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  (M : ∀ X Y : C, Canon.FormalSeriesCat.of (X ⊗ Y) ⟶ Canon.FormalSeriesCat.of (X ⊗ Y))
  (h0 : ∀ X Y, coeff (M X Y) 0 = 𝟙 (X ⊗ Y)) (hM : IsNaturalFamily M)

/-- The gauge transformation of a natural family of automorphisms of the tensor products.  Its
structure maps are the inverses of the family and the identity of the unit object. -/
noncomputable def gauge : Published.TensorCat.FormalGauge C :=
  Published.Links.GaugeTransform.equiv
    { μ X Y :=
        (FormalSeries.equivalence C).functor.mapIso (Canon.FormalDeformation.familyIso M h0 X Y)
      ε := Iso.refl _
      μ_zero := h0
      ε_zero := rfl
      μ_naturality f g := hM f g }

/-- Formal deformations with the same constraints are equal. -/
theorem deformation_ext {D D' : TensorCat.FormalDeformation C}
    (ha : ∀ X Y Z, (D.assoc X Y Z).hom = (D'.assoc X Y Z).hom)
    (hl : ∀ X, (D.leftUnitor X).hom = (D'.leftUnitor X).hom)
    (hr : ∀ X, (D.rightUnitor X).hom = (D'.rightUnitor X).hom) : D = D' := by
  have ha : D.assoc = D'.assoc := funext fun X => funext fun Y => funext fun Z => Iso.ext (ha X Y Z)
  have hl : D.leftUnitor = D'.leftUnitor := funext fun X => Iso.ext (hl X)
  have hr : D.rightUnitor = D'.rightUnitor := funext fun X => Iso.ext (hr X)
  cases D
  cases D'
  cases ha
  cases hl
  cases hr
  rfl

/-- **Transport of formal deformations.** The transport along a natural family is the official gauge
transform by its gauge transformation. -/
theorem transport_eq (D : Canon.FormalDeformation C) :
    DeformationEquivalence.deformationEquiv (D.transport M h0 hM) =
      (gauge M h0 hM).transform (DeformationEquivalence.deformationEquiv D) := by
  refine Eq.trans ?_ (Published.Links.GaugeTransform.gauge_eq _ _)
  refine deformation_ext (fun X Y Z => ?_) (fun X => ?_) fun X => ?_
  · change _ = ((TensorCat.FormalGauge.left _ X Y Z).hom ≫
      ((DeformationEquivalence.deformationEquiv D).assoc X Y Z).hom) ≫
        (TensorCat.FormalGauge.right _ X Y Z).inv
    rw [TensorCat.FormalGauge.left_hom, Category.assoc, Category.assoc]
    rfl
  · change _ = TensorCat.FormalExt.whiskerRight (𝟙 (TensorCat.FormalExt.of (𝟙_ C))) X ≫ _
    rw [TensorCat.FormalExt.whiskerRight_id, Category.id_comp]
    rfl
  · change _ = TensorCat.FormalExt.whiskerLeft X (𝟙 (TensorCat.FormalExt.of (𝟙_ C))) ≫ _
    rw [TensorCat.FormalExt.whiskerLeft_id, Category.id_comp]
    rfl

end Published3.Links.GaugeTransform
