import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.ExchangePasting
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairSquare
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorLeftThree

/-!
# Exchanges with a pair, read in structure cells

The exchange with a product and the two exchanges with its factors differ by one hexagonator, read
past the bracketings as the chain of structure cells which the equation (SM4) contains.

## Main results

* `tensorLeft_unitSquare`: an inserted cancellation, tensored on the left.
* `swapPairForward_reading`: the exchange with a pair as the chain of structure cells.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

namespace SymmetricMonoidalBicategoryData

open CategoryTheory.Prod SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An inserted cancellation in front of a composite, tensored on the left. -/
theorem tensorLeft_unitSquare (c : M) {p q r s : M} (e : p ≌ q) (g : p ⟶ r) (G : r ⟶ s) :
    BicatSquare.tensor (BicatSquare.id (𝟙 c))
        ((λ_ _).symm ≪≫ whiskerRightIso e.unit _ ≪≫ α_ _ _ _ :
          BicatSquare e.hom G g (e.inv ≫ g ≫ G)) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso (WeakInverse.tensorLeft c (.ofEquivalence e)).unit
          (tensorHom (𝟙 c) g ≫ tensorHom (𝟙 c) G) ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 c) e.hom) (comp₃TensorLeft c e.inv g G)) := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring (M := M) c
  ext
  let t : g ≫ G ≅ e.hom ≫ e.inv ≫ g ≫ G :=
    (λ_ _).symm ≪≫ whiskerRightIso e.unit _ ≪≫ α_ _ _ _
  rw [show BicatSquare.tensor (BicatSquare.id (𝟙 c)) _ = _ from tensor_id_eq_mapBicatSquare c t]
  dsimp only [bicategoricalIsoComp, BicategoricalCoherence.iso]
  simp only [comp₃TensorLeft, SymmetricMonoidalHomomorphism.compTensorLeft_eq, t, mapBicatSquare,
    ← leftTensoring_mapId, Iso.trans_hom]
  change (F.mapComp _ _).inv ≫ F.map₂ _ ≫ (F.mapComp _ _).hom =
    𝟙 _ ⊗≫ ((F.mapId p).inv ≫ F.map₂ e.unit.hom ≫ (F.mapComp e.hom e.inv).hom) ▷
      (F.map g ≫ F.map G) ⊗≫ F.map e.hom ◁ (F.map e.inv ◁ (F.mapComp g G).inv ≫
        (F.mapComp e.inv (g ≫ G)).inv)
  simp only [whiskerRightIso_hom, Iso.symm_hom, Iso.trans_hom, F.map₂_comp,
    BicatSquare.map₂_leftUnitor_inv, F.map₂_whisker_right, F.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (F.obj p) ◁ (F.mapComp g G).inv ≫
          ((F.mapId p).inv ≫ F.map₂ e.unit.hom ≫ (F.mapComp e.hom e.inv).hom) ▷ F.map (g ≫ G)) ⊗≫
          F.map e.hom ◁ (F.mapComp e.inv (g ≫ G)).inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The exchange with a pair behind the bracketings, as a chain of structure cells. -/
theorem swapPairForward_reading (a c d b : M) :
    𝟙 (tensorHom (𝟙 a) (associator c d b).hom ≫ (associator a c (tensorObj d b)).inv ≫
          tensorHom (braiding a c) (𝟙 (tensorObj d b)) ≫
          (associator c a (tensorObj d b)).hom ≫ tensorHom (𝟙 c) (associator a d b).inv ≫
          tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)) ≫
          tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        (pentagonatorMixed a c d b).inv ▷
          (tensorHom (braiding a c) (𝟙 (tensorObj d b)) ≫
            (associator c a (tensorObj d b)).hom ≫ tensorHom (𝟙 c) (associator a d b).inv ≫
            tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)) ≫
            tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        (associator a (tensorObj c d) b).inv ◁ tensorHom (associator a c d).inv (𝟙 b) ◁
          (associatorNatFirst (braiding a c) d b).inv ▷
          ((associator c a (tensorObj d b)).hom ≫ tensorHom (𝟙 c) (associator a d b).inv ≫
            tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)) ≫
            tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        (associator a (tensorObj c d) b).inv ◁ tensorHom (associator a c d).inv (𝟙 b) ◁
          tensorHom (tensorHom (braiding a c) (𝟙 d)) (𝟙 b) ◁
          (associator (tensorObj c a) d b).hom ◁ (pentagonatorSplit c a d b).hom ▷
            (tensorHom (𝟙 c) (associator a d b).inv ≫
              tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)) ≫
              tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        (associator a (tensorObj c d) b).inv ◁ tensorHom (associator a c d).inv (𝟙 b) ◁
          tensorHom (tensorHom (braiding a c) (𝟙 d)) (𝟙 b) ◁
          (associator (tensorObj c a) d b).unit.inv ▷
            (tensorHom (associator c a d).hom (𝟙 b) ≫ (associator c (tensorObj a d) b).hom ≫
              tensorHom (𝟙 c) (associator a d b).hom ≫ tensorHom (𝟙 c) (associator a d b).inv ≫
              tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)) ≫
              tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        (associator a (tensorObj c d) b).inv ◁ tensorHom (associator a c d).inv (𝟙 b) ◁
          tensorHom (tensorHom (braiding a c) (𝟙 d)) (𝟙 b) ◁
          tensorHom (associator c a d).hom (𝟙 b) ◁ (associator c (tensorObj a d) b).hom ◁
            (WeakInverse.tensorLeft c (.ofEquivalence (associator a d b))).unit.inv ▷
              (tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)) ≫
                tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        (associator a (tensorObj c d) b).inv ◁ tensorHom (associator a c d).inv (𝟙 b) ◁
          tensorHom (tensorHom (braiding a c) (𝟙 d)) (𝟙 b) ◁
          tensorHom (associator c a d).hom (𝟙 b) ◁
            (associatorNatSecond c (braiding a d) b).inv ▷
              tensorHom (𝟙 c) (associator d a b).hom ⊗≫
        (associator a (tensorObj c d) b).inv ◁ tensorHom (associator a c d).inv (𝟙 b) ◁
          (comp₃TensorRight (associator a c d).hom (braiding a (tensorObj c d))
                (associator c d a).hom b ≪≫
              tensorIso (hexagonatorForward a c d) (Iso.refl (𝟙 b)) ≪≫
              (comp₃TensorRight (tensorHom (braiding a c) (𝟙 d)) (associator c a d).hom
                (tensorHom (𝟙 c) (braiding a d)) b).symm).inv ▷
            ((associator c (tensorObj d a) b).hom ≫ tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        (associator a (tensorObj c d) b).inv ◁
          ((WeakInverse.ofEquivalence (associator a c d)).tensorRight b).counit.hom ▷
            (tensorHom (braiding a (tensorObj c d)) (𝟙 b) ≫
              tensorHom (associator c d a).hom (𝟙 b) ≫ (associator c (tensorObj d a) b).hom ≫
              tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        𝟙 ((associator a (tensorObj c d) b).inv ≫ tensorHom (braiding a (tensorObj c d)) (𝟙 b) ≫
          tensorHom (associator c d a).hom (𝟙 b) ≫ (associator c (tensorObj d a) b).hom ≫
          tensorHom (𝟙 c) (associator d a b).hom) =
      𝟙 (tensorHom (𝟙 a) (associator c d b).hom ≫ (associator a c (tensorObj d b)).inv ≫
          tensorHom (braiding a c) (𝟙 (tensorObj d b)) ≫
          (associator c a (tensorObj d b)).hom ≫ tensorHom (𝟙 c) (associator a d b).inv ≫
          tensorHom (𝟙 c) (tensorHom (braiding a d) (𝟙 b)) ≫
          tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        tensorHom (𝟙 a) (associator c d b).hom ◁ (associator a c (tensorObj d b)).inv ◁
          tensorHom (braiding a c) (𝟙 (tensorObj d b)) ◁ (associator c a (tensorObj d b)).hom ◁
            (comp₃TensorLeft c (associator a d b).inv (tensorHom (braiding a d) (𝟙 b))
              (associator d a b).hom).hom ⊗≫
        (swapPairForward a c d b).hom ⊗≫
        (associator a (tensorObj c d) b).inv ◁ tensorHom (braiding a (tensorObj c d)) (𝟙 b) ◁
          (pentagonator c d a b).inv ⊗≫
        𝟙 ((associator a (tensorObj c d) b).inv ≫ tensorHom (braiding a (tensorObj c d)) (𝟙 b) ≫
          tensorHom (associator c d a).hom (𝟙 b) ≫ (associator c (tensorObj d a) b).hom ≫
          tensorHom (𝟙 c) (associator d a b).hom) := by
  have h := chartTriple_blockExchange a c d b
  rw [← Category.assoc, chartTripleTwoExchanges_hom] at h
  have k := BicatSquare.exchange_reading' (associator a (tensorObj c d) b).unit
    (associator a (tensorObj c d) b).counit
    (WeakInverse.tensorLeft a (.ofEquivalence (associator c d b))).unit
    (associator a c (tensorObj d b)).unit
    ((WeakInverse.ofEquivalence (associator a c d)).tensorRight b).counit
    (pentagonator a c d b) (associator (tensorObj c a) d b).unit
    (associator (tensorObj c a) d b).counit (associatorNatFirst (braiding a c) d b)
    (WeakInverse.tensorLeft c (.ofEquivalence (associator a d b))).unit
    (pentagonator c a d b) (associatorNatSecond c (braiding a d) b)
    (comp₃TensorLeft c (associator a d b).inv (tensorHom (braiding a d) (𝟙 b))
      (associator d a b).hom)
    ((comp₃TensorRight (associator a c d).hom (braiding a (tensorObj c d))
          (associator c d a).hom b ≪≫
        tensorIso (hexagonatorForward a c d) (Iso.refl (𝟙 b)) ≪≫
        (comp₃TensorRight (tensorHom (braiding a c) (𝟙 d)) (associator c a d).hom
          (tensorHom (𝟙 c) (braiding a d)) b).symm).symm)
    (pentagonator c d a b) (blockExchange a c d b) ?_ ?_
    (ηW := ((WeakInverse.ofEquivalence (associator a c d)).tensorRight b).unit)
    (ε₃ := (associator a c (tensorObj d b)).counit) ?_
  · exact k
  · simpa [IsZigzag] using isZigzag_equivalence (associator a (tensorObj c d) b)
  · simpa [IsZigzag] using isZigzag_equivalence (associator (tensorObj c a) d b)
  · rw [chartTripleTail, tensorLeft_unitSquare] at h
    exact h

end SymmetricMonoidalBicategoryData

end Canon
