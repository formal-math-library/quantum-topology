import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Exchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairHexagon

/-!
# The layer of the pair in the slide of two factors

The braid relation with a pair, read along the inverse bracketings, is the outer layer of the
slides of two factors past a pair.

## Main results

* `isNatural_pairLayer`: the hypothesis of `evHeadSlide_exchange` at the layer of the pair.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B}

/-- Squares cancelling natural squares are natural along the same 2-cells, exchanged. -/
theorem IsNatural.cancelPaste {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ a} {v' : b' ⟶ a'}
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁}
    {s' : BicatSquare u' v' g f} {t' : BicatSquare u' v' g₁ f₁} {p : f ⟶ f₁} {q : g ⟶ g₁}
    {i : u ≫ u' ≅ 𝟙 a} {j : v ≫ v' ≅ 𝟙 a'} {u₀ : b ⟶ a} (k : u₀ ≫ u ≅ 𝟙 b)
    (h : IsNatural s t p q) (hs : IsCompatible (BicatSquare.paste s s') (id f) i j)
    (ht : IsCompatible (BicatSquare.paste t t') (id f₁) i j) : IsNatural s' t' q p :=
  IsNatural.of_paste_left k h ((isNatural_id p).congr hs.symm ht.symm)

end BicatSquare

namespace SymmetricMonoidalBicategoryData

open CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The square of the exchange with a pair cancels the same square read along the bracketings. -/
theorem isCompatible_swapPairForward_square (x a b z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (Iso.symm (swapPairForward x a b z) :
          BicatSquare (tensorHom (𝟙 x) (associator a b z).hom)
            (associator a b (tensorObj x z)).hom (swapHead x (tensorObj a b) z) (swapPair x a b z))
        (swapPairSquare x a b z))
      (BicatSquare.id (swapHead x (tensorObj a b) z))
      (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.symm
      (associator a b (tensorObj x z)).unit.symm := by
  simp only [BicatSquare.IsCompatible, swapPairForward, swapPairSquare]
  generalize blockExchange x a b z = β
  generalize (associator a b (tensorObj x z)).unit = η
  generalize (tensorId x (tensorObj (tensorObj a b) z)).symm ≪≫
    tensorIso (Iso.refl (𝟙 x)) (associator a b z).unit ≪≫
      (compTensorLeft x (associator a b z).hom (associator a b z).inv).symm = ε
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  let F := tensorHom (𝟙 x) (associator a b z).hom
  let K := tensorHom (𝟙 x) (associator a b z).inv
  let S := swapHead x (tensorObj a b) z
  let A := (associator a b (tensorObj x z)).hom
  let A' := (associator a b (tensorObj x z)).inv
  symm
  calc
    _ = 𝟙 _ ⊗≫ ε.hom ▷ (S ≫ A ≫ A') ⊗≫ F ◁ (β.inv ≫ β.hom) ▷ A' ⊗≫
          (F ≫ K) ◁ S ◁ η.inv ⊗≫ ε.inv ▷ S ⊗≫ 𝟙 _ := by
      dsimp only [F, K, S, A, A']; bicategory
    _ = 𝟙 _ ⊗≫ (ε.hom ▷ (S ≫ A ≫ A') ≫ (F ≫ K) ◁ (S ◁ η.inv)) ⊗≫ ε.inv ▷ S ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; dsimp only [F, K, S, A, A']; bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 _ ◁ (S ◁ η.inv) ⊗≫ (ε.hom ≫ ε.inv) ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [F, K, S, A, A']; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; dsimp only [F, K, S, A, A']; bicategory

/-- Squares cancelling behind a factor cancel. -/
theorem isCompatible_tensorLeft_cancel (y : M) {p p' q q' : M} {u : p ⟶ q} {v : p' ⟶ q'}
    {u' : q ⟶ p} {v' : q' ⟶ p'} {f : p ⟶ p'} {g : q ⟶ q'} {s : BicatSquare u v f g}
    {t : BicatSquare u' v' g f} {i : WeakInverse u u'} {j : WeakInverse v v'}
    (h : BicatSquare.IsCompatible (BicatSquare.paste s t) (BicatSquare.id f) i.unit.symm
      j.unit.symm) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 y)) s)
        (BicatSquare.tensor (BicatSquare.id (𝟙 y)) t))
      (BicatSquare.id (tensorHom (𝟙 y) f)) (WeakInverse.tensorLeft y i).unit.symm
      (WeakInverse.tensorLeft y j).unit.symm := by
  have k := (isCompatible_compTensorLeft (𝟙 y) s t).trans
    (((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 y))).tensor h).trans
      (BicatSquare.isCompatible_tensor_id (𝟙 y) f))
  convert k using 1 <;> (ext; simp)

/-- The transposed squares of an exchange at a 1-morphism and at its inverse cancel. -/
theorem isCompatible_swapHeadNat_cancel (x y : M) {p q : M} {h : p ⟶ q} {h' : q ⟶ p}
    (i : WeakInverse h h') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) h))
        (swapHeadNat (𝟙 x) (𝟙 y) h).symm (swapHeadNat (𝟙 x) (𝟙 y) h').symm)
      (BicatSquare.id (swapHead x y p))
      (WeakInverse.tensorLeft x (WeakInverse.tensorLeft y i)).unit.symm
      (WeakInverse.tensorLeft y (WeakInverse.tensorLeft x i)).unit.symm := by
  have hn : BicatSquare.IsCompatible _ _
      (tensorIso (Iso.refl (𝟙 x)) (tensorIso (Iso.refl (𝟙 y)) i.unit.symm))
      (tensorIso (Iso.refl (𝟙 y)) (tensorIso (Iso.refl (𝟙 x)) i.unit.symm)) :=
    BicatSquare.IsNatural.isCompatible_symm
      (swapHeadNat_natural (𝟙 (𝟙 x)) (𝟙 (𝟙 y)) i.unit.symm.hom)
  have k := (swapHeadNat_symm_paste x y h h').trans (hn.trans (swapHeadNat_id_symm x y p))
  have e : ∀ (x y : M), compTensorLeftTwice x y h h' ≪≫
      tensorIso (Iso.refl (𝟙 x)) (tensorIso (Iso.refl (𝟙 y)) i.unit.symm) ≪≫
        tensorIso (Iso.refl (𝟙 x)) (tensorId y p) ≪≫ tensorId x (tensorObj y p) =
      (WeakInverse.tensorLeft x (WeakInverse.tensorLeft y i)).unit.symm := by
    intro x y
    have L : ∀ {f g k : tensorObj y p ⟶ tensorObj y p} (α : f ≅ g) (β : g ≅ k),
        tensorIso (Iso.refl (𝟙 x)) (α ≪≫ β) =
          tensorIso (Iso.refl (𝟙 x)) α ≪≫ tensorIso (Iso.refl (𝟙 x)) β := fun α β => by
      ext; simp; erw [← tensor.map₂_comp]; simp
    have hs : ∀ {f g : tensorObj y p ⟶ tensorObj y p} (α : f ≅ g),
        (tensorIso (Iso.refl (𝟙 x)) α).symm = tensorIso (Iso.refl (𝟙 x)) α.symm := fun α => by
      ext; simp
    simp only [compTensorLeftTwice, Iso.trans_symm, hs, L, Iso.symm_symm_eq, Iso.trans_assoc]
    rfl
  rw [← e, ← e]
  exact k

/-- The layer of the pair commutes with the exchange of two factors. -/
theorem isNatural_pairLayer (x y a b z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (associator a b z).inv))
        (f := swapHead x y (tensorObj a (tensorObj b z)))
        (g := swapHead x y (tensorObj (tensorObj a b) z))
        (swapHeadNat (𝟙 x) (𝟙 y) (associator a b z).inv).symm
        (secondFirst y (swapPairSquare x a b z) (swapPairSquare y a b (tensorObj x z))))
      (BicatSquare.comp
        (secondFirst x (swapPairSquare y a b z) (swapPairSquare x a b (tensorObj y z)))
        (pairExchangeSquare a b (swapHead x y z)))
      (pairBraid x y a b z).hom
      (swapHeadBraid x y (tensorObj a b) z ≪≫ (α_ _ _ _).symm).hom := by
  let e := WeakInverse.tensorLeft x
    (WeakInverse.tensorLeft y (WeakInverse.ofEquivalence (associator a b z)))
  refine BicatSquare.IsNatural.cancelPaste (i := e.unit.symm)
    (j := (associator a b (tensorObj y (tensorObj x z))).unit.symm) e.counit
    (isNatural_pairBraid x y a b z) ?_ ?_
  · have k := (isCompatible_swapHeadNat_cancel x y (.ofEquivalence (associator a b z))).comp
      ((isCompatible_tensorLeft_cancel y (j := .ofEquivalence _)
        (isCompatible_swapPairForward_square x a b z)).comp
        (isCompatible_swapPairForward_square y a b (tensorObj x z)))
    rw [BicatSquare.id_comp, BicatSquare.id_comp] at k
    rw [BicatSquare.comp_paste, BicatSquare.comp_paste]
    exact k
  · rw [BicatSquare.comp_paste, BicatSquare.comp_paste]
    have hp : BicatSquare.IsCompatible (BicatSquare.paste
        (associatorNatThird a b (swapHead x y z) :
          BicatSquare (associator a b (tensorObj x (tensorObj y z))).hom
            (associator a b (tensorObj y (tensorObj x z))).hom _ _)
        (pairExchangeSquare a b (swapHead x y z))) (BicatSquare.id _)
        (associator a b (tensorObj x (tensorObj y z))).unit.symm
        (associator a b (tensorObj y (tensorObj x z))).unit.symm := by
      convert (isCompatible_associatorNatThird a b (swapHead x y z)).symm using 2
      ext; simp
    have k := ((isCompatible_tensorLeft_cancel x (j := .ofEquivalence _)
        (isCompatible_swapPairForward_square y a b z)).comp
        (isCompatible_swapPairForward_square x a b (tensorObj y z))).comp hp
    rw [BicatSquare.id_comp, BicatSquare.id_comp] at k
    exact k

end SymmetricMonoidalBicategoryData

end Canon
