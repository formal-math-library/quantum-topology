import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeCubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Pull

/-!
# An exchange past a further factor, on the inverse bracketings

The square carrying an exchange past a further factor, read on the inverse bracketings, is natural
in all four factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' d d' : M}

variable (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (k : d ⟶ d')

/-- The square of the inverse bracketing. -/
abbrev chartTripleInvNat : BicatSquare
    (tensorHom (𝟙 a) (associator b c d).inv ≫ (associator a (tensorObj b c) d).inv)
    (tensorHom (𝟙 a') (associator b' c' d').inv ≫ (associator a' (tensorObj b' c') d').inv)
    (tensorHom f (tensorHom g (tensorHom h k))) (tensorHom (tensorHom f (tensorHom g h)) k) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (associatorInvNat g h k))
    (associatorInvNat f (tensorHom g h) k)

/-- The square of the bracketing pasted with that of its inverse is compatible with an identity
square. -/
theorem isCompatible_chartTripleNat_inv :
    BicatSquare.IsCompatible
      (BicatSquare.paste (chartTripleNat f g h k) (chartTripleInvNat f g h k))
      (BicatSquare.id (tensorHom (tensorHom f (tensorHom g h)) k))
      (chartTripleInverse a b c d).unit.symm (chartTripleInverse a' b' c' d').unit.symm := by
  let A := associatorNat f (tensorHom g h) k
  let T := BicatSquare.tensor (BicatSquare.id f) (associatorNat g h k)
  let T' := BicatSquare.tensor (BicatSquare.id f) (associatorInvNat g h k)
  have hT := (BicatSquare.isCompatible_tensor_paste (BicatSquare.id f) (BicatSquare.id f)
      (associatorNat g h k) (associatorInvNat g h k)).symm.trans
    (((BicatSquare.isCompatible_id_paste (BicatSquare.id f)).tensor
        (BicatSquare.isCompatible_paste_mate (associatorNat g h k))).trans
      (BicatSquare.isCompatible_tensor_id f _))
  have k₁ := (BicatSquare.isCompatible_paste_assoc A T
      (BicatSquare.paste T' (associatorInvNat f (tensorHom g h) k))).trans
    (((BicatSquare.isCompatible_refl A).paste
      ((BicatSquare.isCompatible_paste_assoc T T' (associatorInvNat f (tensorHom g h) k)).symm.trans
        ((hT.paste (BicatSquare.isCompatible_refl _)).trans
          (BicatSquare.isCompatible_id_paste _)))).trans
      (BicatSquare.isCompatible_paste_mate A))
  convert k₁ using 1 <;> ext <;> simp
  all_goals
    congr 2
    erw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, ← tensor.map₂_comp]
    simp

/-- The cell on the inverse bracketings is natural in the four factors. -/
theorem swapHeadChart_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat f g (tensorHom h k)) (chartTripleInvNat g f h k))
      (BicatSquare.paste (chartTripleInvNat f g h k)
        (BicatSquare.tensor (swapHeadNat f g h) (BicatSquare.id k)))
      (swapHeadChart a b c d) (swapHeadChart a' b' c' d') := by
  let N := BicatSquare.tensor (swapHeadNat f g h) (BicatSquare.id k)
  have k₁ := (BicatSquare.isCompatible_paste_assoc (chartTripleNat f g h k)
      (swapHeadNat f g (tensorHom h k)) (chartTripleInvNat g f h k)).symm.trans
    (((chartTripleHead_natural f g h k).symm.paste (BicatSquare.isCompatible_refl _)).trans
      ((BicatSquare.isCompatible_paste_assoc N (chartTripleNat g f h k) _).trans
        (((BicatSquare.isCompatible_refl N).paste (isCompatible_chartTripleNat_inv g f h k)).trans
          ((BicatSquare.isCompatible_paste_id N).trans
            ((BicatSquare.isCompatible_id_paste N).symm.trans
              (((isCompatible_chartTripleNat_inv f g h k).symm.paste
                  (BicatSquare.isCompatible_refl N)).trans
                (BicatSquare.isCompatible_paste_assoc (chartTripleNat f g h k)
                  (chartTripleInvNat f g h k) N)))))))
  refine BicatSquare.IsCompatible.of_paste_left (μ := chartTripleNat f g h k)
    (chartTripleInverse a b c d).counit ?_
  convert k₁ using 1
  all_goals ext
  all_goals simp
      [swapHeadChart, BicatSquare.invertSides, WeakInverse.whiskerLeft_whiskerLeftPreimage]

end Canon.SymmetricMonoidalBicategoryData
