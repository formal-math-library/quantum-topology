import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.UnitCubes

/-!
# Naturality of the slide past an inserted pair

The cell by which a factor slides past an inserted pair is natural in that factor and in the
factor behind the pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The comparison of composites of three tensored on the left is natural. -/
theorem isCompatible_comp₃TensorLeft {a a' b b' c c' d d' x x' : M} {u : a ⟶ b} {v : a' ⟶ b'}
    {u' : b ⟶ c} {v' : b' ⟶ c'} {u'' : c ⟶ d} {v'' : c' ⟶ d'} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : c ⟶ c'} {l : d ⟶ d'} (k : x ⟶ x') (s : BicatSquare u v f g)
    (t : BicatSquare u' v' g h) (r : BicatSquare u'' v'' h l) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id k) s)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id k) t)
          (BicatSquare.tensor (BicatSquare.id k) r)))
      (BicatSquare.tensor (BicatSquare.id k) (BicatSquare.paste s (BicatSquare.paste t r)))
      (comp₃TensorLeft x u u' u'') (comp₃TensorLeft x' v v' v'') :=
  ((isCompatible_compTensorLeft k t r).pasteLeft _).trans
    (isCompatible_compTensorLeft k s (BicatSquare.paste t r))

/-- The slide of a factor past an inserted pair is natural. -/
theorem coevHeadSlide_natural {a b x x' z z' : M} (c : unit ⟶ tensorObj a b) (f : x ⟶ x')
    (k : z ⟶ z') :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (coevHeadNat c k))
        (BicatSquare.paste (swapHeadNat f (𝟙 a) (tensorHom (𝟙 b) k))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat f (𝟙 b) k))))
      (coevHeadNat c (tensorHom f k)) (coevHeadSlide c x z) (coevHeadSlide c x' z') := by
  let S : BicatSquare c c (𝟙 unit) (tensorHom (𝟙 a) (𝟙 b)) :=
    λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (tensorId a b).symm
  let L := (leftUnitorNat k).mate
  let E := BicatSquare.tensor S (BicatSquare.id k)
  let A := associatorNat (𝟙 a) (𝟙 b) k
  let T₁ := BicatSquare.tensor (BicatSquare.id f) L
  let T₂ := BicatSquare.tensor (BicatSquare.id f) E
  let P := BicatSquare.paste (swapHeadNat f (tensorHom (𝟙 a) (𝟙 b)) k)
    (associatorNat (𝟙 a) (𝟙 b) (tensorHom f k))
  let X := BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) A.mate) P
  refine (((blockExchange_natural f (𝟙 a) (𝟙 b) k).pasteLeft
      (BicatSquare.tensor (BicatSquare.id f) (coevHeadNat c k))).trans
    (((isCompatible_comp₃TensorLeft f L E A).symm.pasteRight X).trans
      (IsCompatible.trans ?_
        ((((isCompatible_paste_mate_tensorLeft f A).symm.pasteRight P).pasteLeft
            (BicatSquare.paste T₁ T₂)).trans
          (IsCompatible.trans ?_
            (((((isCompatible_swapHeadNat_squares (BicatSquare.id f) S (BicatSquare.id k)).trans
                (((isCompatible_refl S).tensor (isCompatible_tensor_id f k)).pasteLeft
                  (swapHeadNat f (𝟙 unit) k))).pasteRight
                  (associatorNat (𝟙 a) (𝟙 b) (tensorHom f k))).pasteLeft T₁).trans
              (IsCompatible.trans ?_
                (((leftUnitorInvSwapHead_natural f k).pasteRight
                    (BicatSquare.paste (BicatSquare.tensor S (BicatSquare.id (tensorHom f k)))
                      (associatorNat (𝟙 a) (𝟙 b) (tensorHom f k)))).trans
                  (IsCompatible.trans ?_ (isCompatible_refl _))))))))) :)
  all_goals
    (try dsimp only [S, L, E, A, T₁, T₂, P, X, coevHeadNat])
    simp only [BicatSquare.IsCompatible]
    dsimp [whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
    bicategory

end Canon.SymmetricMonoidalBicategoryData
