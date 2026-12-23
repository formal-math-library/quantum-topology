import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidBlocks
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Tail

/-!
# The exchange with a pair past two further factors

The exchange of a factor with a pair, tensored with a fifth object, agrees with the exchange at the
product of the last two factors, along the squares of exchanges between the two bracketings.

## Main results

* `isNatural_blockExchange_further`: the agreement.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

namespace BicatSquare

variable {M : Type u} [Bicategory.{w, v} M]

/-- An inserted pair of inverses carries a square over when the faces of the pair cancel. -/
theorem IsCompatible.insertPair {a a' c x x' z : M} {u : a ⟶ c} {u₀ : c ⟶ a} {f : a ⟶ a'}
    {U : x ⟶ z} {U₀ : z ⟶ x} {F : x ⟶ x'} {ha : a ⟶ x} {ha' : a' ⟶ x'} {hc : c ⟶ z}
    {i : WeakInverse u u₀} {I : WeakInverse U U₀} {μ : BicatSquare u U ha hc}
    {μ' : BicatSquare u₀ U₀ hc ha} (γ : BicatSquare f F ha ha')
    (hj : IsCompatible (BicatSquare.id ha) (BicatSquare.paste μ μ') i.unit I.unit) :
    IsCompatible γ (BicatSquare.paste μ (BicatSquare.paste μ' γ))
      ((λ_ f).symm ≪≫ whiskerRightIso i.unit _ ≪≫ α_ _ _ _)
      ((λ_ F).symm ≪≫ whiskerRightIso I.unit _ ≪≫ α_ _ _ _) :=
  ((BicatSquare.isCompatible_id_paste γ).symm.trans
    ((hj.pasteRight γ).trans (isCompatible_paste_assoc μ μ' γ)) :)


/-- A pseudofunctor carries a square with a pair of inverses inserted behind it to the same. -/
theorem mapPseudofunctor_insert {C : Type u} [Bicategory.{w, v} C] (F : M ⥤ᵖ C)
    {p p' y q z : M} {A : p ⟶ y} {v : p' ⟶ q} {f : p ⟶ p'} {S : y ⟶ q} {G : y ⟶ z}
    {G₀ : z ⟶ y} (t : BicatSquare A v f S) (η : 𝟙 y ≅ G ≫ G₀) :
    BicatSquare.mapPseudofunctor F
        (t ≪≫ whiskerLeftIso A ((λ_ S).symm ≪≫ whiskerRightIso η S ≪≫ α_ G G₀ S) ≪≫
          (α_ A G (G₀ ≫ S)).symm : BicatSquare (A ≫ G) v f (G₀ ≫ S)) =
      BicatSquare.changeEdge
        (BicatSquare.changeSides (Iso.refl _) (F.mapComp G₀ S).symm
          (BicatSquare.mapPseudofunctor F t ≪≫
            whiskerLeftIso (F.map A) ((λ_ _).symm ≪≫
              whiskerRightIso ((F.mapId y).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp G G₀) _ ≪≫
              α_ _ _ _) ≪≫ (α_ _ _ _).symm))
        (F.mapComp A G).symm := by
  ext
  rw [BicatSquare.mapPseudofunctor_hom]
  simp [BicatSquare.map₂_leftUnitor_inv, BicatSquare.map₂_associator_inv]

end BicatSquare

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory HomFunctor

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The square of the inverse bracketing behind a first factor, past a fifth factor. -/
abbrev furtherFaceTailInv (a b c d e : M) :
    BicatSquare (tensorHom (tensorHom (𝟙 a) (associator b c d).inv) (𝟙 e))
      (tensorHom (𝟙 a) (associator b c (tensorObj d e)).inv) (furtherChart a b c d e)
      (chartTriple a (tensorObj b c) d e) :=
  BicatSquare.invertSides (furtherFaceTail a b c d e)
    ((WeakInverse.tensorLeft a (.ofEquivalence (associator b c d))).tensorRight e)
    (WeakInverse.tensorLeft a (.ofEquivalence (associator b c (tensorObj d e))))

/-- The exchange of a factor with a pair, with inserted bracketings, tensored with an identity. -/
theorem tensor_id_blockSquare (a b c d e : M) :
    BicatSquare.tensor (blockSquare a b c d) (BicatSquare.id (𝟙 e)) =
      BicatSquare.changeEdge
        (BicatSquare.changeSides (Iso.refl _)
          (compTensorRight (tensorHom (𝟙 a) (associator b c d).inv) (swapHead a (tensorObj b c) d)
            e)
          (BicatSquare.tensor (u := (associator a (tensorObj b c) d).hom)
              (v := (associator (tensorObj b c) a d).hom) (g := swapHead a (tensorObj b c) d)
              (exchangeSquare a (tensorObj b c) d) (BicatSquare.id (𝟙 e)) ≪≫
            whiskerLeftIso (tensorHom (associator a (tensorObj b c) d).hom (𝟙 e))
              ((λ_ _).symm ≪≫ whiskerRightIso
                ((WeakInverse.tensorLeft a (.ofEquivalence (associator b c d))).tensorRight e).unit
                _ ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm))
        (compTensorRight (associator a (tensorObj b c) d).hom
          (tensorHom (𝟙 a) (associator b c d).hom) e) := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring (M := M) e
  let W := WeakInverse.tensorLeft a (.ofEquivalence (associator b c d))
  have hW : (W.tensorRight e).unit =
      (F.mapId _).symm ≪≫ F.map₂Iso W.unit ≪≫ F.mapComp _ _ := by
    simp only [← rightTensoring_mapId,
      SymmetricMonoidalHomomorphism.compTensorRight_eq, F]
    ext
    simp
    rfl
  rw [tensor_id_eq_map, tensor_id_eq_map, hW]
  exact BicatSquare.mapPseudofunctor_insert F (exchangeSquare a (tensorObj b c) d) W.unit

/-- The squares of two exchanges of a factor with a pair, past a fifth factor. -/
abbrev furtherBlockLeft (a b c d e : M) :
    BicatSquare (furtherChart a b c d e) (furtherChart b c a d e)
      (tensorHom (swapHead a b (tensorObj c d) ≫ tensorHom (𝟙 b) (swapHead a c d)) (𝟙 e))
      (swapHead a b (tensorObj c (tensorObj d e)) ≫
        tensorHom (𝟙 b) (swapHead a c (tensorObj d e))) :=
  BicatSquare.changeSides (compTensorRight _ _ e) (Iso.refl _)
    (BicatSquare.comp (furtherHead a b c d e).symm (furtherTail b a c d e).symm)

/-- The squares of the exchange with the product of a pair, past a fifth factor. -/
abbrev furtherBlockRight (a b c d e : M) :
    BicatSquare (furtherChart a b c d e) (furtherChart b c a d e)
      (tensorHom (tensorHom (𝟙 a) (associator b c d).inv ≫ swapHead a (tensorObj b c) d ≫
        (associator b c (tensorObj a d)).hom) (𝟙 e))
      (tensorHom (𝟙 a) (associator b c (tensorObj d e)).inv ≫
        swapHead a (tensorObj b c) (tensorObj d e) ≫
          (associator b c (tensorObj a (tensorObj d e))).hom) :=
  BicatSquare.changeSides (comp₃TensorRight _ _ _ e) (Iso.refl _)
    (BicatSquare.comp (f := tensorHom (tensorHom (𝟙 a) (associator b c d).inv) (𝟙 e))
      (g := tensorHom (𝟙 a) (associator b c (tensorObj d e)).inv)
      (furtherFaceTailInv a b c d e).symm
      (BicatSquare.comp (chartTripleHead a (tensorObj b c) d e)
        (furtherFacePair b c a d e).symm))

/-- The exchange with the product of a pair on the bracketings is carried past a fifth factor. -/
theorem isCompatible_blockSquare_further (a b c d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (tensorHom (braiding a (tensorObj b c)) (𝟙 d)) (𝟙 e))
        (v := tensorHom (braiding a (tensorObj b c)) (𝟙 (tensorObj d e)))
        (associatorNatFirst (braiding a (tensorObj b c)) d e).symm
        (pentagonator (tensorObj b c) a d e).symm)
      (BicatSquare.paste (furtherFace a b c d e)
        (BicatSquare.changeSides
          (compTensorRight (tensorHom (𝟙 a) (associator b c d).inv)
            (swapHead a (tensorObj b c) d) e) (Iso.refl _)
          (BicatSquare.comp
            (f := tensorHom (tensorHom (𝟙 a) (associator b c d).inv) (𝟙 e))
            (g := tensorHom (𝟙 a) (associator b c (tensorObj d e)).inv)
            (furtherFaceTailInv a b c d e).symm (chartTripleHead a (tensorObj b c) d e))).symm)
      (BicatSquare.tensor (blockSquare a b c d) (BicatSquare.id (𝟙 e)))
      (blockSquare a b c (tensorObj d e)) := by
  let C := tensorObj b c
  have hj : BicatSquare.IsCompatible _ _ _ _ :=
    (BicatSquare.IsNatural.inv_cells
      (p := ((WeakInverse.ofEquivalence (associator a C d)).tensorRight e).unit.symm)
      (q := (associator a C (tensorObj d e)).unit.symm)
      (BicatSquare.isNatural_comp_invert
        (u := (associator (tensorObj a C) d e).hom) (v := chartTriple a C d e)
        (f := tensorHom (associator a C d).hom (𝟙 e))
        (g := (associator a C (tensorObj d e)).hom) (pentagonator a C d e)
        ((WeakInverse.ofEquivalence (associator a C d)).tensorRight e)
        (.ofEquivalence (associator a C (tensorObj d e))) (by
          convert isZigzag_cancelTensorRight (isZigzag_equivalence (associator a C d)) e using 1
          ext; simp))).isCompatible_symm
      (p := ((WeakInverse.ofEquivalence (associator a C d)).tensorRight e).unit)
      (q := (associator a C (tensorObj d e)).unit)
  rw [BicatSquare.comp_symm] at hj
  have hK := (BicatSquare.IsCompatible.insertUnit
      (i := (WeakInverse.ofEquivalence (associator a C d)).tensorRight e)
      (I := WeakInverse.ofEquivalence (associator a C (tensorObj d e)))
      (f := tensorHom (tensorHom (braiding a C) (𝟙 d)) (𝟙 e))
      (F := tensorHom (braiding a C) (𝟙 (tensorObj d e)))
      (v := tensorHom (associator C a d).hom (𝟙 e))
      (V := (associator C a (tensorObj d e)).hom)
      (associatorNatFirst (braiding a C) d e).symm (pentagonator C a d e).symm hj).changeFaces
    (BicatSquare.isCompatible_refl _) (isCompatible_chartTripleHead_symm a C d e)
  rw [← tensor_id_exchangeSquare, BicatSquare.changeSides_refl] at hK
  have hI := (BicatSquare.IsCompatible.insertPair (chartTripleHead a C d e).symm
    (BicatSquare.isCompatible_paste_invertSides (furtherFaceTail a b c d e)
      ((WeakInverse.tensorLeft a (.ofEquivalence (associator b c d))).tensorRight e)
      (WeakInverse.tensorLeft a (.ofEquivalence (associator b c (tensorObj d e))))).symm).pasteLeft
    (pentagonator a C d e).symm
  have k := hK.trans (hI.trans (BicatSquare.isCompatible_paste_assoc _ _ _).symm)
  rw [tensor_id_blockSquare]
  have hγ := isCompatible_changeSides_symm
    (compTensorRight (tensorHom (𝟙 a) (associator b c d).inv) (swapHead a C d) e) (Iso.refl _)
    (BicatSquare.paste (furtherFaceTailInv a b c d e) (chartTripleHead a C d e).symm)
  rw [BicatSquare.paste_symm, Iso.symm_symm_eq] at hγ
  have k' := k.changeFaces (BicatSquare.isCompatible_refl _) hγ
  have hs : ∀ {a a' b b' : M} {u u₁ : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
      (s : BicatSquare u v f g) (p : u ≅ u₁),
      BicatSquare.IsCompatible s (BicatSquare.changeEdge s p) p (Iso.refl v) := fun s p => by
    simp [BicatSquare.IsCompatible, BicatSquare.changeEdge]
  have k'' := k'.changeEdge (hs _ (compTensorRight _ _ e))
  convert k'' using 1
  · congr 1
    ext; simp [BicatSquare.changeEdge, C]
  · rw [BicatSquare.changeSides_refl]

/-- The exchange with a pair is natural between the bracketings of five factors. -/
theorem isNatural_blockExchange_further (a b c d e : M) :
    BicatSquare.IsNatural (furtherBlockLeft a b c d e) (furtherBlockRight a b c d e)
      (tensorIso (blockExchange a b c d) (Iso.refl (𝟙 e))).hom
      (blockExchange a b c (tensorObj d e)).hom := by
  let p := tensorIso (tensorIso (hexagonExchange a b c) (Iso.refl (𝟙 d))) (Iso.refl (𝟙 e))
  let P := tensorIso (hexagonExchange a b c) (Iso.refl (𝟙 (tensorObj d e)))
  have hq : BicatSquare.IsNatural _ _ p.hom
      (tensorIso (blockExchange a b c d) (Iso.refl (𝟙 e))).hom :=
    (isNatural_blockExchange a b c d).tensor (BicatSquare.isNatural_id (𝟙 (𝟙 e)))
  have hQ : BicatSquare.IsNatural _ _ P.hom (blockExchange a b c (tensorObj d e)).hom :=
    isNatural_blockExchange a b c (tensorObj d e)
  have hp : BicatSquare.IsCompatible _ _ p P :=
    BicatSquare.IsNatural.isCompatible_symm (p := p) (q := P)
      (associatorNatFirst_natural (hexagonExchange a b c).hom d e)
  have hL := ((isCompatible_chartTripleHead_further a b c d e).compFaces
      (isCompatible_chartTripleTail_further b a c d e)).changeFaces
    (isCompatible_associatorNatFirst_comp _ _ d e)
    (isCompatible_changeSides_symm (compTensorRight _ _ e) (Iso.refl _) _)
  have hR := ((isCompatible_blockSquare_further a b c d e).compFaces
      (isCompatible_pentagonator_further b c a d e)).changeFaces
    (isCompatible_associatorNatFirst_comp _ _ d e)
    (isCompatible_changeSides_symm
      (compTensorRight _ _ e ≪≫ tensorIso (α_ _ _ _) (Iso.refl _)) (α_ _ _ _) _)
  simp only [chartTripleTwoExchanges] at hq hQ
  rw [chartTripleBlock_eq, tensor_id_changeSides, tensor_id_changeSides, tensor_id_comp,
    tensor_id_comp, BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides,
    tensorIso_refl, Iso.trans_refl] at hq
  rw [chartTripleBlock_eq] at hQ
  have h := (BicatSquare.IsNatural.isCompatible
    ((chartTripleInverse a b c d).tensorRight e).counit hq hQ hL hR hp).isNatural_symm
  rw [BicatSquare.paste_symm, BicatSquare.paste_symm] at h
  simp only [Iso.symm_symm_eq] at h
  rw [BicatSquare.comp_changeSides_left, BicatSquare.changeSides_changeSides] at h
  refine Eq.mp ?_ h
  congr 1
  simp only [furtherBlockRight]
  rw [← BicatSquare.IsNatural.changeSides_eq (BicatSquare.isNatural_comp_assoc
    (f := tensorHom (tensorHom (𝟙 a) (associator b c d).inv) (𝟙 e))
    (g := tensorHom (𝟙 a) (associator b c (tensorObj d e)).inv)
    (furtherFaceTailInv a b c d e).symm (chartTripleHead a (tensorObj b c) d e)
    (furtherFacePair b c a d e).symm), BicatSquare.changeSides_changeSides]
  congr 1
  · ext
    have k := SwapWord.compTensorRight_assoc (tensorHom (𝟙 a) (associator b c d).inv)
      (swapHead a (tensorObj b c) d) (associator b c (tensorObj a d)).hom e
    simp only [comp₃TensorRight, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      tensorIso] at k ⊢
    exact k.symm
  · ext; simp

end SymmetricMonoidalBicategoryData

end Canon
