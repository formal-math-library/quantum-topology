import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LastVariable
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Maps
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairCube

/-!
# A factor passes the pentagonator

Pushed to the right end, the passages of the bracketings of four factors are the squares of the
pentagonators with the passing factor last, so they agree along the pentagonator.

## Main results

* `isCompatible_passMap_hex`: the passage of a 1-morphism, pushed to the right end.
* `isNatural_pass_pentagonator`: the agreement along the pentagonator.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {p q : M}

/-- The passage of a tensored 1-morphism pushed to the right end. -/
theorem isCompatible_passMap_hex (f : p ⟶ q) (x z : M) :
    IsCompatible
      (paste (passMap f x z) (Iso.symm (elbowExchangeSquare f (braiding x z)) :
        BicatSquare (tensorHom (𝟙 p) (braiding x z)) (tensorHom (𝟙 q) (braiding x z))
          (tensorHom f (𝟙 (tensorObj x z))) (tensorHom f (𝟙 (tensorObj z x)))))
      (paste (u := braiding x (tensorObj p z)) (v := braiding x (tensorObj q z))
        (braidingNat (𝟙 x) (tensorHom f (𝟙 z))) (associatorNatFirst f z x))
      (hexagonExchange x p z) (hexagonExchange x q z) := by
  let R := tensorIso (Iso.refl f) (tensorId z x)
  have h := (hexagonExchange_natural (𝟙 x) f (𝟙 z)).changeSides (Iso.refl _) R
  rw [← paste_changeSides (Iso.refl _) (tensorIso (Iso.refl f) (tensorId x z)) R, ← passMap_eq,
    ← paste_changeSides (Iso.refl _) (Iso.refl _) R, changeSides_refl] at h
  convert h using 1
  · congr 1
    rw [elbowExchangeSquare, tensor_symm, isTransformation.braidingNat_id',
      ← changeSides_refl (BicatSquare.id f), tensor_changeSides, changeSides_changeSides]
    convert (changeSides_refl _).symm using 2 <;>
    · ext
      simp [R]
      try erw [← tensor.map₂_comp]
      try simp
      try exact tensor.map₂_id _
  · congr 1
    ext
    simp [R]

variable (p q)

/-- A factor passes the pentagonator. -/
theorem isNatural_pass_pentagonator (x r z : M) :
    IsNatural
      (passComp (passMap (associator p q r).hom x z)
        (passComp (swapPairForward x p (tensorObj q r) z) (pairFirst x p q r z)))
      (passComp (swapPairForward x (tensorObj p q) r z) (pairSecond x r p q z))
      (tensorHom₂ (𝟙 (𝟙 x)) (pentagonator p q r z).hom)
      (pentagonator p q r (tensorObj x z)).hom := by
  have hL := (isCompatible_passMap_hex (associator p q r).hom x z).comp
    ((isCompatible_swapPairForward_hex x p (tensorObj q r) z).comp
      (isCompatible_pairFirst_hex x p q r z))
  have hR := (isCompatible_swapPairForward_hex x (tensorObj p q) r z).comp
    (isCompatible_pairSecond_hex x r p q z)
  rw [← comp_paste, ← comp_paste, ← comp_paste, ← comp_paste] at hL
  rw [← comp_paste, ← comp_paste] at hR
  let π := pentagonator p q r z
  let q₀ := whiskerLeftIso _ (compTensorRight _ _ x) ≪≫ compTensorRight _ _ x ≪≫
    tensorIso π (Iso.refl (𝟙 x)) ≪≫ (compTensorRight _ _ x).symm
  let p₀ := whiskerLeftIso _ (compTensorLeft x _ _) ≪≫ compTensorLeft x _ _ ≪≫
    tensorIso (Iso.refl (𝟙 x)) π ≪≫ (compTensorLeft x _ _).symm
  have hβ := ((((isNatural_refl
        (braidingNat (𝟙 x) (tensorHom (associator p q r).hom (𝟙 z)))).comp
      (isNatural_braidingNat_comp x (associator p (tensorObj q r) z).hom
        (tensorHom (𝟙 p) (associator q r z).hom))).trans
      (isNatural_braidingNat_comp x _ _)).trans
    (isTransformation.braidingNat_natural (𝟙 (𝟙 x)) π.hom)).trans
    (IsNatural.inv_cells
      (isNatural_braidingNat_comp x (associator (tensorObj p q) r z).hom
        (associator p q (tensorObj r z)).hom))
  have hC := (isCompatible_pentagonator_further p q r z x).isNatural_symm
  have ht : IsNatural (u := tensorHom (𝟙 (tensorObj (tensorObj p q) r)) (braiding x z))
      (v := tensorHom (𝟙 p) (tensorHom (𝟙 q) (tensorHom (𝟙 r) (braiding x z)))) _ _
      (pentagonator p q r (tensorObj x z)).hom (pentagonator p q r (tensorObj z x)).hom :=
    (pentagonator_natural_last p q r (braiding x z)).isNatural_symm
  rw [paste_symm, paste_symm, paste_symm, ← BicatSquare.tensor_idSides_id,
      tensor_id_left_symm] at ht
  have h := IsNatural.congr hL.symm hR.symm (p := p₀.hom)
    (q := (pentagonator p q r (tensorObj z x)).hom) (by
      refine IsNatural.paste (q := q₀.hom) ?_ ?_
      · convert hβ using 1
        · simp [p₀, π]
        · simp [q₀, π]
      · have e : (Iso.symm (furtherFace p q r z x) :
            BicatSquare (associator (tensorObj p (tensorObj q r)) z x).hom (furtherChart p q r z x)
              (tensorHom (chartTriple p q r z) (𝟙 x)) (chartTriple p q r (tensorObj z x))) =
            changeSides (compTensorRight _ _ x) (Iso.refl _)
                (comp (pentagonator p (tensorObj q r) z x)
              (Iso.symm (furtherFaceTail p q r z x))) := by
          ext
          simp
        rw [paste_symm, paste_symm, e, comp_changeSides_right] at hC
        convert (isNatural_changeSides _ _ _).trans hC using 1
        · rfl
        · rfl
        · have eS : (BicatSquare.tensor (u := (associator (tensorObj p q) r z).hom)
              (v := chartTriple p q r z) (f := tensorHom (associator p q r).hom (𝟙 z))
              (g := (associator p q (tensorObj r z)).hom) π (BicatSquare.id (𝟙 x))).hom =
            (compTensorRight _ _ x).hom ≫ tensorHom₂ π.hom (𝟙 _) ≫
              (compTensorRight _ _ x).inv := by
            rw [tensor_id_eq_map, mapPseudofunctor_hom]
            rfl
          rw [eS]
          simp [q₀, π]
        · simp)
  have k := IsNatural.of_paste_right
    (WeakInverse.tensorLeft p
      (WeakInverse.tensorLeft q (WeakInverse.tensorLeft r (braidingInverse x z)))).unit.symm
    ht h
  simp only [passComp, comp_changeSides_right, changeSides_changeSides]
  refine k.changeSides ?_ ?_
  · have key : ∀ {X Y Z W V : tensorObj x (tensorObj (tensorObj (tensorObj p q) r) z) ⟶
          tensorObj x (tensorObj p (tensorObj q (tensorObj r z)))} (w : X ≅ Y) (A : Y ≅ Z)
        (T : Z ≅ W) (C : V ≅ W),
        (w ≪≫ A).hom ≫ T.hom = (w ≪≫ A ≪≫ T ≪≫ C.symm).hom ≫ C.hom := by simp
    exact key _ _ (tensorIso (Iso.refl (𝟙 x)) π) _
  · simp

end Canon.SymmetricMonoidalBicategoryData
