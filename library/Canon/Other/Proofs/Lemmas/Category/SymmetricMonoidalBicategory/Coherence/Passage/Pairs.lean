import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Brackets
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Maps
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Under
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ElbowPrism

/-!
# A factor passes a 1-morphism on a member of a pair

The passages of the bracketings of a pair commute with the passage of a 1-morphism on either
member, along the squares of the associator.

## Main definitions

* `passFirst`: a factor passes a 1-morphism on the first member of a pair.

## Main results

* `isNatural_passFirst_back`, `isNatural_passUnder_forward`: the two agreements.
* `isNatural_passFirst_comp`: passages on the first member respect composites.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {p p' q q' : M}

/-- Bracketings commute with exchanges at 1-morphisms on both members of a pair. -/
theorem isNatural_swapPairBack_nat (g : p ⟶ p') (h : q ⟶ q') (x z : M) :
    IsNatural
      (comp (paste (swapHeadNat (𝟙 x) g (tensorHom h (𝟙 z)))
        (BicatSquare.tensor (BicatSquare.id g) (swapHeadNat (𝟙 x) h (𝟙 z))))
            (swapPairBack x p' q' z))
      (comp (swapPairBack x p q z) (swapHeadNat (𝟙 x) (tensorHom g h) (𝟙 z)))
      (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (associatorInvNat g h (𝟙 z))).hom
      (associatorInvNat g h (tensorHom (𝟙 x) (𝟙 z))).hom := by
  rw [swapPairBack_eq_conjBack, swapPairBack_eq_conjBack]
  exact conjBack_natural (blockExchange_natural (𝟙 x) g h (𝟙 z))
    (isCompatible_paste_mate (associatorNat g h (tensorHom (𝟙 x) (𝟙 z))))

/-- The inverse direction. -/
theorem isNatural_swapPairForward_nat (g : p ⟶ p') (h : q ⟶ q') (x z : M) :
    IsNatural
      (comp (swapHeadNat (𝟙 x) (tensorHom g h) (𝟙 z)) (swapPairForward x p' q' z))
      (comp (swapPairForward x p q z) (paste (swapHeadNat (𝟙 x) g (tensorHom h (𝟙 z)))
        (BicatSquare.tensor (BicatSquare.id g) (swapHeadNat (𝟙 x) h (𝟙 z)))))
      (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (associatorNat g h (𝟙 z))).hom
      (associatorNat g h (tensorHom (𝟙 x) (𝟙 z))).hom := by
  rw [swapPairForward_eq_conjForward, swapPairForward_eq_conjForward]
  exact conjForward_natural (blockExchange_natural (𝟙 x) g h (𝟙 z))
    (isCompatible_paste_mate_tensorLeft (𝟙 x) (associatorNat g h (𝟙 z))).symm

/-- A factor passes a 1-morphism on the first member of a pair. -/
abbrev passFirst (g : p ⟶ p') (x b z : M) :
    BicatSquare (swapPair x p b z) (swapPair x p' b z)
      (tensorHom (𝟙 x) (tensorHom g (𝟙 (tensorObj b z))))
      (tensorHom g (𝟙 (tensorObj b (tensorObj x z)))) :=
  paste (passMap g x (tensorObj b z)) (Iso.symm (elbowExchangeSquare g (swapHead x b z)) :
    BicatSquare (tensorHom (𝟙 p) (swapHead x b z)) (tensorHom (𝟙 p') (swapHead x b z))
      (tensorHom g (𝟙 (tensorObj x (tensorObj b z))))
      (tensorHom g (𝟙 (tensorObj b (tensorObj x z)))))

/-- The passage on the first member as the pasting of two squares of exchanges. -/
theorem isNatural_passFirst (g : p ⟶ p') (x b z : M) :
    IsNatural
      (paste (swapHeadNat (𝟙 x) g (tensorHom (𝟙 b) (𝟙 z)))
        (BicatSquare.tensor (BicatSquare.id g) (swapHeadNat (𝟙 x) (𝟙 b) (𝟙 z))))
      (passFirst g x b z)
      (tensorIso (Iso.refl (𝟙 x)) (tensorIso (Iso.refl g) (tensorId b z))).hom
      (tensorIso (Iso.refl g)
        (tensorIso (Iso.refl (𝟙 b)) (tensorId x z) ≪≫ tensorId b (tensorObj x z))).hom := by
  have h₁ := (swapHeadNat_natural (𝟙 (𝟙 x)) (𝟙 g) (tensorId b z).hom).trans
    (isNatural_changeSides (swapHeadNat (𝟙 x) g (𝟙 (tensorObj b z))) (Iso.refl _)
      (tensorIso (Iso.refl g) (tensorId x (tensorObj b z))))
  rw [← passMap_eq] at h₁
  have hs : IsNatural (swapHeadNat (𝟙 x) (𝟙 b) (𝟙 z)) (idSides (swapHead x b z))
      (tensorIso (Iso.refl _) (tensorId b z) ≪≫ tensorId x (tensorObj b z)).hom
      (tensorIso (Iso.refl _) (tensorId x z) ≪≫ tensorId b (tensorObj x z)).hom := by
    rw [swapHeadNat_id]
    exact (isNatural_changeSides _ _ _).inv_cells
  have e : (Iso.symm (elbowExchangeSquare g (swapHead x b z)) :
      BicatSquare (tensorHom (𝟙 p) (swapHead x b z)) (tensorHom (𝟙 p') (swapHead x b z))
        (tensorHom g (𝟙 _)) (tensorHom g (𝟙 _))) =
      BicatSquare.tensor (BicatSquare.id g) (idSides (swapHead x b z)) := by
    rw [elbowExchangeSquare, tensor_symm]
    congr 1
  simp only [passFirst]
  rw [e]
  have h₂ := (isNatural_id (𝟙 g)).tensor hs
  convert h₁.paste (t₁ := BicatSquare.tensor (BicatSquare.id g) (idSides (swapHead x b z)))
    (by convert h₂ using 1; simp; erw [← tensor.map₂_comp]; simp) using 1
  all_goals simp

/-- The inverse bracketing commutes with a 1-morphism on the first member. -/
theorem isNatural_passFirst_back (g : p ⟶ p') (x b z : M) :
    IsNatural (passComp (passFirst g x b z) (swapPairBack x p' b z))
      (passComp (swapPairBack x p b z) (passMap (tensorHom g (𝟙 b)) x z))
      (tensorHom₂ (𝟙 (𝟙 x)) (associatorInvNatFirst g b z).hom)
      (associatorInvNatFirst g b (tensorObj x z)).hom := by
  have h₀ := IsNatural.inv_cells
    (p := tensorIso (Iso.refl (𝟙 x)) (tensorIso (Iso.refl g) (tensorId b z)))
    (q := tensorIso (Iso.refl g)
      (tensorIso (Iso.refl (𝟙 b)) (tensorId x z) ≪≫ tensorId b (tensorObj x z)))
    (isNatural_passFirst g x b z)
  have h₁ := isNatural_changeSides (swapHeadNat (𝟙 x) (tensorHom g (𝟙 b)) (𝟙 z)) (Iso.refl _)
    (tensorIso (Iso.refl (tensorHom g (𝟙 b))) (tensorId x z))
  rw [← passMap_eq] at h₁
  have h := ((h₀.comp (isNatural_refl (swapPairBack x p' b z))).trans
    (isNatural_swapPairBack_nat g (𝟙 b) x z)).trans
      ((isNatural_refl (swapPairBack x p b z)).comp h₁)
  refine h.changeSides ?_ ?_
  · simp only [associatorInvNatFirst]
    generalize associatorInvNat g (𝟙 b) (𝟙 z) = A
    have k := HomFunctor.tensorComp_natural (𝟙 (𝟙 x))
      (tensorIso (Iso.refl g) (tensorId b z).symm).hom (𝟙 (𝟙 x)) (𝟙 (associator p' b z).inv)
    simp [HomFunctor.tensorHom₂_id] at k ⊢
    erw [reassoc_of% k, ← tensor.map₂_comp, ← tensor.map₂_comp, ← tensor.map₂_comp]
    simp
  · simp only [associatorInvNatFirst]
    have k := associatorInvNat_natural (𝟙 g) (𝟙 (𝟙 b)) (tensorId x z).hom
    simp only [IsNatural, HomFunctor.tensorHom₂_id] at k
    generalize associatorInvNat g (𝟙 b) (tensorHom (𝟙 x) (𝟙 z)) = A at k
    generalize associatorInvNat g (𝟙 b) (𝟙 (tensorObj x z)) = A' at k
    simp
    erw [← k, ← comp_whiskerRight_assoc]
    congr 2
    simp only [tensorHom₂, ← tensor.map₂_comp]
    simp
    erw [← tensor.map₂_comp]
    simp
    erw [tensor.map₂_id, Category.comp_id]

/-- The bracketing commutes with a 1-morphism on the second member. -/
theorem isNatural_passUnder_forward (h : q ⟶ q') (x b z : M) :
    IsNatural (passComp (passMap (tensorHom (𝟙 b) h) x z) (swapPairForward x b q' z))
      (passComp (swapPairForward x b q z) (passUnder b (passMap h x z)))
      (tensorHom₂ (𝟙 (𝟙 x)) (associatorNatSecond b h z).hom)
      (associatorNatSecond b h (tensorObj x z)).hom := by
  have h₁ := isNatural_changeSides (swapHeadNat (𝟙 x) (tensorHom (𝟙 b) h) (𝟙 z)) (Iso.refl _)
    (tensorIso (Iso.refl (tensorHom (𝟙 b) h)) (tensorId x z))
  rw [← passMap_eq] at h₁
  have h₂ := isNatural_changeSides (swapHeadNat (𝟙 x) h (𝟙 z)) (Iso.refl _)
    (tensorIso (Iso.refl h) (tensorId x z))
  rw [← passMap_eq] at h₂
  have h₂' : IsNatural (swapHeadNat (𝟙 x) h (𝟙 z)) (passMap h x z)
      (tensorHom₂ (𝟙 (𝟙 x)) (𝟙 (tensorHom h (𝟙 z))))
      (tensorIso (Iso.refl h) (tensorId x z)).hom := by
    rw [HomFunctor.tensorHom₂_id]
    exact h₂
  have h₃ := (swapHeadNat_natural (𝟙 (𝟙 x)) (𝟙 (𝟙 b)) (𝟙 (tensorHom h (𝟙 z)))).paste
    (s := swapHeadNat (𝟙 x) (𝟙 b) (tensorHom h (𝟙 z))) ((isNatural_id (𝟙 (𝟙 b))).tensor h₂')
  have k := (((IsNatural.inv_cells (p := Iso.refl _) h₁).comp
      (isNatural_refl (swapPairForward x b q' z))).trans
        (isNatural_swapPairForward_nat (𝟙 b) h x z)).trans
      ((isNatural_refl (swapPairForward x b q z)).comp h₃)
  refine k.changeSides ?_ ?_
  · simp [HomFunctor.tensorHom₂_id]
    erw [← tensor.map₂_comp, ← tensor.map₂_comp]
    simp
  · have n := isTransformation.associatorNat_natural (𝟙 (𝟙 b)) (𝟙 h) (tensorId x z).hom
    simp [HomFunctor.tensorHom₂_id] at n ⊢
    erw [← n, ← comp_whiskerRight_assoc, ← tensor.map₂_comp]
    simp
    erw [tensor.map₂_id]
    simp

/-- Squares of a 1-morphism beside a composite compose. -/
theorem isNatural_elbowExchangeSquare_comp {r c c' : M} (g : p ⟶ q) (g' : q ⟶ r) (h : c ⟶ c') :
    IsNatural
      (comp (u := tensorHom (𝟙 p) h) (Iso.symm (elbowExchangeSquare g h))
        (Iso.symm (elbowExchangeSquare g' h)))
      (Iso.symm (elbowExchangeSquare (g ≫ g') h) :
        BicatSquare (tensorHom (𝟙 p) h) (tensorHom (𝟙 r) h) _ _)
      (compTensorRight g g' c).hom (compTensorRight g g' c').hom := by
  simp only [elbowExchangeSquare, tensor_symm]
  have h₁ := isNatural_changeSides
    ((BicatSquare.tensor (BicatSquare.id g) (idSides h)).comp
      (BicatSquare.tensor (BicatSquare.id g') (idSides h)))
    (tensorComp g (𝟙 c) g' (𝟙 c)) (tensorComp g (𝟙 c') g' (𝟙 c'))
  rw [← tensor_comp, BicatSquare.id_comp] at h₁
  have h₂ := (isNatural_id (𝟙 (g ≫ g'))).tensor (isNatural_idSides_comp (idSides h))
  have e : ∀ {a' b' : M} (f : a' ⟶ b'), Iso.symm (idSides f) = BicatSquare.id f ∧
      Iso.symm (BicatSquare.id f) = idSides f := fun f => ⟨by ext; simp, by ext; simp⟩
  rw [(e g).1, (e g').1, (e (g ≫ g')).1, (e h).2]
  convert h₁.trans h₂ using 1
  all_goals simp

/-- The passage of a composite on the first member is the composite of the passages. -/
theorem isNatural_passFirst_comp {r : M} (g : p ⟶ q) (g' : q ⟶ r) (x b z : M) :
    IsNatural (passComp (passFirst g x b z) (passFirst g' x b z)) (passFirst (g ≫ g') x b z)
      (tensorHom₂ (𝟙 (𝟙 x)) (compTensorRight g g' (tensorObj b z)).hom)
      (compTensorRight g g' (tensorObj b (tensorObj x z))).hom := by
  have k := ((isNatural_changeSides _ (compTensorLeft x _ _) (Iso.refl _)).trans
    (isNatural_passMap_comp g g' x (tensorObj b z))).paste
    (t := BicatSquare.comp
      (u := tensorHom (𝟙 p) (swapHead x b z)) (Iso.symm (elbowExchangeSquare g (swapHead x b z)))
      (Iso.symm (elbowExchangeSquare g' (swapHead x b z))))
    (by simpa using isNatural_elbowExchangeSquare_comp g g' (swapHead x b z))
  rw [comp_paste] at k
  convert k.changeSides (A := compTensorLeft x _ _) (A₁ := Iso.refl _)
    (p' := tensorHom₂ (𝟙 (𝟙 x)) (compTensorRight g g' (tensorObj b z)).hom)
    (q' := (compTensorRight g g' (tensorObj b (tensorObj x z))).hom)
    (B₁ := Iso.refl _) (by simp) ?_ using 1
  · rw [changeSides_refl]
    ext
    simp
  · simp

end Canon.SymmetricMonoidalBicategoryData
