import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeComposites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.NaturalLast
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LinkedSlide

/-!
# The braid move is linked at picks behind its letters

A pick behind three exchanged letters, carried back through either side of the braid move, ends at
one position. Its squares are natural along the braid relation: it is natural in what follows the
three letters, and past a further factor it agrees with itself on the inverse bracketings.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u o

namespace SwapWord

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- The 1-morphism of a pick behind three letters, rebracketed. -/
abbrev pushThreeIso (x y z : O) {w : O} {L L' : List O} (P : Pick w L L') :
    tensorHom (𝟙 (obj x)) (tensorHom (𝟙 (obj y)) (tensorHom (𝟙 (obj z)) (P.eval obj))) ≫
        furtherChartInv (obj x) (obj y) (obj z) (nest obj L') (obj w) ≅
      (Pick.tail x (Pick.tail y (Pick.tail z P))).eval obj :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft (obj x) _ _ ≪≫
    tensorIso (Iso.refl _) (P.evalTailTail obj y z).symm) _

/-- A composite tensored twice on the left, followed by a further factor. -/
theorem compTensorLeftTwice_assoc (a b : M) {p q r t : M} (u : p ⟶ q) (v : q ⟶ r)
    (g : tensorObj b r ⟶ t) :
    whiskerLeftIso _ (compTensorLeft a (tensorHom (𝟙 b) v) g).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorLeftTwice a b u v) _ ≪≫ compTensorLeft a _ g =
      compTensorLeft a (tensorHom (𝟙 b) u) (tensorHom (𝟙 b) v ≫ g) ≪≫
        tensorIso (Iso.refl _) ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft b u v) g) := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring (M := M) a
  simp only [compTensorLeftTwice, SymmetricMonoidalHomomorphism.compTensorLeft_eq a]
  change whiskerLeftIso _ (F.mapComp _ g).symm.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((F.mapComp _ _).symm ≪≫ F.map₂Iso (compTensorLeft b u v)) _ ≪≫
        (F.mapComp _ g).symm =
    (F.mapComp _ _).symm ≪≫ F.map₂Iso ((α_ _ _ _).symm ≪≫
      whiskerRightIso (compTensorLeft b u v) g)
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp]
  simp [BicatSquare.map₂_associator_inv]

/-- The two rebracketings of a pick behind three letters agree. -/
theorem pushThreeIso_eq (x y z : O) {w : O} {L L' : List O} (P : Pick w L L') :
    (whiskerLeftIso _ (furtherChartInvIso (obj x) (obj y) (obj z) (nest obj L') (obj w)).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeftTwice (obj x) (obj y) _ _) _ ≪≫
        ((Pick.tail z P).evalTailTail obj x y).symm) = pushThreeIso x y z P := by
  have h := congrArg (fun e => (α_ _ _ _).symm ≪≫ whiskerRightIso e
      (associator (obj x) (nest obj (y :: z :: L')) (obj w)).inv)
    (compTensorLeftTwice_assoc (obj x) (obj y) (tensorHom (𝟙 (obj z)) (P.eval obj))
      (associator (obj z) (nest obj L') (obj w)).inv
      (associator (obj y) (nest obj (z :: L')) (obj w)).inv)
  refine Eq.trans ?_ (h.trans ?_)
  · ext
    dsimp [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
    bicategory
  · ext
    dsimp [Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]

/-- The square at the head of three letters, split into the pick and the bracketing. -/
theorem isCompatible_past_head (x y z : O) {w : O} {L L' : List O} (P : Pick w L L') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (tensorHom (𝟙 (obj z)) (P.eval obj))).symm
        (furtherHeadInv (obj x) (obj y) (obj z) (nest obj L') (obj w)))
      (squarePast obj x y (Pick.tail z P)) (pushThreeIso x y z P) (pushThreeIso y x z P) := by
  let N := (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (tensorHom (𝟙 (obj z)) (P.eval obj))).symm
  have h₁ := (isCompatible_changeSides_symm
    (furtherChartInvIso (obj x) (obj y) (obj z) (nest obj L') (obj w))
    (furtherChartInvIso (obj y) (obj x) (obj z) (nest obj L') (obj w))
    (BicatSquare.paste
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y))
        (associator (obj z) (nest obj L') (obj w)).inv).symm
      (swapHeadChart (obj x) (obj y) (tensorObj (obj z) (nest obj L')) (obj w)))).symm.pasteLeft N
  have k := h₁.trans ((BicatSquare.isCompatible_paste_assoc N _ _).symm.trans
    (((swapHeadNat_symm_paste (obj x) (obj y) (tensorHom (𝟙 (obj z)) (P.eval obj))
        (associator (obj z) (nest obj L') (obj w)).inv).pasteRight
          (swapHeadChart (obj x) (obj y) (tensorObj (obj z) (nest obj L')) (obj w))).trans
      (isCompatible_squarePast x y (Pick.tail z P))))
  rwa [pushThreeIso_eq, pushThreeIso_eq] at k

/-- The square in the middle of three letters, split into the pick and the bracketing. -/
theorem isCompatible_past_tail (x y z : O) {w : O} {L L' : List O} (P : Pick w L L') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
          (swapHeadNat (𝟙 (obj y)) (𝟙 (obj z)) (P.eval obj)).symm)
        (furtherTailInv (obj x) (obj y) (obj z) (nest obj L') (obj w)))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) (squarePast obj y z P))
        (associatorInvNat (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L')) (𝟙 (obj w))))
      (pushThreeIso x y z P) (pushThreeIso x z y P) := by
  have k := (BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans
    (((isCompatible_compTensorLeft (𝟙 (obj x))
        (swapHeadNat (𝟙 (obj y)) (𝟙 (obj z)) (P.eval obj)).symm
        (swapHeadChart (obj y) (obj z) (nest obj L') (obj w))).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 (obj x)))).tensor
        (isCompatible_squarePast y z P))).pasteRight
      (associatorInvNat (𝟙 (obj x)) (swapHead (obj y) (obj z) (nest obj L')) (𝟙 (obj w))))
  exact k

variable (x y z : O)

/-- The square of a letter carried past an exchange under a further letter. -/
abbrev squareLiftPast (a b c : O) {w : O} {L L' : List O} (P : Pick w L L') :
    BicatSquare ((Pick.tail a (Pick.tail b (Pick.tail c P))).eval obj)
      ((Pick.tail a (Pick.tail c (Pick.tail b P))).eval obj)
      (tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj c) (nest obj L)))
      (tensorHom (tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj c) (nest obj L'))) (𝟙 (obj w))) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (obj a))) (squarePast obj b c P))
    (associatorInvNat (𝟙 (obj a)) (swapHead (obj b) (obj c) (nest obj L')) (𝟙 (obj w)))

/-- A pick carried back through an exchange under a further letter. -/
theorem pull_lift_swap (a b c : O) {w : O} {L L' : List O} (P : Pick w L L') :
    pull obj (.lift a (.swap b c L)) (.tail a (.tail c (.tail b P))) =
      ⟨_, .tail a (.tail b (.tail c P)), .lift a (.swap b c L'), squareLiftPast a b c P⟩ := by
  rw [pull.eq_4, pull.eq_7]

/-- A pick behind the three letters carried back through the left side of the braid move. -/
theorem pull_braid_left {w : O} {L L' : List O} (P : Pick w L L') :
    pull obj (.comp (.swap x y (z :: L)) (.comp (.lift y (.swap x z L)) (.swap y z (x :: L))))
        (.tail z (.tail y (.tail x P))) =
      ⟨_, .tail x (.tail y (.tail z P)),
        .comp (.swap x y (z :: L')) (.comp (.lift y (.swap x z L')) (.swap y z (x :: L'))),
        BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
          (BicatSquare.comp (squarePast obj x y (Pick.tail z P))
            (BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
              (BicatSquare.comp (squareLiftPast y x z P)
                (squarePast obj y z (Pick.tail x P)))))⟩ := by
  rw [pull.eq_2, pull.eq_2, pull.eq_7]
  dsimp only
  rw [pull_lift_swap]
  dsimp only
  rw [pull.eq_7]

/-- A pick behind the three letters carried back through the right side of the braid move. -/
theorem pull_braid_right {w : O} {L L' : List O} (P : Pick w L L') :
    pull obj (.comp (.lift x (.swap y z L)) (.comp (.swap x z (y :: L)) (.lift z (.swap x y L))))
        (.tail z (.tail y (.tail x P))) =
      ⟨_, .tail x (.tail y (.tail z P)),
        .comp (.lift x (.swap y z L')) (.comp (.swap x z (y :: L')) (.lift z (.swap x y L'))),
        BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
          (BicatSquare.comp (squareLiftPast x y z P)
            (BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
              (BicatSquare.comp (squarePast obj x z (Pick.tail y P))
                (squareLiftPast z x y P))))⟩ := by
  rw [pull.eq_2, pull.eq_2, pull_lift_swap z x y P]
  dsimp only
  rw [pull.eq_7]
  dsimp only
  rw [pull_lift_swap x y z P]

/-- The braid move links the picks behind its three letters. -/
theorem braid_tail_linked {w : O} {L L' : List O} (P : Pick w L L') :
    Pulled.Linked obj ((SwapMove.braid x y z L).eval obj)
      (pull obj (.comp (.swap x y (z :: L))
        (.comp (.lift y (.swap x z L)) (.swap y z (x :: L)))) (.tail z (.tail y (.tail x P))))
      (pull obj (.comp (.lift x (.swap y z L))
        (.comp (.swap x z (y :: L)) (.lift z (.swap x y L))))
          (.tail z (.tail y (.tail x P)))) := by
  rw [pull_braid_left, pull_braid_right]
  refine .mk (.braid x y z L') ?_
  simp only [SwapMove.eval]
  have k₁ := (swapHeadBraid_natural_last (obj x) (obj y) (obj z) (P.eval obj)).isNatural_symm
  rw [BicatSquare.paste_symm, BicatSquare.paste_symm, BicatSquare.paste_symm,
    BicatSquare.paste_symm, tensor_id_left_symm, tensor_id_left_symm, tensor_id_left_symm] at k₁
  rw [← BicatSquare.changeSides_refl (BicatSquare.comp (a := nest obj (x :: y :: z :: L))
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (tensorHom (𝟙 (obj z)) (P.eval obj))).symm _),
    ← BicatSquare.changeSides_refl (BicatSquare.comp (a := nest obj (x :: y :: z :: L))
      (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
        (swapHeadNat (𝟙 (obj y)) (𝟙 (obj z)) (P.eval obj)).symm) _)] at k₁
  have k := k₁.paste
    (isNatural_swapHeadBraid_furtherInv (obj x) (obj y) (obj z) (nest obj L') (obj w))
  rw [BicatSquare.paste_changeSides, BicatSquare.paste_changeSides, BicatSquare.comp_paste,
    BicatSquare.comp_paste, BicatSquare.comp_paste, BicatSquare.comp_paste] at k
  have k' := k.congr
    (((isCompatible_past_head x y z P).comp
      ((isCompatible_past_tail y x z P).comp (isCompatible_past_head y z x P))).changeSides _ _)
    (((isCompatible_past_tail x y z P).comp
      ((isCompatible_past_head x z y P).comp (isCompatible_past_tail z x y P))).changeSides _ _)
  convert k' using 1
  all_goals first
    | rfl
    | (rw [BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides]
       congr 1
       ext
       simp)

end SwapWord

end Canon.SymmetricMonoidalBicategoryData
