import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ChartNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LinkedInvolution

/-!
# The slide is linked

A pick carried back through an exchange and a word further to the right, in either order, ends at
one position. At the exchanged letters the squares are natural by the naturality of pushing those
letters to the right end; further right, by the naturality of the exchange and of its comparison
past a further factor.
-/

namespace Canon.SymmetricMonoidalBicategoryData.SwapWord

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- Squares composed with trivial ones on opposite ends stay natural when written as squares of
composite words. -/
theorem units_linked {a a' a₁ a'' b b' z : M} {u : a ⟶ tensorObj b z} {v : a' ⟶ tensorObj b z}
    {w : a'' ⟶ tensorObj b' z} {x : a₁ ⟶ tensorObj b' z} {f : a ⟶ a'} {f' : a' ⟶ a''}
    {f₁ : a ⟶ a₁} {f₁' : a₁ ⟶ a''} {r : b ⟶ b'}
    {s : BicatSquare u v f (𝟙 _)} {t : BicatSquare v w f' (tensorHom r (𝟙 z))}
    {t₁ : BicatSquare u x f₁ (tensorHom r (𝟙 z))} {s₁ : BicatSquare x w f₁' (𝟙 _)}
    {θ : f ≫ f' ⟶ f₁ ≫ f₁'}
    (k : BicatSquare.IsNatural (BicatSquare.comp s t) (BicatSquare.comp t₁ s₁) θ
      ((λ_ (tensorHom r (𝟙 z))).hom ≫ (ρ_ (tensorHom r (𝟙 z))).inv)) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (Iso.refl _) (compTensorRight (𝟙 b) r z)
        (BicatSquare.comp (BicatSquare.changeSides (Iso.refl _) (tensorId b z).symm s) t))
      (BicatSquare.changeSides (Iso.refl _) (compTensorRight r (𝟙 b') z)
        (BicatSquare.comp t₁ (BicatSquare.changeSides (Iso.refl _) (tensorId b' z).symm s₁)))
      θ (tensorHom₂ ((λ_ r).hom ≫ (ρ_ r).inv) (𝟙 (𝟙 z))) := by
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides]
  refine k.changeSides (by simp) ?_
  have e : tensorHom₂ (ρ_ r).inv (𝟙 (𝟙 z)) = (ρ_ (tensorHom r (𝟙 z))).inv ≫
      tensorHom r (𝟙 z) ◁ (tensorId b' z).inv ≫ (compTensorRight r (𝟙 b') z).hom := by
    have h : (tensorIso (ρ_ r) (Iso.refl (𝟙 z))).hom =
        ((compTensorRight r (𝟙 b') z).symm ≪≫
          whiskerLeftIso _ (tensorId b' z) ≪≫ ρ_ _).hom := compTensorRight_rightUnitor r z
    have := congrArg Iso.inv (Iso.ext h)
    simpa using this
  have h : tensorHom₂ ((λ_ r).hom ≫ (ρ_ r).inv) (𝟙 (𝟙 z)) =
      tensorHom₂ (λ_ r).hom (𝟙 (𝟙 z)) ≫ tensorHom₂ (ρ_ r).inv (𝟙 (𝟙 z)) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  rw [h, e, compTensorRight_leftUnitor]
  change ((tensorId b z).inv ▷ _ ≫ (compTensorRight (𝟙 b) r z).hom) ≫ _ =
    _ ≫ tensorHom r (𝟙 z) ◁ (tensorId b' z).inv ≫ (compTensorRight r (𝟙 b') z).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]

variable (x y : O)

/-- The squares of a pick behind a letter, rebracketed. -/
theorem isCompatible_past {z : O} {L L' R R' : List O} {Q : Pick z L R} {P : Pick z L' R'}
    {E : nest obj L ⟶ nest obj L'} {r : nest obj R ⟶ nest obj R'}
    (s : BicatSquare (Q.eval obj) (P.eval obj) E (tensorHom r (𝟙 (obj z)))) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (obj y))) s)
            (associatorInvNat (𝟙 (obj y)) r (𝟙 (obj z)))))
        (associatorInvNat (𝟙 (obj x)) (tensorHom (𝟙 (obj y)) r) (𝟙 (obj z))))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj y))) s))
        (chartTripleInvNat (𝟙 (obj x)) (𝟙 (obj y)) r (𝟙 (obj z))))
      (Q.evalTailTail obj x y) (P.evalTailTail obj x y) :=
  ((isCompatible_compTensorLeft (𝟙 (obj x))
      (BicatSquare.tensor (BicatSquare.id (𝟙 (obj y))) s)
      (associatorInvNat (𝟙 (obj y)) r (𝟙 (obj z)))).symm.pasteRight _).trans
    (BicatSquare.isCompatible_paste_assoc _ _ _)

/-- A pick behind two letters carried back through a word with both in front. -/
theorem pull_lift_lift {z : O} {L L₂ L' : List O} (e : SwapWord L L₂) (P : Pick z L₂ L') :
    pull obj (.lift x (.lift y e)) (.tail x (.tail y P)) =
      ⟨x :: y :: (pull obj e P).rest, .tail x (.tail y (pull obj e P).pick),
        .lift x (.lift y (pull obj e P).word),
        BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
            (BicatSquare.paste
              (BicatSquare.tensor (BicatSquare.id (𝟙 (obj y))) (pull obj e P).square)
              (associatorInvNat (𝟙 (obj y)) ((pull obj e P).word.eval obj) (𝟙 (obj z)))))
          (associatorInvNat (𝟙 (obj x)) (tensorHom (𝟙 (obj y)) ((pull obj e P).word.eval obj))
            (𝟙 (obj z)))⟩ := by
  rw [pull.eq_4, pull.eq_4]

/-- The square of a letter carried past an exchange, rebracketed. -/
theorem isCompatible_squarePast {z : O} {L R : List O} (Q : Pick z L R) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (Q.eval obj)).symm
        (swapHeadChart (obj x) (obj y) (nest obj R) (obj z)))
      (squarePast obj x y Q) (Q.evalTailTail obj x y).symm (Q.evalTailTail obj y x).symm :=
  isCompatible_changeSides_symm _ _ _

/-- The squares of a pick behind an exchange and a word further to the right are natural along
the slide. -/
theorem isNatural_slide_past {z : O} {L L' R R' : List O} {Q : Pick z L R} {P : Pick z L' R'}
    {E : nest obj L ⟶ nest obj L'} {r : nest obj R ⟶ nest obj R'}
    (s : BicatSquare (Q.eval obj) (P.eval obj) E (tensorHom r (𝟙 (obj z)))) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
        (BicatSquare.comp (squarePast obj x y Q)
          (BicatSquare.paste
            (BicatSquare.tensor (BicatSquare.id (𝟙 (obj y)))
              (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x))) s)
                (associatorInvNat (𝟙 (obj x)) r (𝟙 (obj z)))))
            (associatorInvNat (𝟙 (obj y)) (tensorHom (𝟙 (obj x)) r) (𝟙 (obj z))))))
      (BicatSquare.changeSides (Iso.refl _) (compTensorRight _ _ _)
        (BicatSquare.comp
          (BicatSquare.paste
            (BicatSquare.tensor (BicatSquare.id (𝟙 (obj x)))
              (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (obj y))) s)
                (associatorInvNat (𝟙 (obj y)) r (𝟙 (obj z)))))
            (associatorInvNat (𝟙 (obj x)) (tensorHom (𝟙 (obj y)) r) (𝟙 (obj z))))
          (squarePast obj x y P)))
      (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) E).inv
      (tensorHom₂ (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) r).inv (𝟙 (𝟙 (obj z)))) := by
  let N := swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (tensorHom r (𝟙 (obj z)))
  let N₀ := swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) E
  have h₁ := (isCompatible_swapHeadNat_squares (BicatSquare.id (𝟙 (obj x)))
    (BicatSquare.id (𝟙 (obj y))) s).isNatural_symm
  rw [BicatSquare.paste_symm, BicatSquare.paste_symm] at h₁
  have k₁ := BicatSquare.IsNatural.inv_cells (p := N₀) (q := N)
    (BicatSquare.IsNatural.rotate
      (p := Iso.symm (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (Q.eval obj)))
      (q := Iso.symm (swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (P.eval obj))) h₁.inv_cells)
  have k₂ := (swapHeadChart_natural (𝟙 (obj x)) (𝟙 (obj y)) r (𝟙 (obj z))).rotate
  have k := k₁.paste k₂
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste] at k
  have k' := k.congr ((isCompatible_squarePast x y Q).comp (isCompatible_past y x s).symm)
    ((isCompatible_past x y s).symm.comp (isCompatible_squarePast x y P))
  refine BicatSquare.IsNatural.changeSides (A := Iso.refl _) (A₁ := Iso.refl _) k'
    ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
  simp
  erw [← tensor.map₂_comp, ← tensor.map₂_comp]
  simp

/-- The slide links a pick behind the exchanged letters. -/
theorem slide_tail_linked {z : O} {L L₂ L' : List O} (e : SwapWord L L₂) (P : Pick z L₂ L') :
    Pulled.Linked obj ((SwapMove.slide x y e).eval obj)
      (pull obj (.comp (.swap x y L) (.lift y (.lift x e))) (.tail y (.tail x P)))
      (pull obj (.comp (.lift x (.lift y e)) (.swap x y L₂)) (.tail y (.tail x P))) := by
  rw [pull.eq_2, pull.eq_2, pull_lift_lift, pull.eq_7]
  dsimp only
  rw [pull.eq_7, pull_lift_lift]
  dsimp only
  refine .mk (.slide x y (pull obj e P).word) ?_
  simp only [SwapMove.eval]
  exact isNatural_slide_past x y (pull obj e P).square

variable {x y} in
/-- The slide links. -/
theorem isLinked_slide {L L₂ : List O} (e : SwapWord L L₂) :
    IsLinked (obj := obj) ((SwapMove.slide x y e).eval obj) := by
  intro z L' P
  cases P with
  | head =>
    simp only [pull]
    refine .mk ((SwapMove.leftUnit _).trans (SwapMove.rightUnit _).symm) ?_
    have k := ((swapHeadSndToEnd_natural (𝟙 (obj x)) (𝟙 (obj y)) (e.eval obj)).trans
      (BicatSquare.isCompatible_paste_id _).symm).rotate
    simp only [SwapMove.eval]
    exact units_linked k
  | tail _ P =>
    cases P with
    | head =>
      simp only [pull]
      refine .mk ((SwapMove.leftUnit _).trans (SwapMove.rightUnit _).symm) ?_
      have k := ((swapHeadToEnd_natural (𝟙 (obj x)) (𝟙 (obj y)) (e.eval obj)).trans
        (BicatSquare.isCompatible_paste_id _).symm).rotate
      simp only [SwapMove.eval]
      exact units_linked k
    | tail _ P => exact slide_tail_linked x y e P

end Canon.SymmetricMonoidalBicategoryData.SwapWord
