import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Linked
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution

/-!
# The laws of composition are linked

The moves of associativity and unit of composition of words of exchanges, and those putting a
letter in front of composites and empty words, link the words they relate. Linking is preserved by
putting a letter in front.
-/

namespace Canon.SymmetricMonoidalBicategoryData.SwapWord

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {L L₂ L₃ L₄ : List O}

/-- The three-fold comparison of `- ⊗ c` is associative. -/
theorem compTensorRight_assoc {a₁ a₂ a₃ a₄ : M} (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) (h : a₃ ⟶ a₄)
    (c : M) :
    (α_ _ _ _).hom ≫ tensorHom f (𝟙 c) ◁ (compTensorRight g h c).hom ≫
        (compTensorRight f (g ≫ h) c).hom =
      (compTensorRight f g c).hom ▷ tensorHom h (𝟙 c) ≫ (compTensorRight (f ≫ g) h c).hom ≫
        tensorHom₂ (α_ f g h).hom (𝟙 (𝟙 c)) := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring c
  change (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ (F.mapComp g h).inv ≫
      (F.mapComp f (g ≫ h)).inv =
    (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv ≫ F.map₂ (α_ f g h).hom
  rw [F.map₂_associator]
  simp

/-- Tensoring on the right respects left unitors. -/
theorem compTensorRight_leftUnitor {a b : M} (f : a ⟶ b) (c : M) :
    tensorHom₂ (λ_ f).hom (𝟙 (𝟙 c)) = (compTensorRight (𝟙 a) f c).inv ≫
      (tensorId a c).hom ▷ tensorHom f (𝟙 c) ≫ (λ_ (tensorHom f (𝟙 c))).hom := by
  have h := (SymmetricMonoidalHomomorphism.rightTensoring c).map₂_left_unitor f
  refine h.trans ?_
  change ((SymmetricMonoidalHomomorphism.rightTensoring c).mapComp _ _).hom ≫ _ =
    ((SymmetricMonoidalHomomorphism.rightTensoring c).mapComp _ _).hom ≫ _
  rw [rightTensoring_mapId]
  rfl

/-- Tensoring on the right respects right unitors. -/
theorem compTensorRight_rightUnitor {a b : M} (f : a ⟶ b) (c : M) :
    tensorHom₂ (ρ_ f).hom (𝟙 (𝟙 c)) = (compTensorRight f (𝟙 b) c).inv ≫
      tensorHom f (𝟙 c) ◁ (tensorId b c).hom ≫ (ρ_ (tensorHom f (𝟙 c))).hom := by
  have h := (SymmetricMonoidalHomomorphism.rightTensoring c).map₂_right_unitor f
  refine h.trans ?_
  change ((SymmetricMonoidalHomomorphism.rightTensoring c).mapComp _ _).hom ≫ _ =
    ((SymmetricMonoidalHomomorphism.rightTensoring c).mapComp _ _).hom ≫ _
  rw [rightTensoring_mapId]
  rfl

/-- The associativity move links. -/
theorem isLinked_assoc (e : SwapWord L L₂) (e' : SwapWord L₂ L₃) (e'' : SwapWord L₃ L₄) :
    IsLinked ((SwapMove.assoc e e' e'').eval obj) := fun P => by
  simp only [pull]
  refine .mk (.assoc _ _ _) ?_
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides]
  refine (BicatSquare.isNatural_comp_assoc _ _ _).changeSides (by simp [SwapMove.eval]) ?_
  simpa only [SwapMove.eval, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc] using (compTensorRight_assoc _ _ _ _).symm

/-- The move omitting an empty word in front links. -/
theorem isLinked_leftUnit (e : SwapWord L L₂) :
    IsLinked ((SwapMove.leftUnit e).eval obj) := fun {x} _ P => by
  simp only [pull]
  refine .mk (.leftUnit _) ?_
  rw [BicatSquare.comp_changeSides_left, BicatSquare.changeSides_changeSides]
  convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells.trans
    (BicatSquare.isNatural_idSides_comp _) using 1
  all_goals simp [SwapMove.eval, compTensorRight_leftUnitor]

/-- The move omitting an empty word at the end links. -/
theorem isLinked_rightUnit (e : SwapWord L L₂) :
    IsLinked ((SwapMove.rightUnit e).eval obj) := fun {x} _ P => by
  simp only [pull]
  refine .mk (.rightUnit _) ?_
  rw [BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides]
  convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells.trans
    (BicatSquare.isNatural_comp_idSides _) using 1
  all_goals simp [SwapMove.eval, compTensorRight_rightUnitor]

/-- Linking is preserved by putting a letter in front. -/
theorem isLinked_lift (a : O) {p q : SwapWord L L₂} (n : SwapMove p q)
    (h : IsLinked (n.eval obj)) : IsLinked ((SwapMove.lift a n).eval obj) := by
  intro x L' P
  cases P with
  | head =>
    exact .mk n (isTransformation.braidingNat_natural (𝟙 (𝟙 (obj a))) (n.eval obj).hom)
  | tail _ P =>
    simp only [pull]
    have k := h P
    revert k
    generalize pull obj p P = A
    generalize pull obj q P = B
    rintro ⟨m, k⟩
    refine .mk (.lift a m) ?_
    exact ((BicatSquare.isNatural_id _).tensor k).paste
      (associatorInvNat_natural (𝟙 (𝟙 (obj a))) (m.eval obj).hom (𝟙 (𝟙 (obj x))))

/-- The square of the inverse associator at composites. -/
theorem associatorInvNat_comp {a a' a'' b b' b'' c c' c'' : M} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') (h : c ⟶ c') (h' : c' ⟶ c'') :
    associatorInvNat (f ≫ f') (g ≫ g') (h ≫ h') =
      BicatSquare.changeSides
        (tensorComp f (tensorHom g h) f' (tensorHom g' h') ≪≫
          tensorIso (Iso.refl _) (tensorComp g h g' h'))
        (tensorComp (tensorHom f g) h (tensorHom f' g') h' ≪≫
          tensorIso (tensorComp f g f' g') (Iso.refl _))
        ((associatorInvNat f g h).comp (associatorInvNat f' g' h')) := by
  simp only [associatorInvNat]
  rw [isTransformation.associatorNat_comp' f f' g g' h h', BicatSquare.mate_changeSides,
    BicatSquare.mate_comp]

open HomFunctor in
/-- The braiding squares with an identity in the first variable respect composites. -/
theorem braidingNat_id_comp {a b b' b'' : M} (f : b ⟶ b') (f' : b' ⟶ b'') :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (Iso.refl _) (compTensorRight f f' a)
        ((braidingNat (𝟙 a) f).comp (braidingNat (𝟙 a) f')))
      (braidingNat (𝟙 a) (f ≫ f')) (compTensorLeft a f f').hom
          (tensorHom₂ (𝟙 (f ≫ f')) (𝟙 (𝟙 a))) := by
  have h₁ := BicatSquare.isNatural_changeSides
    ((braidingNat (𝟙 a) f).comp (braidingNat (𝟙 a) f'))
    (tensorComp (𝟙 a) f (𝟙 a) f') (tensorComp f (𝟙 a) f' (𝟙 a))
  rw [← isTransformation.braidingNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.braidingNat_natural (λ_ (𝟙 a)).hom (𝟙 (f ≫ f'))
  convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells.trans (h₁.trans h₂) using 1
  all_goals simp
  erw [← tensorHom₂_comp, Category.id_comp, Iso.inv_hom_id]

open HomFunctor in
/-- The squares of a letter to the left of a pulled word respect composites. -/
theorem tensor_paste_associatorInvNat_comp {a x b b' b'' c c' c'' : M} {f : b ⟶ b'}
    {f' : b' ⟶ b''} {r : c ⟶ c'} {r' : c' ⟶ c''} {u : b ⟶ tensorObj c x}
    {v : b' ⟶ tensorObj c' x} {w : b'' ⟶ tensorObj c'' x}
    (s : BicatSquare u v f (tensorHom r (𝟙 x))) (t : BicatSquare v w f' (tensorHom r' (𝟙 x))) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (Iso.refl _)
        (compTensorRight (tensorHom (𝟙 a) r) (tensorHom (𝟙 a) r') x)
        (BicatSquare.comp
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s)
            (associatorInvNat (𝟙 a) r (𝟙 x)))
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) t)
            (associatorInvNat (𝟙 a) r' (𝟙 x)))))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.changeSides (Iso.refl _) (compTensorRight r r' x) (s.comp t)))
        (associatorInvNat (𝟙 a) (r ≫ r') (𝟙 x)))
      (compTensorLeft a f f').hom
      (tensorHom₂ (compTensorLeft a r r').hom (𝟙 (𝟙 x))) := by
  have h₁ := BicatSquare.isNatural_changeSides
    ((BicatSquare.tensor (BicatSquare.id (𝟙 a)) s).comp
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) t))
    (tensorComp (𝟙 a) f (𝟙 a) f')
    (tensorComp (𝟙 a) (tensorHom r (𝟙 x)) (𝟙 a) (tensorHom r' (𝟙 x)))
  rw [← BicatSquare.tensor_comp, BicatSquare.id_comp] at h₁
  have h₂ := (BicatSquare.isNatural_id (λ_ (𝟙 a)).hom).tensor
    (BicatSquare.isNatural_changeSides (s.comp t) (Iso.refl _) (compTensorRight r r' x))
  have h₃ := BicatSquare.isNatural_changeSides
    ((associatorInvNat (𝟙 a) r (𝟙 x)).comp (associatorInvNat (𝟙 a) r' (𝟙 x)))
    (tensorComp (𝟙 a) (tensorHom r (𝟙 x)) (𝟙 a) (tensorHom r' (𝟙 x)) ≪≫
      tensorIso (Iso.refl _) (tensorComp r (𝟙 x) r' (𝟙 x)))
    (tensorComp (tensorHom (𝟙 a) r) (𝟙 x) (tensorHom (𝟙 a) r') (𝟙 x) ≪≫
      tensorIso (tensorComp (𝟙 a) r (𝟙 a) r') (Iso.refl _))
  rw [← associatorInvNat_comp] at h₃
  have h₄ := associatorInvNat_natural (λ_ (𝟙 a)).hom (𝟙 (r ≫ r')) (λ_ (𝟙 x)).hom
  have h₅ := h₃.trans h₄
  have h₆ := h₁.trans h₂
  rw [← BicatSquare.comp_paste]
  have e : (tensorComp (𝟙 a) (tensorHom r (𝟙 x)) (𝟙 a) (tensorHom r' (𝟙 x))).hom ≫
      tensorHom₂ (λ_ (𝟙 a)).hom (compTensorRight r r' x).hom =
    (tensorComp (𝟙 a) (tensorHom r (𝟙 x)) (𝟙 a) (tensorHom r' (𝟙 x)) ≪≫
      tensorIso (Iso.refl _) (tensorComp r (𝟙 x) r' (𝟙 x))).hom ≫
      tensorHom₂ (λ_ (𝟙 a)).hom (tensorHom₂ (𝟙 (r ≫ r')) (λ_ (𝟙 x)).hom) := by
    simp only [Iso.trans_hom, Category.assoc]
    erw [← tensorHom₂_comp]
    erw [Category.id_comp]
    rfl
  rw [e] at h₆
  convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells.trans (h₆.paste h₅) using 1
  · simp
  · simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    erw [← tensorHom₂_comp, ← tensorHom₂_comp]
    simp

/-- The move putting a letter in front of a composite links. -/
theorem isLinked_liftComp (a : O) (e : SwapWord L L₂) (e' : SwapWord L₂ L₃) :
    IsLinked ((SwapMove.liftComp a e e').eval obj) := by
  intro x L' P
  cases P with
  | head =>
    exact .mk (.refl _) (braidingNat_id_comp (a := obj a) (e.eval obj) (e'.eval obj))
  | tail _ P =>
    exact .mk (.liftComp a _ _) (tensor_paste_associatorInvNat_comp _ _)

open HomFunctor in
/-- The squares of a letter to the left of an empty word are trivial. -/
theorem tensor_paste_associatorInvNat_id {a x b c : M} (u : b ⟶ tensorObj c x) :
    BicatSquare.IsNatural
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.changeSides (Iso.refl _) (tensorId c x).symm (BicatSquare.idSides u)))
        (associatorInvNat (𝟙 a) (𝟙 c) (𝟙 x)))
      (BicatSquare.changeSides (Iso.refl _) (tensorId (tensorObj a c) x).symm
        (BicatSquare.idSides (tensorHom (𝟙 a) u ≫ (associator a c x).inv)))
      (tensorId a b).hom (tensorHom₂ (tensorId a c).hom (𝟙 (𝟙 x))) := by
  have e : associatorInvNat (𝟙 a) (𝟙 c) (𝟙 x) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId c x) ≪≫ tensorId a (tensorObj c x)).symm
        (tensorIso (tensorId a c) (Iso.refl _) ≪≫ tensorId (tensorObj a c) x).symm
        (BicatSquare.idSides (associator a c x).inv) := by
    simp only [associatorInvNat]
    rw [isTransformation.associatorNat_id' a c x, BicatSquare.mate_changeSides,
      BicatSquare.mate_idSides]
  rw [e, BicatSquare.id_id a, ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 a)),
    BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
    BicatSquare.changeSides_changeSides]
  have q : (tensorId a (tensorObj c x)).symm ≪≫ tensorIso (Iso.refl (𝟙 a)) (tensorId c x).symm =
      (tensorIso (Iso.refl _) (tensorId c x) ≪≫ tensorId a (tensorObj c x)).symm := rfl
  rw [q, BicatSquare.paste_changeSides, BicatSquare.paste_idSides]
  refine (BicatSquare.isNatural_refl _).changeSides ?_ ?_
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.trans_hom, Category.assoc]
    rw [tensorIso_refl]
    simp
  · simp
    erw [← tensorHom₂_comp]
    simp [tensorHom₂_id]

/-- The move putting a letter in front of an empty word links. -/
theorem isLinked_liftId (a : O) (L : List O) :
    IsLinked (obj := obj) ((SwapMove.liftId a L).eval obj) := by
  intro x L' P
  cases P with
  | head =>
    refine .mk (.refl _) ?_
    rw [show braidingNat (𝟙 (obj a)) ((SwapWord.id L).eval obj) = _ from
      isTransformation.braidingNat_id' (obj a) (nest obj L)]
    refine (BicatSquare.isNatural_refl _).changeSides ?_ ?_
    · simp [SwapMove.eval]
    · simp [SwapMove.eval, HomFunctor.tensorHom₂_id]
  | tail _ P => exact .mk (.liftId a _) (tensor_paste_associatorInvNat_id (P.eval obj))

end Canon.SymmetricMonoidalBicategoryData.SwapWord
