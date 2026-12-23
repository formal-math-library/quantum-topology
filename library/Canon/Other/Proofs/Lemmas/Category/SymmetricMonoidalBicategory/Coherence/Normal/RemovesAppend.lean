import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.RemovesRelated

/-!
# Removals commute with exchanges behind the pair

A removal from a normal form commutes with a word of exchanges of the letters behind the pair at
the head.

## Main results

* `PairNormal.Removes.exists_appendWord`: a removal after such exchanges, from one before them.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An insertion and a removal next to a composite, through the squares of the composite, are
those of the second 1-morphism followed by those of the first. -/
theorem circle_trans {B : Type u} [Bicategory.{w, v} B] {o z z' p q q' : B} {f : o ⟶ z}
    {g : z ⟶ z'} {C₀ : o ⟶ p} {C : z ⟶ q} {C' : z' ⟶ q'} {E₀ : p ⟶ o} {E : q ⟶ z} {E' : q' ⟶ z'}
    {F : p ⟶ q} {G : q ⟶ q'} {H : p ⟶ q'} (k : F ≫ G ≅ H) (s : BicatSquare C₀ C f F)
    (s' : BicatSquare C C' g G) (t : BicatSquare E₀ E F f) (t' : BicatSquare E E' G g)
    {K : o ⟶ o} (η : C₀ ≫ E₀ ≅ K) :
    (α_ (f ≫ g) C' E').symm ≪≫
        whiskerRightIso (BicatSquare.changeSides (Iso.refl _) k (s.comp s')) E' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso C₀ (BicatSquare.changeSides k (Iso.refl _) (t.comp t')) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso η (f ≫ g) =
      α_ _ _ _ ≪≫
        whiskerLeftIso f ((α_ _ _ _).symm ≪≫ whiskerRightIso s' _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ t' ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso s _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ t ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso η f) g ≪≫ α_ _ _ _ := by
  ext
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ s'.hom ▷ E' ⊗≫ s.hom ▷ G ▷ E' ⊗≫ C₀ ◁ (k.hom ≫ k.inv) ▷ E' ⊗≫
          C₀ ◁ F ◁ t'.hom ⊗≫ C₀ ◁ t.hom ▷ g ⊗≫ η.hom ▷ f ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ s'.hom ▷ E' ⊗≫ (s.hom ▷ (G ≫ E') ≫ (C₀ ≫ F) ◁ t'.hom) ⊗≫
          C₀ ◁ t.hom ▷ g ⊗≫ η.hom ▷ f ▷ g ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The circle of an inserted and removed pair in front of a composite. -/
theorem headCircle_comp {x y z z' : M} (e : tensorObj x y ⟶ unit) (c : unit ⟶ tensorObj x y)
    (u : unit ⟶ z) (v : z ⟶ z') :
    headCircle e c (u ≫ v) =
      α_ _ _ _ ≪≫
        whiskerLeftIso u ((α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadNat c v) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (evHeadNat e v) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (headCircle e c u) v ≪≫ α_ _ _ _ := by
  simp only [headCircle, coevHeadNat_comp, evHeadNat_comp]
  exact circle_trans _ _ _ _ _ _

/-- A step after a 2-cell, carried through a square, is the step carried through it after the
2-cell. -/
theorem step_transfer {B : Type u} [Bicategory.{w, v} B] {o x x' y y' : B} {X Y : o ⟶ x}
    {F : x ⟶ x'} {V : x ⟶ y} {V' : x' ⟶ y'} {g : y ⟶ y'} {X' Y' : o ⟶ x'} {Z : o ⟶ y}
    {Z' : o ⟶ y'} (T : BicatSquare V V' F g) (i : X ≫ F ≅ X') (j : Y ≫ F ≅ Y') (θ : X ≅ Y)
    (z : Y ≫ V ≅ Z) (z' : Y' ≫ V' ≅ Z') (q : Z ≫ g ≅ Z')
    (h : whiskerRightIso j V' ≪≫ z' =
      α_ _ _ _ ≪≫ whiskerLeftIso Y T ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso z g ≪≫ q) :
    whiskerRightIso (i.symm ≪≫ whiskerRightIso θ F ≪≫ j) V' ≪≫ z' =
      whiskerRightIso i.symm V' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso X T ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso θ V ≪≫ z) g ≪≫ q := by
  have h' := congrArg Iso.hom h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h' ⊢
  simp only [comp_whiskerRight, Category.assoc]
  rw [h', associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- Closing a circle commutes with a 1-morphism behind the pair. -/
theorem close_transfer {B : Type u} [Bicategory.{w, v} B] {o p p' l l' q q' : B} {E K : o ⟶ o}
    {A : o ⟶ p} {R : p ⟶ l} {V : l ⟶ l'} {P : p ⟶ p'} {C : l ⟶ q} {C' : l' ⟶ q'} {W : q ⟶ l}
    {W' : q' ⟶ l'} {F : p' ⟶ q} {G : q ⟶ q'} {H : p' ⟶ q'} (k : F ≫ G ≅ H)
    (s : BicatSquare P C R F) (s' : BicatSquare C C' V G) (t : BicatSquare W W' G V)
    (η : (A ≫ R) ≫ C ≫ W ≅ K ≫ A ≫ R) (η' : (A ≫ R ≫ V) ≫ C' ≫ W' ≅ K ≫ A ≫ R ≫ V)
    (hη : η' = whiskerRightIso (α_ A R V).symm _ ≪≫
      (α_ _ _ _ ≪≫
        whiskerLeftIso (A ≫ R) ((α_ _ _ _).symm ≪≫ whiskerRightIso s' _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ t ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso η V ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso K (α_ A R V)) :
    whiskerRightIso ((α_ E ((A ≫ P) ≫ F) G ≪≫ whiskerLeftIso E (α_ (A ≫ P) F G)) ≪≫
          whiskerLeftIso E (whiskerLeftIso (A ≫ P) k)) W' ≪≫
        whiskerRightIso (α_ E (A ≫ R ≫ V) C' ≪≫
          whiskerLeftIso E (α_ A (R ≫ V) C' ≪≫
            whiskerLeftIso A (BicatSquare.changeSides (Iso.refl _) k (s.comp s')) ≪≫
            (α_ A P H).symm)).symm W' ≪≫
        α_ (E ≫ A ≫ R ≫ V) C' W' ≪≫ α_ E (A ≫ R ≫ V) (C' ≫ W') ≪≫ whiskerLeftIso E η' ≪≫
        (α_ E K (A ≫ R ≫ V)).symm =
      α_ (E ≫ (A ≫ P) ≫ F) G W' ≪≫ whiskerLeftIso (E ≫ (A ≫ P) ≫ F) t ≪≫
        (α_ (E ≫ (A ≫ P) ≫ F) W V).symm ≪≫
        whiskerRightIso
          (whiskerRightIso (α_ E (A ≫ R) C ≪≫
            whiskerLeftIso E (α_ A R C ≪≫ whiskerLeftIso A s ≪≫ (α_ A P F).symm)).symm W ≪≫
          α_ (E ≫ A ≫ R) C W ≪≫ α_ E (A ≫ R) (C ≫ W) ≪≫ whiskerLeftIso E η ≪≫
          (α_ E K (A ≫ R)).symm) V ≪≫
        α_ (E ≫ K) (A ≫ R) V ≪≫ whiskerLeftIso (E ≫ K) (α_ A R V) := by
  subst hη
  ext
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ E ◁ A ◁ P ◁ (k.hom ≫ k.inv) ▷ W' ⊗≫ E ◁ A ◁ s.inv ▷ G ▷ W' ⊗≫
          E ◁ A ◁ R ◁ (s'.inv ≫ s'.hom) ▷ W' ⊗≫ E ◁ A ◁ R ◁ C ◁ t.hom ⊗≫
          E ◁ η.hom ▷ V ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ E ◁ A ◁ (s.inv ▷ (G ≫ W') ≫ (R ≫ C) ◁ t.hom) ⊗≫
          E ◁ η.hom ▷ V ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Cancelling two pairs commutes with a 1-morphism behind the pair. -/
theorem cancel_transfer {B : Type u} [Bicategory.{w, v} B] {o p p' l l' q q' : B} {E : o ⟶ o}
    {A₂ : o ⟶ p'} {A₁ : o ⟶ p} {X : p' ⟶ p'} {W₀ : p' ⟶ p} {R : p ⟶ l} {V : l ⟶ l'} {W : q ⟶ l}
    {W' : q' ⟶ l'} {F : p' ⟶ q} {G : q ⟶ q'} {H : p' ⟶ q'} (k : F ≫ G ≅ H)
    (s : BicatSquare W₀ W F R) (t : BicatSquare W W' G V) (η : A₂ ≫ X ≫ W₀ ≅ A₁) :
    whiskerRightIso ((α_ E (A₂ ≫ X ≫ F) G ≪≫ whiskerLeftIso E (α_ A₂ (X ≫ F) G)) ≪≫
          whiskerLeftIso E (whiskerLeftIso A₂ (α_ X F G ≪≫ whiskerLeftIso X k))) W' ≪≫
        α_ E (A₂ ≫ X ≫ H) W' ≪≫
        whiskerLeftIso E (α_ A₂ (X ≫ H) W' ≪≫
          whiskerLeftIso A₂ (α_ X H W' ≪≫
            whiskerLeftIso X (BicatSquare.changeSides k (Iso.refl _) (s.comp t)) ≪≫
            (α_ X W₀ (R ≫ V)).symm) ≪≫
          (α_ A₂ (X ≫ W₀) (R ≫ V)).symm ≪≫ whiskerRightIso η (R ≫ V)) =
      α_ (E ≫ A₂ ≫ X ≫ F) G W' ≪≫ whiskerLeftIso (E ≫ A₂ ≫ X ≫ F) t ≪≫
        (α_ (E ≫ A₂ ≫ X ≫ F) W V).symm ≪≫
        whiskerRightIso
          (α_ E (A₂ ≫ X ≫ F) W ≪≫
            whiskerLeftIso E (α_ A₂ (X ≫ F) W ≪≫
              whiskerLeftIso A₂ (α_ X F W ≪≫ whiskerLeftIso X s ≪≫ (α_ X W₀ R).symm) ≪≫
              (α_ A₂ (X ≫ W₀) R).symm ≪≫ whiskerRightIso η R)) V ≪≫
        α_ E (A₁ ≫ R) V ≪≫ whiskerLeftIso E (α_ A₁ R V) := by
  ext
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ E ◁ A₂ ◁ X ◁ (k.hom ≫ k.inv) ▷ W' ⊗≫ E ◁ A₂ ◁ X ◁ F ◁ t.hom ⊗≫
          E ◁ A₂ ◁ X ◁ s.hom ▷ V ⊗≫ E ◁ η.hom ▷ R ▷ V ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)} {L L' : List O}

namespace PairNormal

/-- A word changed by a move gives a related normal form. -/
theorem Related.moveWord {n : ℕ} {P : List Unit} {w w' : SwapWord (pairList a b P) L}
    (m : SwapMove w w') :
    Related obj e c ⟨n, P, w⟩ ⟨n, P, w'⟩
      (whiskerLeftIso _ (whiskerLeftIso _ (m.eval obj))) := by
  convert Related.mk (e := e) (c := c) (IsShuffle.refl n) (SwapWord.id P)
    (SwapMove.trans (.leftUnit w') m.symm) using 1
  ext
  simp [gaugeIso, SwapMove.eval, pairsGauge]

/-- A removal followed by exchanges of the letters behind the pair is a removal after them. -/
theorem Removes.exists_appendWord {N : PairNormal a b (a :: b :: L)} {N₁ : PairNormal a b L}
    {θ : N.eval obj e c ≫ evHead e (nest obj L) ≅ N₁.eval obj e c} (h : Removes φ N N₁ θ)
    (v : SwapWord L L') :
    ∃ θ', Removes φ (N.appendWord (.lift a (.lift b v))) (N₁.appendWord v) θ' ∧
      θ' = whiskerRightIso (N.evalAppendWord obj e c (.lift a (.lift b v))).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (evHeadNat e (v.eval obj)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso θ _ ≪≫ N₁.evalAppendWord obj e c v := by
  cases h with
  | @close K θ₀ h =>
    obtain ⟨n, P, r⟩ := K
    let m : SwapMove (.comp (.lift a (.lift b r)) (.lift a (.lift b v)))
        (.lift a (.lift b (.comp r v))) :=
      .trans (.liftComp a (.lift b r) (.lift b v)) (.lift a (.liftComp b r v))
    have hm := Related.moveWord (obj := obj) (e := e) (c := c) (n := n) (P := () :: P) m
    have hr := (h.appendWord (.lift a (.lift b v))).trans hm
    refine ⟨_, Removes.close (K := ⟨n, P, .comp r v⟩) hr, ?_⟩
    simp only [Iso.trans_assoc]
    refine step_transfer _ _ _ θ₀ _ _ _ ?_
    simp only [m, evalClosePair, evalAddPair, evalAppendWord, SwapMove.eval, coevHeadNat_comp]
    rw [compTensorLeft_eq]
    refine close_transfer _ _ _ _ _ _ ?_
    rw [← headCircle_comp]
    ext
    have h₁ := headCircle_natural e c (α_ (pairsHom obj c P) (r.eval obj) (v.eval obj)).hom
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← h₁, inv_hom_whiskerRight_assoc]
  | @cancel n P r θ₀ h =>
    let m : SwapMove
        (.comp (.comp (pairCross a b (pairList a b P)) (.lift a (.lift b r))) (.lift a (.lift b v)))
        (.comp (pairCross a b (pairList a b P)) (.lift a (.lift b (.comp r v)))) :=
      .trans (.assoc _ _ _) (.whiskerLeft (pairCross a b (pairList a b P))
        (.trans (.liftComp a (.lift b r) (.lift b v)) (.lift a (.liftComp b r v))))
    have hm := Related.moveWord (obj := obj) (e := e) (c := c) (n := n)
      (P := () :: () :: P) m
    have hr := (h.appendWord (.lift a (.lift b v))).trans hm
    refine ⟨_, Removes.cancel (r := .comp r v) hr, ?_⟩
    simp only [Iso.trans_assoc]
    refine step_transfer _ _ _ θ₀ _ _ _ ?_
    simp only [m, evalCancel, evalAppendWord, SwapMove.eval, evHeadNat_comp]
    rw [compTensorLeft_eq]
    exact cancel_transfer _ _ _ _

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
