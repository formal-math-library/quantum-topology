import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Compatible
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.RemovesAppend
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ShiftedMoves

/-!
# Equal shifted layers reduce to related normal forms

Moves of the words of a shifted layer, and words carried past its elbow, change what a normal form
advances to only up to relatedness, along their 2-cells.

## Main results

* `PairNormal.Advances.exists_of_ne`: every shifted layer advances every normal form.
* `ShiftedEq.related`: advances along equal shifted layers end in related normal forms.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)} {L L' : List O}

/-- An inserted pair behind a composite, with the second 1-morphism carried behind the pair. -/
theorem coev_transfer {B : Type u} [Bicategory.{w, v} B] {o P Q l l' q q' t : B} {E : o ⟶ o}
    {A : o ⟶ P} {C₀ : P ⟶ Q} {W : P ⟶ l} {V : l ⟶ l'} {C : l ⟶ q} {C' : l' ⟶ q'} {H : Q ⟶ q}
    {G : q ⟶ q'} {X : P ⟶ l'} {H₁ H' : Q ⟶ q'} {R : q' ⟶ t} (s : BicatSquare C₀ C W H)
    (s' : BicatSquare C C' V G) (k : H ≫ G ≅ H₁) (p : W ≫ V ≅ X) (r : H₁ ≅ H')
    (s'' : BicatSquare C₀ C' X H')
    (h : p.hom ▷ C' ≫ s''.hom =
      (BicatSquare.changeSides (Iso.refl _) k (s.comp s')).hom ≫ C₀ ◁ r.hom) :
    𝟙 (E ≫ (A ≫ C₀) ≫ H' ≫ R) ⊗≫ E ◁ A ◁ s''.inv ▷ R ⊗≫ E ◁ A ◁ p.inv ▷ (C' ≫ R) ⊗≫
        E ◁ A ◁ W ◁ s'.hom ▷ R ⊗≫ E ◁ A ◁ s.hom ▷ (G ≫ R) ⊗≫
        𝟙 (E ≫ (A ≫ C₀) ≫ H ≫ G ≫ R) =
      𝟙 (E ≫ (A ≫ C₀) ≫ H' ≫ R) ⊗≫ E ◁ (A ≫ C₀) ◁ ((r.inv ≫ k.inv) ▷ R) ⊗≫
        𝟙 (E ≫ (A ≫ C₀) ≫ H ≫ G ≫ R) := by
  have h' : s''.inv ≫ p.inv ▷ C' =
      C₀ ◁ r.inv ≫ (BicatSquare.changeSides (Iso.refl _) k (s.comp s')).inv := by
    rw [← cancel_epi s''.hom, Iso.hom_inv_id_assoc, ← cancel_epi (p.hom ▷ C'),
      hom_inv_whiskerRight, reassoc_of% h, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso] at h'
  calc
    _ = 𝟙 _ ⊗≫ E ◁ A ◁ (s''.inv ≫ p.inv ▷ C') ▷ R ⊗≫ E ◁ A ◁ W ◁ s'.hom ▷ R ⊗≫
          E ◁ A ◁ s.hom ▷ (G ≫ R) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ E ◁ A ◁ C₀ ◁ (r.inv ≫ k.inv) ▷ R ⊗≫ E ◁ A ◁ s.inv ▷ (G ≫ R) ⊗≫
          E ◁ A ◁ W ◁ (s'.inv ≫ s'.hom) ▷ R ⊗≫ E ◁ A ◁ s.hom ▷ (G ≫ R) ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ E ◁ A ◁ C₀ ◁ (r.inv ≫ k.inv) ▷ R ⊗≫
          E ◁ A ◁ (s.inv ≫ s.hom) ▷ (G ≫ R) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

namespace PairNormal

/-- With distinct letters, a shifted layer advances every normal form. -/
theorem Advances.exists_of_ne (hab : a ≠ b) (N : PairNormal a b L) :
    ∀ s : ShiftedLayer a b L L', ∃ N' θ, Advances (e := e) (c := c) φ N s N' θ
  | .word w => ⟨_, _, .word N w⟩
  | .coev pre post => ⟨_, _, .coev N pre post⟩
  | .ev pre post =>
    let ⟨_, _, h⟩ := Removes.exists_of_ne (φ := φ) hab (N.appendWord pre)
    ⟨_, _, .ev N pre post h⟩

end PairNormal

open PairNormal in
/-- Advances along equal shifted layers end in related normal forms. -/
theorem ShiftedEq.related (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b) :
    ∀ {L L' : List O} {s s' : ShiftedLayer a b L L'} {ρ : s.eval obj e c ≅ s'.eval obj e c},
    ShiftedEq obj e c s s' ρ →
    ∀ {N : PairNormal a b L} {N₁ N₂ : PairNormal a b L'}
      {θ : N.eval obj e c ≫ s.eval obj e c ≅ N₁.eval obj e c}
      {θ' : N.eval obj e c ≫ s'.eval obj e c ≅ N₂.eval obj e c},
      Advances φ N s N₁ θ → Advances φ N s' N₂ θ' →
      Related obj e c N₁ N₂ (θ.symm ≪≫ whiskerLeftIso _ ρ ≪≫ θ') := by
  intro L L' s s' ρ h
  induction h with
  | word m =>
    intro N N₁ N₂ θ θ' h₁ h₂
    cases h₁
    cases h₂
    convert Related.moveWord (obj := obj) (e := e) (c := c) (n := N.loops)
      (SwapMove.whiskerLeft N.word m) using 1
    ext
    simp [evalAppendWord, SwapMove.eval]
  | @ev K L' pre pre' post post' m n =>
    intro N N₁ N₂ θ θ' h₁ h₂
    cases h₁ with
    | @ev _ _ _ _ _ K₁ θ₁ k₁ =>
      cases h₂ with
      | @ev _ _ _ _ _ K₂ θ₂ k₂ =>
        have hρ : Related obj e c (N.appendWord pre) (N.appendWord pre') _ :=
          Related.moveWord (SwapMove.whiskerLeft N.word m)
        convert ((Removes.related H hφ hρ k₁ k₂).appendWord post).trans
          (Related.moveWord (obj := obj) (e := e) (c := c) (n := K₂.loops)
            (SwapMove.whiskerLeft K₂.word n)) using 1
        ext
        simp only [evalAppendWord, SwapMove.eval]
        dsimp [whiskerLeftIso, whiskerRightIso]
        calc
          _ = 𝟙 _ ⊗≫ θ₁.inv ▷ post.eval obj ⊗≫
                N.eval obj e c ◁ (m.eval obj).hom ▷ (evHead e (nest obj K) ≫ post.eval obj) ⊗≫
                (((N.appendWord pre').eval obj e c ≫ evHead e (nest obj K)) ◁ (n.eval obj).hom ≫
                  θ₂.hom ▷ post'.eval obj) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [whisker_exchange]; bicategory
  | @coev K L' pre pre' post post' m n =>
    intro N N₁ N₂ θ θ' h₁ h₂
    cases h₁
    cases h₂
    have hρ : Related obj e c (N.appendWord pre) (N.appendWord pre') _ :=
      Related.moveWord (SwapMove.whiskerLeft N.word m)
    convert (hρ.addPair.appendWord post).trans
      (Related.moveWord (obj := obj) (e := e) (c := c) (n := N.loops)
        (SwapMove.whiskerLeft (N.appendWord pre').addPair.word n)) using 1
    ext
    simp only [evalAppendWord, SwapMove.eval]
    dsimp [whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ ((N.appendWord pre).evalAddPair obj e c).inv ▷ post.eval obj ⊗≫
            N.eval obj e c ◁ (m.eval obj).hom ▷ (coevHead c (nest obj K) ≫ post.eval obj) ⊗≫
            (((N.appendWord pre').eval obj e c ≫ coevHead c (nest obj K)) ◁ (n.eval obj).hom ≫
              ((N.appendWord pre').evalAddPair obj e c).hom ▷ post'.eval obj) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  | @evTransfer K K' L' pre v post =>
    intro N N₁ N₂ θ θ' h₁ h₂
    cases h₁ with
    | @ev _ _ _ _ _ K₁ θ₁ k₁ =>
      cases h₂ with
      | @ev _ _ _ _ _ K₂ θ₂ k₂ =>
        obtain ⟨θ₃, k₃, rfl⟩ := k₁.exists_appendWord v
        have hρ : Related obj e c ((N.appendWord pre).appendWord (.lift a (.lift b v)))
            (N.appendWord (.comp pre (.lift a (.lift b v)))) _ :=
          Related.moveWord (SwapMove.assoc N.word pre (.lift a (.lift b v)))
        convert (Related.moveWord (obj := obj) (e := e) (c := c) (n := K₁.loops)
          (SwapMove.assoc K₁.word v post).symm).trans
          ((Removes.related H hφ hρ k₃ k₂).appendWord post) using 1
        ext
        simp only [evalAppendWord, SwapMove.eval]
        dsimp [whiskerLeftIso, whiskerRightIso]
        bicategory
  | @coevTransfer K K' L' pre v post =>
    intro N N₁ N₂ θ θ' h₁ h₂
    cases h₁
    cases h₂
    let m : SwapMove (.lift a (.lift b (.comp N.word (.comp pre v))))
        (.comp (.lift a (.lift b (.comp N.word pre))) (.lift a (.lift b v))) :=
      .trans (.symm (.lift a (.lift b (.assoc N.word pre v))))
        (.symm (.trans (.liftComp a _ _) (.lift a (.liftComp b _ _))))
    convert (Related.moveWord (obj := obj) (e := e) (c := c) (n := N.loops) (P := () :: N.pairs)
      ((SwapMove.whiskerRight m post).trans (.assoc _ _ _))) using 1
    ext
    have hn := coevHeadNat_natural c (α_ (N.word.eval obj) (pre.eval obj) (v.eval obj)).hom
    rw [coevHeadNat_comp c (N.word.eval obj ≫ pre.eval obj) (v.eval obj)] at hn
    simp only [BicatSquare.IsNatural] at hn
    have key := coev_transfer (E := endoPow (c ≫ e) N.loops) (A := pairsHom obj c N.pairs)
      (R := post.eval obj) _ _ _ _ (tensorIso (Iso.refl _) (tensorIso (Iso.refl _) (α_ _ _ _))) _ hn
    simp only [m, evalAppendWord, evalAddPair, SwapMove.eval]
    rw [compTensorLeft_eq]
    dsimp [whiskerLeftIso, whiskerRightIso] at key ⊢
    refine Eq.trans ?_ (Eq.trans key ?_)
    · bicategory
    · bicategory
  | symm h ih =>
    intro N N₁ N₂ θ θ' h₁ h₂
    convert (ih h₂ h₁).symm H using 1
    ext
    simp
  | @trans L' s s' s'' ρ ρ' h h' ih ih' =>
    intro N N₁ N₂ θ θ' h₁ h₂
    obtain ⟨N', η, hη⟩ := Advances.exists_of_ne (φ := φ) hab N s'
    convert (ih h₁ hη).trans (ih' hη h₂) using 1
    ext
    simp

end Canon.SymmetricMonoidalBicategoryData
