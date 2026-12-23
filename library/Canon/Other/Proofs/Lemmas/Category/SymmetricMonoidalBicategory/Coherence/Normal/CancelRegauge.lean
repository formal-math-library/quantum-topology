import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.RemovesRelated

/-!
# Cancellations of two pairs do not depend on the representative

Two crossed pairs at the head are related only through regaugings that fix both. If the
cancellation is natural in what follows the pairs, cancelling leaves related normal forms.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

/-- A cancellation natural in a 1-morphism carries an absorption of that 1-morphism. -/
theorem cancel_absorb {B : Type u} [Bicategory.{w, v} B] {x y₁ y₂ z₁ z₂ l t : B}
    {P₁ : x ⟶ y₁} {P₂ : x ⟶ y₂} {u₁ : y₁ ⟶ z₁} {u₂ : y₂ ⟶ z₂} {X₁ : z₁ ⟶ z₁} {X₂ : z₂ ⟶ z₂}
    {V₁ : z₁ ⟶ y₁} {V₂ : z₂ ⟶ y₂} {Vt : t ⟶ l} {F : y₁ ⟶ y₂} {G : z₁ ⟶ z₂} {R : y₁ ⟶ l}
    {R' : y₂ ⟶ l} {H : z₁ ⟶ t} {H' : z₂ ⟶ t} (s : BicatSquare u₁ u₂ F G)
    (k : G ≫ X₂ ≅ X₁ ≫ G) (sF : BicatSquare V₁ V₂ G F) (sR : BicatSquare V₁ Vt H R)
    (sR' : BicatSquare V₂ Vt H' R') (π₁ : u₁ ≫ X₁ ≫ V₁ ≅ 𝟙 y₁) (π₂ : u₂ ≫ X₂ ≫ V₂ ≅ 𝟙 y₂)
    (p : P₁ ≫ F ≅ P₂) (μ : G ≫ H' ≅ H) (m : F ≫ R' ≅ R)
    (hμ : BicatSquare.IsNatural (sF.comp sR') sR μ.hom m.hom)
    (hπ : (BicatSquare.paste s (BicatSquare.paste k sF)) ≪≫ whiskerRightIso π₁ F ≪≫ λ_ F =
      whiskerLeftIso F π₂ ≪≫ ρ_ F) :
    (α_ (P₁ ≫ u₁) (X₁ ≫ H) Vt ≪≫
          whiskerLeftIso (P₁ ≫ u₁) (α_ _ _ _ ≪≫ whiskerLeftIso X₁ sR ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso P₁ π₁ ≪≫ ρ_ P₁) R).symm ≪≫
        whiskerRightIso
          (whiskerLeftIso (P₁ ≫ u₁)
              ((α_ G X₂ H').symm ≪≫ whiskerRightIso k H' ≪≫ α_ _ _ _ ≪≫
                whiskerLeftIso X₁ μ).symm ≪≫
            (α_ _ _ _).symm ≪≫
            whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso P₁ s.symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso p u₂) (X₂ ≫ H')) Vt ≪≫
        (α_ (P₂ ≫ u₂) (X₂ ≫ H') Vt ≪≫
          whiskerLeftIso (P₂ ≫ u₂) (α_ _ _ _ ≪≫ whiskerLeftIso X₂ sR' ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso P₂ π₂ ≪≫ ρ_ P₂) R') =
      whiskerLeftIso P₁ m.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso p R' := by
  simp only [BicatSquare.IsNatural] at hμ
  have e : sR.inv ≫ μ.inv ▷ Vt = V₁ ◁ m.inv ≫ (sF.comp sR').inv := by
    rw [← cancel_epi sR.hom, Iso.hom_inv_id_assoc, ← cancel_epi (μ.hom ▷ Vt),
      hom_inv_whiskerRight, reassoc_of% hμ, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  have hπ' := congrArg (fun θ : _ ≅ _ => θ.inv) hπ
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso] at hπ'
  have key : π₁.inv ▷ F ⊗≫ u₁ ◁ X₁ ◁ sF.inv ⊗≫ u₁ ◁ k.inv ▷ V₂ ⊗≫ s.inv ▷ (X₂ ≫ V₂) =
      𝟙 (𝟙 y₁ ≫ F) ⊗≫ F ◁ π₂.inv ⊗≫ 𝟙 ((F ≫ u₂) ≫ X₂ ≫ V₂) := by
    calc _ = (λ_ F).hom ≫ ((λ_ F).inv ≫ π₁.inv ▷ F ⊗≫ u₁ ◁ X₁ ◁ sF.inv ⊗≫
            u₁ ◁ k.inv ▷ V₂ ⊗≫ s.inv ▷ (X₂ ≫ V₂) ⊗≫ 𝟙 (F ≫ u₂ ≫ X₂ ≫ V₂)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = (λ_ F).hom ≫ ((ρ_ F).inv ≫ F ◁ π₂.inv) ⊗≫ 𝟙 _ := by rw [← hπ']; bicategory
      _ = _ := by bicategory
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ P₁ ◁ π₁.inv ▷ R ⊗≫ P₁ ◁ u₁ ◁ X₁ ◁ (sR.inv ≫ μ.inv ▷ Vt) ⊗≫
          P₁ ◁ u₁ ◁ k.inv ▷ (H' ≫ Vt) ⊗≫ P₁ ◁ s.inv ▷ (X₂ ≫ H' ≫ Vt) ⊗≫
          (p.hom ▷ (u₂ ≫ X₂ ≫ H' ≫ Vt) ≫ P₂ ◁ u₂ ◁ X₂ ◁ sR'.hom) ⊗≫
          P₂ ◁ π₂.hom ▷ R' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P₁ ◁ (π₁.inv ▷ R ≫ (u₁ ≫ X₁ ≫ V₁) ◁ m.inv) ⊗≫
          P₁ ◁ u₁ ◁ X₁ ◁ sF.inv ▷ R' ⊗≫
          P₁ ◁ u₁ ◁ ((X₁ ≫ G) ◁ sR'.inv ≫ k.inv ▷ (H' ≫ Vt)) ⊗≫
          P₁ ◁ s.inv ▷ (X₂ ≫ H' ≫ Vt) ⊗≫
          (P₁ ≫ F) ◁ u₂ ◁ X₂ ◁ sR'.hom ⊗≫ (p.hom ▷ ((u₂ ≫ X₂ ≫ V₂) ≫ R') ≫
          P₂ ◁ π₂.hom ▷ R') ⊗≫ 𝟙 _ := by
      rw [e, ← whisker_exchange]
      dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ P₁ ◁ m.inv ⊗≫ P₁ ◁ π₁.inv ▷ (F ≫ R') ⊗≫
          P₁ ◁ u₁ ◁ X₁ ◁ sF.inv ▷ R' ⊗≫
          P₁ ◁ u₁ ◁ k.inv ▷ (V₂ ≫ R') ⊗≫
          P₁ ◁ ((u₁ ≫ G) ◁ (X₂ ◁ sR'.inv) ≫ s.inv ▷ (X₂ ≫ H' ≫ Vt)) ⊗≫
          (P₁ ≫ F) ◁ u₂ ◁ X₂ ◁ sR'.hom ⊗≫
          (P₁ ≫ F) ◁ π₂.hom ▷ R' ⊗≫ p.hom ▷ R' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange π₁.inv m.inv, whisker_exchange k.inv sR'.inv,
        ← whisker_exchange p.hom]
      bicategory
    _ = 𝟙 _ ⊗≫ P₁ ◁ m.inv ⊗≫ P₁ ◁ π₁.inv ▷ (F ≫ R') ⊗≫
          P₁ ◁ u₁ ◁ X₁ ◁ sF.inv ▷ R' ⊗≫
          P₁ ◁ u₁ ◁ k.inv ▷ (V₂ ≫ R') ⊗≫
          P₁ ◁ s.inv ▷ (X₂ ≫ V₂ ≫ R') ⊗≫
          (P₁ ≫ F) ◁ u₂ ◁ X₂ ◁ (sR'.inv ≫ sR'.hom) ⊗≫
          (P₁ ≫ F) ◁ π₂.hom ▷ R' ⊗≫ p.hom ▷ R' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange s.inv]
      bicategory
    _ = 𝟙 _ ⊗≫ P₁ ◁ m.inv ⊗≫ P₁ ◁ π₁.inv ▷ (F ≫ R') ⊗≫
          P₁ ◁ ((u₁ ◁ X₁ ◁ sF.inv ⊗≫ u₁ ◁ k.inv ▷ V₂ ⊗≫ s.inv ▷ (X₂ ≫ V₂) ⊗≫
            F ◁ π₂.hom) ▷ R') ⊗≫ p.hom ▷ R' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ P₁ ◁ m.inv ⊗≫ P₁ ◁ (((π₁.inv ▷ F ⊗≫ u₁ ◁ X₁ ◁ sF.inv ⊗≫
            u₁ ◁ k.inv ▷ V₂ ⊗≫ s.inv ▷ (X₂ ≫ V₂)) ⊗≫ F ◁ π₂.hom) ▷ R') ⊗≫
          p.hom ▷ R' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P₁ ◁ m.inv ⊗≫ P₁ ◁ ((𝟙 (𝟙 y₁ ≫ F) ⊗≫ (F ◁ π₂.inv ≫ F ◁ π₂.hom) ⊗≫
            𝟙 (F ≫ 𝟙 y₂)) ▷ R') ⊗≫ p.hom ▷ R' ⊗≫ 𝟙 _ := by
      rw [key]; bicategory
    _ = _ := by rw [whiskerLeft_inv_hom]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- The cancellation of two crossed pairs is natural in the exchanges behind them, whatever the
move that carries these through the crossing. -/
def CancelNatural (φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)) : Prop :=
  ∀ {K K' : List O} (v : SwapWord K K')
    (k : SwapMove (.comp (.lift a (.lift b (.lift a (.lift b v)))) (pairCross a b K'))
      (.comp (pairCross a b K) (.lift a (.lift b (.lift a (.lift b v)))))),
    BicatSquare.paste (coevHeadNat c ((SwapWord.lift a (.lift b v)).eval obj))
          (BicatSquare.paste (k.eval obj)
            (evHeadNat e ((SwapWord.lift a (.lift b v)).eval obj))) ≪≫
        whiskerRightIso (pairCancel φ (nest obj K)) _ ≪≫ λ_ _ =
      whiskerLeftIso _ (pairCancel φ (nest obj K')) ≪≫ ρ_ _

variable {L : List O} {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

/-- The move of a regauging under two crossed pairs. -/
def crossGaugeMove {P P' : List Unit} (g : SwapWord P P')
    {r : SwapWord (pairList a b (() :: P)) L} {r' : SwapWord (pairList a b (() :: P')) L}
    (m : SwapMove (.comp ((SwapWord.lift () g).double a b) r') r)
    (k : SwapMove
      (.comp (.lift a (.lift b (.lift a (.lift b (g.double a b)))))
        (pairCross a b (pairList a b P')))
      (.comp (pairCross a b (pairList a b P))
        (.lift a (.lift b (.lift a (.lift b (g.double a b))))))) :
    SwapMove
      (.comp ((SwapWord.lift () (.lift () g)).double a b)
        (.comp (pairCross a b (pairList a b P')) (.lift a (.lift b r'))))
      (.comp (pairCross a b (pairList a b P)) (.lift a (.lift b r))) :=
  .trans (.symm (.assoc _ _ _))
    (.trans (.whiskerRight k _) (.trans (.assoc _ _ _) (.whiskerLeft _ (liftGaugeMove m))))

/-- A cancellation carries a regauging to the regauging of the pair that is left. -/
theorem evalCancel_gauge (hφ : CancelNatural φ) {n : ℕ} {P P' : List Unit}
    (σ : endoPow (c ≫ e) n ≅ endoPow (c ≫ e) n) (g : SwapWord P P')
    {r : SwapWord (a :: b :: pairList a b P) L} {r' : SwapWord (a :: b :: pairList a b P') L}
    (m : SwapMove (.comp ((SwapWord.lift () g).double a b) r') r)
    (k : SwapMove
      (.comp (.lift a (.lift b (.lift a (.lift b (g.double a b)))))
        (pairCross a b (pairList a b P')))
      (.comp (pairCross a b (pairList a b P))
        (.lift a (.lift b (.lift a (.lift b (g.double a b))))))) :
    (evalCancel φ n P r).symm ≪≫
        whiskerRightIso (whiskerRightIso σ _ ≪≫
          whiskerLeftIso _ (gaugeIso obj c (.lift () (.lift () g)) (crossGaugeMove g m k))) _ ≪≫
        evalCancel φ n P' r' =
      whiskerRightIso σ _ ≪≫ whiskerLeftIso _ (gaugeIso obj c (.lift () g) m) := by
  have hn := evHeadNat_natural e (m.eval obj).hom
  rw [evHeadNat_comp e (((SwapWord.lift () g).double a b).eval obj) (r'.eval obj)] at hn
  have hμ : BicatSquare.IsNatural
      ((evHeadNat e (((SwapWord.lift () g).double a b).eval obj)).comp
        (evHeadNat e (r'.eval obj)))
      (evHeadNat e (r.eval obj)) ((liftGaugeMove m).eval obj).hom (m.eval obj).hom := by
    have h := (BicatSquare.isNatural_changeSides _ _ _).trans hn
    simp only [Iso.refl_hom, Category.id_comp] at h
    convert h using 1
    simp only [SwapMove.eval]
    rw [compTensorLeft_eq]
    rfl
  simp only [evalCancel]
  refine (prefix_trans σ _ _ _).trans ?_
  refine congrArg (fun θ => whiskerRightIso σ _ ≪≫ whiskerLeftIso _ θ) ?_
  refine (cancel_absorb _ (k.eval obj) _ _ _ _ _ (pairsGauge obj c (.lift () g))
    ((liftGaugeMove m).eval obj) (m.eval obj) hμ (hφ (g.double a b) k)).trans ?_
  simp only [gaugeIso]

/-- A removal from normal forms related by a 2-cell leaves related normal forms. -/
theorem Removes.related (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {N M : PairNormal a b (a :: b :: L)} {N' M' : PairNormal a b L}
    {θ : N.eval obj e c ≫ evHead e (nest obj L) ≅ N'.eval obj e c}
    {θ' : M.eval obj e c ≫ evHead e (nest obj L) ≅ M'.eval obj e c}
    {ρ : N.eval obj e c ≅ M.eval obj e c} (hρ : Related obj e c N M ρ)
    (hN : Removes φ N N' θ) (hM : Removes φ M M' θ') :
    Related obj e c N' M' (θ.symm ≪≫ whiskerRightIso ρ _ ≪≫ θ') := by
  have key : ∀ {A B : PairNormal a b (a :: b :: L)} {α : N.eval obj e c ≅ A.eval obj e c}
      {β : M.eval obj e c ≅ B.eval obj e c} {N₀ M₀ : unit ⟶ nest obj L}
      (x : A.eval obj e c ≫ evHead e (nest obj L) ≅ N₀)
      (y : B.eval obj e c ≫ evHead e (nest obj L) ≅ M₀),
      (whiskerRightIso α _ ≪≫ x).symm ≪≫ whiskerRightIso ρ _ ≪≫ (whiskerRightIso β _ ≪≫ y) =
        x.symm ≪≫ whiskerRightIso (α.symm ≪≫ ρ ≪≫ β) _ ≪≫ y := fun x y => by
    ext
    simp
  cases hN with
  | @close K α hα =>
    cases hM with
    | @close K' β hβ =>
      rw [key]
      obtain ⟨τ, hτ, e₀⟩ := ((hα.symm H).trans (hρ.trans hβ)).exists_of_addPair H
      rw [e₀]
      exact hτ.closePair
    | @cancel n P r β hβ =>
      obtain ⟨n', Q, u⟩ := K
      have h := (hα.symm H).trans (hρ.trans hβ)
      generalize α.symm ≪≫ ρ ≪≫ β = τ at h
      cases h with
      | @mk _ _ _ _ _ σ hσ g m =>
        have h₀ := congrFun m.position_eq 0
        have h₁ := congrFun m.position_eq 1
        have g₀ := SwapWord.position_double (a := a) (b := b) g 0
        have p₀ : (g.double a b).position 0 = 0 := by
          apply (SwapWord.comp (pairCross a b (pairList a b P))
            (.lift a (.lift b r))).position_bijective.1
          simpa [SwapWord.position, Equiv.swap_apply_def] using h₀
        have p₁ : (g.double a b).position 1 = 3 := by
          apply (SwapWord.comp (pairCross a b (pairList a b P))
            (.lift a (.lift b r))).position_bijective.1
          simpa [SwapWord.position, Equiv.swap_apply_def] using h₁
        simp only [Nat.mul_zero, Nat.zero_add] at g₀
        omega
  | @cancel n P r α hα =>
    cases hM with
    | @close K β hβ =>
      obtain ⟨n', Q, u⟩ := K
      have h := (hα.symm H).trans (hρ.trans hβ)
      generalize α.symm ≪≫ ρ ≪≫ β = τ at h
      cases h with
      | @mk _ _ _ _ _ σ hσ g m =>
        have g₀ := SwapWord.position_double (a := a) (b := b) g 0
        have g₁ := SwapWord.position_double (a := a) (b := b) g 1
        have h₀ := congrFun m.position_eq 0
        have h₁ := congrFun m.position_eq 3
        have p₀ : (g.double a b).position 0 = 0 := by
          apply (SwapWord.lift a (SwapWord.lift b u)).position_bijective.1
          simpa [SwapWord.position, Equiv.swap_apply_def] using h₀
        have p₁ : (g.double a b).position 3 = 1 := by
          apply (SwapWord.lift a (SwapWord.lift b u)).position_bijective.1
          simpa [SwapWord.position, Equiv.swap_apply_def] using h₁
        simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceAdd] at g₀ g₁
        exact absurd (g.position_bijective.1 (show g.position 1 = g.position 0 by omega))
          Nat.one_ne_zero
    | @cancel n' P' r' β hβ =>
      rw [key]
      obtain ⟨τ, hτ⟩ : ∃ τ, τ = α.symm ≪≫ ρ ≪≫ β := ⟨_, rfl⟩
      have h := (hα.symm H).trans (hρ.trans hβ)
      rw [← hτ] at h ⊢
      cases h with
      | @mk _ _ _ _ _ σ hσ g m =>
        have p₀ : (g.double a b).position 0 = 0 := by
          apply (SwapWord.comp (pairCross a b (pairList a b P'))
            (.lift a (.lift b r'))).position_bijective.1
          simpa [SwapWord.position, Equiv.swap_apply_def] using congrFun m.position_eq 0
        have p₁ : (g.double a b).position 3 = 3 := by
          apply (SwapWord.comp (pairCross a b (pairList a b P'))
            (.lift a (.lift b r'))).position_bijective.1
          simpa [SwapWord.position, Equiv.swap_apply_def] using congrFun m.position_eq 3
        have q₀ := (SwapWord.position_double (a := a) (b := b) g 0).1
        have q₁ := (SwapWord.position_double (a := a) (b := b) g 1).2
        simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceAdd] at q₀ q₁
        have e₀ : g.position 0 = 0 := by omega
        have e₁ : g.position 1 = 1 := by omega
        obtain ⟨g₁, ⟨k⟩⟩ := g.exists_move_lift_lift e₀ e₁
        obtain ⟨k', -⟩ := H.exists_respectsGauge k
        obtain ⟨k₁⟩ := SwapMove.nonempty_of_position_eq
          (p := SwapWord.comp (.lift a (.lift b (.lift a (.lift b (g₁.double a b)))))
            (pairCross a b (pairList a b P')))
          (q := SwapWord.comp (pairCross a b (pairList a b P))
            (.lift a (.lift b (.lift a (.lift b (g₁.double a b)))))) (by
            funext i
            match i with
            | 0 => simp [SwapWord.position, Equiv.swap_apply_def]
            | 1 => simp [SwapWord.position, Equiv.swap_apply_def]
            | 2 => simp [SwapWord.position, Equiv.swap_apply_def]
            | 3 => simp [SwapWord.position, Equiv.swap_apply_def]
            | i + 4 => simp [SwapWord.position, Equiv.swap_apply_def])
        obtain ⟨m₁⟩ := SwapMove.nonempty_of_position_eq
          (p := SwapWord.comp ((SwapWord.lift () g₁).double a b) r') (q := r) (by
            funext i
            have h₂ : ∀ j, (SwapWord.comp ((SwapWord.lift () (.lift () g₁)).double a b)
                (.comp (pairCross a b (pairList a b P')) (.lift a (.lift b r')))).position j =
              (SwapWord.comp (pairCross a b (pairList a b P)) (.lift a (.lift b r))).position j :=
              congrFun ((k'.symm.whiskerRight _).trans m).position_eq
            match i with
            | 0 => simpa [SwapWord.position, Equiv.swap_apply_def] using h₂ 2
            | 1 => simpa [SwapWord.position, Equiv.swap_apply_def] using h₂ 1
            | i + 2 => simpa [SwapWord.position, Equiv.swap_apply_def] using h₂ (i + 4))
        rw [gaugeIso_eq H m (crossGaugeMove g₁ m₁ k₁) k, evalCancel_gauge hφ σ g₁ m₁ k₁]
        exact .mk hσ _ _

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
