/-
The mate of the leaf at a tube on the words of the two trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeAlgebra

/-!
# The mate at the leaf on words

The vertex of a tube with the word `b'`, `K`, `a'`, `K'`, merged along `b'` with a vertex on `b`
and the word `WP`, is mated along `a'` and carried across the edge of `K` and `K'`: it is the
mate at the tube of the bent evaluation of the first tree.

## Main results

* `contractLeg_turnList_tube`: the statement.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type t}

/-- **The mate of the leaf at a tube, on words.** -/
theorem contractLeg_turnList_tube {A : ι → C} {WP : List ι} {b b' a a' K K' : ι} {z₂ B : Center C}
    {z₁ X : C} (π : z₂.1 ⊗ z₁ ⟶ 𝟙_ C) (e : A b ⊗ A b' ⟶ 𝟙_ C) (e₂ : A a ⊗ A a' ⟶ 𝟙_ C)
    (u : 𝟙_ C ⟶ z₁ ⊗ A b') (v : 𝟙_ C ⟶ z₂.1 ⊗ A a') (hK : A K = X) (hK' : A K' = (Xᘁ : C))
    (φ : 𝟙_ C ⟶ A b ⊗ listObj A WP) (val : listObj A WP ⟶ B.1)
    (eK : A K' ⊗ A K ⟶ 𝟙_ C) (heK : eK = eqToHom (by rw [hK, hK']) ≫ ε_ X (Xᘁ : C)) :
    contractLeg e₂ (turnList A (WP ++ [K]) (a' :: [K']) rfl rfl
          (((crossCup (z₂.2.β X).inv (contractLeg π u) (η_ X (Xᘁ : C)) v ≫
              A b' ◁ (eqToHom hK.symm ⊗ₘ A a' ◁ (eqToHom hK'.symm ≫ (ρ_ (A K')).inv))) ≫
              contractLeg (bentPairing e) φ ▷ listObj A [K, a', K'] ≫
                (appIso A WP [K, a', K']).inv) ≫
            (castIso A (List.append_assoc WP [K] [a', K']).symm).hom)) ≫
        A K' ◁ ((appIso A WP [K]).hom ≫ (val ⊗ₘ 𝟙 (listObj A [K]))) ≫ crossPair B eK (𝟙_ C) ≫
          (ρ_ B.1).hom =
      tubeMate X e₂ v (contractLeg π (φ ≫ (contractLeg e (turnEquiv z₁ (A b') u) ⊗ₘ val))) := by
  subst hK
  have hco : (appIso A WP [K, a', K']).inv ≫
      (castIso A (List.append_assoc WP [K] [a', K']).symm).hom ≫
        (appIso A (WP ++ [K]) [a', K']).hom =
      (listObj A WP ◁ (appIso A [K] [a', K']).hom ≫ (α_ _ _ _).inv) ≫
        (appIso A WP [K]).inv ▷ listObj A [a', K'] := by
    have h := appIso_assoc A WP [K] [a', K']
    rw [← cancel_mono ((appIso A WP [K]).hom ▷ listObj A [a', K'])]
    simp only [Category.assoc]
    rw [inv_hom_whiskerRight, Category.comp_id,
      ← cancel_mono (α_ (listObj A WP) (listObj A [K]) (listObj A [a', K'])).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h]
    simp only [castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp]
    exact Iso.inv_hom_id_assoc (appIso A WP ([K] ++ [a', K'])) _
  rw [← contractLeg_tube π e e₂ u v φ val, ← contractLeg_comp_whiskerLeft,
    ← contractLeg_comp_whiskerLeft]
  refine congrArg (contractLeg e₂) ?_
  rw [turnList_apply]
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp,
    Category.assoc]
  rw [hco]
  set γ := (appIso A WP [K]).inv with hγ
  set θ := contractLeg (bentPairing e) φ
  set χ := crossCup (z₂.2.β (A K)).inv (contractLeg π u) (η_ (A K) ((A K)ᘁ : C)) v
  have key : ∀ (Q : C) (hQ : Q = ((A K)ᘁ : C)) (eK : Q ⊗ A K ⟶ 𝟙_ C)
      (_ : eK = eqToHom (by rw [hQ]) ≫ ε_ (A K) ((A K)ᘁ : C))
      (g : A a' ⊗ (Q ⊗ (listObj A WP ⊗ (A K ⊗ 𝟙_ C))) ⟶ A a' ⊗ B.1)
      (_ : g = A a' ◁ (Q ◁ (val ⊗ₘ 𝟙 (A K ⊗ 𝟙_ C)) ≫ crossPair B eK (𝟙_ C) ≫ (ρ_ B.1).hom)),
      turnEquiv (listObj A WP ⊗ (A K ⊗ 𝟙_ C)) (A a' ⊗ (Q ⊗ 𝟙_ C))
          ((χ ≫ A b' ◁ (𝟙 (A K) ⊗ₘ A a' ◁ (eqToHom hQ.symm ≫ (ρ_ Q).inv))) ≫
            θ ▷ (A K ⊗ (A a' ⊗ (Q ⊗ 𝟙_ C))) ≫
              listObj A WP ◁ (A K ◁ (λ_ (A a' ⊗ (Q ⊗ 𝟙_ C))).inv ≫ (α_ _ _ _).inv) ≫
                (α_ _ _ _).inv) ≫
        (α_ (A a') (Q ⊗ 𝟙_ C) _).hom ≫ A a' ◁ ((α_ Q (𝟙_ C) _).hom ≫ Q ◁ (λ_ _).hom) ≫ g =
      (turnEquiv (listObj A WP ⊗ A K) (A a' ⊗ ((A K)ᘁ : C))
            ((χ ≫ θ ▷ (A K ⊗ (A a' ⊗ ((A K)ᘁ : C)))) ≫ (α_ _ (A K) _).inv) ≫
          (α_ (A a') ((A K)ᘁ : C) _).hom) ≫
        A a' ◁ (((A K)ᘁ : C) ◁ (val ⊗ₘ (ρ_ (A K)).inv) ≫
          crossPair B (ε_ (A K) ((A K)ᘁ : C)) (𝟙_ C) ≫ (ρ_ B.1).hom) := by
    intro Q hQ eK heK g hg
    subst hQ hg
    rw [eqToHom_refl, Category.id_comp] at heK
    subst heK
    have h₁ : (χ ≫ A b' ◁ (𝟙 (A K) ⊗ₘ A a' ◁ (eqToHom rfl ≫ (ρ_ ((A K)ᘁ : C)).inv))) ≫
          θ ▷ (A K ⊗ (A a' ⊗ (((A K)ᘁ : C) ⊗ 𝟙_ C))) ≫
            listObj A WP ◁ (A K ◁ (λ_ (A a' ⊗ (((A K)ᘁ : C) ⊗ 𝟙_ C))).inv ≫ (α_ _ _ _).inv) ≫
              (α_ _ _ _).inv =
        ((χ ≫ θ ▷ (A K ⊗ (A a' ⊗ ((A K)ᘁ : C)))) ≫ (α_ _ (A K) _).inv) ≫
          (listObj A WP ◁ (ρ_ (A K)).inv ⊗ₘ A a' ◁ (ρ_ ((A K)ᘁ : C)).inv) := by
      rw [eqToHom_refl, Category.id_comp]
      simp only [Category.assoc]
      rw [whisker_exchange_assoc]
      simp only [tensorHom_def]
      monoidal
    rw [h₁, turnEquiv_comp_tensorHom]
    simp only [tensorHom_def, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    monoidal
  have hturn : ∀ (ψ : 𝟙_ C ⟶ (listObj A WP ⊗ listObj A [K]) ⊗ listObj A [a', K']),
      turnEquiv (listObj A (WP ++ [K])) (listObj A [a', K']) (ψ ≫ γ ▷ listObj A [a', K']) =
        turnEquiv (listObj A WP ⊗ listObj A [K]) (listObj A [a', K']) ψ ≫
          listObj A [a', K'] ◁ γ := fun ψ => by
    rw [← tensorHom_id, turnEquiv_comp_tensorHom, id_tensorHom]
  have h₂ := hturn ((χ ≫ A b' ◁ (eqToHom rfl ⊗ₘ A a' ◁ (eqToHom hK'.symm ≫ (ρ_ (A K')).inv))) ≫
    θ ▷ listObj A [K, a', K'] ≫ listObj A WP ◁ (appIso A [K] [a', K']).hom ≫ (α_ _ _ _).inv)
  simp only [Category.assoc] at h₂ ⊢
  rw [h₂]
  have hγ' : (appIso A [a', K'] (WP ++ [K])).inv =
      (α_ (A a') (A K' ⊗ 𝟙_ C) _).hom ≫ A a' ◁ ((α_ (A K') (𝟙_ C) _).hom ≫
        A K' ◁ (λ_ (listObj A (WP ++ [K]))).hom) := by
    rw [appIso_cons_inv, appIso_cons_inv, appIso_nil_inv]
  rw [hγ', Category.assoc]
  have k := key (A K') hK' eK heK _ rfl
  simp only [Category.assoc] at k
  refine Eq.trans ?_ k
  simp only [Category.assoc, eqToHom_refl, appIso_cons_hom, appIso_nil_hom]
  refine congrArg (_ ≫ ·) ?_
  show (A a' ⊗ (A K' ⊗ 𝟙_ C)) ◁ γ ≫ _ = _
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine congrArg (_ ≫ A a' ◁ ·) ?_
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    leftUnitor_naturality, hγ]
  simp

end ShortProofs.TuraevViroExtended
