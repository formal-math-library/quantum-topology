/-
The value of a tree with the tree of another sphere grafted through a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeGraftInsert
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeMate

/-!
# A tree grafted through a tube

The vertex of a tube, merged with the vertex of the first tree and turned to the leaf of the second
tree, stands in the word of the second tree.  Followed by the value of the grafted word it is the
value of the second tree whose leaf carries the mate at the tube of the bent evaluation of the
first tree.

## Main results

* `TreeShape.value_tube`: the statement.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace TreeShape

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type t} [DecidableEq ι] {A : ι → C} {s s' : ι → ι} {a a' b b' K K' : ι}
  {TP : TreeShape} {z z' : ι → Center C} (v : ∀ y, A y ⟶ (z y).1) (v' : ∀ y, A y ⟶ (z' y).1)
  (e : ∀ y l, A y ⊗ A l ⟶ 𝟙_ C) (fl : ι → ι) {z₂ : Center C} {z₁ X : C}
  (hlast : TP.last s (s K') = K)
  (h₀ : ∀ y, y ≠ a → s y = if s' y = a then K' else s' y)
  (h₁ : s K = if s' a = a then K' else s' a)
  (hz₀ : z' a = TP.block s z (s K')) (hz : ∀ y, y ≠ a → z' y = z y)

include hlast h₀ h₁ hz₀ hz in
/-- **A tree grafted through a tube.** -/
theorem value_tube (T : TreeShape) {i i' : ι} (hi : i' = if i = a then K' else i)
    (hm : T.OffEdges s' a i) (hp : T.Paired s' fl i)
    (hv : ∀ y ∈ T.leaves s' i, ∀ hy : y ≠ a,
      v' y = v y ≫ eqToHom (congrArg (·.1) (hz y hy).symm))
    (π : z₂.1 ⊗ z₁ ⟶ 𝟙_ C) (eb : A b ⊗ A b' ⟶ 𝟙_ C) (e₂ : A a ⊗ A a' ⟶ 𝟙_ C)
    (u : 𝟙_ C ⟶ z₁ ⊗ A b') (w : 𝟙_ C ⟶ z₂.1 ⊗ A a') (hK : A K = X) (hK' : A K' = (Xᘁ : C))
    (heK : e K' K = eqToHom (by rw [hK, hK']) ≫ ε_ X (Xᘁ : C))
    {WP : List ι} (hWP : WP = List.iterate s (s K') (TP.len 0))
    (φ₁ : 𝟙_ C ⟶ A b ⊗ listObj A WP)
    (hva : v' a = tubeMate X e₂ w (contractLeg π (φ₁ ≫ (contractLeg eb (turnEquiv z₁ (A b') u) ⊗ₘ
        ((castIso A hWP).hom ≫ TP.value s z v e 0 (s K') (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom)))) ≫
      eqToHom (congrArg (·.1) hz₀.symm))
    {P₁ P₂ : List ι} (hw : List.iterate s' i (T.len 0) = P₁ ++ a :: P₂)
    (ha₁ : a ∉ P₁) (ha₂ : a ∉ P₂)
    (hl : P₁ ++ (([K'] ++ (WP ++ [K])) ++ P₂) =
      List.iterate s i' ((T.graft s' a TP i).len 0)) :
    ∃ hB : (T.graft s' a TP i).block s z i' = T.block s' z' i,
      ((appIso A P₁ (a :: P₂)).hom ≫ listObj A P₁ ◁
          (contractLeg e₂ (turnList A (WP ++ [K]) (a' :: [K'])
              (List.append_assoc WP [K] [a', K']).symm rfl
              ((crossCup (z₂.2.β X).inv (contractLeg π u) (η_ X (Xᘁ : C)) w ≫
                  A b' ◁ (eqToHom hK.symm ⊗ₘ A a' ◁ (eqToHom hK'.symm ≫ (ρ_ (A K')).inv))) ≫
                contractLeg (bentPairing eb) φ₁ ▷ listObj A [K, a', K'] ≫
                  (appIso A WP [K, a', K']).inv)) ▷ listObj A P₂ ≫
            (appIso A ([K'] ++ (WP ++ [K])) P₂).inv) ≫
          (appIso A P₁ (([K'] ++ (WP ++ [K])) ++ P₂)).inv ≫ (castIso A hl).hom) ≫
        (T.graft s' a TP i).value s z v e 0 i' (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom ≫
          eqToHom (congrArg (·.1) hB) =
        (castIso A hw.symm).hom ≫ T.value s' z' v' e 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom := by
  have h1 : List.iterate s (s K') (TP.len 1) = WP ++ [K] := by
    rw [TP.len_eq_add 1, List.iterate_add, TP.iterate_len s 0, hWP, ← hlast]
    rfl
  have hW : [K'] ++ (WP ++ [K]) = List.iterate s K' ((spike TP nil).len 0) :=
    congrArg (K' :: ·) h1.symm
  have hbv : ∀ (q : [K'] ++ (WP ++ [K]) = List.iterate s K' ((spike TP nil).len 0)),
      (castIso A q).hom ≫ branchValue s z v e TP K' =
        A K' ◁ ((appIso A WP [K]).hom ≫ (((castIso A hWP).hom ≫
            TP.value s z v e 0 (s K') (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ 𝟙 (listObj A [K]))) ≫
          crossPair (TP.block s z (s K')) (e K' K) (𝟙_ C) ≫ (ρ_ _).hom := by
    intro q
    subst hlast hWP
    rw [branchValue, value_append s z v e TP 1 (s K') (G := A _ ⊗ 𝟙_ C) (𝟙 _) h1,
      show (castIso A q).hom = A K' ◁ (castIso A h1.symm).hom from castIso_cons A K' h1.symm]
    refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans
      (congrArg (A K' ◁ · ≫ _) ?_)
    erw [castIso_hom_trans_assoc, castIso_refl, Category.id_comp, Category.id_comp]
    rfl
  have key : ∀ (W : List ι) (hW : [K'] ++ (WP ++ [K]) = W) (θ : A a ⟶ listObj A ([K'] ++ (WP ++ [K])))
      (hl' : P₁ ++ (W ++ P₂) = List.iterate s i' ((T.graft s' a TP i).len 0)),
      (appIso A P₁ (a :: P₂)).hom ≫ listObj A P₁ ◁ (θ ▷ listObj A P₂ ≫
            (appIso A ([K'] ++ (WP ++ [K])) P₂).inv) ≫
          (appIso A P₁ (([K'] ++ (WP ++ [K])) ++ P₂)).inv ≫ (castIso A hl).hom =
        (appIso A P₁ (a :: P₂)).hom ≫ listObj A P₁ ◁ ((θ ≫ (castIso A hW).hom) ▷ listObj A P₂ ≫
            (appIso A W P₂).inv) ≫
          (appIso A P₁ (W ++ P₂)).inv ≫ (castIso A hl').hom := by
    intro W hW θ hl'
    subst hW
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
  rw [key _ hW _ (by rw [← hW]; exact hl)]
  refine value_graft_insert v v' e fl h₀ (by rw [hlast]; exact h₁) hz₀ hz T hi hm hp hv _ ?_ hw
    ha₁ ha₂ _
  rw [hva, Category.assoc, ← Category.assoc (castIso A hW).hom, hbv hW, ← Category.assoc]
  refine congrArg (· ≫ _) (Eq.trans ?_ (contractLeg_turnList_tube π eb e₂ u w hK hK' φ₁
    ((castIso A hWP).hom ≫ TP.value s z v e 0 (s K') (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) (e K' K) heK))
  have hturn : ∀ (L : List ι) (q : L = WP ++ [K] ++ (a' :: [K'])) (f : 𝟙_ C ⟶ listObj A L),
      turnList A (WP ++ [K]) (a' :: [K']) q rfl f =
        turnList A (WP ++ [K]) (a' :: [K']) rfl rfl (f ≫ (castIso A q).hom) := by
    rintro _ rfl f
    simp
  rw [hturn _ (List.append_assoc WP [K] [a', K']).symm]

end TreeShape

end ShortProofs.TuraevViroExtended
