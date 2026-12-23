/-
The merged vertices of two edges around the same branch, as words.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorBranches
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistCross
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeOperator

/-!
# The merged vertices of a twist

The vertex of a 2-cell `L La q` and the vertex of a 2-cell `l Lr Q` merge along the edge of `Q`
in the word `L La l Lr` and along the edge of `L` in the word `Q La q Lr`, the words of two plane
trees with one edge around the branch `La`.

## Main results

* `TreeShape.value_spike_branches`: the value of such a word from those of its branches.
* `merged_wound`: the values of the two merged vertices.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} (A : ι → C)

namespace TreeShape

variable (σ s : ι → ι) (z : ι → Center C) (v : ∀ i, A i ⟶ (z i).1)
  (e : ∀ i j, A i ⊗ A j ⟶ 𝟙_ C)

/-- **The word of one edge around a branch**, in the values of the branches along another
successor. -/
theorem value_spike_branches (a r : TreeShape) {L x l y : ι} (hl : a.last σ (σ L) = l)
    (ha : ∀ m < a.len 0, σ^[m] (σ L) = s^[m] x) (hr : ∀ m < r.len 0, σ^[m] (σ l) = s^[m] y) :
    ∃ (hw : List.iterate σ L ((spike a r).len 0) =
        L :: (List.iterate s x (a.len 0) ++ l :: List.iterate s y (r.len 0)))
      (hb : a.block s z x ⊗ r.block s z y = (spike a r).block σ z L),
      (spike a r).value σ z v e 0 L (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom =
        (castIso A hw).hom ≫ A L ◁ ((appIso A _ _).hom ≫
            ((a.value s z v e 0 x (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ
              A l ◁ (r.value s z v e 0 y (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom))) ≫
          crossPair (a.block s z x) (e L l) (r.block s z y).1 ≫
            eqToHom (congrArg (·.1) hb) := by
  subst hl
  obtain ⟨la, ba, va⟩ := value_eq_of_iterate_eq A σ s z v e a ha
  obtain ⟨lr, br, vr⟩ := value_eq_of_iterate_eq A σ s z v e r hr
  set l := a.last σ (σ L)
  have key : ∀ (La La' Lr Lr' : List ι) (Ab Ab' Rb Rb' : Center C)
      (fa : listObj A La ⟶ Ab.1 ⊗ 𝟙_ C) (fa' : listObj A La' ⟶ Ab'.1 ⊗ 𝟙_ C)
      (fr : listObj A Lr ⟶ Rb.1 ⊗ 𝟙_ C) (fr' : listObj A Lr' ⟶ Rb'.1 ⊗ 𝟙_ C)
      (_ : La = La') (_ : Ab = Ab') (_ : HEq fa fa') (_ : Lr = Lr') (_ : Rb = Rb')
      (_ : HEq fr fr') (Wa : List ι) (hWa : Wa = La ++ l :: Lr),
      ∃ (hw : L :: Wa = L :: (La' ++ l :: Lr')) (hb : Ab' ⊗ Rb' = Ab ⊗ Rb),
        (A L ◁ ((castIso A hWa).hom ≫ (appIso A La (l :: Lr)).hom ≫
              ((fa ≫ (ρ_ _).hom) ⊗ₘ A l ◁ fr)) ≫
            crossPair Ab (e L l) (Rb.1 ⊗ 𝟙_ C) ≫ (α_ Ab.1 Rb.1 (𝟙_ C)).inv) ≫
              (ρ_ (Ab.1 ⊗ Rb.1)).hom =
          (castIso A hw).hom ≫ A L ◁ ((appIso A La' (l :: Lr')).hom ≫
              ((fa' ≫ (ρ_ _).hom) ⊗ₘ A l ◁ (fr' ≫ (ρ_ _).hom))) ≫
            crossPair Ab' (e L l) Rb'.1 ≫ eqToHom (congrArg (·.1) hb) := by
    intro La La' Lr Lr' Ab Ab' Rb Rb' fa fa' fr fr' h1 h2 h3 h4 h5 h6 Wa hWa
    subst h1 h2 h4 h5 hWa
    cases h3
    cases h6
    refine ⟨rfl, rfl, ?_⟩
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm))
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.assoc]
    rw [show (α_ Ab.1 Rb.1 (𝟙_ C)).inv ≫ (ρ_ (Ab.1 ⊗ Rb.1)).hom = Ab.1 ◁ (ρ_ Rb.1).hom by simp,
      ← crossPair_naturality]
    simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  obtain ⟨hw, hb, h⟩ := key _ _ _ _ _ _ _ _ _ _ _ _ la ba va lr br vr _
    (show List.iterate σ (σ L) (a.len (r.len 0 + 1)) =
      List.iterate σ (σ L) (a.len 0) ++ List.iterate σ l (r.len 0 + 1) by
      rw [a.len_eq_add (r.len 0 + 1), List.iterate_add, a.iterate_len σ 0]
      rfl)
  refine ⟨hw, hb, Eq.trans ?_ h⟩
  exact congrArg (fun m => (A L ◁ m ≫ _) ≫ _) (a.value_append σ z v e _ (σ L) _ _)

end TreeShape

variable [RigidCategory C] [PivotalCategoryB C]

/-- The word with its last letter turned to the front, followed by a morphism behind it. -/
theorem turnList_last_comp {K K₀ : List ι} (Q : ι) (e₁ : K₀ = K ++ [Q]) {Y : C}
    (g : listObj A K ⟶ Y) (X : 𝟙_ C ⟶ listObj A K₀) :
    turnList A K [Q] e₁ rfl X ≫ A Q ◁ g = turnEquiv Y (A Q)
      (X ≫ (castIso A e₁).hom ≫ (appIso A K [Q]).hom ≫ (g ⊗ₘ (ρ_ (A Q)).hom)) := by
  rw [turnList_apply, Category.assoc]
  have h : ((appIso A [Q] K).inv ≫ (castIso A (rfl : Q :: K = [Q] ++ K)).inv) ≫ A Q ◁ g =
      (ρ_ (A Q)).hom ⊗ₘ g := by
    simp only [castIso_refl, Iso.refl_inv, appIso_cons_inv, appIso_nil_inv, tensorHom_def]
    monoidal
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [← turnEquiv_comp_tensorHom]
  simp only [Category.assoc]

/-- **The values of the two merged vertices.** -/
theorem merged_wound (b : Center C) {R : C} {L l Q q : ι} (La Lr : List ι)
    (fa : listObj A La ⟶ b.1) (fr : listObj A Lr ⟶ R) (eL : A L ⊗ A l ⟶ 𝟙_ C)
    (eQ : A Q ⊗ A q ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ listObj A ((L :: La) ++ [q]))
    (χ : 𝟙_ C ⟶ listObj A ((l :: Lr) ++ [Q]))
    (e₁ : (La ++ [q]) ++ (Lr ++ [Q]) = ((La ++ [q]) ++ Lr) ++ [Q])
    (e₂ : (La ++ [q]) ++ Lr = La ++ q :: Lr) :
    turnList A ((La ++ [q]) ++ Lr) [Q] e₁ rfl
          (χ ≫ contractLeg (bentPairing eL) ψ ▷ _ ≫ (appIso A (La ++ [q]) (Lr ++ [Q])).inv) ≫
        A Q ◁ ((castIso A e₂).hom ≫ (appIso A La (q :: Lr)).hom ≫ (fa ⊗ₘ A q ◁ fr)) ≫
          crossPair b eQ R =
      turnEquiv R b.1
        (((turnList A (K' := Q :: l :: Lr) (l :: Lr) [Q] rfl rfl χ ≫
            contractLeg eQ (turnList A (K' := q :: L :: La) (L :: La) [q] rfl rfl ψ) ▷ _ ≫
            (appIso A (L :: La) (l :: Lr)).inv) ≫
          A L ◁ ((appIso A La (l :: Lr)).hom ≫ (fa ⊗ₘ A l ◁ fr)) ≫ crossPair b eL R) ≫
        (b.2.β R).hom) := by
  set φ := ψ ≫ A L ◁ ((appIso A La [q]).hom ≫ (fa ⊗ₘ (ρ_ (A q)).hom)) with hφ
  set δ := χ ≫ A l ◁ ((appIso A Lr [Q]).hom ≫ (fr ⊗ₘ (ρ_ (A Q)).hom)) with hδ
  have hcons : ∀ {p q' : ι} {M : List ι} {Y : C} (g : listObj A M ⟶ Y),
      (appIso A (p :: M) [q']).hom ≫ (A p ◁ g ⊗ₘ (ρ_ (A q')).hom) =
        A p ◁ ((appIso A M [q']).hom ≫ (g ⊗ₘ (ρ_ (A q')).hom)) ≫ (α_ _ _ _).inv := by
    intro p q' M Y g
    simp only [appIso_cons_hom, tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  have h₁ : (turnList A (K' := Q :: l :: Lr) (l :: Lr) [Q] rfl rfl χ ≫
      contractLeg eQ (turnList A (K' := q :: L :: La) (L :: La) [q] rfl rfl ψ) ▷ _ ≫
        (appIso A (L :: La) (l :: Lr)).inv) ≫
      A L ◁ ((appIso A La (l :: Lr)).hom ≫ (fa ⊗ₘ A l ◁ fr)) =
      turnEquiv (A l ⊗ R) (A Q) (δ ≫ (α_ (A l) R (A Q)).inv) ≫
        contractLeg eQ (turnEquiv (A L ⊗ b.1) (A q) (φ ≫ (α_ (A L) b.1 (A q)).inv)) ▷
          (A l ⊗ R) ≫ (α_ (A L) b.1 (A l ⊗ R)).hom := by
    have hT := turnList_last_comp A (K := l :: Lr) Q rfl (A l ◁ fr) χ
    have hS := turnList_last_comp A (K := L :: La) q rfl (A L ◁ fa) ψ
    rw [castIso_refl, Iso.refl_hom, Category.id_comp, hcons, ← Category.assoc χ, ← hδ] at hT
    rw [castIso_refl, Iso.refl_hom, Category.id_comp, hcons, ← Category.assoc ψ, ← hφ] at hS
    rw [← hT, ← hS, contractLeg_comp]
    set T := turnList A (K' := Q :: l :: Lr) (l :: Lr) [Q] rfl rfl χ
    set θ := contractLeg eQ (turnList A (K' := q :: L :: La) (L :: La) [q] rfl rfl ψ)
    simp only [Category.assoc]
    refine congrArg (T ≫ ·) ?_
    calc
      _ = θ ▷ listObj A (l :: Lr) ⊗≫ A L ◁ fa ▷ (A l ⊗ listObj A Lr) ⊗≫
            A L ◁ b.1 ◁ A l ◁ fr := by
        simp only [appIso_cons_inv, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, whiskerLeft_inv_hom_assoc]
        monoidal
      _ = 𝟙 _ ⊗≫ ((θ ≫ A L ◁ fa) ▷ (A l ⊗ listObj A Lr) ≫ (A L ⊗ b.1) ◁ (A l ◁ fr)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [← whisker_exchange]
        monoidal
  have h₂ : turnList A ((La ++ [q]) ++ Lr) [Q] e₁ rfl
        (χ ≫ contractLeg (bentPairing eL) ψ ▷ _ ≫ (appIso A (La ++ [q]) (Lr ++ [Q])).inv) ≫
      A Q ◁ ((castIso A e₂).hom ≫ (appIso A La (q :: Lr)).hom ≫ (fa ⊗ₘ A q ◁ fr)) =
      turnEquiv ((b.1 ⊗ A q) ⊗ R) (A Q)
          (δ ≫ contractLeg (bentPairing eL) φ ▷ (R ⊗ A Q) ≫ (α_ _ R (A Q)).inv) ≫
        A Q ◁ (α_ b.1 (A q) R).hom := by
    set g := (appIso A (La ++ [q]) Lr).hom ≫
      ((appIso A La [q]).hom ≫ (fa ⊗ₘ (ρ_ (A q)).hom) ⊗ₘ fr) with hg
    have hα : (castIso A e₂).hom ≫ (appIso A La (q :: Lr)).hom ≫ (fa ⊗ₘ A q ◁ fr) =
        g ≫ (α_ b.1 (A q) R).hom := by
      have h := appIso_assoc A La [q] Lr
      calc
        _ = (castIso A (List.append_assoc La [q] Lr)).hom ≫ (appIso A La ([q] ++ Lr)).hom ≫
              listObj A La ◁ (appIso A [q] Lr).hom ≫
              (fa ⊗ₘ ((ρ_ (A q)).hom ⊗ₘ fr)) := by
          refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
          simp only [appIso_cons_hom, appIso_nil_hom, tensorHom_def]
          rw [whisker_exchange_assoc]
          monoidal
        _ = _ := by
          rw [← reassoc_of% h, hg]
          simp only [Category.assoc, tensorHom_def]
          monoidal
    rw [hα, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, turnList_last_comp]
    refine congrArg (turnEquiv _ (A Q) · ≫ _) ?_
    have h := appIso_assoc A (La ++ [q]) Lr [Q]
    have hd : contractLeg (bentPairing eL) φ =
        contractLeg (bentPairing eL) ψ ≫ (appIso A La [q]).hom ≫ (fa ⊗ₘ (ρ_ (A q)).hom) := by
      rw [hφ, contractLeg_comp]
    rw [hd, hδ, hg]
    set κ := contractLeg (bentPairing eL) ψ
    set pa := (appIso A La [q]).hom ≫ (fa ⊗ₘ (ρ_ (A q)).hom)
    simp only [Category.assoc]
    refine congrArg (χ ≫ ·) ?_
    calc
      _ = κ ▷ listObj A (Lr ++ [Q]) ≫ ((appIso A (La ++ [q]) (Lr ++ [Q])).inv ≫
            (castIso A e₁).hom ≫ (appIso A ((La ++ [q]) ++ Lr) [Q]).hom ≫
              (appIso A (La ++ [q]) Lr).hom ▷ listObj A [Q] ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv ≫ ((pa ⊗ₘ fr) ⊗ₘ (ρ_ (A Q)).hom) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
          Category.id_comp]
        rfl
      _ = κ ▷ listObj A (Lr ++ [Q]) ≫ listObj A (La ++ [q]) ◁ (appIso A Lr [Q]).hom ≫
            (α_ _ _ _).inv ≫ ((pa ⊗ₘ fr) ⊗ₘ (ρ_ (A Q)).hom) := by
        rw [h, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp,
          Iso.inv_hom_id_assoc]
      _ = _ := by
        rw [← associator_inv_naturality, comp_whiskerRight, Category.assoc,
          whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          tensorHom_def' pa]
        simp only [Category.assoc]
        rfl
  have key := crossPair_wound b eL eQ φ δ
  rw [reassoc_of% h₂]
  refine key.trans (congrArg (fun m => turnEquiv R b.1 (m ≫ _)) ?_)
  have h := congrArg (· ≫ crossPair b eL R) h₁
  simp only [Category.assoc] at h ⊢
  exact h.symm

end ShortProofs.TuraevViroExtended
