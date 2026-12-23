import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Universal

/-!
# The outer actions on balanced pairs

For an `A`-`C`-bimodule category `M` and a `C`-`E`-bimodule category `N`, balanced pairs carry a
left action of `A` through the first half and a right action of `E` through the second, and the
two commute strictly.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {k : Type w} [CommRing k]
  {A : Type u₄} [Category.{v₄} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {E : Type u₅} [Category.{v₅} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction C M] [BimoduleCategory k A C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [BimoduleCategory k C E N]

namespace BalancedPair

variable {x y z : BalancedPair k C M N}

/-- Acting on the first half of a pair. -/
abbrev actFst (a : A) (x : BalancedPair k C M N) : BalancedPair k C M N := ⟨a ⊙ₗ x.fst, x.snd⟩

/-- Acting on the second half of a pair. -/
abbrev actSnd (x : BalancedPair k C M N) (e : E) : BalancedPair k C M N := ⟨x.fst, x.snd ⊙ᵣ e⟩

variable [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

/-- An isomorphism of first halves as an isomorphism of pairs. -/
@[simps]
noncomputable def fstIso {m m' : M} (e : m ≅ m') (n : N) :
    (⟨m, n⟩ : BalancedPair k C M N) ≅ ⟨m', n⟩ where
  hom := pair e.hom (𝟙 n)
  inv := pair e.inv (𝟙 n)
  hom_inv_id := by
    rw [pair_comp_pair, Iso.hom_inv_id, Category.comp_id]
    rfl
  inv_hom_id := by
    rw [pair_comp_pair, Iso.inv_hom_id, Category.comp_id]
    rfl

/-- Acting on the first halves of a morphism of pairs. -/
noncomputable def actFstMap (a : A) : (x ⟶ y) →ₗ[k] (actFst a x ⟶ actFst a y) :=
  lift (fun c ↦ LinearMap.mk₂ k
      (fun f g ↦ homMk (x := actFst a x) (y := actFst a y) c
        (a ⊴ₗ f ≫ (BimoduleCategory.middle k a y.fst c).inv) g)
      (fun f f' g ↦ by
        obtain ⟨_, _, _⟩ := BimoduleCategory.left_actionLeft (k := k) (D := C) (M := M) a
        rw [← homMk_add_left, ← Preadditive.add_comp]
        congr
        exact (MonoidalLeftAction.actionLeft M a).map_add)
      (fun r f g ↦ by
        obtain ⟨_, _, _⟩ := BimoduleCategory.left_actionLeft (k := k) (D := C) (M := M) a
        rw [← homMk_smul_left, ← Linear.smul_comp]
        congr
        exact Functor.map_smul (MonoidalLeftAction.actionLeft M a) r f)
      (fun f g g' ↦ homMk_add_right _ _ _ _)
      (fun r f g ↦ homMk_smul_right _ _ _ _))
    (fun c c' φ f g ↦ by
      simp only [LinearMap.mk₂_apply]
      have h : a ⊴ₗ (f ≫ y.fst ⊴ᵣ φ) ≫ (BimoduleCategory.middle k a y.fst c').inv =
          (a ⊴ₗ f ≫ (BimoduleCategory.middle k a y.fst c).inv) ≫ (a ⊙ₗ y.fst) ⊴ᵣ φ := by
        rw [← cancel_mono (BimoduleCategory.middle k a y.fst c').hom, Category.assoc,
          Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          BimoduleCategory.middle_naturality_right, Iso.inv_hom_id_assoc,
          MonoidalLeftAction.actionHomRight_comp]
      rw [h, homMk_natural])

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem actFstMap_homMk (a : A) (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    actFstMap a (homMk c f g : x ⟶ y) =
      homMk (x := actFst a x) (y := actFst a y) c
        (a ⊴ₗ f ≫ (BimoduleCategory.middle k a y.fst c).inv) g := by
  simp [actFstMap]

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem actFstMap_pair (a : A) (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) :
    actFstMap a (pair f g : x ⟶ y) = pair (x := actFst a x) (y := actFst a y) (a ⊴ₗ f) g := by
  rw [pair, actFstMap_homMk, pair]
  congr 1
  have h : a ⊴ₗ (ρᵣ y.fst).inv ≫ (BimoduleCategory.middle k a y.fst (𝟙_ C)).inv =
      (ρᵣ (a ⊙ₗ y.fst : M)).inv := by
    rw [← cancel_mono (ρᵣ (a ⊙ₗ y.fst : M)).hom, Iso.inv_hom_id,
      ← BimoduleCategory.triangle_right (k := k), Category.assoc, Iso.inv_hom_id_assoc,
      MonoidalLeftAction.actionHomRight_inv_hom]
  rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, h]

theorem actFstMap_comp (a : A) (p : x ⟶ y) (q : y ⟶ z) :
    actFstMap a (p ≫ q) = actFstMap a p ≫ actFstMap a q := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.add_comp, h, h']
  | mk c f g r =>
    induction q using induction with
    | zero => simp
    | add p p' h h' => simp only [Preadditive.comp_add, map_add, h, h']
    | mk c' f' g' r' =>
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul]
      congr 2
      rw [homMk_comp_homMk, actFstMap_homMk, actFstMap_homMk, actFstMap_homMk,
        homMk_comp_homMk (x := actFst a x) (y := actFst a y) (z := actFst a z)]
      congr 1
      have hp : a ⊴ₗ (αᵣ z.fst c' c).inv ≫ (BimoduleCategory.middle k a z.fst (c' ⊗ c)).inv =
          (BimoduleCategory.middle k a (z.fst ⊙ᵣ c' : M) c).inv ≫
            (BimoduleCategory.middle k a z.fst c').inv ⊵ᵣ c ≫
              (αᵣ (a ⊙ₗ z.fst : M) c' c).inv := by
        rw [← cancel_mono ((BimoduleCategory.middle k a z.fst (c' ⊗ c)).hom ≫
            a ⊴ₗ (αᵣ z.fst c' c).hom)]
        simp only [Category.assoc]
        rw [Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom,
          BimoduleCategory.pentagon_right, Iso.inv_hom_id_assoc,
          MonoidalRightAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id]
      have hn : a ⊴ₗ (f' ⊵ᵣ c) ≫ (BimoduleCategory.middle k a (z.fst ⊙ᵣ c' : M) c).inv =
          (BimoduleCategory.middle k a y.fst c).inv ≫ (a ⊴ₗ f') ⊵ᵣ c := by
        rw [← cancel_mono (BimoduleCategory.middle k a (z.fst ⊙ᵣ c' : M) c).hom, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id,
          BimoduleCategory.middle_naturality, Iso.inv_hom_id_assoc]
      simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
        Category.assoc, hp]
      rw [reassoc_of% hn]

/-- Acting on the first halves commutes with morphisms of `A`. -/
theorem actFstMap_exchange {a a' : A} (φ : a ⟶ a') (p : x ⟶ y) :
    pair (x := actFst a x) (y := actFst a' x) (φ ⊵ₗ x.fst) (𝟙 x.snd) ≫ actFstMap a' p =
      actFstMap a p ≫ pair (x := actFst a y) (y := actFst a' y) (φ ⊵ₗ y.fst) (𝟙 y.snd) := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, actFstMap_homMk]
    congr 1
    rw [pair_comp_homMk (x := actFst a x) (y := actFst a' x) (z := actFst a' y),
      homMk_comp_pair (x := actFst a x) (y := actFst a y) (z := actFst a' y)]
    congr 1
    · have hn : (BimoduleCategory.middle k a y.fst c).inv ≫ (φ ⊵ₗ y.fst) ⊵ᵣ c =
          φ ⊵ₗ (y.fst ⊙ᵣ c : M) ≫ (BimoduleCategory.middle k a' y.fst c).inv := by
        rw [Iso.inv_comp_eq, ← cancel_mono (BimoduleCategory.middle k a' y.fst c).hom,
          Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          BimoduleCategory.middle_naturality_left]
      rw [Category.assoc, hn, ← MonoidalLeftAction.action_exchange_assoc]
    · rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id]

/-- Acting on the first halves by a tensor product. -/
theorem actFstMap_assoc (a b : A) (p : x ⟶ y) :
    actFstMap (a ⊗ b) p ≫
        pair (x := actFst (a ⊗ b) y) (y := actFst a (actFst b y)) (αₗ a b y.fst).hom (𝟙 y.snd) =
      pair (x := actFst (a ⊗ b) x) (y := actFst a (actFst b x)) (αₗ a b x.fst).hom (𝟙 x.snd) ≫
        actFstMap a (actFstMap b p) := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, actFstMap_homMk]
    congr 1
    rw [homMk_comp_pair (x := actFst (a ⊗ b) x) (y := actFst (a ⊗ b) y)
        (z := actFst a (actFst b y)),
      pair_comp_homMk (x := actFst (a ⊗ b) x) (y := actFst a (actFst b x))
        (z := actFst a (actFst b y))]
    congr 1
    · have hp : (αₗ a b (y.fst ⊙ᵣ c : M)).inv ≫
          (BimoduleCategory.middle k (a ⊗ b) y.fst c).inv ≫ (αₗ a b y.fst).hom ⊵ᵣ c =
          a ⊴ₗ (BimoduleCategory.middle k b y.fst c).inv ≫
            (BimoduleCategory.middle k a (b ⊙ₗ y.fst : M) c).inv := by
        rw [← cancel_mono ((BimoduleCategory.middle k a (b ⊙ₗ y.fst : M) c).hom ≫
            a ⊴ₗ (BimoduleCategory.middle k b y.fst c).hom)]
        simp only [Category.assoc, ← BimoduleCategory.pentagon_left, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_inv_hom]
      simp only [MonoidalLeftAction.tensor_actionHomRight, MonoidalLeftAction.actionHomRight_comp,
        Category.assoc, hp]
    · rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id]

/-- Acting on the first halves by the unit. -/
theorem actFstMap_unit (p : x ⟶ y) :
    actFstMap (𝟙_ A) p ≫ pair (x := actFst (𝟙_ A) y) (y := y) (λₗ y.fst).hom (𝟙 y.snd) =
      pair (x := actFst (𝟙_ A) x) (y := x) (λₗ x.fst).hom (𝟙 x.snd) ≫ p := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, actFstMap_homMk]
    congr 1
    rw [homMk_comp_pair (x := actFst (𝟙_ A) x) (y := actFst (𝟙_ A) y) (z := y),
      pair_comp_homMk (x := actFst (𝟙_ A) x)]
    congr 1
    · rw [Category.assoc, ← BimoduleCategory.triangle_left (k := k), Iso.inv_hom_id_assoc,
        MonoidalLeftAction.actionUnitIso_hom_naturality]
    · rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id]

variable (k C M N) in
/-- The left action on balanced pairs through the first half. -/
@[instance_reducible]
noncomputable def leftAction : MonoidalLeftAction A (BalancedPair k C M N) where
  actionObj a x := actFst a x
  actionHomLeft {a a'} φ x := pair (x := actFst a x) (y := actFst a' x) (φ ⊵ₗ x.fst) (𝟙 x.snd)
  actionHomRight a _ _ p := actFstMap a p
  actionHom {a a' x y} φ p :=
    pair (x := actFst a x) (y := actFst a' x) (φ ⊵ₗ x.fst) (𝟙 x.snd) ≫ actFstMap a' p
  actionAssocIso a b x := fstIso (αₗ a b x.fst) x.snd
  actionUnitIso x := fstIso (λₗ x.fst) x.snd
  actionHom_def _ _ := rfl
  actionHomRight_id a x := by
    rw [id_def, actFstMap_pair, MonoidalLeftAction.actionHomRight_id]
    rfl
  id_actionHomLeft a x := by
    rw [MonoidalLeftAction.id_actionHomLeft]
    rfl
  actionHom_comp {a₁ a₂ a₃ x₁ x₂ x₃} φ₁ φ₂ p q := by
    rw [actFstMap_comp, MonoidalLeftAction.comp_actionHomLeft,
      show (pair (x := actFst a₁ x₁) (y := actFst a₃ x₁) (φ₁ ⊵ₗ x₁.fst ≫ φ₂ ⊵ₗ x₁.fst) (𝟙 x₁.snd)) =
        pair (x := actFst a₁ x₁) (y := actFst a₂ x₁) (φ₁ ⊵ₗ x₁.fst) (𝟙 x₁.snd) ≫
          pair (x := actFst a₂ x₁) (y := actFst a₃ x₁) (φ₂ ⊵ₗ x₁.fst) (𝟙 x₁.snd) by
        rw [pair_comp_pair, Category.comp_id], Category.assoc, Category.assoc,
      reassoc_of% actFstMap_exchange φ₂ p]
  actionAssocIso_hom_naturality {a₁ a₂ a₃ a₄ x₁ x₂} φ ψ p := by
    simp only [fstIso_hom, Category.assoc, actFstMap_comp, actFstMap_pair, actFstMap_assoc]
    rw [reassoc_of% (pair_comp_pair (x := actFst (a₁ ⊗ a₃) x₁) (y := actFst (a₂ ⊗ a₄) x₁)
        (z := actFst a₂ (actFst a₄ x₁))),
      reassoc_of% (pair_comp_pair (x := actFst (a₁ ⊗ a₃) x₁) (y := actFst a₁ (actFst a₃ x₁))
        (z := actFst a₂ (actFst a₃ x₁))),
      reassoc_of% (pair_comp_pair (x := actFst (a₁ ⊗ a₃) x₁) (y := actFst a₂ (actFst a₃ x₁))
        (z := actFst a₂ (actFst a₄ x₁)))]
    congr 1
    have h := MonoidalLeftAction.actionAssocIso_hom_naturality φ ψ (𝟙 x₁.fst)
    simp only [MonoidalLeftAction.actionHom_def, Category.comp_id,
      MonoidalLeftAction.actionHomRight_id] at h
    simp only [Category.comp_id, Category.assoc, h]
  actionUnitIso_hom_naturality {x₁ x₂} p := (actFstMap_unit p).symm
  whiskerLeft_actionHomLeft a _ _ φ x := by
    simp only [fstIso_hom, fstIso_inv, actFstMap_pair, pair_comp_pair, Category.comp_id,
      MonoidalLeftAction.whiskerLeft_actionHomLeft]
  whiskerRight_actionHomLeft b φ x := by
    simp only [fstIso_hom, fstIso_inv, pair_comp_pair, Category.comp_id,
      MonoidalLeftAction.whiskerRight_actionHomLeft]
  associator_actionHom a b c x := by
    simp only [fstIso_hom, actFstMap_pair, pair_comp_pair, Category.comp_id,
      MonoidalLeftAction.associator_actionHom]
  leftUnitor_actionHom a x := by
    simp only [fstIso_hom, pair_comp_pair, Category.comp_id,
      MonoidalLeftAction.leftUnitor_actionHom]
  rightUnitor_actionHom a x := by
    simp only [fstIso_hom, actFstMap_pair, pair_comp_pair, Category.comp_id,
      MonoidalLeftAction.rightUnitor_actionHom]

/-- An isomorphism of second halves as an isomorphism of pairs. -/
@[simps]
noncomputable def sndIso (m : M) {n n' : N} (e : n ≅ n') :
    (⟨m, n⟩ : BalancedPair k C M N) ≅ ⟨m, n'⟩ where
  hom := pair (𝟙 m) e.hom
  inv := pair (𝟙 m) e.inv
  hom_inv_id := by
    rw [pair_comp_pair, Iso.hom_inv_id, Category.comp_id]
    rfl
  inv_hom_id := by
    rw [pair_comp_pair, Iso.inv_hom_id, Category.comp_id]
    rfl

/-- Acting on the second halves of a morphism of pairs. -/
noncomputable def actSndMap (e : E) : (x ⟶ y) →ₗ[k] (actSnd x e ⟶ actSnd y e) :=
  lift (fun c ↦ LinearMap.mk₂ k
      (fun f g ↦ homMk (x := actSnd x e) (y := actSnd y e) c f
        ((BimoduleCategory.middle k c x.snd e).inv ≫ g ⊵ᵣ e))
      (fun f f' g ↦ homMk_add_left _ _ _ _)
      (fun r f g ↦ homMk_smul_left _ _ _ _)
      (fun f g g' ↦ by
        obtain ⟨_, _, _⟩ := BimoduleCategory.right_actionRight (k := k) (C := C) (M := N) e
        rw [← homMk_add_right, ← Preadditive.comp_add]
        congr
        exact (MonoidalRightAction.actionRight N e).map_add)
      (fun r f g ↦ by
        obtain ⟨_, _, _⟩ := BimoduleCategory.right_actionRight (k := k) (C := C) (M := N) e
        rw [← homMk_smul_right, ← Linear.comp_smul]
        congr
        exact Functor.map_smul (MonoidalRightAction.actionRight N e) r g))
    (fun c c' φ f g ↦ by
      simp only [LinearMap.mk₂_apply]
      rw [homMk_natural]
      congr 1
      rw [MonoidalRightAction.comp_actionHomLeft, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_epi (BimoduleCategory.middle k c x.snd e).hom, Iso.hom_inv_id_assoc,
        ← Category.assoc, ← BimoduleCategory.middle_naturality_left, Category.assoc,
        Iso.hom_inv_id, Category.comp_id])

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem actSndMap_homMk (e : E) (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    actSndMap e (homMk c f g : x ⟶ y) =
      homMk (x := actSnd x e) (y := actSnd y e) c f
        ((BimoduleCategory.middle k c x.snd e).inv ≫ g ⊵ᵣ e) := by
  simp [actSndMap]

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem actSndMap_pair (e : E) (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) :
    actSndMap e (pair f g : x ⟶ y) = pair (x := actSnd x e) (y := actSnd y e) f (g ⊵ᵣ e) := by
  rw [pair, actSndMap_homMk, pair]
  congr 1
  rw [MonoidalRightAction.comp_actionHomLeft, ← BimoduleCategory.triangle_left (k := k),
    Category.assoc, Iso.inv_hom_id_assoc]

theorem actSndMap_comp (e : E) (p : x ⟶ y) (q : y ⟶ z) :
    actSndMap e (p ≫ q) = actSndMap e p ≫ actSndMap e q := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.add_comp, h, h']
  | mk c f g r =>
    induction q using induction with
    | zero => simp
    | add p p' h h' => simp only [Preadditive.comp_add, map_add, h, h']
    | mk c' f' g' r' =>
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul]
      congr 2
      rw [homMk_comp_homMk, actSndMap_homMk, actSndMap_homMk, actSndMap_homMk,
        homMk_comp_homMk (x := actSnd x e) (y := actSnd y e) (z := actSnd z e)]
      congr 1
      have hp : (BimoduleCategory.middle k (c' ⊗ c) x.snd e).inv ≫ (αₗ c' c x.snd).hom ⊵ᵣ e =
          (αₗ c' c (x.snd ⊙ᵣ e : N)).hom ≫ c' ⊴ₗ (BimoduleCategory.middle k c x.snd e).inv ≫
            (BimoduleCategory.middle k c' (c ⊙ₗ x.snd : N) e).inv := by
        rw [Iso.inv_comp_eq, reassoc_of% BimoduleCategory.pentagon_left,
          MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
      have hn : c' ⊴ₗ (g ⊵ᵣ e) ≫ (BimoduleCategory.middle k c' y.snd e).inv =
          (BimoduleCategory.middle k c' (c ⊙ₗ x.snd : N) e).inv ≫ (c' ⊴ₗ g) ⊵ᵣ e := by
        rw [← cancel_mono (BimoduleCategory.middle k c' y.snd e).hom, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, BimoduleCategory.middle_naturality,
          Iso.inv_hom_id_assoc]
      simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
        Category.assoc, reassoc_of% hp, reassoc_of% hn]

/-- Acting on the second halves commutes with morphisms of `E`. -/
theorem actSndMap_exchange {e e' : E} (ψ : e ⟶ e') (p : x ⟶ y) :
    pair (x := actSnd x e) (y := actSnd x e') (𝟙 x.fst) (x.snd ⊴ᵣ ψ) ≫ actSndMap e' p =
      actSndMap e p ≫ pair (x := actSnd y e) (y := actSnd y e') (𝟙 y.fst) (y.snd ⊴ᵣ ψ) := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, actSndMap_homMk]
    congr 1
    rw [pair_comp_homMk (x := actSnd x e) (y := actSnd x e') (z := actSnd y e'),
      homMk_comp_pair (x := actSnd x e) (y := actSnd y e) (z := actSnd y e')]
    congr 1
    · rw [MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.comp_id]
    · have hn : c ⊴ₗ (x.snd ⊴ᵣ ψ) ≫ (BimoduleCategory.middle k c x.snd e').inv =
          (BimoduleCategory.middle k c x.snd e).inv ≫ (c ⊙ₗ x.snd : N) ⊴ᵣ ψ := by
        rw [← cancel_mono (BimoduleCategory.middle k c x.snd e').hom, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id,
          BimoduleCategory.middle_naturality_right, Iso.inv_hom_id_assoc]
      rw [reassoc_of% hn, Category.assoc, MonoidalRightAction.action_exchange]

/-- Acting on the second halves by a tensor product. -/
theorem actSndMap_assoc (e e' : E) (p : x ⟶ y) :
    actSndMap (e ⊗ e') p ≫
        pair (x := actSnd y (e ⊗ e')) (y := actSnd (actSnd y e) e') (𝟙 y.fst)
          (αᵣ y.snd e e').hom =
      pair (x := actSnd x (e ⊗ e')) (y := actSnd (actSnd x e) e') (𝟙 x.fst)
          (αᵣ x.snd e e').hom ≫
        actSndMap e' (actSndMap e p) := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, actSndMap_homMk]
    congr 1
    rw [homMk_comp_pair (x := actSnd x (e ⊗ e')) (y := actSnd y (e ⊗ e'))
        (z := actSnd (actSnd y e) e'),
      pair_comp_homMk (x := actSnd x (e ⊗ e')) (y := actSnd (actSnd x e) e')
        (z := actSnd (actSnd y e) e')]
    congr 1
    · rw [MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.comp_id]
    · have hp : (BimoduleCategory.middle k c x.snd (e ⊗ e')).inv ≫
          (αᵣ (c ⊙ₗ x.snd : N) e e').hom =
          c ⊴ₗ (αᵣ x.snd e e').hom ≫ (BimoduleCategory.middle k c (x.snd ⊙ᵣ e : N) e').inv ≫
            (BimoduleCategory.middle k c x.snd e).inv ⊵ᵣ e' := by
        rw [Iso.inv_comp_eq, reassoc_of% BimoduleCategory.pentagon_right, Iso.hom_inv_id_assoc,
          MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
      simp only [MonoidalRightAction.actionHomLeft_tensor, MonoidalRightAction.comp_actionHomLeft,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% hp]

/-- Acting on the second halves by the unit. -/
theorem actSndMap_unit (p : x ⟶ y) :
    actSndMap (𝟙_ E) p ≫ pair (x := actSnd y (𝟙_ E)) (y := y) (𝟙 y.fst) (ρᵣ y.snd).hom =
      pair (x := actSnd x (𝟙_ E)) (y := x) (𝟙 x.fst) (ρᵣ x.snd).hom ≫ p := by
  induction p using induction with
  | zero => simp
  | add p p' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, actSndMap_homMk]
    congr 1
    rw [homMk_comp_pair (x := actSnd x (𝟙_ E)) (y := actSnd y (𝟙_ E)) (z := y),
      pair_comp_homMk (x := actSnd x (𝟙_ E))]
    congr 1
    · rw [MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality,
        ← BimoduleCategory.triangle_right (k := k), ← Category.assoc, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]

variable (k C M N) in
/-- The right action on balanced pairs through the second half. -/
@[instance_reducible]
noncomputable def rightAction : MonoidalRightAction E (BalancedPair k C M N) where
  actionObj x e := actSnd x e
  actionHomRight x e e' ψ :=
    pair (x := actSnd x e) (y := actSnd x e') (𝟙 x.fst) (x.snd ⊴ᵣ ψ)
  actionHomLeft p e := actSndMap e p
  actionHom {e e' x y} p ψ :=
    actSndMap e p ≫ pair (x := actSnd y e) (y := actSnd y e') (𝟙 y.fst) (y.snd ⊴ᵣ ψ)
  actionAssocIso x e e' := sndIso x.fst (αᵣ x.snd e e')
  actionUnitIso x := sndIso x.fst (ρᵣ x.snd)
  actionHom_def _ _ := rfl
  actionHomRight_id e x := by
    rw [MonoidalRightAction.actionHomRight_id]
    rfl
  id_actionHomLeft e x := by
    rw [id_def, actSndMap_pair, MonoidalRightAction.id_actionHomLeft]
    rfl
  actionHom_comp {e₁ e₂ e₃ x₁ x₂ x₃} p q ψ₁ ψ₂ := by
    rw [actSndMap_comp, MonoidalRightAction.actionHomRight_comp,
      show (pair (x := actSnd x₃ e₁) (y := actSnd x₃ e₃) (𝟙 x₃.fst)
          (x₃.snd ⊴ᵣ ψ₁ ≫ x₃.snd ⊴ᵣ ψ₂)) =
        pair (x := actSnd x₃ e₁) (y := actSnd x₃ e₂) (𝟙 x₃.fst) (x₃.snd ⊴ᵣ ψ₁) ≫
          pair (x := actSnd x₃ e₂) (y := actSnd x₃ e₃) (𝟙 x₃.fst) (x₃.snd ⊴ᵣ ψ₂) by
        rw [pair_comp_pair, Category.comp_id], Category.assoc, Category.assoc,
      ← reassoc_of% actSndMap_exchange ψ₁ q]
  actionAssocIso_hom_naturality {x₁ x₂ e₁ e₂ e₃ e₄} p φ ψ := by
    simp only [sndIso_hom, Category.assoc, actSndMap_comp, actSndMap_pair]
    rw [pair_comp_pair (x := actSnd x₂ (e₁ ⊗ e₃)) (y := actSnd x₂ (e₂ ⊗ e₄))
        (z := actSnd (actSnd x₂ e₂) e₄),
      ← reassoc_of% actSndMap_assoc e₁ e₃ p,
      pair_comp_pair (x := actSnd (actSnd x₂ e₁) e₃) (y := actSnd (actSnd x₂ e₂) e₃)
        (z := actSnd (actSnd x₂ e₂) e₄),
      pair_comp_pair (x := actSnd x₂ (e₁ ⊗ e₃)) (y := actSnd (actSnd x₂ e₁) e₃)
        (z := actSnd (actSnd x₂ e₂) e₄)]
    have h := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 x₂.snd) φ ψ
    simp only [MonoidalRightAction.actionHom_def, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp] at h
    simp only [Category.comp_id, h]
  actionUnitIso_hom_naturality {x₁ x₂} p := (actSndMap_unit p).symm
  actionHomRight_whiskerRight φ e x := by
    simp only [sndIso_hom, sndIso_inv, actSndMap_pair, pair_comp_pair, Category.comp_id,
      MonoidalRightAction.actionHomRight_whiskerRight]
  whiskerRight_actionHomLeft e _ _ φ x := by
    simp only [sndIso_hom, sndIso_inv, pair_comp_pair, Category.comp_id,
      MonoidalRightAction.whiskerRight_actionHomLeft]
  actionHom_associator e₁ e₂ e₃ x := by
    simp only [sndIso_hom, actSndMap_pair, pair_comp_pair, Category.comp_id,
      MonoidalRightAction.actionHom_associator]
  actionHom_leftUnitor e x := by
    simp only [sndIso_hom, actSndMap_pair, pair_comp_pair, Category.comp_id,
      MonoidalRightAction.actionHom_leftUnitor]
  actionHom_rightUnitor e x := by
    simp only [sndIso_hom, pair_comp_pair, Category.comp_id,
      MonoidalRightAction.actionHom_rightUnitor]

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
/-- The two outer actions on balanced pairs commute strictly. -/
theorem actSndMap_actFstMap (a : A) (e : E) (p : x ⟶ y) :
    actSndMap e (actFstMap a p) = actFstMap a (actSndMap e p) := by
  induction p using induction with
  | zero => simp only [map_zero]
  | add p p' h h' => simp only [map_add, h, h']
  | mk c f g r => simp only [map_smul, actFstMap_homMk, actSndMap_homMk]

end BalancedPair

end Canon
