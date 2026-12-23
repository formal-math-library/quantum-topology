import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Universal

/-!
# Componentwise actions on balanced pairs

A monoidal category acting on both halves, compatibly with the right action of `C` on the first
and the left action of `C` on the second, acts on balanced pairs componentwise; two such actions
that commute on each half commute on balanced pairs.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon.BalancedPair

universe w v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable (K : Type u₄) [Category.{v₄} K] [MonoidalCategory K]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [MonoidalRightAction C M] [MonoidalLeftAction K M]
  (N : Type u₃) [Category.{v₃} N] [MonoidalLeftAction C N] [MonoidalLeftAction K N]

/-- The comparisons by which translations by objects of `K` commute with the actions of `C` on
the two halves of a pair. -/
structure ComponentwiseData where
  /-- Translations commute with the right action on first halves. -/
  fstIso (p : K) (m : M) (c : C) : p ⊙ₗ (m ⊙ᵣ c) ≅ (p ⊙ₗ m) ⊙ᵣ c
  /-- Translations commute with the left action on second halves. -/
  sndIso (c : C) (p : K) (n : N) : c ⊙ₗ (p ⊙ₗ n) ≅ p ⊙ₗ (c ⊙ₗ n)
  fstIso_naturality_left {p p' : K} (φ : p ⟶ p') (m : M) (c : C) :
    φ ⊵ₗ (m ⊙ᵣ c) ≫ (fstIso p' m c).hom = (fstIso p m c).hom ≫ (φ ⊵ₗ m) ⊵ᵣ c
  fstIso_naturality_middle (p : K) {m m' : M} (g : m ⟶ m') (c : C) :
    p ⊴ₗ (g ⊵ᵣ c) ≫ (fstIso p m' c).hom = (fstIso p m c).hom ≫ (p ⊴ₗ g) ⊵ᵣ c
  fstIso_naturality_right (p : K) (m : M) {c c' : C} (ψ : c ⟶ c') :
    p ⊴ₗ (m ⊴ᵣ ψ) ≫ (fstIso p m c').hom = (fstIso p m c).hom ≫ (p ⊙ₗ m) ⊴ᵣ ψ
  sndIso_naturality_left {c c' : C} (ψ : c ⟶ c') (p : K) (n : N) :
    ψ ⊵ₗ (p ⊙ₗ n) ≫ (sndIso c' p n).hom = (sndIso c p n).hom ≫ p ⊴ₗ (ψ ⊵ₗ n)
  sndIso_naturality_middle (c : C) {p p' : K} (φ : p ⟶ p') (n : N) :
    c ⊴ₗ (φ ⊵ₗ n) ≫ (sndIso c p' n).hom = (sndIso c p n).hom ≫ φ ⊵ₗ (c ⊙ₗ n)
  sndIso_naturality_right (c : C) (p : K) {n n' : N} (h : n ⟶ n') :
    c ⊴ₗ (p ⊴ₗ h) ≫ (sndIso c p n').hom = (sndIso c p n).hom ≫ p ⊴ₗ (c ⊴ₗ h)
  fstIso_tensor_left (p q : K) (m : M) (c : C) :
    (fstIso (p ⊗ q) m c).hom ≫ (αₗ p q m).hom ⊵ᵣ c =
      (αₗ p q (m ⊙ᵣ c)).hom ≫ p ⊴ₗ (fstIso q m c).hom ≫ (fstIso p (q ⊙ₗ m) c).hom
  fstIso_unit_left (m : M) (c : C) :
    (fstIso (𝟙_ K) m c).hom ≫ (λₗ m).hom ⊵ᵣ c = (λₗ (m ⊙ᵣ c)).hom
  fstIso_tensor_right (p : K) (m : M) (c c' : C) :
    (fstIso p m (c ⊗ c')).hom ≫ (αᵣ (p ⊙ₗ m) c c').hom =
      p ⊴ₗ (αᵣ m c c').hom ≫ (fstIso p (m ⊙ᵣ c) c').hom ≫ (fstIso p m c).hom ⊵ᵣ c'
  fstIso_unit_right (p : K) (m : M) :
    (fstIso p m (𝟙_ C)).hom ≫ (ρᵣ (p ⊙ₗ m)).hom = p ⊴ₗ (ρᵣ m).hom
  sndIso_tensor_left (c : C) (p q : K) (n : N) :
    (sndIso c (p ⊗ q) n).hom ≫ (αₗ p q (c ⊙ₗ n)).hom =
      c ⊴ₗ (αₗ p q n).hom ≫ (sndIso c p (q ⊙ₗ n)).hom ≫ p ⊴ₗ (sndIso c q n).hom
  sndIso_unit_left (c : C) (n : N) :
    (sndIso c (𝟙_ K) n).hom ≫ (λₗ (c ⊙ₗ n)).hom = c ⊴ₗ (λₗ n).hom
  sndIso_tensor_right (c c' : C) (p : K) (n : N) :
    (sndIso (c ⊗ c') p n).hom ≫ p ⊴ₗ (αₗ c c' n).hom =
      (αₗ c c' (p ⊙ₗ n)).hom ≫ c ⊴ₗ (sndIso c' p n).hom ≫ (sndIso c p (c' ⊙ₗ n)).hom
  sndIso_unit_right (p : K) (n : N) :
    (sndIso (𝟙_ C) p n).hom ≫ p ⊴ₗ (λₗ n).hom = (λₗ (p ⊙ₗ n)).hom

namespace ComponentwiseData

variable {k : Type w} [CommRing k] {K C M N} [Preadditive M] [Linear k M]
  [Preadditive N] [Linear k N]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
  [∀ p : K, (MonoidalLeftAction.actionLeft M p).Additive]
  [∀ p : K, (MonoidalLeftAction.actionLeft M p).Linear k]
  [∀ p : K, (MonoidalLeftAction.actionLeft N p).Additive]
  [∀ p : K, (MonoidalLeftAction.actionLeft N p).Linear k]
  (s : ComponentwiseData K C M N) {x y z : BalancedPair k C M N}

/-- A pair translated componentwise. -/
abbrev act (p : K) (x : BalancedPair k C M N) : BalancedPair k C M N := ⟨p ⊙ₗ x.fst, p ⊙ₗ x.snd⟩

/-- A morphism of pairs translated componentwise. -/
noncomputable def map (p : K) : (x ⟶ y) →ₗ[k] (act p x ⟶ act p y) :=
  lift (fun c ↦ LinearMap.mk₂ k
      (fun f g ↦ homMk (x := act p x) (y := act p y) c (p ⊴ₗ f ≫ (s.fstIso p y.fst c).hom)
        ((s.sndIso c p x.snd).hom ≫ p ⊴ₗ g))
      (fun f f' g ↦ by
        rw [← homMk_add_left, ← Preadditive.add_comp]
        congr
        exact (MonoidalLeftAction.actionLeft M p).map_add)
      (fun r f g ↦ by
        rw [← homMk_smul_left, ← Linear.smul_comp]
        congr
        exact Functor.map_smul (MonoidalLeftAction.actionLeft M p) r f)
      (fun f g g' ↦ by
        rw [← homMk_add_right, ← Preadditive.comp_add]
        congr
        exact (MonoidalLeftAction.actionLeft N p).map_add)
      (fun r f g ↦ by
        rw [← homMk_smul_right, ← Linear.comp_smul]
        congr
        exact Functor.map_smul (MonoidalLeftAction.actionLeft N p) r g))
    (fun c c' φ f g ↦ by
      simp only [LinearMap.mk₂_apply]
      have h : p ⊴ₗ (f ≫ y.fst ⊴ᵣ φ) ≫ (s.fstIso p y.fst c').hom =
          (p ⊴ₗ f ≫ (s.fstIso p y.fst c).hom) ≫ (p ⊙ₗ y.fst) ⊴ᵣ φ := by
        simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
          s.fstIso_naturality_right]
      rw [h, homMk_natural, reassoc_of% (s.sndIso_naturality_left φ p x.snd),
        MonoidalLeftAction.actionHomRight_comp])

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem map_homMk (p : K) (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    s.map p (homMk c f g : x ⟶ y) =
      homMk (x := act p x) (y := act p y) c (p ⊴ₗ f ≫ (s.fstIso p y.fst c).hom)
        ((s.sndIso c p x.snd).hom ≫ p ⊴ₗ g) := by
  simp [map]

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
theorem map_pair (p : K) (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) :
    s.map p (pair f g : x ⟶ y) = pair (x := act p x) (y := act p y) (p ⊴ₗ f) (p ⊴ₗ g) := by
  rw [pair, map_homMk, pair]
  congr 1
  · rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← cancel_mono (ρᵣ (p ⊙ₗ y.fst : M)).hom,
      Category.assoc, Category.assoc, Category.assoc, s.fstIso_unit_right, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_inv_hom]
  · rw [MonoidalLeftAction.actionHomRight_comp, reassoc_of% (s.sndIso_unit_right p x.snd)]

theorem map_comp (p : K) (a : x ⟶ y) (b : y ⟶ z) : s.map p (a ≫ b) = s.map p a ≫ s.map p b := by
  induction a using induction with
  | zero => simp
  | add a a' h h' => simp [Preadditive.add_comp, h, h']
  | mk c f g r =>
    induction b using induction with
    | zero => simp
    | add b b' h h' => simp only [Preadditive.comp_add, map_add, h, h']
    | mk c' f' g' r' =>
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul]
      congr 2
      rw [homMk_comp_homMk, map_homMk, map_homMk, map_homMk,
        homMk_comp_homMk (x := act p x) (y := act p y) (z := act p z)]
      have hf : p ⊴ₗ (αᵣ z.fst c' c).inv ≫ (s.fstIso p z.fst (c' ⊗ c)).hom =
          (s.fstIso p (z.fst ⊙ᵣ c') c).hom ≫ (s.fstIso p z.fst c').hom ⊵ᵣ c ≫
            (αᵣ (p ⊙ₗ z.fst : M) c' c).inv := by
        rw [← cancel_mono (αᵣ (p ⊙ₗ z.fst : M) c' c).hom, Category.assoc, Category.assoc,
          Category.assoc, s.fstIso_tensor_right, Iso.inv_hom_id, Category.comp_id,
          MonoidalLeftAction.actionHomRight_inv_hom_assoc]
      congr 1
      · simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
          Category.assoc]
        rw [hf, reassoc_of% (s.fstIso_naturality_middle p f' c)]
      · simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
          reassoc_of% (s.sndIso_tensor_right c' c p x.snd),
          reassoc_of% (s.sndIso_naturality_right c' p g)]

/-- Translation commutes with morphisms of `K`. -/
theorem map_exchange {p p' : K} (φ : p ⟶ p') (a : x ⟶ y) :
    pair (x := act p x) (y := act p' x) (φ ⊵ₗ x.fst) (φ ⊵ₗ x.snd) ≫ s.map p' a =
      s.map p a ≫ pair (x := act p y) (y := act p' y) (φ ⊵ₗ y.fst) (φ ⊵ₗ y.snd) := by
  induction a using induction with
  | zero => simp
  | add a a' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, map_homMk]
    congr 1
    rw [pair_comp_homMk (x := act p x) (y := act p' x) (z := act p' y),
      homMk_comp_pair (x := act p x) (y := act p y) (z := act p' y)]
    congr 1
    · rw [← MonoidalLeftAction.action_exchange_assoc, s.fstIso_naturality_left, Category.assoc]
    · rw [reassoc_of% (s.sndIso_naturality_middle c φ x.snd), Category.assoc,
        MonoidalLeftAction.action_exchange]

/-- Translation by a tensor product. -/
theorem map_assoc (p q : K) (a : x ⟶ y) :
    s.map (p ⊗ q) a ≫ pair (x := act (p ⊗ q) y) (y := act p (act q y)) (αₗ p q y.fst).hom
        (αₗ p q y.snd).hom =
      pair (x := act (p ⊗ q) x) (y := act p (act q x)) (αₗ p q x.fst).hom (αₗ p q x.snd).hom ≫
        s.map p (s.map q a) := by
  induction a using induction with
  | zero => simp
  | add a a' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, map_homMk]
    congr 1
    rw [homMk_comp_pair (x := act (p ⊗ q) x) (y := act (p ⊗ q) y) (z := act p (act q y)),
      pair_comp_homMk (x := act (p ⊗ q) x) (y := act p (act q x)) (z := act p (act q y))]
    congr 1
    · simp only [MonoidalLeftAction.tensor_actionHomRight, MonoidalLeftAction.actionHomRight_comp,
        Category.assoc, s.fstIso_tensor_left, Iso.inv_hom_id_assoc]
    · simp only [MonoidalLeftAction.tensor_actionHomRight, MonoidalLeftAction.actionHomRight_comp,
        Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% (s.sndIso_tensor_left c p q x.snd)]

/-- Translation by the unit. -/
theorem map_unit (a : x ⟶ y) :
    s.map (𝟙_ K) a ≫ pair (x := act (𝟙_ K) y) (y := y) (λₗ y.fst).hom (λₗ y.snd).hom =
      pair (x := act (𝟙_ K) x) (y := x) (λₗ x.fst).hom (λₗ x.snd).hom ≫ a := by
  induction a using induction with
  | zero => simp
  | add a a' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, map_homMk]
    congr 1
    rw [homMk_comp_pair (x := act (𝟙_ K) x) (y := act (𝟙_ K) y) (z := y),
      pair_comp_homMk (x := act (𝟙_ K) x)]
    congr 1
    · rw [Category.assoc, s.fstIso_unit_left, MonoidalLeftAction.actionUnitIso_hom_naturality]
    · rw [Category.assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
        reassoc_of% (s.sndIso_unit_left c x.snd)]

/-- A pair of isomorphisms, as an isomorphism of pairs. -/
@[simps]
noncomputable def pairIso {m m' : M} {n n' : N} (e : m ≅ m') (e' : n ≅ n') :
    (⟨m, n⟩ : BalancedPair k C M N) ≅ ⟨m', n'⟩ where
  hom := pair e.hom e'.hom
  inv := pair e.inv e'.inv
  hom_inv_id := by
    rw [pair_comp_pair, Iso.hom_inv_id, Iso.hom_inv_id]
    rfl
  inv_hom_id := by
    rw [pair_comp_pair, Iso.inv_hom_id, Iso.inv_hom_id]
    rfl

variable (k) in
/-- The componentwise action on balanced pairs. -/
@[instance_reducible]
noncomputable def action : MonoidalLeftAction K (BalancedPair k C M N) where
  actionObj p x := act p x
  actionHomLeft {p p'} φ x :=
    pair (x := act p x) (y := act p' x) (φ ⊵ₗ x.fst) (φ ⊵ₗ x.snd)
  actionHomRight p _ _ a := s.map p a
  actionHom {p p' x y} φ a :=
    pair (x := act p x) (y := act p' x) (φ ⊵ₗ x.fst) (φ ⊵ₗ x.snd) ≫ s.map p' a
  actionAssocIso p q x := pairIso (αₗ p q x.fst) (αₗ p q x.snd)
  actionUnitIso x := pairIso (λₗ x.fst) (λₗ x.snd)
  actionHom_def _ _ := rfl
  actionHomRight_id p x := by
    rw [id_def, map_pair, MonoidalLeftAction.actionHomRight_id,
      MonoidalLeftAction.actionHomRight_id]
    rfl
  id_actionHomLeft p x := by
    rw [MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHomLeft]
    rfl
  actionHom_comp {p₁ p₂ p₃ x₁ x₂ x₃} φ₁ φ₂ a b := by
    rw [map_comp, MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      ← pair_comp_pair (x := act p₁ x₁) (y := act p₂ x₁) (z := act p₃ x₁), Category.assoc,
      Category.assoc, reassoc_of% (s.map_exchange φ₂ a)]
  actionAssocIso_hom_naturality {p₁ p₂ p₃ p₄ x₁ x₂} φ ψ a := by
    simp only [pairIso_hom, Category.assoc, map_comp, map_pair, map_assoc]
    rw [reassoc_of% (pair_comp_pair (x := act (p₁ ⊗ p₃) x₁) (y := act (p₂ ⊗ p₄) x₁)
        (z := act p₂ (act p₄ x₁))),
      reassoc_of% (pair_comp_pair (x := act (p₁ ⊗ p₃) x₁) (y := act p₁ (act p₃ x₁))
        (z := act p₂ (act p₃ x₁))),
      reassoc_of% (pair_comp_pair (x := act (p₁ ⊗ p₃) x₁) (y := act p₂ (act p₃ x₁))
        (z := act p₂ (act p₄ x₁)))]
    have h := MonoidalLeftAction.actionAssocIso_hom_naturality φ ψ (𝟙 x₁.fst)
    have h' := MonoidalLeftAction.actionAssocIso_hom_naturality φ ψ (𝟙 x₁.snd)
    simp only [MonoidalLeftAction.actionHom_def, Category.comp_id,
      MonoidalLeftAction.actionHomRight_id] at h h'
    simp only [Category.assoc, h, h']
  actionUnitIso_hom_naturality {x₁ x₂} a := (s.map_unit a).symm
  whiskerLeft_actionHomLeft p _ _ φ x := by
    simp only [pairIso_hom, pairIso_inv, map_pair, pair_comp_pair,
      MonoidalLeftAction.whiskerLeft_actionHomLeft]
  whiskerRight_actionHomLeft q φ x := by
    simp only [pairIso_hom, pairIso_inv, pair_comp_pair,
      MonoidalLeftAction.whiskerRight_actionHomLeft]
  associator_actionHom p q r x := by
    simp only [pairIso_hom, map_pair, pair_comp_pair, MonoidalLeftAction.associator_actionHom]
  leftUnitor_actionHom p x := by
    simp only [pairIso_hom, pair_comp_pair, MonoidalLeftAction.leftUnitor_actionHom]
  rightUnitor_actionHom p x := by
    simp only [pairIso_hom, map_pair, pair_comp_pair, MonoidalLeftAction.rightUnitor_actionHom]

section Commute

variable {L : Type u₅} [Category.{v₅} L] [MonoidalCategory L]
  [MonoidalLeftAction L M] [MonoidalLeftAction L N]
  [∀ q : L, (MonoidalLeftAction.actionLeft M q).Additive]
  [∀ q : L, (MonoidalLeftAction.actionLeft M q).Linear k]
  [∀ q : L, (MonoidalLeftAction.actionLeft N q).Additive]
  [∀ q : L, (MonoidalLeftAction.actionLeft N q).Linear k]
  (t : ComponentwiseData L C M N)

/-- Componentwise translations commute when they do so on each half, compatibly with `C`. -/
theorem map_map_comm (p : K) (q : L) (κ : ∀ m : M, q ⊙ₗ (p ⊙ₗ m) ≅ p ⊙ₗ (q ⊙ₗ m))
    (κ' : ∀ n : N, q ⊙ₗ (p ⊙ₗ n) ≅ p ⊙ₗ (q ⊙ₗ n))
    (hκ : ∀ {m m' : M} (g : m ⟶ m'), q ⊴ₗ (p ⊴ₗ g) ≫ (κ m').hom = (κ m).hom ≫ p ⊴ₗ (q ⊴ₗ g))
    (hκ' : ∀ {n n' : N} (g : n ⟶ n'),
      q ⊴ₗ (p ⊴ₗ g) ≫ (κ' n').hom = (κ' n).hom ≫ p ⊴ₗ (q ⊴ₗ g))
    (hfst : ∀ m c, q ⊴ₗ (s.fstIso p m c).hom ≫ (t.fstIso q (p ⊙ₗ m) c).hom ≫ (κ m).hom ⊵ᵣ c =
      (κ (m ⊙ᵣ c)).hom ≫ p ⊴ₗ (t.fstIso q m c).hom ≫ (s.fstIso p (q ⊙ₗ m) c).hom)
    (hsnd : ∀ c n, c ⊴ₗ (κ' n).hom ≫ (s.sndIso c p (q ⊙ₗ n)).hom ≫ p ⊴ₗ (t.sndIso c q n).hom =
      (t.sndIso c q (p ⊙ₗ n)).hom ≫ q ⊴ₗ (s.sndIso c p n).hom ≫ (κ' (c ⊙ₗ n)).hom)
    (a : x ⟶ y) :
    t.map q (s.map p a) ≫ pair (x := act q (act p y)) (y := act p (act q y)) (κ y.fst).hom
        (κ' y.snd).hom =
      pair (x := act q (act p x)) (y := act p (act q x)) (κ x.fst).hom (κ' x.snd).hom ≫
        s.map p (t.map q a) := by
  induction a using induction with
  | zero => simp
  | add a a' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c f g r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp, map_homMk]
    congr 1
    rw [homMk_comp_pair (x := act q (act p x)) (y := act q (act p y)) (z := act p (act q y)),
      pair_comp_homMk (x := act q (act p x)) (y := act p (act q x)) (z := act p (act q y))]
    congr 1
    · simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
      rw [hfst, reassoc_of% (hκ f)]
    · simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
      rw [reassoc_of% (hsnd c x.snd), hκ' g]

end Commute

end ComponentwiseData

end Canon.BalancedPair
