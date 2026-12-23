import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Serre

/-!
# Functors between categories of 1-morphisms in a symmetric monoidal bicategory

Tensoring with an identity, composition with fixed 1-morphisms, and the natural isomorphisms
between their composites.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u

namespace HomFunctor

open SymmetricMonoidalBicategory (isTransformation)

variable {B : Type u} [Bicategory.{w, v} B]

/-- Composition with two 1-morphisms in turn, in front. -/
def precompComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : B) :
    precomp x g ⋙ precomp x f ≅ precomp x (f ≫ g) :=
  (associatorNatIsoRight f g x).symm

/-- Composition with two 1-morphisms in turn, behind. -/
def postcompComp {a b c : B} (x : B) (g : a ⟶ b) (h : b ⟶ c) :
    postcomp x g ⋙ postcomp x h ≅ postcomp x (g ≫ h) :=
  associatorNatIsoLeft x g h

/-- Composition in front commutes with composition behind. -/
def precompPostcomp {a b c d : B} (f : a ⟶ b) (h : c ⟶ d) :
    precomp c f ⋙ postcomp a h ≅ postcomp b h ⋙ precomp d f :=
  associatorNatIsoMiddle f h

/-- An invertible 2-cell gives an isomorphism of the functors composing in front. -/
def precompCongr {a b : B} {f f' : a ⟶ b} (η : f ≅ f') (x : B) : precomp x f ≅ precomp x f' :=
  (precomposing a b x).mapIso η

/-- An invertible 2-cell gives an isomorphism of the functors composing behind. -/
def postcompCongr {a b : B} (x : B) {f f' : a ⟶ b} (η : f ≅ f') : postcomp x f ≅ postcomp x f' :=
  (postcomposing x a b).mapIso η

/-- Composition with an identity in front changes nothing. -/
def precompId (a x : B) : precomp x (𝟙 a) ≅ 𝟭 (a ⟶ x) :=
  leftUnitorNatIso a x

/-- Composition with an identity behind changes nothing. -/
def postcompId (x a : B) : postcomp x (𝟙 a) ≅ 𝟭 (x ⟶ a) :=
  rightUnitorNatIso x a

/-- Composition in front with an equivalence is an equivalence of categories. -/
theorem isEquivalence_precomp {a b : B} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) (x : B) :
    (precomp x f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (precomp x f) (precomp x g)
    ((precompId b x).symm ≪≫ precompCongr i.counit.symm x ≪≫ (precompComp g f x).symm)
    (precompComp f g x ≪≫ precompCongr i.unit.symm x ≪≫ precompId a x)).isEquivalence_functor

/-- Composition behind with an equivalence is an equivalence of categories. -/
theorem isEquivalence_postcomp {a b : B} (x : B) {f : a ⟶ b} {g : b ⟶ a}
    (i : WeakInverse f g) : (postcomp x f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (postcomp x f) (postcomp x g)
    ((postcompId x a).symm ≪≫ postcompCongr x i.unit ≪≫ (postcompComp x f g).symm)
    (postcompComp x g f ≪≫ postcompCongr x i.counit ≪≫ postcompId x b)).isEquivalence_functor

section

variable [SymmetricMonoidalBicategoryData B]

/-- Tensoring on the left with an identity. -/
abbrev tensorLeft (c a b : B) : (a ⟶ b) ⥤ ((tensorObj c a) ⟶ (tensorObj c b)) where
  obj g := (tensorHom (𝟙 c) g)
  map η := (tensorHom₂ (𝟙 (𝟙 c)) η)
  map_id g := SymmetricMonoidalBicategoryData.tensor.map₂_id (𝟙 c ×ₘ g)
  map_comp η θ := by
    refine Eq.trans ?_ (SymmetricMonoidalBicategoryData.tensor.map₂_comp
      (f := 𝟙 c ×ₘ _) (g := 𝟙 c ×ₘ _) (h := 𝟙 c ×ₘ _) (𝟙 _ ×ₘ η) (𝟙 _ ×ₘ θ))
    exact congrArg SymmetricMonoidalBicategoryData.tensor.map₂
      (Prod.ext (Category.id_comp _).symm rfl)

/-- The tensorator is natural. -/
theorem tensorComp_natural {a₁ a₂ a₃ b₁ b₂ b₃ : B} {f f₁ : a₁ ⟶ a₂} {g g₁ : b₁ ⟶ b₂}
    {f' f₁' : a₂ ⟶ a₃} {g' g₁' : b₂ ⟶ b₃} (η : f ⟶ f₁) (θ : g ⟶ g₁) (η' : f' ⟶ f₁')
    (θ' : g' ⟶ g₁') :
    (tensorHom₂ η θ) ▷ (tensorHom f' g') ≫ (tensorHom f₁ g₁) ◁ (tensorHom₂ η' θ') ≫
          (tensorComp f₁ g₁ f₁' g₁').hom =
      (tensorComp f g f' g').hom ≫ (tensorHom₂ (η ▷ f' ≫ f₁ ◁ η') (θ ▷ g' ≫ g₁ ◁ θ')) := by
  have h₁ := SymmetricMonoidalBicategoryData.tensor.map₂_whisker_right (f := f ×ₘ g)
    (g := f₁ ×ₘ g₁) (η ×ₘ θ) (f' ×ₘ g')
  have h₂ := SymmetricMonoidalBicategoryData.tensor.map₂_whisker_left (f₁ ×ₘ g₁)
    (g := f' ×ₘ g') (h := f₁' ×ₘ g₁') (η' ×ₘ θ')
  have h₃ := SymmetricMonoidalBicategoryData.tensor.map₂_comp
    ((η ×ₘ θ) ▷ (f' ×ₘ g')) ((f₁ ×ₘ g₁) ◁ (η' ×ₘ θ'))
  rw [h₁, h₂] at h₃
  refine Eq.trans ?_ (congrArg _ h₃.symm)
  simp

/-- Tensor products of 2-cells compose componentwise. -/
theorem tensorHom₂_comp {a a' b b' : B} {f f₁ f₂ : a ⟶ a'} {g g₁ g₂ : b ⟶ b'} (η : f ⟶ f₁)
    (η' : f₁ ⟶ f₂) (θ : g ⟶ g₁) (θ' : g₁ ⟶ g₂) :
    (tensorHom₂ (η ≫ η') (θ ≫ θ')) = (tensorHom₂ η θ) ≫ (tensorHom₂ η' θ') :=
  SymmetricMonoidalBicategoryData.tensor.map₂_comp (f := f ×ₘ g) (g := f₁ ×ₘ g₁) (h := f₂ ×ₘ g₂)
    (η ×ₘ θ) (η' ×ₘ θ')

/-- The tensor product of identity 2-cells is an identity. -/
theorem tensorHom₂_id {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    (tensorHom₂ (𝟙 f) (𝟙 g)) = 𝟙 (tensorHom f g) :=
  SymmetricMonoidalBicategoryData.tensor.map₂_id (f ×ₘ g)

/-- Tensoring on the left respects composition, naturally in the first 1-morphism. -/
theorem compTensorLeft_natural_left (c : B) {a b b' : B} {g g' : a ⟶ b} (η : g ⟶ g')
    (h : b ⟶ b') :
    (tensorHom₂ (𝟙 (𝟙 c)) η) ▷ (tensorHom (𝟙 c) h) ≫ (compTensorLeft c g' h).hom =
      (compTensorLeft c g h).hom ≫ (tensorHom₂ (𝟙 (𝟙 c)) (η ▷ h)) := by
  have h₀ := tensorComp_natural (𝟙 (𝟙 c)) η (𝟙 (𝟙 c)) (𝟙 h)
  simp only [tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp] at h₀
  change _ ≫ (tensorComp (𝟙 c) g' (𝟙 c) h).hom ≫ (tensorHom₂ ((λ_ (𝟙 c)).hom) (𝟙 (g' ≫ h))) =
    ((tensorComp (𝟙 c) g (𝟙 c) h).hom ≫ (tensorHom₂ ((λ_ (𝟙 c)).hom) (𝟙 (g ≫ h)))) ≫ _
  rw [reassoc_of% h₀, Category.assoc, ← tensorHom₂_comp, ← tensorHom₂_comp]
  simp

/-- Tensoring on the left respects composition, naturally in the second 1-morphism. -/
theorem compTensorLeft_natural_right (c : B) {a b b' : B} (g : a ⟶ b) {h h' : b ⟶ b'}
    (η : h ⟶ h') :
    (tensorHom (𝟙 c) g) ◁ (tensorHom₂ (𝟙 (𝟙 c)) η) ≫ (compTensorLeft c g h').hom =
      (compTensorLeft c g h).hom ≫ (tensorHom₂ (𝟙 (𝟙 c)) (g ◁ η)) := by
  have h₀ := tensorComp_natural (𝟙 (𝟙 c)) (𝟙 g) (𝟙 (𝟙 c)) η
  simp only [tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp] at h₀
  change _ ≫ (tensorComp (𝟙 c) g (𝟙 c) h').hom ≫ (tensorHom₂ ((λ_ (𝟙 c)).hom) (𝟙 (g ≫ h'))) =
    ((tensorComp (𝟙 c) g (𝟙 c) h).hom ≫ (tensorHom₂ ((λ_ (𝟙 c)).hom) (𝟙 (g ≫ h)))) ≫ _
  rw [reassoc_of% h₀, Category.assoc, ← tensorHom₂_comp, ← tensorHom₂_comp]
  simp

/-- The interchange of 1-morphisms in different factors is natural in the second. -/
theorem interchange_natural {a a' b b' : B} (f : a ⟶ a') {g g' : b ⟶ b'} (η : g ⟶ g') :
    (tensorHom f (𝟙 b)) ◁ (tensorHom₂ (𝟙 (𝟙 a')) η) ≫ (interchange f g').hom =
      (interchange f g).hom ≫ (tensorHom₂ (𝟙 (𝟙 a)) η) ▷ (tensorHom f (𝟙 b')) := by
  have h₁ := tensorComp_natural (𝟙 f) (𝟙 (𝟙 b)) (𝟙 (𝟙 a')) η
  have h₂ := tensorComp_natural (𝟙 (𝟙 a)) η (𝟙 f) (𝟙 (𝟙 b'))
  simp only [tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp] at h₁ h₂
  change _ ≫ (tensorComp f (𝟙 b) (𝟙 a') g').hom ≫
      (tensorHom₂ ((ρ_ f).hom ≫ (λ_ f).inv) ((λ_ g').hom ≫ (ρ_ g').inv)) ≫
        (tensorComp (𝟙 a) g' f (𝟙 b')).inv =
    ((tensorComp f (𝟙 b) (𝟙 a') g).hom ≫ (tensorHom₂ ((ρ_ f).hom ≫ (λ_ f).inv) ((λ_ g).hom ≫
          (ρ_ g).inv)) ≫
      (tensorComp (𝟙 a) g f (𝟙 b')).inv) ≫ _
  have h₂' : (tensorComp (𝟙 a) g f (𝟙 b')).inv ≫ (tensorHom₂ (𝟙 (𝟙 a)) η) ▷ (tensorHom f (𝟙 b')) =
      (tensorHom₂ (𝟙 (𝟙 a ≫ f)) (η ▷ 𝟙 b')) ≫ (tensorComp (𝟙 a) g' f (𝟙 b')).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₂
  rw [reassoc_of% h₁, Category.assoc, Category.assoc, h₂', ← Category.assoc (tensorHom₂ _ _),
    ← Category.assoc (tensorHom₂ _ _), ← tensorHom₂_comp, ← tensorHom₂_comp]
  simp

/-- Tensoring with an identity commutes with composition behind. -/
def tensorLeftPostcomp (c a : B) {b b' : B} (h : b ⟶ b') :
    postcomp a h ⋙ tensorLeft c a b' ≅ tensorLeft c a b ⋙
          postcomp (tensorObj c a) (tensorHom (𝟙 c) h) :=
  (NatIso.ofComponents (fun g => compTensorLeft c g h)
    fun η => compTensorLeft_natural_left c η h).symm

/-- Tensoring with an identity commutes with composition in front. -/
def tensorLeftPrecomp (c : B) {a' a : B} (h : a' ⟶ a) (b : B) :
    precomp b h ⋙ tensorLeft c a' b ≅ tensorLeft c a b ⋙
          precomp (tensorObj c b) (tensorHom (𝟙 c) h) :=
  (NatIso.ofComponents (fun g => compTensorLeft c h g)
    fun η => compTensorLeft_natural_right c h η).symm

/-- 1-morphisms in different factors commute, naturally. -/
def tensorLeftInterchange {a a' : B} (f : a ⟶ a') (b b' : B) :
    tensorLeft a' b b' ⋙ precomp (tensorObj a' b') (tensorHom f (𝟙 b)) ≅
      tensorLeft a b b' ⋙ postcomp (tensorObj a b) (tensorHom f (𝟙 b')) :=
  NatIso.ofComponents (fun g => interchange f g) fun η => interchange_natural f η

end

variable [SymmetricMonoidalBicategory B]

/-- Tensoring twice with identities is tensoring with their product, up to associators. -/
def tensorLeftAssociator (a b c c' : B) :
    tensorLeft b c c' ⋙ tensorLeft a (tensorObj b c) (tensorObj b c') ⋙
        precomp (tensorObj a (tensorObj b c')) (associator a b c).hom ≅
      tensorLeft (tensorObj a b) c c' ⋙
            postcomp (tensorObj (tensorObj a b) c) (associator a b c').hom :=
  (NatIso.ofComponents (fun g => associatorNatThird a b g) fun {g g'} η => by
    have h := (isTransformation (B := B)).associatorNat_natural (𝟙 (𝟙 a)) (𝟙 (𝟙 b)) η
    have h' : (tensorHom₂ (𝟙 (𝟙 (tensorObj a b))) η) ≫ (tensorHom₂ ((tensorId a b).inv) (𝟙 g')) =
        (tensorHom₂ ((tensorId a b).inv) (𝟙 g)) ≫
              (tensorHom₂ (tensorHom₂ (𝟙 (𝟙 a)) (𝟙 (𝟙 b))) η) := by
      rw [← tensorHom₂_comp, ← tensorHom₂_comp, tensorHom₂_id]
      simp
    change (tensorHom₂ (𝟙 (𝟙 (tensorObj a b))) η) ▷ _ ≫
          (tensorHom₂ ((tensorId a b).inv) (𝟙 g')) ▷ _ ≫
        (associatorNat (𝟙 a) (𝟙 b) g').hom =
      ((tensorHom₂ ((tensorId a b).inv) (𝟙 g)) ▷ _ ≫ (associatorNat (𝟙 a) (𝟙 b) g).hom) ≫ _
    rw [← comp_whiskerRight_assoc, h', comp_whiskerRight, Category.assoc]
    exact (congrArg _ h).trans (Category.assoc _ _ _).symm).symm

/-- Tensoring with the unit is conjugation by the inverse left unitors. -/
def tensorLeftUnit (a b : B) :
    tensorLeft unit a b ⋙ precomp (tensorObj unit b) (leftUnitor a).inv ≅
      postcomp a (leftUnitor b).inv :=
  (NatIso.ofComponents (fun g => (leftUnitorNat g).mate) fun η =>
    BicatSquare.mate_natural _ _ η _ ((isTransformation (B := B)).leftUnitorNat_natural η)).symm

/-- Tensoring with the unit is conjugation by the left unitors. -/
def tensorLeftUnit' (a b : B) :
    tensorLeft unit a b ⋙ postcomp (tensorObj unit a) (leftUnitor b).hom ≅
          precomp b (leftUnitor a).hom :=
  NatIso.ofComponents (fun g => leftUnitorNat g) fun η =>
    (isTransformation (B := B)).leftUnitorNat_natural η

end HomFunctor

end Canon
