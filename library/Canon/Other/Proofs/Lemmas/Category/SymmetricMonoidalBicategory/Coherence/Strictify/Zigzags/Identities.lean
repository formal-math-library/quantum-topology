import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Elbows
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.NaturalityMatched

/-!
# Identities in the squares of zigzags

The squares of tensor products with identities, read in front of a list, are the squares of the
structure cells: a letter beside a 1-morphism goes through by the square of the associator, and
between readings by identities rebracketing is the pentagonator. Inserted inverse equivalences
compose and pass through tensoring on the left.

## Main results

* `SymmetricMonoidalComputad.PathReading.isCompatible_tensor_id`, `isCompatible_id_tensor`.
* `SymmetricMonoidalBicategoryData.rebracketIso_id`, `tensor_id_equivalenceSquare`.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
open BicategoricalCoherence

universe w v u t g

namespace BicatSquare

variable {B : Type u} [Bicategory.{w, v} B] {x y m₀ m n n' : B}

/-- Two inserted inverse equivalences, the second the equivalence that ends the first composite,
are one. -/
theorem changeSides_comp_equivalenceSquare (α : x ≌ y) (F : x ⟶ m₀) (μ : m₀ ≌ m) (G : m₀ ⟶ n)
    (l : n ⟶ n') {F' : x ⟶ n} (p : F ≫ G ≅ F') :
    changeSides p
        (Iso.refl _ ≪⊗≫ whiskerLeftIso (α.inv ≫ F) (whiskerRightIso μ.unit.symm (G ≫ l)) ≪⊗≫
          whiskerLeftIso α.inv (whiskerRightIso p l) ≪⊗≫ Iso.refl _)
        (BicatSquare.comp (equivalenceSquare α F μ.hom) (equivalenceSquare μ G l)) =
      equivalenceSquare α F' l := by
  ext
  dsimp [equivalenceSquare, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
    bicategoricalIso]
  calc
    _ = 𝟙 _ ⊗≫ p.inv ▷ l ⊗≫ F ◁ μ.unit.hom ▷ (G ≫ l) ⊗≫
          (α.unit.hom ▷ ((F ≫ μ.hom ≫ μ.inv) ≫ (G ≫ l)) ≫
            (α.hom ≫ α.inv) ◁ (𝟙 _ ⊗≫ F ◁ μ.unit.inv ▷ (G ≫ l) ⊗≫ p.hom ▷ l)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ p.inv ▷ l ⊗≫ F ◁ (μ.unit.hom ≫ μ.unit.inv) ▷ (G ≫ l) ⊗≫ p.hom ▷ l ⊗≫
          α.unit.hom ▷ (F' ≫ l) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (p.inv ≫ p.hom) ▷ l ⊗≫ α.unit.hom ▷ (F' ≫ l) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- New sides on the tails of a composite of five collect to new sides of the composite. -/
theorem changeSides_comp₅ {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : B} {u₀ : a₀ ⟶ b₀}
    {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {u₄ : a₄ ⟶ b₄} {u₅ : a₅ ⟶ b₅}
    {f₁ : a₀ ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃} {f₄ : a₃ ⟶ a₄} {f₅ : a₄ ⟶ a₅}
    {g₁ : b₀ ⟶ b₁} {g₂ : b₁ ⟶ b₂} {g₃ : b₂ ⟶ b₃} {g₄ : b₃ ⟶ b₄} {g₅ : b₄ ⟶ b₅}
    {f₄' : a₃ ⟶ a₅} {f₃' : a₂ ⟶ a₅} {f₂' : a₁ ⟶ a₅} {f₁' : a₀ ⟶ a₅}
    {g₄' : b₃ ⟶ b₅} {g₃' : b₂ ⟶ b₅} {g₂' : b₁ ⟶ b₅} {g₁' : b₀ ⟶ b₅}
    (s₁ : BicatSquare u₀ u₁ f₁ g₁) (s₂ : BicatSquare u₁ u₂ f₂ g₂)
    (s₃ : BicatSquare u₂ u₃ f₃ g₃) (s₄ : BicatSquare u₃ u₄ f₄ g₄)
    (s₅ : BicatSquare u₄ u₅ f₅ g₅) (p₄ : f₄ ≫ f₅ ≅ f₄') (q₄ : g₄ ≫ g₅ ≅ g₄')
    (p₃ : f₃ ≫ f₄' ≅ f₃') (q₃ : g₃ ≫ g₄' ≅ g₃') (p₂ : f₂ ≫ f₃' ≅ f₂')
    (q₂ : g₂ ≫ g₃' ≅ g₂') (p₁ : f₁ ≫ f₂' ≅ f₁') (q₁ : g₁ ≫ g₂' ≅ g₁') :
    changeSides p₁ q₁ (BicatSquare.comp s₁ (changeSides p₂ q₂ (BicatSquare.comp s₂
        (changeSides p₃ q₃ (BicatSquare.comp s₃ (changeSides p₄ q₄
          (BicatSquare.comp s₄ s₅))))))) =
      changeSides (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ p₄ ≪≫ p₃) ≪≫ p₂) ≪≫ p₁)
        (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ q₄ ≪≫ q₃) ≪≫ q₂) ≪≫ q₁)
        (BicatSquare.comp s₁ (BicatSquare.comp s₂ (BicatSquare.comp s₃
          (BicatSquare.comp s₄ s₅)))) := by
  simp only [comp_changeSides_right, changeSides_changeSides]

/-- Squares natural along identities are equal. -/
theorem IsNatural.eq_of_id {x' y' : B} {u : x ⟶ y} {v : x' ⟶ y'} {f : x ⟶ x'} {g : y ⟶ y'}
    {s t : BicatSquare u v f g} (h : IsNatural s t (𝟙 f) (𝟙 g)) : s = t :=
  Iso.ext (by simpa [IsNatural] using h.symm)

end BicatSquare

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Tensoring a composite with identities on the left respects the removal of the identities. -/
theorem comp₃TensorLeft_identities (x : M) {a b : M} (f : a ⟶ b) {U : b ⟶ b} (u : U ≅ 𝟙 b) :
    (comp₃TensorLeft x f U (𝟙 b)).inv ≫
        tensorHom (𝟙 x) f ◁ (tensorHom₂ (𝟙 (𝟙 x)) u.hom ≫ (tensorId x b).hom) ▷
            tensorHom (𝟙 x) (𝟙 b) ≫
          tensorHom (𝟙 x) f ◁ ((λ_ _).hom ≫ (tensorId x b).hom) ≫ (ρ_ _).hom =
      tensorHom₂ (𝟙 (𝟙 x)) (f ◁ ((ρ_ U).hom ≫ u.hom) ≫ (ρ_ f).hom) := by
  have hr := fun {p q : M} (g : p ⟶ q) => compTensorLeft_comp_id x g
  have hn := fun {p q r : M} (g : p ⟶ q) {h h' : q ⟶ r} (η : h ⟶ h') =>
    HomFunctor.compTensorLeft_natural_right x g η
  have hr' : ∀ {p q : M} (g : p ⟶ q), (compTensorLeft x g (𝟙 q)).inv ≫
      tensorHom (𝟙 x) g ◁ (tensorId x q).hom ≫ (ρ_ _).hom =
      tensorHom₂ (𝟙 (𝟙 x)) (ρ_ g).hom := fun g => by
    rw [Iso.inv_comp_eq, ← hr g, whiskerLeft_hom_inv_assoc]
  have key : (compTensorLeft x U (𝟙 b)).inv ≫
      (tensorHom₂ (𝟙 (𝟙 x)) u.hom ≫ (tensorId x b).hom) ▷ tensorHom (𝟙 x) (𝟙 b) ≫
        (λ_ _).hom ≫ (tensorId x b).hom =
      tensorHom₂ (𝟙 (𝟙 x)) ((ρ_ U).hom ≫ u.hom) ≫ (tensorId x b).hom := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality,
      reassoc_of% (hr' U)]
    conv_rhs => rw [← Category.comp_id (𝟙 (𝟙 x)), HomFunctor.tensorHom₂_comp]
    simp
  have e : (comp₃TensorLeft x f U (𝟙 b)).inv =
      (compTensorLeft x f (U ≫ 𝟙 b)).inv ≫ _ ◁ (compTensorLeft x U (𝟙 b)).inv := rfl
  rw [e]
  simp only [Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc, key,
    Bicategory.whiskerLeft_comp, Category.assoc, Iso.inv_comp_eq]
  conv_rhs => rw [← Category.comp_id (𝟙 (𝟙 x)), HomFunctor.tensorHom₂_comp, ← Category.assoc,
    ← hn, Category.assoc, ← hr' f, Iso.hom_inv_id_assoc]

/-- The square of the associator at an identity in the third variable has identity sides. -/
theorem associatorNatThird_id (x y m : M) :
    associatorNatThird x y (𝟙 m) =
      BicatSquare.changeSides (tensorId (tensorObj x y) m).symm
        (tensorIso (Iso.refl _) (tensorId y m) ≪≫ tensorId x (tensorObj y m)).symm
        (BicatSquare.idSides (associator x y m).hom) := by
  ext
  rw [associatorNatThird, isTransformation.associatorNat_id']
  simp [whiskerLeftIso, whiskerRightIso]
  erw [← comp_whiskerRight_assoc, ← tensor.map₂_comp]
  simp
  erw [tensor.map₂_id]
  simp

/-- Identities between the two bracketings of four factors are removed. -/
theorem rebracket_identities {B : Type u} [Bicategory.{w, v} B] {p q r t m : B} {A : p ⟶ q}
    {α : q ⟶ r} {F : r ⟶ t} {α₂ : p ⟶ m} {β : m ⟶ t} {U V : t ⟶ t} {T : r ⟶ t} {W : m ⟶ m}
    (C : T ⟶ F ≫ U ≫ V) (π : A ≫ α ≫ F ⟶ α₂ ≫ β) (w' : W ≅ 𝟙 m) (u : U ≅ 𝟙 t) (v' : V ≅ 𝟙 t) :
    𝟙 (A ≫ α ≫ T ≫ 𝟙 t) ⊗≫ A ◁ α ◁ C ▷ 𝟙 t ⊗≫ π ▷ (U ≫ V ≫ 𝟙 t) ⊗≫
        α₂ ◁ (BicatSquare.changeSides w'.symm u.symm (BicatSquare.idSides β)).inv ▷ (V ≫ 𝟙 t) ⊗≫
        α₂ ◁ (w'.hom ▷ (β ≫ V ≫ 𝟙 t) ≫ (λ_ _).hom ≫ β ◁ ((ρ_ V).hom ≫ v'.hom) ≫ (ρ_ β).hom) =
      A ◁ α ◁ ((ρ_ T).hom ≫ C ≫ F ◁ u.hom ▷ V ≫ F ◁ ((λ_ V).hom ≫ v'.hom) ≫ (ρ_ F).hom) ≫ π := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ α ◁ C ⊗≫ π ▷ (U ≫ V) ⊗≫ α₂ ◁ β ◁ u.hom ▷ V ⊗≫
          α₂ ◁ (w'.inv ≫ w'.hom) ▷ (β ≫ V) ⊗≫ α₂ ◁ β ◁ v'.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ A ◁ α ◁ C ⊗≫ (π ▷ (U ≫ V) ≫ (α₂ ≫ β) ◁ (u.hom ▷ V ⊗≫ v'.hom)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Between readings by identities, rebracketing is the pentagonator. -/
theorem rebracketIso_id (x y z L : M) :
    rebracketIso (x := x) (y := y) (z := z) (L := L) (𝟙 _) (𝟙 _) (𝟙 _) ≪≫
        whiskerLeftIso (associator (tensorObj x y) z L).hom
          (whiskerRightIso (tensorId (tensorObj x y) (tensorObj z L)) _ ≪≫ λ_ _ ≪≫
            associatorReadingIso x y (tensorObj z L)) =
      whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _ ≪≫
        tensorIso (Iso.refl (𝟙 x)) (associatorReadingIso y z L))) ≪≫
        pentagonator x y z L := by
  have h := comp₃TensorLeft_identities x (associator y z L).hom (tensorId y (tensorObj z L))
  have h' : (tensorIso (Iso.refl (𝟙 x)) (associatorReadingIso y z L)).hom =
      tensorHom₂ (𝟙 (𝟙 x)) ((associator y z L).hom ◁
        ((ρ_ (tensorHom (𝟙 y) (𝟙 (tensorObj z L)))).hom ≫ (tensorId y (tensorObj z L)).hom) ≫
        (ρ_ (associator y z L).hom).hom) := rfl
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, h', ← h]
  refine Eq.trans ?_ (rebracket_identities (comp₃TensorLeft x (associator y z L).hom
    (tensorHom (𝟙 y) (𝟙 (tensorObj z L))) (𝟙 _)).inv (pentagonator x y z L).hom
    (tensorId (tensorObj x y) (tensorObj z L))
    (tensorIso (Iso.refl (𝟙 x)) (tensorId y (tensorObj z L)) ≪≫
      tensorId x (tensorObj y (tensorObj z L)))
    (tensorId x (tensorObj y (tensorObj z L))))
  dsimp only [rebracketIso, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso]
  rw [associatorNatThird_id]
  generalize comp₃TensorLeft x (associator y z L).hom
    (tensorHom (𝟙 y) (𝟙 (tensorObj z L))) (𝟙 (tensorObj y (tensorObj z L))) = C
  generalize tensorIso (Iso.refl (𝟙 x)) (tensorId y (tensorObj z L)) ≪≫
    tensorId x (tensorObj y (tensorObj z L)) = u
  dsimp [associatorReadingIso, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- An inserted inverse equivalence, tensored on the left, is the inserted inverse of the tensored
equivalence. -/
theorem tensor_id_equivalenceSquare (x : M) {p q r t : M} (α : p ≌ q) (F : p ⟶ r) (l : r ⟶ t) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (BicatSquare.equivalenceSquare α F l)).hom =
      𝟙 _ ⊗≫ (WeakInverse.tensorLeft x (.ofEquivalence α)).unit.hom ▷
          (tensorHom (𝟙 x) F ≫ tensorHom (𝟙 x) l) ⊗≫
        tensorHom (𝟙 x) α.hom ◁ (comp₃TensorLeft x α.inv F l).hom := by
  have hT : (tensorIso (BicatSquare.id (𝟙 x)) (BicatSquare.equivalenceSquare α F l)).hom =
      tensorHom₂ (ρ_ (𝟙 x)).hom (𝟙 (F ≫ l)) ≫
        tensorHom₂ (𝟙 (𝟙 x)) (BicatSquare.equivalenceSquare α F l).hom ≫
          tensorHom₂ (λ_ (𝟙 x)).inv (𝟙 _) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  rw [← unitors_equal] at hT
  have hE : tensorHom₂ (𝟙 (𝟙 x)) (BicatSquare.equivalenceSquare α F l).hom =
      tensorHom₂ (𝟙 (𝟙 x)) (λ_ (F ≫ l)).inv ≫ tensorHom₂ (𝟙 (𝟙 x)) (α.unit.hom ▷ (F ≫ l)) ≫
        tensorHom₂ (𝟙 (𝟙 x)) (α_ α.hom α.inv (F ≫ l)).hom := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, Category.comp_id,
      Category.comp_id]
    rfl
  calc
    _ = (compTensorLeft x F l).hom ≫
          tensorHom₂ (𝟙 (𝟙 x)) (BicatSquare.equivalenceSquare α F l).hom ≫
            (compTensorLeft x α.hom (α.inv ≫ F ≫ l)).inv := by
      simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, hT, Iso.symm_hom]
      rfl
    _ = _ := by
      have h₁ := compTensorLeft_assoc x α.hom α.inv (F ≫ l)
      have h₂ := HomFunctor.compTensorLeft_natural_left x α.unit.hom (F ≫ l)
      have h₃ := compTensorLeft_id_comp x (F ≫ l)
      have h : tensorHom₂ (𝟙 (𝟙 x)) (λ_ (F ≫ l)).inv ≫
          tensorHom₂ (𝟙 (𝟙 x)) (α.unit.hom ▷ (F ≫ l)) ≫
            tensorHom₂ (𝟙 (𝟙 x)) (α_ α.hom α.inv (F ≫ l)).hom ≫
              (compTensorLeft x α.hom (α.inv ≫ F ≫ l)).inv =
          (λ_ _).inv ≫ (WeakInverse.tensorLeft x (.ofEquivalence α)).unit.hom ▷
              tensorHom (𝟙 x) (F ≫ l) ≫ (α_ _ _ _).hom ≫
            tensorHom (𝟙 x) α.hom ◁ (compTensorLeft x α.inv (F ≫ l)).hom := by
        rw [← cancel_mono (compTensorLeft x α.hom (α.inv ≫ F ≫ l)).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← h₁]
        rw [show (WeakInverse.tensorLeft x (.ofEquivalence α)).unit.hom =
          (tensorId x p).inv ≫ tensorHom₂ (𝟙 (𝟙 x)) α.unit.hom ≫
            (compTensorLeft x α.hom α.inv).inv from rfl]
        simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
        erw [reassoc_of% h₂]
        rw [Iso.eq_inv_comp, ← h₃]
        simp only [Category.assoc]
        have hl : tensorHom₂ (𝟙 (𝟙 x)) (λ_ (F ≫ l)).hom ≫
            tensorHom₂ (𝟙 (𝟙 x)) (λ_ (F ≫ l)).inv = 𝟙 _ := by
          rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Iso.hom_inv_id,
            HomFunctor.tensorHom₂_id]
        rw [reassoc_of% hl]
      rw [hE]
      simp only [Category.assoc]
      rw [h]
      change _ = 𝟙 _ ⊗≫ (WeakInverse.tensorLeft x (.ofEquivalence α)).unit.hom ▷
          (tensorHom (𝟙 x) F ≫ tensorHom (𝟙 x) l) ⊗≫
        tensorHom (𝟙 x) α.hom ◁ (tensorHom (𝟙 x) α.inv ◁ (compTensorLeft x F l).hom ≫
          (compTensorLeft x α.inv (F ≫ l)).hom)
      generalize (WeakInverse.tensorLeft x (.ofEquivalence α)).unit = η
      generalize compTensorLeft x F l = C
      generalize compTensorLeft x α.inv (F ≫ l) = C'
      calc _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ C.hom ≫ η.hom ▷ tensorHom (𝟙 x) (F ≫ l)) ⊗≫
            tensorHom (𝟙 x) α.hom ◁ C'.hom := by bicategory
        _ = _ := by rw [whisker_exchange]; bicategory

/-- Inverse squares of compatible squares are compatible. -/
theorem isCompatible_inverseSquare {x y L N : M} {f : x ⟶ y} {g : y ⟶ x} (i : WeakInverse f g)
    {u u' : tensorObj x L ⟶ N} {v v' : tensorObj y L ⟶ N} {P : u ≅ u'} {Q : v ≅ v'}
    {s : BicatSquare u v (tensorHom f (𝟙 L)) (𝟙 N)}
    {t : BicatSquare u' v' (tensorHom f (𝟙 L)) (𝟙 N)} (h : BicatSquare.IsCompatible s t P Q) :
    BicatSquare.IsCompatible (inverseSquare i s) (inverseSquare i t) Q P := by
  simp only [BicatSquare.IsCompatible] at h ⊢
  unfold inverseSquare
  generalize WeakInverse.counit (i.tensorRight L) = κ
  dsimp [whiskerLeftIso, whiskerRightIso]
  have h' : P.hom ≫ (ρ_ u').inv ≫ t.inv = ((ρ_ u).inv ≫ s.inv) ≫ tensorHom f (𝟙 L) ◁ Q.hom := by
    rw [← cancel_mono t.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
    rw [rightUnitor_inv_naturality]
  calc
    _ = 𝟙 _ ⊗≫ tensorHom g (𝟙 L) ◁ (P.hom ≫ (ρ_ u').inv ≫ t.inv) ⊗≫ κ.hom ▷ v' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ tensorHom g (𝟙 L) ◁ ((ρ_ u).inv ≫ s.inv) ⊗≫
          ((tensorHom g (𝟙 L) ≫ tensorHom f (𝟙 L)) ◁ Q.hom ≫ κ.hom ▷ v') ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The reading of a letter behind a word, with the identity of the letter removed. -/
def readingBesideIso (x k z : M) {m : M} (K : tensorObj x (tensorObj k z) ⟶ m) :
    (associator x k z).hom ≫ tensorHom (𝟙 x) (𝟙 (tensorObj k z)) ≫ K ≅
      (associator x k z).hom ≫ K :=
  whiskerLeftIso _ (whiskerRightIso (tensorId x (tensorObj k z)) K ≪≫ λ_ K)

/-- The reading of a word behind a letter, with the identity of the letter removed. -/
def readingAfterIso (k y z : M) {m : M} (K : tensorObj y z ⟶ m) :
    (associator k y z).hom ≫ tensorHom (𝟙 k) K ≫ 𝟙 _ ≅
      (associator k y z).hom ≫ tensorHom (𝟙 k) K :=
  whiskerLeftIso _ (ρ_ _)

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.PathReading

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {x x' : Word O} {f : x.eval obj ⟶ x'.eval obj}

/-- An identity read in front of a path is the slide of the path. -/
theorem tensorPathSquare_id (x : Word O) {m m' : List O} (q : Layers G m m') :
    LayerReading.tensorPathSquare ((id (G := G) (layerHom := layerHom) x).square m) q =
      x.slide obj layerHom q := by
  change BicatSquare.changeSides _
    (Layers.evalAppend obj layerHom (Layers.nil (x.flatten m)) (x.liftLayers q)).symm
    (BicatSquare.comp
    (BicatSquare.changeSides (tensorId (x.eval obj) (nest obj m)).symm
      (Iso.refl (𝟙 (nest obj (x.flatten m)))) (BicatSquare.idSides (x.reading obj m)))
    (x.slide obj layerHom q)) = _
  rw [BicatSquare.comp_changeSides_left, BicatSquare.idSides_comp,
      BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides]
  conv_rhs => rw [← BicatSquare.changeSides_refl (x.slide obj layerHom q)]
  congr 1
  · ext
    have hl : (tensorId (x.eval obj) (nest obj m)).inv ▷ tensorHom (𝟙 (x.eval obj))
        (q.eval obj layerHom) ≫ (tensorComp (𝟙 (x.eval obj)) (𝟙 (nest obj m)) (𝟙 (x.eval obj))
          (q.eval obj layerHom)).hom ≫
        tensorHom₂ (λ_ (𝟙 (x.eval obj))).hom (λ_ (q.eval obj layerHom)).hom = (λ_ _).hom := by
      rw [show tensorHom₂ (λ_ (𝟙 (x.eval obj))).hom (λ_ (q.eval obj layerHom)).hom =
          SymmetricMonoidalBicategoryData.tensor.map₂
        (λ_ (Prod.mkHom (𝟙 (x.eval obj)) (q.eval obj layerHom) :
          (x.eval obj, nest obj m) ⟶ (x.eval obj, nest obj m'))).hom from rfl,
        SymmetricMonoidalBicategoryData.tensor.map₂_left_unitor]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom]
    rw [Iso.inv_comp_eq, Category.comp_id]
    rw [unitors_equal] at hl
    exact hl
  · ext
    simp [Layers.evalAppend]

/-- A letter behind a 1-morphism goes through by the square of the associator. -/
theorem isCompatible_tensor_id (r : PathReading obj G layerHom x x' f) (k : O) (l : List O) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorNat f (𝟙 (obj k)) (𝟙 (nest obj l)))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id f)
            ((id (G := G) (layerHom := layerHom) (.of k)).square l))
          (r.square (k :: l))))
      (BicatSquare.paste (associatorNatFirst f (obj k) (nest obj l)) (r.square (k :: l)))
      (readingBesideIso (x.eval obj) (obj k) (nest obj l) (x.reading obj (k :: l)))
      (readingBesideIso (x'.eval obj) (obj k) (nest obj l) (x'.reading obj (k :: l))) := by
  let q := tensorIso (Iso.refl f) (tensorId (obj k) (nest obj l))
  have e : BicatSquare.changeSides (tensorIso (Iso.refl f) (tensorId (obj k) (nest obj l)).symm)
      (Iso.refl _) (BicatSquare.id (tensorHom f (𝟙 (tensorObj (obj k) (nest obj l))))) =
      BicatSquare.changeSides (Iso.refl _) q
        (BicatSquare.id (tensorHom f (tensorHom (𝟙 (obj k)) (𝟙 (nest obj l))))) := by
    rw [show tensorIso (Iso.refl f) (tensorId (obj k) (nest obj l)).symm = q.symm from rfl,
      ← BicatSquare.changeSides_id_same q, BicatSquare.changeSides_changeSides, Iso.self_symm_id,
      Iso.trans_refl]
  have e' : associatorNatFirst f (obj k) (nest obj l) = BicatSquare.changeSides (Iso.refl _) q
      (associatorNat f (𝟙 (obj k)) (𝟙 (nest obj l))) := by
    ext
    simp [q]
  have ht : BicatSquare.tensor (BicatSquare.id f)
      ((id (G := G) (layerHom := layerHom) (.of k)).square l) =
      BicatSquare.changeSides (tensorIso (Iso.refl f) (tensorId (obj k) (nest obj l)).symm)
        (Iso.refl _)
        (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.id (𝟙 (nest obj (k :: l))))) := by
    change BicatSquare.tensor _ (BicatSquare.changeSides (tensorId (obj k) (nest obj l)).symm
      (Iso.refl (𝟙 (nest obj (k :: l)))) (BicatSquare.idSides (𝟙 (nest obj (k :: l))))) = _
    rw [BicatSquare.tensor_id_changeSides, tensorIso_refl, BicatSquare.id_id]
  rw [ht, e']
  have h₁ := ((BicatSquare.isCompatible_tensor_id f (𝟙 (nest obj (k :: l)))).changeSides
    (tensorIso (Iso.refl f) (tensorId (obj k) (nest obj l)).symm) (Iso.refl _)).pasteRight
      (r.square (k :: l))
  rw [e] at h₁
  have h₂ := (BicatSquare.isCompatible_paste_id
    (associatorNat f (𝟙 (obj k)) (𝟙 (nest obj l)))).changeSides (Iso.refl _) q
  rw [← BicatSquare.paste_changeSides (q := Iso.refl _)] at h₂
  rw [BicatSquare.changeSides_refl (associatorNat f (𝟙 (obj k)) (𝟙 (nest obj l)))] at h₂
  have h := (h₁.pasteLeft (associatorNat f (𝟙 (obj k)) (𝟙 (nest obj l)))).trans
    ((BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans (h₂.pasteRight (r.square (k :: l))))
  have hP : ∀ (z : M) {m : M} (K : tensorObj z (tensorObj (obj k) (nest obj l)) ⟶ m),
      readingBesideIso z (obj k) (nest obj l) K =
        whiskerLeftIso (associator z (obj k) (nest obj l)).hom
            (whiskerRightIso (tensorId z (tensorObj (obj k) (nest obj l))) K) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ _) K := fun z {m} K => by
    ext
    simp [readingBesideIso, whiskerLeftIso, whiskerRightIso]
  rw [hP, hP]
  exact h

/-- A letter in front of a 1-morphism goes through by the square of the associator. -/
theorem isCompatible_id_tensor (r : PathReading obj G layerHom x x' f) (k : O) (l : List O) :
    BicatSquare.IsCompatible
      (((id (G := G) (layerHom := layerHom) (.of k)).tensor r).square l)
      (BicatSquare.paste (associatorNat (𝟙 (obj k)) f (𝟙 (nest obj l)))
        (BicatSquare.changeSides (Iso.refl _) (Layers.evalLift obj layerHom k (r.path l)).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 (obj k))) (r.square l))))
      (readingAfterIso (obj k) (x.eval obj) (nest obj l) (x.reading obj l))
      (readingAfterIso (obj k) (x'.eval obj) (nest obj l) (x'.reading obj l)) := by
  have h := ((BicatSquare.isCompatible_paste_id (BicatSquare.tensor (BicatSquare.id (𝟙 (obj k)))
    (r.square l))).changeSides (Iso.refl _) (Layers.evalLift obj layerHom k (r.path l)).symm)
  rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl] at h
  change BicatSquare.IsCompatible
    (BicatSquare.paste (associatorNat (𝟙 (obj k)) f (𝟙 (nest obj l)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 (obj k))) (r.square l))
        (LayerReading.tensorPathSquare
          ((id (G := G) (layerHom := layerHom) (.of k)).square (x.flatten l)) (r.path l))))
    _ _ _
  rw [tensorPathSquare_id (.of k) (r.path l)]
  exact h.pasteLeft _

/-- The square of an associator of letters is the pentagonator. -/
theorem isCompatible_assoc (x y z : O) (l : List O) :
    BicatSquare.IsCompatible
      ((assoc (G := G) (layerHom := layerHom) (.of x) (.of y) (.of z)).square l)
      (pentagonator (obj x) (obj y) (obj z) (nest obj l) ≪≫ (ρ_ _).symm)
      (whiskerLeftIso _ (whiskerRightIso (tensorId (tensorObj (obj x) (obj y)) _) _ ≪≫ λ_ _ ≪≫
        associatorReadingIso (obj x) (obj y) (nest obj (z :: l))))
      (whiskerLeftIso _ (ρ_ _ ≪≫
        tensorIso (Iso.refl _) (associatorReadingIso (obj y) (obj z) (nest obj l)))) := by
  have h := congrArg Iso.hom (rebracketIso_id (obj x) (obj y) (obj z) (nest obj l))
  simp only [Iso.trans_hom, whiskerLeftIso_hom] at h
  simp only [BicatSquare.IsCompatible]
  refine (Eq.trans (Category.assoc _ _ _).symm ((congrArg (· ≫ (ρ_ _).inv) h.symm).trans ?_))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg _ (rightUnitor_inv_naturality _)

variable {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

variable (obj e c) in
/-- The square of a coevaluation followed by the swap of its letters, without identities. -/
def coevSwapSquare (l : List O) :=
  BicatSquare.changeSides (compTensorRight c (braiding (obj a) (obj b)) (nest obj l))
    (Layers.evalAppend obj (ElbowLayer.eval obj e c)
      (Layers.single (.of (.coev l))) (Layers.single (.swap a b l))).symm
    (BicatSquare.comp
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
          (tensorHom c (𝟙 (nest obj l))) (associator (obj a) (obj b) (nest obj l)).hom))
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (swapHeadSquare (obj a) (obj b) (nest obj l))))

/-- A coevaluation followed by the swap of its letters reads as its square without identities. -/
theorem isCompatible_coev_comp_swap (l : List O) :
    BicatSquare.IsCompatible (((coev obj e c).comp (swap a b)).square l)
      (coevSwapSquare obj e c l) (Iso.refl _)
      (associatorReadingIso (obj b) (obj a) (nest obj l)) := by
  have h := ((BicatSquare.isCompatible_changeEnds (Iso.refl _)
      (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
          (tensorHom c (𝟙 (nest obj l))) (associator (obj a) (obj b) (nest obj l)).hom))).symm.comp
    (BicatSquare.isCompatible_changeEnds
      (associatorReadingIso (obj a) (obj b) (nest obj l)).symm
      (associatorReadingIso (obj b) (obj a) (nest obj l)).symm
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (swapHeadSquare (obj a) (obj b) (nest obj l)))).symm).changeSides
      (compTensorRight c (braiding (obj a) (obj b)) (nest obj l))
      (Layers.evalAppend obj (ElbowLayer.eval obj e c)
        (Layers.single (.of (.coev l))) (Layers.single (.swap a b l))).symm
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mpr h <;> ext <;> simp

/-- A coevaluation followed by the swap of its letters inserts the inverse of a left unitor, up
to turning the coevaluation. -/
theorem coevSwapSquare_eq (l : List O) :
    coevSwapSquare obj e c l =
      BicatSquare.changeSides (Iso.refl _)
        ((coevHeadTurn c (nest obj l)).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm)
        (BicatSquare.equivalenceSquare (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
          (tensorHom (c ≫ braiding (obj a) (obj b)) (𝟙 (nest obj l)))
          (associator (obj b) (obj a) (nest obj l)).hom) := by
  rw [coevSwapSquare, BicatSquare.comp_changeSides, BicatSquare.changeSides_changeSides]
  refine Eq.trans ?_ (congrArg (BicatSquare.changeSides (Iso.refl _) _)
    (BicatSquare.changeSides_comp_equivalenceSquare
      (SymmetricMonoidalBicategoryData.leftUnitor (nest obj l))
      (tensorHom c (𝟙 (nest obj l))) (associator (obj a) (obj b) (nest obj l))
      (tensorHom (braiding (obj a) (obj b)) (𝟙 (nest obj l)))
      (associator (obj b) (obj a) (nest obj l)).hom
      (compTensorRight c (braiding (obj a) (obj b)) (nest obj l))))
  rw [BicatSquare.changeSides_changeSides]
  congr 1
  · ext
    simp
  · ext
    change _ = (coevHeadTurn c (nest obj l)).hom ≫ (coevHeadTurn c (nest obj l)).inv ≫ _
    rw [Iso.hom_inv_id_assoc]
    dsimp [Layers.single, Layers.eval, Layer.eval, Layers.evalAppend, whiskerLeftIso,
      whiskerRightIso]
    bicategory

end SymmetricMonoidalComputad.PathReading

end Canon
