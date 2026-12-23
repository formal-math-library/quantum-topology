import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Balanced bifunctors from monoidal functors on a product

Let `P : C × D ⥤ T` be monoidal, let `F : B ⥤ C` and `G : B ⥤ D` be monoidal, and let `θ` be a
monoidal natural isomorphism between the two composites `B ⥤ T` through the two factors. Moving
`F b` across by `θ` balances `P` over `B`, for the right action of `B` on `C` through `F` and the
left one on `D` through `G`.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]

/-- The constant functor at the tensor unit. -/
def constUnit : C ⥤ D := (Functor.const C).obj (𝟙_ D)

/-- The constant functor at the tensor unit is monoidal. -/
instance constUnit.monoidal : (constUnit C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ λ_ (𝟙_ D)
      μIso_hom_natural_left := fun _ _ ↦ by simp [constUnit]
      μIso_hom_natural_right := fun _ _ ↦ by simp [constUnit]
      associativity := fun _ _ _ ↦ by simp [constUnit, unitors_equal]
      left_unitality := fun _ ↦ by simp [constUnit]
      right_unitality := fun _ ↦ by simp [constUnit, unitors_equal] }

/-- The monoidal functor `c ↦ (c, 𝟙)` into a product. -/
abbrev inclLeft : C ⥤ C × D := (𝟭 C).prod' (constUnit C D)

/-- The monoidal functor `d ↦ (𝟙, d)` into a product. -/
abbrev inclRight : D ⥤ C × D := (constUnit D C).prod' (𝟭 D)

end

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B]
  (P : C × D ⥤ T) [P.Monoidal]

/-- An object in the image of a monoidal functor on a product is the tensor product of the images
of its two components. -/
def splitPair (c : C) (d : D) :
    P.obj (c, d) ≅ P.obj ((inclLeft C D).obj c) ⊗ P.obj ((inclRight C D).obj d) :=
  P.mapIso ((ρ_ c).symm.prod (λ_ d).symm) ≪≫
    (Functor.Monoidal.μIso P (c, 𝟙_ D) (𝟙_ C, d)).symm

variable {P} {F : B ⥤ C} [F.Monoidal] {G : B ⥤ D} [G.Monoidal]

section

variable {L : C ⥤ T} [L.Monoidal] {R : D ⥤ T} [R.Monoidal]

/-- Moving `F b` from a left factor to a right one by an isomorphism `F ⋙ L ≅ G ⋙ R`. -/
def middleCore (θ : F ⋙ L ≅ G ⋙ R) (c : C) (b : B) (d : D) :
    L.obj (c ⊗ F.obj b) ⊗ R.obj d ≅ L.obj c ⊗ R.obj (G.obj b ⊗ d) :=
  whiskerRightIso (Functor.Monoidal.μIso L c (F.obj b)).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (θ.app b) _ ≪≫ Functor.Monoidal.μIso R (G.obj b) d)

variable (θ : F ⋙ L ≅ G ⋙ R)

omit [MonoidalCategory B] [F.Monoidal] [G.Monoidal] in
/-- `middleCore` is natural in the object of `C`. -/
@[reassoc]
lemma middleCore_naturality_left {c c' : C} (f : c ⟶ c') (b : B) (d : D) :
    (L.map (f ▷ F.obj b) ⊗ₘ R.map (𝟙 d)) ≫ (middleCore θ c' b d).hom =
      (middleCore θ c b d).hom ≫ (L.map f ⊗ₘ R.map (𝟙 (G.obj b ⊗ d))) := by
  simp only [middleCore, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_inv, Category.assoc]
  erw [R.map_id, R.map_id]
  simp only [tensorHom_id]
  have e : L.map (f ▷ F.obj b) ≫ δ L c' (F.obj b) = δ L c (F.obj b) ≫ L.map f ▷ L.obj (F.obj b) :=
    (δ_natural_left L f _).symm
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange]

omit [MonoidalCategory B] [F.Monoidal] [G.Monoidal] in
/-- `middleCore` is natural in the object of `B`. -/
@[reassoc]
lemma middleCore_naturality_middle (c : C) {b b' : B} (g : b ⟶ b') (d : D) :
    (L.map (c ◁ F.map g) ⊗ₘ R.map (𝟙 d)) ≫ (middleCore θ c b' d).hom =
      (middleCore θ c b d).hom ≫ (L.map (𝟙 c) ⊗ₘ R.map (G.map g ▷ d)) := by
  have h := θ.hom.naturality g
  dsimp at h
  simp [middleCore, ← comp_whiskerRight_assoc, ← δ_natural_right]
  simp [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc, h]

omit [MonoidalCategory B] [F.Monoidal] [G.Monoidal] in
/-- `middleCore` is natural in the object of `D`. -/
@[reassoc]
lemma middleCore_naturality_right (c : C) (b : B) {d d' : D} (h : d ⟶ d') :
    (L.map (𝟙 (c ⊗ F.obj b)) ⊗ₘ R.map h) ≫ (middleCore θ c b d').hom =
      (middleCore θ c b d).hom ≫ (L.map (𝟙 c) ⊗ₘ R.map (G.obj b ◁ h)) := by
  simp [middleCore, whisker_exchange_assoc]
  simp [← MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]

/-- Moving a tensor product across at once, or one factor after the other, agree. -/
lemma middleCore_pentagon [NatTrans.IsMonoidal θ.hom] (c : C) (b b' : B) (d : D) :
    (middleCore θ c (b ⊗ b') d).hom ≫
        (L.map (𝟙 c) ⊗ₘ R.map (δ G b b' ▷ d ≫ (α_ (G.obj b) (G.obj b') d).hom)) =
      (L.map (c ◁ δ F b b' ≫ (α_ c (F.obj b) (F.obj b')).inv) ⊗ₘ R.map (𝟙 d)) ≫
        (middleCore θ (c ⊗ F.obj b) b' d).hom ≫ (middleCore θ c b (G.obj b' ⊗ d)).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) b b'
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj] at h
  have e : θ.hom.app (b ⊗ b') = L.map (δ F b b') ≫ δ L (F.obj b) (F.obj b') ≫
      (θ.hom.app b ⊗ₘ θ.hom.app b') ≫ μ R (G.obj b) (G.obj b') ≫ R.map (μ G b b') := by
    rw [← h]; simp [← Functor.map_comp_assoc]
  simp only [middleCore, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Iso.app_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, e]
  have k : R.map (μ G b b' ▷ d) ≫ R.map (δ G b b' ▷ d) = 𝟙 _ := by
    simp [← Functor.map_comp, ← comp_whiskerRight]
  have a := Functor.LaxMonoidal.associativity (F := R) (G.obj b) (G.obj b') d
  have o : L.map (α_ c (F.obj b) (F.obj b')).inv ≫ δ L (c ⊗ F.obj b) (F.obj b') ≫
      δ L c (F.obj b) ▷ L.obj (F.obj b') =
      δ L c (F.obj b ⊗ F.obj b') ≫ L.obj c ◁ δ L (F.obj b) (F.obj b') ≫
        (α_ (L.obj c) (L.obj (F.obj b)) (L.obj (F.obj b'))).inv := by
    simp
  simp [tensorHom_def]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    reassoc_of% k, a]
  rw [whisker_exchange_assoc (δ L c (F.obj b))]
  have e₁ : δ L c (F.obj (b ⊗ b')) ≫ L.obj c ◁ L.map (δ F b b') =
      L.map (c ◁ δ F b b') ≫ δ L c (F.obj b ⊗ F.obj b') := by simp
  simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, reassoc_of% e₁]
  simp only [comp_whiskerRight, Category.assoc]
  simp
  have o' := congrArg (· ▷ R.obj d) o
  simp only [comp_whiskerRight] at o'
  rw [reassoc_of% o']
  simp only [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange_assoc]
  simp

/-- Moving the unit across is the unitors. -/
lemma middleCore_triangle [NatTrans.IsMonoidal θ.hom] (c : C) (d : D) :
    (middleCore θ c (𝟙_ B) d).hom ≫ (L.map (𝟙 c) ⊗ₘ R.map (η G ▷ d ≫ (λ_ d).hom)) =
      (L.map (c ◁ η F ≫ (ρ_ c).hom) ⊗ₘ R.map (𝟙 d)) := by
  have h := NatTrans.IsMonoidal.unit (τ := θ.hom)
  simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_obj] at h
  have e : θ.hom.app (𝟙_ B) = L.map (η F) ≫ η L ≫ ε R ≫ R.map (ε G) := by
    rw [← h]; simp [← Functor.map_comp_assoc]
  have k : R.map (ε G ▷ d) ≫ R.map (η G ▷ d) = 𝟙 _ := by
    simp [← Functor.map_comp, ← comp_whiskerRight]
  simp only [middleCore, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Iso.app_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, e]
  simp [tensorHom_def]
  simp only [← MonoidalCategory.whiskerLeft_comp, reassoc_of% k,
    ← Functor.LaxMonoidal.left_unitality]
  have e₁ : δ L c (F.obj (𝟙_ B)) ≫ L.obj c ◁ L.map (η F) =
      L.map (c ◁ η F) ≫ δ L c (𝟙_ C) := by simp
  simp only [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, reassoc_of% e₁]
  rw [Functor.Monoidal.map_rightUnitor]
  simp only [comp_whiskerRight, Category.assoc, triangle]

end

/-- Moving `F b` across a monoidal functor on a product by an isomorphism of the two composites
out of `B`. -/
def middleBalance (θ : F ⋙ inclLeft C D ⋙ P ≅ G ⋙ inclRight C D ⋙ P) (c : C) (b : B) (d : D) :
    P.obj (c ⊗ F.obj b, d) ≅ P.obj (c, G.obj b ⊗ d) :=
  splitPair P (c ⊗ F.obj b) d ≪≫ middleCore θ c b d ≪≫ (splitPair P c (G.obj b ⊗ d)).symm

variable (θ : F ⋙ inclLeft C D ⋙ P ≅ G ⋙ inclRight C D ⋙ P)

/-- The splitting into the images of the two components is natural. -/
@[reassoc]
lemma splitPair_hom_naturality {c c' : C} (f : c ⟶ c') {d d' : D} (g : d ⟶ d') :
    P.map (f ×ₘ g) ≫ (splitPair P c' d').hom =
      (splitPair P c d).hom ≫
        (P.map ((inclLeft C D).map f) ⊗ₘ P.map ((inclRight C D).map g)) := by
  simp [splitPair, constUnit, ← Functor.map_comp_assoc, δ_natural]

/-- The inverse of the splitting is natural. -/
@[reassoc]
lemma splitPair_inv_naturality {c c' : C} (f : c ⟶ c') {d d' : D} (g : d ⟶ d') :
    (P.map ((inclLeft C D).map f) ⊗ₘ P.map ((inclRight C D).map g)) ≫ (splitPair P c' d').inv =
      (splitPair P c d).inv ≫ P.map (f ×ₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, splitPair_hom_naturality, Iso.inv_hom_id_assoc]

omit [MonoidalCategory B] [F.Monoidal] [G.Monoidal] in
/-- The balancing is natural in the object of `C`. -/
lemma middleBalance_naturality_left {c c' : C} (f : c ⟶ c') (b : B) (d : D) :
    P.map ((f ▷ F.obj b) ×ₘ 𝟙 d) ≫ (middleBalance θ c' b d).hom =
      (middleBalance θ c b d).hom ≫ P.map (f ×ₘ 𝟙 (G.obj b ⊗ d)) := by
  have h₁ := middleCore_naturality_left θ f b d
  simp only [Functor.comp_map] at h₁
  simp only [middleBalance, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    splitPair_hom_naturality_assoc, reassoc_of% h₁, splitPair_inv_naturality]

omit [MonoidalCategory B] [F.Monoidal] [G.Monoidal] in
/-- The balancing is natural in the object of `B`. -/
lemma middleBalance_naturality_middle (c : C) {b b' : B} (g : b ⟶ b') (d : D) :
    P.map ((c ◁ F.map g) ×ₘ 𝟙 d) ≫ (middleBalance θ c b' d).hom =
      (middleBalance θ c b d).hom ≫ P.map (𝟙 c ×ₘ G.map g ▷ d) := by
  have h₁ := middleCore_naturality_middle θ c g d
  simp only [Functor.comp_map] at h₁
  simp only [middleBalance, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    splitPair_hom_naturality_assoc, reassoc_of% h₁, splitPair_inv_naturality]

omit [MonoidalCategory B] [F.Monoidal] [G.Monoidal] in
/-- The balancing is natural in the object of `D`. -/
lemma middleBalance_naturality_right (c : C) (b : B) {d d' : D} (h : d ⟶ d') :
    P.map (𝟙 (c ⊗ F.obj b) ×ₘ h) ≫ (middleBalance θ c b d').hom =
      (middleBalance θ c b d).hom ≫ P.map (𝟙 c ×ₘ G.obj b ◁ h) := by
  have h₁ := middleCore_naturality_right θ c b h
  simp only [Functor.comp_map] at h₁
  simp only [middleBalance, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    splitPair_hom_naturality_assoc, reassoc_of% h₁, splitPair_inv_naturality]

/-- The pentagon of the balancing. -/
lemma middleBalance_pentagon [NatTrans.IsMonoidal θ.hom] (c : C) (b b' : B) (d : D) :
    (middleBalance θ c (b ⊗ b') d).hom ≫
        P.map (𝟙 c ×ₘ (δ G b b' ▷ d ≫ (α_ (G.obj b) (G.obj b') d).hom)) =
      P.map ((c ◁ δ F b b' ≫ (α_ c (F.obj b) (F.obj b')).inv) ×ₘ 𝟙 d) ≫
        (middleBalance θ (c ⊗ F.obj b) b' d).hom ≫ (middleBalance θ c b (G.obj b' ⊗ d)).hom := by
  have h₁ := middleCore_pentagon θ c b b' d
  simp only [Functor.comp_map] at h₁
  simp only [middleBalance, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    splitPair_hom_naturality_assoc, Iso.inv_hom_id_assoc, ← splitPair_inv_naturality,
    reassoc_of% h₁]

/-- The triangle of the balancing. -/
lemma middleBalance_triangle [NatTrans.IsMonoidal θ.hom] (c : C) (d : D) :
    (middleBalance θ c (𝟙_ B) d).hom ≫ P.map (𝟙 c ×ₘ (η G ▷ d ≫ (λ_ d).hom)) =
      P.map ((c ◁ η F ≫ (ρ_ c).hom) ×ₘ 𝟙 d) := by
  have h₁ := middleCore_triangle θ c d
  simp only [Functor.comp_map] at h₁
  simp only [middleBalance, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← splitPair_inv_naturality, reassoc_of% h₁]
  exact (congrArg (_ ≫ ·) (splitPair_inv_naturality _ _)).trans (Iso.hom_inv_id_assoc _ _)

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive T] [Linear k T]

/-- A monoidal functor on a product, right exact linear in each variable, as a balanced functor
for the actions through `F` and `G`, balanced by a monoidal isomorphism of the composites. -/
def middleBalancedFunctor [NatTrans.IsMonoidal θ.hom]
    (h₁ : ∀ c, IsRightExactLinear k ((Functor.curry.obj P).obj c))
    (h₂ : ∀ d, IsRightExactLinear k ((Functor.curry.obj P).flip.obj d)) :
    letI := restrictRightAction F C
    letI := restrictLeftAction G D
    BalancedFunctor k B C D T :=
  letI := restrictRightAction F C
  letI := restrictLeftAction G D
  { toFunctor := Functor.curry.obj P
    rightExactLinear_left := h₁
    rightExactLinear_right := h₂
    balance := fun c b d ↦ middleBalance θ c b d
    balance_naturality_left := fun f b d ↦ middleBalance_naturality_left θ f b d
    balance_naturality_middle := fun c _ _ g d ↦ middleBalance_naturality_middle θ c g d
    balance_naturality_right := fun c b _ _ g ↦ middleBalance_naturality_right θ c b g
    pentagon := fun c b b' d ↦ middleBalance_pentagon θ c b b' d
    triangle := fun c d ↦ middleBalance_triangle θ c d }

end

end Canon
