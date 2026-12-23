/-
Graded classes of morphisms closed under the operations of a ribbon category, and the values of
coloured tangles.
-/
import Canon.Lemmas.Tangle.Coloured.Value
import Canon.Lemmas.Pivotal.Twist
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# The values of coloured tangles lie in degree zero

A grading of a ribbon category by an additive monoid is a family of classes of morphisms in
which composition and tensor product add the degrees, which is closed under sums, and whose class
of degree zero holds the structure morphisms.  The value of a coloured class of framed tangles
has degree zero: the evaluation in the additive envelope is built from structure morphisms.

## Main definitions

* `TangleB.RibbonCat.IsRibbonGrading θ P`: the classes `P a` are a grading.

## Main results

* `TangleB.RibbonCat.IsRibbonGrading.cval_mem`: values of coloured tangles have degree zero.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

universe w v u

noncomputable section

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

/-- The classes `P a` of morphisms are a **grading** of the ribbon category: degrees add in
composites and tensor products, each class is closed under sums and holds the zero morphisms,
and the structure morphisms and the components of the twist have degree zero. -/
structure IsRibbonGrading {M : Type w} [AddMonoid M] (θ : 𝟭 C ≅ 𝟭 C)
    (P : M → MorphismProperty C) : Prop where
  /-- Identifications have degree zero. -/
  eqToHom_mem : ∀ {X Y : C} (h : X = Y), P 0 (eqToHom h)
  /-- Degrees add in composites. -/
  comp : ∀ {a b : M} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, P a f → P b g → P (a + b) (f ≫ g)
  /-- Degrees add in tensor products. -/
  tensor : ∀ {a b : M} {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'},
    P a f → P b g → P (a + b) (f ⊗ₘ g)
  /-- Zero morphisms have every degree. -/
  zero : ∀ (a : M) (X Y : C), P a (0 : X ⟶ Y)
  /-- Sums keep the degree. -/
  add : ∀ {a : M} {X Y : C} {f g : X ⟶ Y}, P a f → P a g → P a (f + g)
  /-- The associators have degree zero. -/
  associator : ∀ X Y Z : C, P 0 (α_ X Y Z).hom ∧ P 0 (α_ X Y Z).inv
  /-- The left unitors have degree zero. -/
  leftUnitor : ∀ X : C, P 0 (λ_ X).hom ∧ P 0 (λ_ X).inv
  /-- The right unitors have degree zero. -/
  rightUnitor : ∀ X : C, P 0 (ρ_ X).hom ∧ P 0 (ρ_ X).inv
  /-- The crossings have degree zero. -/
  braiding : ∀ X Y : C, P 0 (β_ X Y).hom ∧ P 0 (β_ X Y).inv
  /-- The turns have degree zero. -/
  pairing : ∀ X : C, P 0 (η_ X (Xᘁ : C)) ∧ P 0 (ε_ X (Xᘁ : C))
  /-- The twist has degree zero. -/
  twist : ∀ X : C, P 0 (θ.hom.app X) ∧ P 0 (θ.inv.app X)

/-- All entries of a morphism of the additive envelope lie in a class. -/
def EntriesIn (Q : MorphismProperty C) {A B : Mat_ C} (f : A ⟶ B) : Prop :=
  ∀ i j, Q (f i j)

namespace IsRibbonGrading

variable {M : Type w} [AddMonoid M] {θ : 𝟭 C ≅ 𝟭 C} {P : M → MorphismProperty C}
  (h : IsRibbonGrading θ P)

include h

omit [MonoidalPreadditive C] in
/-- Identities have degree zero. -/
theorem id_mem (X : C) : P 0 (𝟙 X) := eqToHom_refl X rfl ▸ h.eqToHom_mem rfl

omit [MonoidalPreadditive C] in
/-- A morphism of degree zero does not change the degree on the left. -/
theorem comp_zero_left {a : M} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : P 0 f) (hg : P a g) :
    P a (f ≫ g) := zero_add a ▸ h.comp hf hg

omit [MonoidalPreadditive C] in
/-- A morphism of degree zero does not change the degree on the right. -/
theorem comp_zero_right {a : M} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : P a f) (hg : P 0 g) :
    P a (f ≫ g) := add_zero a ▸ h.comp hf hg

omit [MonoidalPreadditive C] in
/-- Whiskering on the left keeps the degree. -/
theorem whiskerLeft_mem {a : M} (X : C) {Y Z : C} {f : Y ⟶ Z} (hf : P a f) : P a (X ◁ f) := by
  rw [← id_tensorHom]
  exact zero_add a ▸ h.tensor (h.id_mem X) hf

omit [MonoidalPreadditive C] in
/-- Whiskering on the right keeps the degree. -/
theorem whiskerRight_mem {a : M} {Y Z : C} {f : Y ⟶ Z} (hf : P a f) (X : C) : P a (f ▷ X) := by
  rw [← tensorHom_id]
  exact add_zero a ▸ h.tensor hf (h.id_mem X)

omit [MonoidalPreadditive C] in
/-- The pairing of each sign in a valuation has degree zero. -/
theorem valuation_pairing_mem (X : C) (s : Bool) :
    P 0 (@ExactPairing.coevaluation C _ _ (valuationObj X s) (valuationObj X (!s))
        ((valuation θ X).pairing s)) ∧
      P 0 (@ExactPairing.evaluation C _ _ (valuationObj X s) (valuationObj X (!s))
        ((valuation θ X).pairing s)) := by
  cases s
  · refine ⟨?_, ?_⟩
    · change P 0 (@ExactPairing.coevaluation C _ _ (Xᘁ : C) X
        (Pivotal.twistedSwap X (Xᘁ : C) (θ.app X)))
      rw [Pivotal.twistedSwap_coevaluation]
      exact h.comp_zero_left (h.comp_zero_left (h.pairing X).1 (h.braiding _ _).2)
        (h.whiskerLeft_mem _ (h.twist X).2)
    · change P 0 (@ExactPairing.evaluation C _ _ (Xᘁ : C) X
        (Pivotal.twistedSwap X (Xᘁ : C) (θ.app X)))
      rw [Pivotal.twistedSwap_evaluation, Pivotal.swapEvaluation]
      exact h.comp_zero_left (h.whiskerRight_mem (h.twist X).1 _)
        (h.comp_zero_left (h.braiding _ _).1 (h.pairing X).2)
  · exact h.pairing X

/-! ### The additive envelope -/

omit [MonoidalPreadditive C] in
/-- A sum of morphisms of one degree has that degree. -/
theorem sum_mem {a : M} {ι : Type} {X Y : C} (s : Finset ι) (f : ι → (X ⟶ Y))
    (hf : ∀ i ∈ s, P a (f i)) : P a (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun z => P a z) (fun _ _ => h.add) (h.zero a X Y) hf

omit [MonoidalPreadditive C] in
/-- Composites of matrices of degree zero have degree zero. -/
theorem entries_comp {A B D : Mat_ C} {f : A ⟶ B} {g : B ⟶ D} (hf : EntriesIn (P 0) f)
    (hg : EntriesIn (P 0) g) : EntriesIn (P 0) (f ≫ g) := fun i k => by
  rw [Mat_.comp_apply]
  exact h.sum_mem _ _ fun j _ => h.comp_zero_left (hf i j) (hg j k)

omit [MonoidalPreadditive C] in
/-- The identities of the additive envelope have entries of degree zero. -/
theorem entries_id (A : Mat_ C) : EntriesIn (P 0) (𝟙 A) := fun i j => by
  rw [Mat_.id_def]
  dsimp only
  split_ifs with hij
  · exact h.eqToHom_mem _
  · exact h.zero _ _ _

omit [MonoidalPreadditive C] in
/-- A monomial matrix of morphisms of degree zero has degree zero. -/
theorem entries_mono {A B : Mat_ C} (e : A.ι → B.ι) (φ : ∀ i, A.X i ⟶ B.X (e i))
    (hφ : ∀ i, P 0 (φ i)) : EntriesIn (P 0) (Mat_.mono e φ) := fun i j => by
  by_cases he : e i = j
  · rw [Mat_.mono_apply_of_eq e φ he]
    exact h.comp_zero_left (hφ i) (h.eqToHom_mem _)
  · rw [Mat_.mono_apply_of_ne e φ he]
    exact h.zero _ _ _

omit [MonoidalPreadditive C] in
/-- Whiskering a matrix on the left keeps the degree zero. -/
theorem entries_whiskerLeft (A : Mat_ C) {B D : Mat_ C} {f : B ⟶ D} (hf : EntriesIn (P 0) f) :
    EntriesIn (P 0) (A ◁ f) := fun p q =>
  zero_add (0 : M) ▸ h.tensor (h.entries_id A p.1 q.1) (hf p.2 q.2)

omit [MonoidalPreadditive C] in
/-- Whiskering a matrix on the right keeps the degree zero. -/
theorem entries_whiskerRight {B D : Mat_ C} {f : B ⟶ D} (hf : EntriesIn (P 0) f) (A : Mat_ C) :
    EntriesIn (P 0) (f ▷ A) := fun p q =>
  zero_add (0 : M) ▸ h.tensor (hf p.1 q.1) (h.entries_id A p.2 q.2)

omit [MonoidalPreadditive C] in
/-- An identification of families has degree zero. -/
theorem entries_eqToHom {A B : Mat_ C} (e : A = B) : EntriesIn (P 0) (eqToHom e) := by
  subst e
  exact h.entries_id A

/-- The comparisons of list tensor products have degree zero. -/
theorem entries_appIso {L : Type*} (o : L → Mat_ C) : ∀ a r : List L,
    EntriesIn (P 0) (appIso o a r).hom ∧ EntriesIn (P 0) (appIso o a r).inv
  | [], _ => ⟨h.entries_mono _ _ fun _ => (h.leftUnitor _).2,
      h.entries_mono _ _ fun _ => (h.leftUnitor _).1⟩
  | _ :: a, r => ⟨h.entries_comp (h.entries_whiskerLeft _ (entries_appIso o a r).1)
        (h.entries_mono _ _ fun _ => (h.associator _ _ _).2),
      h.entries_comp (h.entries_mono _ _ fun _ => (h.associator _ _ _).1)
        (h.entries_whiskerLeft _ (entries_appIso o a r).2)⟩

/-- The coevaluation of a family has degree zero. -/
theorem entries_coevaluation (U : Mat_ C) : EntriesIn (P 0) (η_ U (Uᘁ : Mat_ C)) := by
  rintro ⟨⟩ ⟨i, j⟩
  by_cases hij : i = j
  · subst hij
    rw [Mat_.coevaluation_apply_self]
    exact (h.pairing _).1
  · rw [Mat_.coevaluation_apply_of_ne U hij]
    exact h.zero _ _ _

/-- The evaluation of a family has degree zero. -/
theorem entries_evaluation (U : Mat_ C) : EntriesIn (P 0) (ε_ U (Uᘁ : Mat_ C)) := by
  rintro ⟨i, j⟩ ⟨⟩
  by_cases hij : i = j
  · subst hij
    rw [Mat_.evaluation_apply_self]
    exact (h.pairing _).2
  · rw [Mat_.evaluation_apply_of_ne U hij]
    exact h.zero _ _ _

/-- The matrix of a generator has degree zero. -/
theorem entries_genMat (U : Mat_ C) (g : Gen sig) : EntriesIn (P 0) (genMat θ U g) := by
  have hρ : ∀ A : Mat_ C, EntriesIn (P 0) (ρ_ A).hom ∧ EntriesIn (P 0) (ρ_ A).inv := fun A =>
    ⟨h.entries_mono _ _ fun _ => (h.rightUnitor _).1,
      h.entries_mono _ _ fun _ => (h.rightUnitor _).2⟩
  have hβ : ∀ A B : Mat_ C, EntriesIn (P 0) (β_ A B).hom ∧ EntriesIn (P 0) (β_ A B).inv :=
    fun A B => ⟨h.entries_mono _ _ fun _ => (h.braiding _ _).1,
      h.entries_mono _ _ fun _ => (h.braiding _ _).2⟩
  have hη : ∀ s : Bool,
      EntriesIn (P 0) (@ExactPairing.coevaluation (Mat_ C) _ _ (valuationObj U s)
        (valuationObj U (!s)) ((valuation (Mat_.twist θ) U).pairing s)) ∧
      EntriesIn (P 0) (@ExactPairing.evaluation (Mat_ C) _ _ (valuationObj U s)
        (valuationObj U (!s)) ((valuation (Mat_.twist θ) U).pairing s)) := by
    intro s
    cases s
    · refine ⟨?_, ?_⟩
      · change EntriesIn (P 0) (@ExactPairing.coevaluation (Mat_ C) _ _ (Uᘁ : Mat_ C) U
          (Pivotal.twistedSwap U (Uᘁ : Mat_ C) ((Mat_.twist θ).app U)))
        rw [Pivotal.twistedSwap_coevaluation]
        exact h.entries_comp (h.entries_comp (h.entries_coevaluation U) (hβ _ _).2)
          (h.entries_whiskerLeft _ (h.entries_mono _ _ fun _ => (h.twist _).2))
      · change EntriesIn (P 0) (@ExactPairing.evaluation (Mat_ C) _ _ (Uᘁ : Mat_ C) U
          (Pivotal.twistedSwap U (Uᘁ : Mat_ C) ((Mat_.twist θ).app U)))
        rw [Pivotal.twistedSwap_evaluation, Pivotal.swapEvaluation]
        exact h.entries_comp (h.entries_whiskerRight (h.entries_mono _ _ fun _ => (h.twist _).1) _)
          (h.entries_comp (hβ _ _).1 (h.entries_evaluation U))
    · exact ⟨h.entries_coevaluation U, h.entries_evaluation U⟩
  cases g with
  | box g =>
    obtain ⟨p, s, t⟩ := g
    cases p
    · exact h.entries_comp (h.entries_whiskerLeft _ (hρ _).1)
        (h.entries_comp (hβ _ _).2 (h.entries_whiskerLeft _ (hρ _).2))
    · exact h.entries_comp (h.entries_whiskerLeft _ (hρ _).1)
        (h.entries_comp (hβ _ _).1 (h.entries_whiskerLeft _ (hρ _).2))
  | cup s => exact h.entries_comp (hη s).1 (h.entries_whiskerLeft _ (hρ _).2)
  | cap s => exact h.entries_comp (h.entries_whiskerLeft _ (hρ _).1) (hη s).2

/-- The matrix of a slab has degree zero. -/
theorem entries_slabMap (U : Mat_ C) {a b : List Bool}
    {f : listObj (valuationObj U) a ⟶ listObj (valuationObj U) b} (hf : EntriesIn (P 0) f)
    (r : List Bool) : ∀ l : List Bool,
      EntriesIn (P 0) (slabMap (S := sig) (valuationObj U) l f r)
  | [] => h.entries_comp (h.entries_appIso _ a r).1
      (h.entries_comp (h.entries_whiskerRight hf _) (h.entries_appIso _ b r).2)
  | _ :: l => h.entries_whiskerLeft _ (entries_slabMap U hf r l)

/-- The matrix of a morphism of the presented ribbon category has degree zero. -/
theorem entries_evalMat (hθ : TensorCat.IsRibbon θ) (U : Mat_ C) {a b : List Bool}
    (m : ofList a ⟶ ofList b) : EntriesIn (P 0) (evalMat hθ U m) := by
  suffices key : ∀ {x y : RibbonCat} (f : x ⟶ y),
      EntriesIn (P 0) ((eval (Mat_.isRibbon_twist hθ) U).map f) from key m
  intro x y f
  induction f using MonoidalQuotient.hom_induction with | _ g =>
  induction g using Autonomous.WordCat.hom_induction with | _ w =>
  obtain ⟨W, hW⟩ := w
  change EntriesIn (P 0) ((valuation (Mat_.twist θ) U).path W hW)
  revert hW
  generalize hx : Obj.as (S := sig) _ = a
  clear hx
  induction W generalizing a with
  | nil =>
    intro hW
    exact h.entries_eqToHom (congrArg (listObj (valuation (Mat_.twist θ) U).obj) hW)
  | cons s W ih =>
    intro hW
    exact h.entries_comp
      (h.entries_eqToHom (congrArg (listObj (valuation (Mat_.twist θ) U).obj) hW.1))
      (h.entries_comp (h.entries_slabMap U (h.entries_genMat U s.gen) s.right s.left)
        (ih _ hW.2))

/-- **The value of a coloured class of framed tangles has degree zero.** -/
theorem cval_mem (hθ : TensorCat.IsRibbon θ) {v w : List Bool} (f : FramedHom v w)
    (vb vt : List (C × Bool)) : P 0 (f.cval hθ vb vt) := by
  unfold FramedHom.cval
  split_ifs with hs
  · exact h.comp_zero_left (h.eqToHom_mem _)
      (h.comp_zero_left (h.entries_evalMat hθ _ _ _ _) (h.eqToHom_mem _))
  · exact h.zero _ _ _

end IsRibbonGrading

end TangleB.RibbonCat
