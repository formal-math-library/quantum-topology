/-
Lines in two copies.
-/
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.TensorCat.PointedFiber
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The category of lines in two copies

The lines indexed by `ℤ/2`, each in two copies with a mark in `ℤ/2`, so that there are isomorphic
simple objects that are different.

* `FurtherNotions.RelativeSpherical.MarkedLine`: the category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace FurtherNotions.RelativeSpherical

noncomputable section

/-- The line of a parity. -/
abbrev parityLine (z : ZMod 2) : Pointed (trivialBicharacter (ZMod 2) ℚ) := ⟨z⟩

/-- The lines indexed by `ℤ/2`, each in two copies: pairs of a parity and a mark. -/
abbrev MarkedLine : Type :=
  InducedCategory (Pointed (trivialBicharacter (ZMod 2) ℚ)) fun p : ZMod 2 × ZMod 2 =>
    parityLine p.1

namespace MarkedLine

/-- The copy with the mark `m` of the line of parity `z`. -/
abbrev mk (z m : ZMod 2) : MarkedLine := (z, m)

/-- The product adds parities and marks. -/
instance : MonoidalCategoryStruct MarkedLine where
  tensorObj X Y := (X.1 + Y.1, X.2 + Y.2)
  whiskerLeft X _ _ f := InducedCategory.homMk (parityLine X.1 ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ parityLine Y.1)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := (0, 0)
  associator X Y Z := InducedCategory.isoMk (α_ (parityLine X.1) (parityLine Y.1) (parityLine Z.1))
  leftUnitor X := InducedCategory.isoMk (λ_ (parityLine X.1))
  rightUnitor X := InducedCategory.isoMk (ρ_ (parityLine X.1))

/-- Forgetting the mark keeps the monoidal structure. -/
def forgetMark : Monoidal.InducingFunctorData
    (inducedFunctor fun p : ZMod 2 × ZMod 2 => parityLine p.1 : MarkedLine ⥤ _) where
  μIso _ _ := Pointed.isoOfUnit 1 rfl
  whiskerLeft_eq _ _ _ _ := Pointed.hom_ext (by simp; rfl)
  whiskerRight_eq _ _ := Pointed.hom_ext (by simp; rfl)
  tensorHom_eq _ _ := Pointed.hom_ext (by simp; rfl)
  εIso := Pointed.isoOfUnit 1 rfl
  associator_eq _ _ _ := Pointed.hom_ext (by simp; rfl)
  leftUnitor_eq _ := Pointed.hom_ext (by simp; rfl)
  rightUnitor_eq _ := Pointed.hom_ext (by simp; rfl)

instance : MonoidalCategory MarkedLine := Monoidal.induced _ forgetMark

instance : MonoidalPreadditive MarkedLine where
  whiskerLeft_zero {X _ _} := InducedCategory.hom_ext
    (MonoidalPreadditive.whiskerLeft_zero (X := parityLine X.1))
  zero_whiskerRight {X _ _} := InducedCategory.hom_ext
    (MonoidalPreadditive.zero_whiskerRight (X := parityLine X.1))
  whiskerLeft_add {X _ _} f g := InducedCategory.hom_ext
    (MonoidalPreadditive.whiskerLeft_add (X := parityLine X.1) f.hom g.hom)
  add_whiskerRight {X _ _} f g := InducedCategory.hom_ext
    (MonoidalPreadditive.add_whiskerRight (X := parityLine X.1) f.hom g.hom)

instance : MonoidalLinear ℚ MarkedLine where
  whiskerLeft_smul X _ _ r f := InducedCategory.hom_ext
    (MonoidalLinear.whiskerLeft_smul (parityLine X.1) r f.hom)
  smul_whiskerRight r _ _ f X := InducedCategory.hom_ext
    (MonoidalLinear.smul_whiskerRight r f.hom (parityLine X.1))

/-- A marked line is its own dual. -/
instance : RightRigidCategory MarkedLine where
  rightDual X :=
    { rightDual := ((-X.1, -X.2) : ZMod 2 × ZMod 2)
      exact :=
        { coevaluation' := InducedCategory.homMk (η_ (parityLine X.1) ((parityLine X.1)ᘁ))
          evaluation' := InducedCategory.homMk (ε_ (parityLine X.1) ((parityLine X.1)ᘁ))
          coevaluation_evaluation' := InducedCategory.hom_ext
            (ExactPairing.coevaluation_evaluation (parityLine X.1) ((parityLine X.1)ᘁ))
          evaluation_coevaluation' := InducedCategory.hom_ext
            (ExactPairing.evaluation_coevaluation (parityLine X.1) ((parityLine X.1)ᘁ)) } }

/-- The trivial pivotal structure on the lines indexed by `ℤ/2`. -/
abbrev parityPivotal : PivotalCategoryB (Pointed (trivialBicharacter (ZMod 2) ℚ)) :=
  Pointed.pivotalOfCharacter (fun _ => 1) fun _ _ => (mul_one 1).symm

attribute [local instance] parityPivotal

/-- The trivial pivotal structure. -/
instance : PivotalCategoryB MarkedLine where
  pivotalIso X := InducedCategory.isoMk (PivotalCategoryB.pivotalIso (parityLine X.1))
  pivotalIso_naturality f := InducedCategory.hom_ext (PivotalCategoryB.pivotalIso_naturality f.hom)
  pivotalIso_tensor X Y := InducedCategory.hom_ext
    (PivotalCategoryB.pivotalIso_tensor (parityLine X.1) (parityLine Y.1))

/-- Marked lines have scalar endomorphisms. -/
theorem isSimple (x : MarkedLine) : ModifiedTrace.IsSimple ℚ x :=
  ⟨fun _ _ e => (Pointed.isSimple (parityLine x.1)).1 (congrArg (·.hom) e), fun f =>
    ((Pointed.isSimple (parityLine x.1)).2 f.hom).imp fun _ e => InducedCategory.hom_ext e⟩

/-- There is no non-zero morphism between marked lines of different parity. -/
theorem hom_eq_zero {x y : MarkedLine} (h : x.1 ≠ y.1) (f : x ⟶ y) : f = 0 :=
  InducedCategory.hom_ext (Pointed.eq_zero_of_deg_ne f.hom h)

/-- The morphisms between marked lines are a line when the parities agree and zero otherwise. -/
theorem finrank_hom (x y : MarkedLine) :
    Module.finrank ℚ (x ⟶ y) = if x.1 = y.1 then 1 else 0 :=
  InducedCategory.homLinearEquiv.finrank_eq.trans
    (Pointed.finrank_hom (k := ℚ) (parityLine x.1) (parityLine y.1))

/-- Marked lines of the same parity are isomorphic. -/
def isoOfEq {x y : MarkedLine} (h : x.1 = y.1) : x ≅ y :=
  InducedCategory.isoMk (Pointed.isoOfUnit 1 h)

/-- An object is the direct sum of one object isomorphic to it. -/
theorem exists_bicone {x y : MarkedLine} (e : x ≅ y) :
    ∃ b : Bicone fun _ : Fin 1 => y, b.pt = x ∧ Nonempty b.IsBilimit :=
  ⟨.mk x (fun _ => e.hom) (fun _ => e.inv) fun j j' => by simp [Subsingleton.elim j j'], rfl,
    ⟨isBilimitOfTotal _ (by simp)⟩⟩

end MarkedLine

end

end FurtherNotions.RelativeSpherical
