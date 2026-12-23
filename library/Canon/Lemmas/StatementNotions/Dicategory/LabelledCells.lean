/-
Commutative monoids as the 1-cells and the labels of 2-cells of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Graded
import Mathlib.Algebra.Group.PUnit

/-!
# Labelled 2-cells with tensor products

Two commutative monoids `N` and `A` give a dicategory object in symmetric monoidal categories with
one 0-cell. Its 1-cells are the elements of `N`. Its 2-cells go from a 1-cell to itself and have a
label in `A`. Composition and tensor products of 1-cells are the multiplication of `N`, those of
2-cells multiply the labels, and all isomorphisms of cells are equalities.

## Main definitions

* `StatementNotions.LabelledCells.dicategory N A`: the dicategory object.
-/

noncomputable section

namespace StatementNotions.LabelledCells

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory DegreeCategory
open Graded (rCell rArrow lArrow lCell)

variable (N A : Type) [CommMonoid N] [CommMonoid A]

/-- One 0-cell, the elements of `N` as 1-cells and a 2-cell for each of them and each label. -/
abbrev cells : Cells smc.{0, 0} where
  C₀ := obj (MonoidHom.id PUnit)
  C₁ := obj (MonoidHom.id N)
  C₂ := obj (MonoidHom.id (N × A))
  s₀ := ofFun (fun _ => ⟨⟩) 1 fun _ => rfl
  t₀ := ofFun (fun _ => ⟨⟩) 1 fun _ => rfl
  s₁ := ofFun Prod.fst (MonoidHom.fst N A) fun _ => rfl
  t₁ := ofFun Prod.fst (MonoidHom.fst N A) fun _ => rfl
  target_source := hom_ext fun _ => rfl
  target_target := hom_ext fun _ => rfl
  isIso₀ f := (iso f.down).isIso_hom
  isIso₁ f := (iso f.down).isIso_hom
  fibration₁ D _ _ _ _ := ⟨D, iso rfl, rfl, rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, iso rfl, DegreeCategory.ext φ.hom.down,
    DegreeCategory.ext ψ.hom.down, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- 1-cells multiply along horizontal composition and labels along vertical composition. -/
abbrev operations : Operations smc.{0, 0} where
  toCells := cells N A
  id₁ := ofFun (fun _ => 1) 1 fun _ => rfl
  id₁_source := hom_ext fun _ => rfl
  id₁_target := hom_ext fun _ => rfl
  hcomp := ofPair (cells N A).hLeft (cells N A).hRight (MonoidHom.id N) (MonoidHom.id N)
    (fun x => x.fst.val * x.snd.val) fun _ => rfl
  hcomp_source := hom_ext fun _ => rfl
  hcomp_target := hom_ext fun _ => rfl
  id₂ := ofFun (fun n => (n, 1)) ((MonoidHom.id N).prod 1) fun _ => rfl
  id₂_source := hom_ext fun _ => rfl
  id₂_target := hom_ext fun _ => rfl
  vcomp := ofPair (cells N A).vUpper (cells N A).vLower (MonoidHom.id (N × A))
    ((1 : N →* N).prodMap (MonoidHom.id A))
    (fun x => (x.fst.val.1, x.fst.val.2 * x.snd.val.2)) fun _ => Prod.ext (mul_one _).symm rfl
  vcomp_source := hom_ext fun _ => rfl
  vcomp_target := hom_ext fun x => congrArg DegreeCategory.val x.eq
  whiskerR := ofPair (rCell (cells N A)) (rArrow (cells N A)) (MonoidHom.id (N × A))
    ((MonoidHom.id N).prod 1) (fun x => (x.fst.val.1 * x.snd.val, x.fst.val.2))
    fun _ => Prod.ext rfl (mul_one _).symm
  whiskerR_source := hom_ext fun _ => rfl
  whiskerR_target := hom_ext fun _ => rfl
  whiskerL := ofPair (lArrow (cells N A)) (lCell (cells N A)) ((MonoidHom.id N).prod 1)
    (MonoidHom.id (N × A)) (fun x => (x.fst.val * x.snd.val.1, x.snd.val.2))
    fun _ => Prod.ext rfl (one_mul _).symm
  whiskerL_source := hom_ext fun _ => rfl
  whiskerL_target := hom_ext fun _ => rfl
  leftId := ofFun (fun n => (1 * n, 1)) ((MonoidHom.id N).prod 1) fun _ => Prod.ext (one_mul _) rfl
  leftId_source := hom_ext fun _ => rfl
  leftId_target := hom_ext fun _ => one_mul _
  rightId := ofFun (fun n => (n * 1, 1)) ((MonoidHom.id N).prod 1) fun _ => Prod.ext (mul_one _) rfl
  rightId_source := hom_ext fun _ => rfl
  rightId_target := hom_ext fun _ => mul_one _

variable {N A} in
/-- The isomorphism of equal 2-cells. -/
abbrev cellIso {x y : (cells N A).C₂.carrier} (h : x.val.1 = y.val.1) (h' : x.val.2 = y.val.2) :
    x ≅ y :=
  iso (Prod.ext h h')

/-- An isomorphism in a category of elements with equal ends is an identity. -/
theorem isEqToHom {N : Type} [CommMonoid N] {x y : DegreeCategory (MonoidHom.id N)} (f : x ⟶ y) :
    IsEqToHom f :=
  ⟨DegreeCategory.ext f.down, Subsingleton.elim _ _⟩

/-- The structure isomorphisms are equalities. -/
abbrev transformations : Transformations smc.{0, 0} where
  toOperations := operations N A
  topId _ := cellIso rfl (one_mul _)
  bottomId _ := cellIso rfl (mul_one _)
  vassoc _ _ _ _ _ := cellIso rfl (mul_assoc _ _ _)
  expandR _ _ _ := cellIso rfl rfl
  expandL _ _ _ := cellIso rfl rfl
  topId_source _ := isEqToHom _
  topId_target _ := isEqToHom _
  bottomId_source _ := isEqToHom _
  bottomId_target _ := isEqToHom _
  vassoc_source _ _ _ _ _ := isEqToHom _
  vassoc_target _ _ _ _ _ := isEqToHom _
  expandR_source _ _ _ := isEqToHom _
  expandR_target _ _ _ := isEqToHom _
  expandL_source _ _ _ := isEqToHom _
  expandL_target _ _ _ := isEqToHom _
  topId_isTwoIso := isTwoIso
  bottomId_isTwoIso := isTwoIso
  vassoc_isTwoIso := isTwoIso
  expandR_isTwoIso := isTwoIso
  expandL_isTwoIso := isTwoIso
  dewhiskerR _ _ _ _ _ := cellIso rfl rfl
  dewhiskerL _ _ _ _ _ := cellIso rfl rfl
  switch _ _ _ := cellIso rfl (mul_comm _ _)
  dewhiskerR_source _ _ _ _ _ := isEqToHom _
  dewhiskerR_target _ _ _ _ _ := isEqToHom _
  dewhiskerL_source _ _ _ _ _ := isEqToHom _
  dewhiskerL_target _ _ _ _ _ := isEqToHom _
  switch_source _ _ _ := isEqToHom _
  switch_target _ _ _ := isEqToHom _
  dewhiskerR_isTwoIso := isTwoIso
  dewhiskerL_isTwoIso := isTwoIso
  switch_isTwoIso := isTwoIso
  whiskerAssocR _ _ _ _ _ := cellIso (mul_assoc _ _ _) rfl
  whiskerAssocL _ _ _ _ _ := cellIso (mul_assoc _ _ _) rfl
  whiskerAssocM _ _ _ _ _ := cellIso (mul_assoc _ _ _) rfl
  hassoc _ _ _ _ _ := iso (mul_assoc _ _ _)
  hassoc_source _ _ _ _ _ := isEqToHom _
  hassoc_target _ _ _ _ _ := isEqToHom _
  whiskerAssocR_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_isTwoIso := isTwoIso
  whiskerAssocL_isTwoIso := isTwoIso
  whiskerAssocM_isTwoIso := isTwoIso
  hassoc_isTwoIso := isTwoIso
  passL _ := cellIso rfl (mul_comm _ _)
  passR _ := cellIso rfl (mul_comm _ _)
  swap _ := cellIso rfl rfl
  idExpandL _ _ _ := cellIso (by simp) rfl
  idExpandR _ _ _ := cellIso (by simp) rfl
  flip _ _ _ := cellIso (by simp) rfl
  passL_source _ := isEqToHom _
  passL_target _ := isEqToHom _
  passR_source _ := isEqToHom _
  passR_target _ := isEqToHom _
  swap_source _ := isEqToHom _
  swap_target _ := isEqToHom _
  idExpandL_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandL_target _ _ _ := isEqToHom _
  idExpandR_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandR_target _ _ _ := isEqToHom _
  flip_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  flip_target _ _ _ := isEqToHom _
  passL_isTwoIso := isTwoIso
  passR_isTwoIso := isTwoIso
  swap_isTwoIso := isTwoIso
  idExpandL_isTwoIso := isTwoIso
  idExpandR_isTwoIso := isTwoIso
  flip_isTwoIso := isTwoIso

/-- All diagrams of equalities commute. -/
theorem coherent :
    VerticalCoherence (transformations N A) ∧ CompositionCoherence (transformations N A) ∧
      AssociatorCoherence (transformations N A) ∧ PentagonCoherence (transformations N A) ∧
      PassCoherence (transformations N A) ∧ SwitchIdentityCoherence (transformations N A) ∧
      IdentityExpansionCoherence (transformations N A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros <;> exact Subsingleton.elim _ _

/-- The family of the label `1` is invertible. -/
theorem isInvertibleFamily (u : (cells N A).C₁ ⟶ (cells N A).C₂)
    (h : ∀ D, (Hom.obj u D).val.2 = (1 : A)) : IsInvertibleFamily (transformations N A) u :=
  have e (D) : (Hom.obj u D).val.2 * (Hom.obj u D).val.2 = 1 := by rw [h D, one_mul]
  ⟨u, hom_ext fun _ => rfl, hom_ext fun _ => rfl, fun D => cellIso rfl (e D),
    fun D => cellIso rfl (e D), isTwoIso, isTwoIso, fun _ => isEqToHom _, fun _ => isEqToHom _,
    fun _ => isEqToHom _, fun _ => isEqToHom _,
    fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Labelled 2-cells as a dicategory object in symmetric monoidal categories. -/
def dicategory : Dicategory smc.{0, 0} where
  toTransformations := transformations N A
  leftId_invertible := isInvertibleFamily N A _ fun _ => rfl
  rightId_invertible := isInvertibleFamily N A _ fun _ => rfl
  vertical := (coherent N A).1
  composition := (coherent N A).2.1
  associator := (coherent N A).2.2.1
  pentagon := (coherent N A).2.2.2.1
  pass := (coherent N A).2.2.2.2.1
  switchIdentity := (coherent N A).2.2.2.2.2.1
  identityExpansion := (coherent N A).2.2.2.2.2.2

end StatementNotions.LabelledCells
