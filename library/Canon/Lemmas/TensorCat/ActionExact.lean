/-
Acting on a fixed object is exact in the acting object, when the acting category is rigid.
-/
import Canon.Lemmas.TensorCat.ActionAdjunction
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The action of a rigid category is exact in the acting variable

Let a rigid monoidal category `C` act on a category `M`, and let `f : X ⟶ Y` be a morphism of
`C` such that every `f ▷ Z` is a monomorphism. Then the right dual `fᘁ : Yᘁ ⟶ Xᘁ` is an
epimorphism, and if acting with it on every object of `M` gives an epimorphism, then acting
with `f` on every object of `M` gives a monomorphism: a morphism `n ⟶ X ⊙ₗ m` is the same
thing as a morphism `Xᘁ ⊙ₗ n ⟶ m`, and composing with `f ⊵ₗ m` on one side is composing with
`fᘁ ⊵ₗ n` on the other.

Hence an action that is right exact in the acting variable is exact in it. This is the
argument behind the second half of Corollary 2.2.14 of Douglas, Schommer-Pries and Snyder,
*Dualizable tensor categories*, done without the description of module categories as
categories of modules over an algebra object. A right action of `D` is a left action of the
monoidal opposite of `D`, in which left duals of `D` are right duals; this gives the same for
right actions.

* `TensorCat.epi_rightAdjointMate`
* `TensorCat.mono_actionHomLeft_of_epi_rightAdjointMate`
* `TensorCat.exactPairingMop`, `TensorCat.mono_actionHomRight_of_epi`
* `TensorCat.preservesFiniteLimits_of_preservesMonomorphisms`
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite

universe v₁ u₁ v₂ u₂

section Mate

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The right dual `fᘁ : Yᘁ ⟶ Xᘁ` of a morphism `f : X ⟶ Y` is an epimorphism as soon as
tensoring `f` on the right with any object gives a monomorphism: morphisms `Xᘁ ⟶ Z`
correspond to morphisms `𝟙 ⟶ X ⊗ Z`, and composing with `fᘁ` corresponds to composing with
`f ▷ Z`. -/
theorem epi_rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y)
    (hf : ∀ Z : C, Mono (f ▷ Z)) : Epi (fᘁ) := by
  refine ⟨fun {Z} h h' e => ?_⟩
  have key : ∀ g : Xᘁ ⟶ Z, η_ Y Yᘁ ≫ Y ◁ (fᘁ ≫ g) = (η_ X Xᘁ ≫ X ◁ g) ≫ f ▷ Z := by
    intro g
    rw [MonoidalCategory.whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc,
      Category.assoc, whisker_exchange]
  have h1 : (η_ X Xᘁ ≫ X ◁ h) ≫ f ▷ Z = (η_ X Xᘁ ≫ X ◁ h') ≫ f ▷ Z := by
    rw [← key h, ← key h', e]
  have := hf Z
  have h2 := congrArg (tensorLeftHomEquiv _ X Xᘁ _).symm ((cancel_mono (f ▷ Z)).mp h1)
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h2
  exact (cancel_epi (ρ_ Xᘁ).hom).mp h2

end Mate

section Action

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- Under the adjunctions between acting by an object and acting by its right dual, composing
a morphism `g : n ⟶ X ⊙ₗ m` with `f ⊵ₗ m` corresponds to composing its transpose
`Xᘁ ⊙ₗ n ⟶ m` with `fᘁ ⊵ₗ n`. -/
theorem rightAdjointMate_actionHomLeft_comp_transpose {X Y : C} [HasRightDual X]
    [HasRightDual Y] (f : X ⟶ Y) {n m : M} (g : n ⟶ X ⊙ₗ m) :
    fᘁ ⊵ₗ n ≫ Xᘁ ⊴ₗ g ≫ (αₗ Xᘁ X m).inv ≫ ε_ X Xᘁ ⊵ₗ m ≫ (λₗ m).hom =
      Yᘁ ⊴ₗ (g ≫ f ⊵ₗ m) ≫ (αₗ Yᘁ Y m).inv ≫ ε_ Y Yᘁ ⊵ₗ m ≫ (λₗ m).hom := by
  have h1 : fᘁ ⊵ₗ (X ⊙ₗ m) ≫ (αₗ Xᘁ X m).inv = (αₗ Yᘁ X m).inv ≫ (fᘁ ▷ X) ⊵ₗ m := by
    rw [whiskerRight_actionHomLeft]
    simp
  have h2 : Yᘁ ⊴ₗ (f ⊵ₗ m) ≫ (αₗ Yᘁ Y m).inv = (αₗ Yᘁ X m).inv ≫ (Yᘁ ◁ f) ⊵ₗ m := by
    rw [whiskerLeft_actionHomLeft]
    simp
  have h3 : (fᘁ ▷ X) ⊵ₗ m ≫ ε_ X Xᘁ ⊵ₗ m = (Yᘁ ◁ f) ⊵ₗ m ≫ ε_ Y Yᘁ ⊵ₗ m := by
    rw [← comp_actionHomLeft, ← comp_actionHomLeft, rightAdjointMate_comp_evaluation]
  rw [← action_exchange_assoc, reassoc_of% h1, reassoc_of% h3, actionHomRight_comp,
    Category.assoc, reassoc_of% h2]

/-- Acting with `f : X ⟶ Y` on an object of `M` gives a monomorphism as soon as acting with
the right dual `fᘁ` on every object of `M` gives an epimorphism. -/
theorem mono_actionHomLeft_of_epi_rightAdjointMate {X Y : C} [HasRightDual X]
    [HasRightDual Y] (f : X ⟶ Y) (hf : ∀ n : M, Epi (fᘁ ⊵ₗ n)) (m : M) :
    Mono (f ⊵ₗ m) := by
  refine ⟨fun {n} g g' e => ?_⟩
  have h1 := rightAdjointMate_actionHomLeft_comp_transpose f g
  have h2 := rightAdjointMate_actionHomLeft_comp_transpose f g'
  rw [e, ← h2] at h1
  have := hf n
  have h3 := (cancel_epi (fᘁ ⊵ₗ n)).mp h1
  let adj := actionLeftAdjunction M X Xᘁ
  have h4 : (adj.homEquiv n m).symm (show n ⟶ (actionLeft M X).obj m from g) =
      (adj.homEquiv n m).symm (show n ⟶ (actionLeft M X).obj m from g') := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact h3
  exact (adj.homEquiv n m).symm.injective h4

end Action

section Opposite

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- An exact pairing in `D` is an exact pairing in the monoidal opposite, with the two
objects exchanged. -/
@[instance_reducible]
def exactPairingMop (X Y : D) [ExactPairing X Y] : ExactPairing (mop Y) (mop X) where
  coevaluation' := (η_ X Y).mop
  evaluation' := (ε_ X Y).mop
  coevaluation_evaluation' := by
    apply Quiver.Hom.unmop_inj
    simp
  evaluation_coevaluation' := by
    apply Quiver.Hom.unmop_inj
    simp

omit [MonoidalCategory D] in
/-- A monomorphism of `D` is a monomorphism of the monoidal opposite. -/
theorem mono_mop {X Y : D} (f : X ⟶ Y) (hf : Mono f) : Mono f.mop :=
  ⟨fun _ _ e => Quiver.Hom.unmop_inj ((cancel_mono f).mp (congrArg Quiver.Hom.unmop e))⟩

omit [MonoidalCategory D] in
/-- An epimorphism of the monoidal opposite is an epimorphism of `D`. -/
theorem epi_unmop {X Y : Dᴹᵒᵖ} (f : X ⟶ Y) (hf : Epi f) : Epi f.unmop :=
  ⟨fun _ _ e => Quiver.Hom.mop_inj ((cancel_epi f).mp (congrArg Quiver.Hom.mop e))⟩

variable {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction D M]

open scoped MonoidalRightAction

/-- Acting on the right with `f : X ⟶ Y` on an object of `M` gives a monomorphism, if `D` has
left duals of `X` and `Y`, tensoring `f` on the left with any object gives a monomorphism
and acting on any object of `M` with an epimorphism gives an epimorphism. -/
theorem mono_actionHomRight_of_epi {X Y : D} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y)
    (hf : ∀ Z : D, Mono (Z ◁ f))
    (hM : ∀ (n : M) {Z Z' : D} (g : Z ⟶ Z'), Epi g → Epi (n ⊴ᵣ g)) (m : M) :
    Mono (m ⊴ᵣ f) := by
  let _ := MonoidalLeftAction.monoidalOppositeLeftAction D M
  let _ : HasRightDual (mop X) := { rightDual := mop (ᘁX), exact := exactPairingMop (ᘁX) X }
  let _ : HasRightDual (mop Y) := { rightDual := mop (ᘁY), exact := exactPairingMop (ᘁY) Y }
  have h1 : Epi ((f.mop)ᘁ) := epi_rightAdjointMate f.mop fun Z => mono_mop _ (hf (unmop Z))
  exact mono_actionHomLeft_of_epi_rightAdjointMate f.mop
    (fun n => hM n _ (epi_unmop _ h1)) m

end Opposite

section Abelian

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B]

/-- An additive functor between abelian categories that preserves finite colimits and
monomorphisms preserves finite limits. -/
theorem preservesFiniteLimits_of_preservesMonomorphisms
    (hA : ∃ a : Abelian A, a.toPreadditive = ‹Preadditive A›)
    (hB : ∃ a : Abelian B, a.toPreadditive = ‹Preadditive B›) (F : A ⥤ B) [F.Additive]
    [PreservesFiniteColimits F] [F.PreservesMonomorphisms] : PreservesFiniteLimits F := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have h1 := ((Functor.preservesFiniteColimits_tfae F).out 3 0).mp ‹PreservesFiniteColimits F›
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
    fun S hS => ⟨(h1 S hS).1, ?_⟩
  have := hS.mono_f
  infer_instance

end Abelian

end TensorCat
