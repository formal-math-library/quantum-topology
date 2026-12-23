/-
The pointed braided category of graded lines, and the ribbon structures on super lines.
-/
import Canon.Other.Proofs.Lemmas.Category.BicharacterLine
import Canon.Published3.PointedCategory.SuperLines

/-!
# Graded lines

For a bicharacter `b` of an abelian group with values in the units of a field, the proofs have a
category `Canon.Test.BicharacterLine k b` with one simple object in each degree.  It is isomorphic
to the official category of graded lines, by a linear braided monoidal functor that keeps the
degrees and the scalars.  The isomorphism respects the duals and the ribbon structures.

## Main results

In the namespace `Published3.Links.GradedLine`:

* `superSign_eq`, `doubleSuperSign_eq`, `threeFermionSign_eq`: the sign bicharacters.
* `equivalence`: the isomorphism of categories, with the instances for its structure.
* `braided`: it respects the braidings.
* `simpleClassEquiv_eq`: the classes of simple objects.
* `map_coevaluation`, `map_evaluation`: the duals.
* `mapIso_twist_ribbonOfQuadratic`, `mapIso_twist_superTwist`, `mapIso_twist_trivialTwist`: the
  ribbon structures.
-/

open CategoryTheory MonoidalCategory

open Canon.Test (BicharacterLine)

namespace Published3.Links.GradedLine

section Sign

variable (k : Type) [Field k]

/-- The bicharacters of the two versions for a form with values in `ℤ/2`. -/
theorem signBicharacter_eq {A : Type} [AddCommGroup A] (B : A → A → ZMod 2)
    (hl : ∀ x y z, B (x + y) z = B x z + B y z) (hr : ∀ x y z, B x (y + z) = B x y + B x z) :
    Canon.Test.signBicharacter k B hl hr = signBicharacter k B hl hr := by
  have h : ∀ a : ZMod 2, (-1 : kˣ) ^ a.val = Units.map (Int.castRingHom k) ((-1 : ℤˣ) ^ a) := by
    intro a
    obtain rfl | rfl : a = 0 ∨ a = 1 := by decide +revert
    · simp
    · ext
      simp [ZMod.val_one]
  exact MonoidHom.ext fun x => MonoidHom.ext fun y => h _

/-- **The sign of super vector spaces.** -/
theorem superSign_eq : Canon.Test.superSign k = superSign k :=
  signBicharacter_eq k _ _ _

/-- **The sign of two copies of super vector spaces.** -/
theorem doubleSuperSign_eq : Canon.Test.doubleSuperSign k = doubleSuperSign k :=
  signBicharacter_eq k _ _ _

/-- **The sign of the three-fermion category.** -/
theorem threeFermionSign_eq : Canon.Test.threeFermionSign k = threeFermionSign k :=
  signBicharacter_eq k _ _ _

end Sign

variable {k : Type} [Field k] {G : Type} [CommGroup G] (b c : G →* G →* kˣ)

/-- The functor from the graded lines of the proofs to the official ones that keeps the degrees and
the scalars. -/
def functor : BicharacterLine k b ⥤ GradedLine c where
  obj X := ⟨X.degree⟩
  map f := ⟨f.1, f.2⟩

/-- **The categories of graded lines are isomorphic.** -/
def equivalence : BicharacterLine k b ≌ GradedLine c where
  functor := functor b c
  inverse :=
    { obj := fun x => ⟨x.degree⟩
      map := fun f => ⟨f.1, f.2⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Subtype.ext (mul_one 1)

instance : (functor b c).Additive where

instance : (functor b c).Linear k where

/-- The isomorphism respects the tensor products. -/
instance : (functor b c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f _ => Subtype.ext ((mul_one f.1).trans (one_mul f.1).symm)
      μIso_hom_natural_right := fun _ f => Subtype.ext ((mul_one f.1).trans (one_mul f.1).symm)
      associativity := fun _ _ _ => Subtype.ext <| by
        change (1 : k) * (1 * 1) = 1 * (1 * 1)
        rfl
      left_unitality := fun _ => Subtype.ext <| by
        change (1 : k) = 1 * (1 * 1)
        simp
      right_unitality := fun _ => Subtype.ext <| by
        change (1 : k) = 1 * (1 * 1)
        simp }

variable {b c}

/-- The isomorphism respects the braidings if the bicharacters are equal. -/
@[instance_reducible]
def braided (h : b = c) : (functor b c).Braided where
  braided _ _ := Subtype.ext <| by
    subst h
    exact (one_mul _).trans (mul_one _).symm

/-- **The classes of simple objects** are the elements of the group in both versions. -/
theorem simpleClassEquiv_eq (X : BicharacterLine k b) :
    BicharacterLine.simpleClassEquiv (Canon.SimpleClass.mk X) =
      GradedLine.simpleClassEquiv c (TensorCat.SimpleClass.mk ((functor b c).obj X)) :=
  BicharacterLine.simpleClassEquiv.apply_symm_apply X.degree

/-- **The duals**: the coevaluations agree. -/
theorem map_coevaluation (X : BicharacterLine k b) :
    (functor b c).map (BicharacterLine.pairing X).coevaluation' =
      (GradedLine.exactPairing ((functor b c).obj X)).coevaluation' :=
  rfl

/-- **The duals**: the evaluations agree. -/
theorem map_evaluation (X : BicharacterLine k b) :
    (functor b c).map (BicharacterLine.pairing X).evaluation' =
      (GradedLine.exactPairing ((functor b c).obj X)).evaluation' :=
  rfl

/-- **Ribbon structures on graded lines**: the isomorphism carries the twist of the proofs to the
official one. -/
theorem mapIso_twist_ribbonOfQuadratic (θ : G → kˣ)
    (hmul : ∀ x y, θ (x * y) = b x y * b y x * (θ x * θ y)) (hinv : ∀ x, θ x⁻¹ = θ x)
    (X : BicharacterLine k b) :
    (functor b b).mapIso ((BicharacterLine.ribbonOfQuadratic θ hmul hinv).twist X) =
      (GradedLine.ribbonOfTwist θ (fun x y => by rw [hmul, mul_assoc _ (θ x)]) hinv).twist
        ((functor b b).obj X) :=
  rfl

/-- **The unitary ribbon structure on super lines.** -/
theorem mapIso_twist_superTwist (X : BicharacterLine k (Canon.Test.superSign k)) :
    (functor _ (superSign k)).mapIso ((Canon.Test.superTwist k).twist X) =
      (superTwist k).twist ((functor _ _).obj X) :=
  Iso.ext <| Subtype.ext <| congrArg Units.val <|
    DFunLike.congr_fun (DFunLike.congr_fun (superSign_eq k) X.degree) X.degree

/-- **The ribbon structure on super lines with trivial twist.** -/
theorem mapIso_twist_trivialTwist (X : BicharacterLine k (Canon.Test.superSign k)) :
    (functor _ (superSign k)).mapIso ((Canon.Test.trivialTwist k).twist X) =
      (trivialTwist k).twist ((functor _ _).obj X) :=
  rfl

end Published3.Links.GradedLine
