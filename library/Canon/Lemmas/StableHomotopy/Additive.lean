import Canon.Lemmas.CategoryTheory.Localization.LoopStructure
import Canon.Lemmas.StableHomotopy.LoopSuspension
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The additive structure of the homotopy category of spectra

The sets of morphisms of `ho S` into the image of a loop spectrum `ΩZ` carry a group structure,
given by the concatenation of loops.  Since every spectrum `Y` is weakly equivalent to the loop
spectrum `Ω(Y ∧ S¹)`, all the sets of morphisms of `ho S` become groups; composition is additive
in both variables and the groups are commutative.

The products and loop spectra of spectra, with the concatenation of loops, the suspensions and
the maps `Y → Ω(Y ∧ S¹)` form a loop structure for the weak equivalences, and the results are
those of `CategoryTheory.MorphismProperty.LoopStructure` for it.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace SequentialSpectrum

/-- The loop structure for the weak equivalences of spectra: products and loop spectra with the
concatenation of loops, suspensions, and the maps `Y → Ω(Y ∧ S¹)`. -/
def loopStructure : weakEquivalences.{u}.LoopStructure where
  prod := prod
  fst := prodFst
  snd := prodSnd
  lift := prodLift
  lift_fst := prodLift_fst
  lift_snd := prodLift_snd
  isLimit := prodIsLimitHo
  point := point
  toPoint := toPoint
  isTerminal := pointIsTerminalHo
  loop := loop
  loopMap := loopMap
  susp := suspension
  suspMap := suspensionMap
  unit := loopUnit
  unit_mem := weakEquivalences_loopUnit
  unit_naturality j := (loopUnit_naturality j).symm
  mul := loopMul
  mul_loopMap := loopMul_loopMap
  one Z := fromPoint Z.loop
  inv := loopInv
  map_mul_one Z := (loopMulReflHomotopy Z).eq_in_ho.symm
  map_mul_inv Z := (loopMulInvHomotopy Z).eq_in_ho.symm
  map_mul_assoc Z := (loopMulAssocHomotopy Z).eq_in_ho.symm

variable {A A' : HomotopyCategory.{u}} {X Y B : SequentialSpectrum.{u}}

/-- The morphism of `ho S` into the image of a product of two spectra with given components. -/
def hoPair (f : A ⟶ toHomotopyCategory.obj X) (g : A ⟶ toHomotopyCategory.obj Y) :
    A ⟶ toHomotopyCategory.obj (prod X Y) :=
  (prodIsLimitHo X Y).lift (BinaryFan.mk f g)

/-- The first component of the morphism into a product. -/
@[reassoc (attr := simp)]
theorem hoPair_fst (f : A ⟶ toHomotopyCategory.obj X) (g : A ⟶ toHomotopyCategory.obj Y) :
    hoPair f g ≫ toHomotopyCategory.map (prodFst X Y) = f :=
  (prodIsLimitHo X Y).fac (BinaryFan.mk f g) ⟨WalkingPair.left⟩

/-- The second component of the morphism into a product. -/
@[reassoc (attr := simp)]
theorem hoPair_snd (f : A ⟶ toHomotopyCategory.obj X) (g : A ⟶ toHomotopyCategory.obj Y) :
    hoPair f g ≫ toHomotopyCategory.map (prodSnd X Y) = g :=
  (prodIsLimitHo X Y).fac (BinaryFan.mk f g) ⟨WalkingPair.right⟩

/-- A morphism of `ho S` into the image of a product of two spectra is determined by its two
components. -/
theorem hoPair_ext {v w : A ⟶ toHomotopyCategory.obj (prod X Y)}
    (h₁ : v ≫ toHomotopyCategory.map (prodFst X Y) = w ≫ toHomotopyCategory.map (prodFst X Y))
    (h₂ : v ≫ toHomotopyCategory.map (prodSnd X Y) = w ≫ toHomotopyCategory.map (prodSnd X Y)) :
    v = w :=
  BinaryFan.IsLimit.hom_ext (prodIsLimitHo X Y) h₁ h₂

variable (Z : SequentialSpectrum.{u})

/-- The sum of two morphisms of `ho S` into the image of a loop spectrum: the pair of the two
followed by the concatenation of loops. -/
def loopAdd (f g : A ⟶ toHomotopyCategory.obj Z.loop) : A ⟶ toHomotopyCategory.obj Z.loop :=
  hoPair f g ≫ toHomotopyCategory.map (loopMul Z)

variable (A) in
/-- The zero morphism of `ho S` into the image of a loop spectrum: it factors through the image
of the point spectrum. -/
def loopZero : A ⟶ toHomotopyCategory.obj Z.loop :=
  pointIsTerminalHo.from A ≫ toHomotopyCategory.map (fromPoint Z.loop)

/-- The sum of two morphisms that factor through a common morphism `v` and maps of spectra `a`
and `b` factors through `v` and the map "concatenate `a` and `b`". -/
theorem loopAdd_comp_map (v : A ⟶ toHomotopyCategory.obj B) (a b : B ⟶ Z.loop) :
    loopAdd Z (v ≫ toHomotopyCategory.map a) (v ≫ toHomotopyCategory.map b) =
      v ≫ toHomotopyCategory.map (prodLift a b ≫ loopMul Z) :=
  loopStructure.loopAdd_comp_map Z v a b

/-- Composition on the source side distributes over the sum. -/
theorem comp_loopAdd (v : A' ⟶ A) (f g : A ⟶ toHomotopyCategory.obj Z.loop) :
    v ≫ loopAdd Z f g = loopAdd Z (v ≫ f) (v ≫ g) :=
  loopStructure.comp_loopAdd Z v f g

/-- A morphism followed by the image of a constant map of spectra is the zero morphism. -/
theorem comp_map_toPoint_fromPoint (v : A ⟶ toHomotopyCategory.obj B) :
    v ≫ toHomotopyCategory.map (toPoint B ≫ fromPoint Z.loop) = loopZero A Z :=
  loopStructure.comp_map_toPoint_one Z v

/-- Composition on the source side preserves the zero morphism. -/
theorem comp_loopZero (v : A' ⟶ A) : v ≫ loopZero A Z = loopZero A' Z :=
  loopStructure.comp_loopZero Z v

/-- The zero morphism is a right unit for the sum. -/
theorem loopAdd_zero (f : A ⟶ toHomotopyCategory.obj Z.loop) : loopAdd Z f (loopZero A Z) = f :=
  loopStructure.loopAdd_zero Z f

/-- The zero morphism is a left unit for the sum of morphisms into a loop spectrum. -/
theorem zero_loopAdd (f : A ⟶ toHomotopyCategory.obj Z.loop) : loopAdd Z (loopZero A Z) f = f :=
  loopStructure.zero_loopAdd Z f

/-- The sum is associative. -/
theorem loopAdd_assoc (f g h : A ⟶ toHomotopyCategory.obj Z.loop) :
    loopAdd Z (loopAdd Z f g) h = loopAdd Z f (loopAdd Z g h) :=
  loopStructure.loopAdd_assoc Z f g h

/-- The sum of morphisms into the image of a loop spectrum is commutative. -/
theorem loopAdd_comm (f g : A ⟶ toHomotopyCategory.obj Z.loop) :
    loopAdd Z f g = loopAdd Z g f :=
  loopStructure.loopAdd_comm Z f g

variable (Y)

/-- The image in `ho S` of the weak equivalence `Y → Ω(Y ∧ S¹)` is an isomorphism. -/
instance isIso_map_loopUnit : IsIso (toHomotopyCategory.map Y.loopUnit) :=
  weakEquivalences.Q_inverts _ Y.weakEquivalences_loopUnit

/-- The sum of two morphisms of `ho S` into the image of a spectrum `Y`: the sum of the two
morphisms into the image of the loop spectrum `Ω(Y ∧ S¹)`, which is isomorphic to that of `Y`. -/
def hoAdd (f g : A ⟶ toHomotopyCategory.obj Y) : A ⟶ toHomotopyCategory.obj Y :=
  loopAdd Y.suspension (f ≫ toHomotopyCategory.map Y.loopUnit)
    (g ≫ toHomotopyCategory.map Y.loopUnit) ≫ inv (toHomotopyCategory.map Y.loopUnit)

variable (A) in
/-- The zero morphism of `ho S` into the image of a spectrum `Y`. -/
def hoZero : A ⟶ toHomotopyCategory.obj Y :=
  loopZero A Y.suspension ≫ inv (toHomotopyCategory.map Y.loopUnit)

/-- The opposite of a morphism of `ho S` into the image of a spectrum `Y`, given by the reversal
of loops of `Y ∧ S¹`. -/
def hoNeg (f : A ⟶ toHomotopyCategory.obj Y) : A ⟶ toHomotopyCategory.obj Y :=
  (f ≫ toHomotopyCategory.map Y.loopUnit) ≫ toHomotopyCategory.map (loopInv Y.suspension) ≫
    inv (toHomotopyCategory.map Y.loopUnit)

/-- The sum of two morphisms, seen in the image of the loop spectrum. -/
theorem hoAdd_comp_map_loopUnit (f g : A ⟶ toHomotopyCategory.obj Y) :
    hoAdd Y f g ≫ toHomotopyCategory.map Y.loopUnit =
      loopAdd Y.suspension (f ≫ toHomotopyCategory.map Y.loopUnit)
        (g ≫ toHomotopyCategory.map Y.loopUnit) :=
  loopStructure.homAdd_comp_map_unit Y f g

/-- The sum of morphisms of `ho S` is associative. -/
theorem hoAdd_assoc (f g h : A ⟶ toHomotopyCategory.obj Y) :
    hoAdd Y (hoAdd Y f g) h = hoAdd Y f (hoAdd Y g h) :=
  loopStructure.homAdd_assoc Y f g h

/-- The zero morphism is a right unit for the sum of morphisms of `ho S`. -/
theorem hoAdd_zero (f : A ⟶ toHomotopyCategory.obj Y) : hoAdd Y f (hoZero A Y) = f :=
  loopStructure.homAdd_zero Y f

/-- The zero morphism is a left unit for the sum of morphisms of `ho S`. -/
theorem zero_hoAdd (f : A ⟶ toHomotopyCategory.obj Y) : hoAdd Y (hoZero A Y) f = f :=
  loopStructure.zero_homAdd Y f

/-- The opposite of a morphism of `ho S` is a right inverse for the sum. -/
theorem hoAdd_neg (f : A ⟶ toHomotopyCategory.obj Y) : hoAdd Y f (hoNeg Y f) = hoZero A Y :=
  loopStructure.homAdd_neg Y f

/-- The sum of morphisms of `ho S` is commutative. -/
theorem hoAdd_comm (f g : A ⟶ toHomotopyCategory.obj Y) : hoAdd Y f g = hoAdd Y g f :=
  loopStructure.homAdd_comm Y f g

/-- Composition on the source side distributes over the sum of morphisms of `ho S`. -/
theorem comp_hoAdd (v : A' ⟶ A) (f g : A ⟶ toHomotopyCategory.obj Y) :
    v ≫ hoAdd Y f g = hoAdd Y (v ≫ f) (v ≫ g) :=
  loopStructure.comp_homAdd Y v f g

variable {Y} in
/-- Composition with the image of a map of spectra distributes over the sum of morphisms of
`ho S`. -/
theorem hoAdd_comp_map {Y' : SequentialSpectrum.{u}} (j : Y ⟶ Y')
    (f g : A ⟶ toHomotopyCategory.obj Y) :
    hoAdd Y f g ≫ toHomotopyCategory.map j =
      hoAdd Y' (f ≫ toHomotopyCategory.map j) (g ≫ toHomotopyCategory.map j) :=
  loopStructure.homAdd_comp_map j f g

/-- On the morphisms into the image of a loop spectrum, the sum of morphisms of `ho S` is the
sum given by the concatenation of loops. -/
theorem hoAdd_eq_loopAdd (f g : A ⟶ toHomotopyCategory.obj Z.loop) :
    hoAdd Z.loop f g = loopAdd Z f g :=
  loopStructure.homAdd_eq_loopAdd Z f g

/-- On the morphisms into the image of a loop spectrum, the zero morphism of `ho S` is the one
that factors through the point spectrum. -/
theorem hoZero_eq_loopZero : hoZero A Z.loop = loopZero A Z :=
  loopStructure.homZero_eq_loopZero Z

/-- The spectrum underlying an object of `ho S`: the objects of the localization are those of
the category of spectra. -/
def ofHo (B : HomotopyCategory.{u}) : SequentialSpectrum.{u} :=
  (Localization.Construction.objEquiv weakEquivalences).symm B

/-- Composition on the target side distributes over the sum of morphisms of `ho S`: this holds
for the images of maps of spectra and for the inverses of isomorphisms with this property, which
generate the morphisms of the localization. -/
theorem hoAdd_comp {B B' : HomotopyCategory.{u}} (φ : B ⟶ B') (f g : A ⟶ B) :
    hoAdd (ofHo B) f g ≫ φ = hoAdd (ofHo B') (f ≫ φ) (g ≫ φ) :=
  loopStructure.homAdd_comp φ f g

/-- The group of morphisms of `ho S` into the image of a spectrum. -/
abbrev hoAddGroup (A : HomotopyCategory.{u}) (Y : SequentialSpectrum.{u}) :
    AddGroup (A ⟶ toHomotopyCategory.obj Y) :=
  loopStructure.homAddGroup A Y

/-- The commutative group of morphisms of `ho S` into the image of a spectrum. -/
abbrev hoAddCommGroup (A : HomotopyCategory.{u}) (Y : SequentialSpectrum.{u}) :
    AddCommGroup (A ⟶ toHomotopyCategory.obj Y) :=
  loopStructure.homAddCommGroup A Y

/-- The structure of preadditive category on the homotopy category of spectra given by the sum
of morphisms. -/
abbrev hoPreadditive : Preadditive HomotopyCategory.{u} :=
  loopStructure.preadditive

/-- There is only one structure of preadditive category on the homotopy category of spectra:
a category with binary products has at most one. -/
theorem preadditive_eq_hoPreadditive (P : Preadditive HomotopyCategory.{u}) :
    P = hoPreadditive := by
  let _ := hoPreadditive.{u}
  have : HasBinaryBiproducts HomotopyCategory.{u} := HasBinaryBiproducts.of_hasBinaryProducts
  exact Subsingleton.elim _ _

end SequentialSpectrum
