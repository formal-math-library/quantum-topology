import Canon.Other.Proofs.Lemmas.Algebra.BalancedTensor.Parts
import Canon.Other.Proofs.Lemmas.Category.Linear.PiLinear
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Algebra
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Induction and restriction between cyclotomic quotients

An object of the category `Modules P a` is a module over the cyclotomic quotient on `n` strands for
every `n`. Induction of colour `i` tensors with the diagrams whose new strand has colour `i`, and
restriction of colour `i` keeps the part on which the last strand has colour `i`.

## Main definitions

* `Canon.KLR.Cyclotomic.Modules`: the category.
* `Canon.KLR.Cyclotomic.induce`, `Canon.KLR.Cyclotomic.restrict`: the two functors.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra InductionPart

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [CommRing k]
  (P : KLRParameters D k) (a : I → Polynomial k)

namespace Cyclotomic

/-- A module over the cyclotomic quotient on each number of strands. -/
abbrev Modules : Type (max u v + 1) :=
  ∀ n, ModuleCat.{max u v} (CyclotomicAlgebra P n a)

variable {P a}

instance : Preadditive (Modules P a) := piPreadditive

instance : Linear k (Modules P a) := piLinear

/-- The colour `i` of the last strand. -/
def lastColour (n : ℕ) (i : I) : CyclotomicAlgebra P (n + 1) a :=
  cyclotomicMk P (n + 1) a (colour P n i)

lemma lastColour_mul_self (n : ℕ) (i : I) :
    lastColour (P := P) (a := a) n i * lastColour n i = lastColour n i := by
  rw [lastColour, ← map_mul, colour_mul_self]

lemma commute_lastColour (n : ℕ) (i : I) (b : CyclotomicAlgebra P n a) :
    Commute (addStrandQuot P n a b) (lastColour n i) := by
  obtain ⟨b, rfl⟩ := cyclotomicMk_surjective b
  exact (commute_addStrand_colour b i).map (cyclotomicMk P (n + 1) a)

variable (i : I)

/-- The modules of `induce`. -/
def induceObj (M : Modules P a) : Modules P a
  | 0 => ModuleCat.of _ PUnit.{max u v + 1}
  | n + 1 => inducedObj (M n) (commute_lastColour n i)

instance (M : Modules P a) : Subsingleton (induceObj i M 0) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Maps into the modules of `induce` on no strand are equal. -/
lemma hom_induceObj_zero {M : Modules P a} {L : ModuleCat.{max u v} (CyclotomicAlgebra P 0 a)}
    (f g : L ⟶ induceObj i M 0) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- The maps of `induce`. -/
def induceMap {M M' : Modules P a} (f : M ⟶ M') : induceObj i M ⟶ induceObj i M'
  | 0 => 0
  | n + 1 => inducedPartMap (commute_lastColour n i) (f n)

/-- Adding a strand of colour `i`. -/
def induce : Modules P a ⥤ Modules P a where
  obj := induceObj i
  map := induceMap i
  map_id _ := funext fun n => by
    cases n with
    | zero => exact hom_induceObj_zero i _ _
    | succ n => exact inducedPartMap_id _
  map_comp _ _ := funext fun n => by
    cases n with
    | zero => exact hom_induceObj_zero i _ _
    | succ n => exact inducedPartMap_comp _ _ _

instance : (induce (P := P) (a := a) i).Additive where
  map_add {_ M'} := funext fun n => by
    cases n with
    | zero => exact hom_induceObj_zero i (M := M') _ _
    | succ n => exact inducedPartMap_add _ _ _

instance : (induce (P := P) (a := a) i).Linear k where
  map_smul {_ M'} _ _ := funext fun n => by
    cases n with
    | zero => exact hom_induceObj_zero i (M := M') _ _
    | succ n => exact inducedPartMap_smul _ _ _

/-- Restricting to one strand fewer, the removed strand being of colour `i`. -/
def restrict : Modules P a ⥤ Modules P a where
  obj M n := restrictedObj (commute_lastColour n i) (M (n + 1))
  map f n := restrictedPartMap (commute_lastColour n i) (f (n + 1))
  map_id _ := funext fun _ => rfl
  map_comp _ _ := funext fun _ => rfl

instance : (restrict (P := P) (a := a) i).Additive where
  map_add := funext fun _ => rfl

instance : (restrict (P := P) (a := a) i).Linear k where
  map_smul _ _ := funext fun _ => restrictedPartMap_smul _ _ _

end Cyclotomic

end Canon.KLR

end
