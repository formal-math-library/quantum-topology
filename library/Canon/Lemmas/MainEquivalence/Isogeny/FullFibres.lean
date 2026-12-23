import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Fibres of full simplicial subsets

Maps to a fibre of a full simplicial subset are naturally equivalent when they are so in the whole
fibre.

## Main results

* `MainEquivalence.areNaturallyEquivalent_of_comp_fibreMap`
-/

noncomputable section

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace MainEquivalence

variable {T E B : SSet.{w}} {p : E ⟶ B} {s : B _⦋0⦌} {V : Set (E _⦋0⦌)}

variable (p s V) in
/-- The part of a fibre with vertices in a set. -/
abbrev fibrePart : (fibre p s : SSet.{w}).Subcomplex :=
  fullSubcomplex _ {x : (fibre p s : SSet.{w}) _⦋0⦌ | x.1 ∈ V}

variable (p s V) in
theorem range_fibrePart_le :
    SSet.Subcomplex.range ((fibrePart p s V).ι ≫ (fibre p s).ι) ≤ fullSubcomplex E V :=
  range_le_fullSubcomplex _ fun x => (vertex_mem_fullSubcomplex_iff _).1 x.2

variable (p s V) in
/-- It is the fibre of the part. -/
def fromFibrePart :
    (fibrePart p s V : SSet.{w}) ⟶ (fibre ((fullSubcomplex E V).ι ≫ p) s : SSet.{w}) :=
  SSet.Subcomplex.lift (SSet.Subcomplex.lift _ (range_fibrePart_le p s V)) (range_le_fibre _ _ _ (by
    rw [SSet.Subcomplex.lift_ι_assoc, Category.assoc, fibre_ι_comp, SSet.comp_const]))

theorem range_comp_fibreMap_le (F : T ⟶ (fibre ((fullSubcomplex E V).ι ≫ p) s : SSet.{w})) :
    SSet.Subcomplex.range (F ≫ fibreMap (fullSubcomplex E V).ι rfl s) ≤ fibrePart p s V :=
  range_le_fullSubcomplex _ fun x => (vertex_mem_fullSubcomplex_iff _).1 (F.app _ x).1.2

theorem lift_comp_fromFibrePart (F : T ⟶ (fibre ((fullSubcomplex E V).ι ≫ p) s : SSet.{w})) :
    SSet.Subcomplex.lift _ (range_comp_fibreMap_le F) ≫ fromFibrePart p s V = F :=
  rfl

/-- Maps to a fibre of a full simplicial subset that are naturally equivalent in the whole fibre. -/
theorem areNaturallyEquivalent_of_comp_fibreMap
    {F G : T ⟶ (fibre ((fullSubcomplex E V).ι ≫ p) s : SSet.{w})}
    (h : AreNaturallyEquivalent (F ≫ fibreMap (fullSubcomplex E V).ι rfl s)
      (G ≫ fibreMap (fullSubcomplex E V).ι rfl s)) : AreNaturallyEquivalent F G := by
  have h' := (areNaturallyEquivalent_of_comp_ι
    (f := SSet.Subcomplex.lift _ (range_comp_fibreMap_le F))
    (g := SSet.Subcomplex.lift _ (range_comp_fibreMap_le G)) h).comp_right (fromFibrePart p s V)
  exact h'

end MainEquivalence
