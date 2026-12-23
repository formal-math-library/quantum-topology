import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.InfinityCat.CorrespondenceFibre

/-!
# Tuples of sections over one space

The family on correspondences whose spaces over the operations of pointed finite sets are all the
same space `Z`: its objects over a tuple are a coCartesian section over `Z` at each position.

## Main definitions

* `SatakeTheory.CoarseFunctor.constantFamily`: the family, with `constantFamily.proj`.
* `SatakeTheory.CoarseFunctor.constantFamily.pullback`: pullback along a map of spaces.
* `SatakeTheory.CoarseFunctor.constantFamily.ofSections`: sections as tuples in one position.
-/

universe w

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {B E Z Z' : SSet.{w}} (b : Z ⟶ B) {b' : Z' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})

variable (Z) in
/-- The operations of pointed finite sets, with a point of a fixed space. -/
abbrev constantOperations :
    nerve (Operation (𝟭 FinPtd.{w})) ⊗ Z ⟶ nerve (Operation (𝟭 FinPtd.{w})) :=
  fst _ _

/-- **The family of tuples of sections over one space.** -/
abbrev constantFamily : SSet.{w} :=
  correspondenceFamily (constantOperations Z) (snd _ _ ≫ b) p

/-- The positions of a tuple. -/
abbrev constantFamily.proj : constantFamily b p ⟶ NFin.{w} :=
  correspondenceFamily.proj (constantOperations Z) (snd _ _ ≫ b) p

/-- Pullback of tuples of sections along a map of spaces. -/
abbrev constantFamily.pullback (g : Z' ⟶ Z) (h : g ≫ b = b') :
    constantFamily b p ⟶ constantFamily b' p :=
  correspondenceFamily.pullback p (_ ◁ g) (whiskerLeft_fst _ _)
    ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) h))

/-- Sections as tuples in one position. -/
abbrev constantFamily.ofSections :
    (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) ⟶ constantFamily b p :=
  correspondenceFamily.ofSections (X := FinPtd.of 1) (r := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z) (snd _ _ ≫ b) p b
    (pullback.snd _ _ ≫ snd _ _) (Category.assoc _ _ _)

end SatakeTheory.CoarseFunctor

end
