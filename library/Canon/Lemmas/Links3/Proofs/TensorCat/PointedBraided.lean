import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.Links3.Proofs.TensorCat.VecG
import Canon.Other.Proofs.Category.Pointed.Braided
import Canon.TensorCat.VecG.Braided

/-!
# The braiding of graded vector spaces in the proofs

Some proofs work with a category `Canon.PointedBraided β` of graded vector spaces with trivial
associator, braided by a bicharacter `β`. A bicharacter is an abelian 3-cocycle `(1, β)`, and the
functor that keeps bases and matrices is a braided equivalence from the official braided category
of this cocycle to theirs.

## Main results

* `Published3.Links.PointedBraided.braiding_comp`: the two braidings agree.
* `Published3.Links.PointedBraided.comparison`: the functor, with instances that make it braided,
  linear and an equivalence.
-/

universe v u

open CategoryTheory MonoidalCategory groupCohomology

namespace Published3.Links.PointedBraided

open Canon.GradedVect Canon.VecG VecG

variable {k : Type v} [CommRing k] {A : Type u} [CommGroup A] (β : A →* A →* kˣ)

/-- The abelian 3-cocycle `(1, β)` of a bicharacter `β`. -/
abbrev abelianCocycle : mulAbelianCocycles₃ A kˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun a b => β a b) (fun _ _ _ => by simp) fun _ _ _ =>
    map_mul _ _ _

/-- The official category of graded vector spaces with trivial associator and braiding `β`. -/
abbrev Official : Type _ :=
  TensorCat.VecG k (mulAbelianCocycles₃.toCocycle (abelianCocycle β))

/-- The braiding of the proofs is that of the abelian 3-cocycle of the bicharacter. -/
theorem braiding_comp (X Y : Official β) :
    (Canon.PointedBraided.braiding β (obj X) (obj Y)).hom ≫ (VecG.tensorIso Y X).hom =
      (VecG.tensorIso X Y).hom ≫ map (β_ X Y).hom := by
  have h := map_mono (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.prodComm X.ι Y.ι)
    (TensorCat.VecG.degPreserving_prodComm X Y) fun p : X.ι × Y.ι => (β (X.deg p.1) (Y.deg p.2) : k)
  refine Eq.trans ?_ (congrArg ((VecG.tensorIso X Y).hom ≫ ·) h).symm
  simp only [VecG.tensorIso, Canon.PointedBraided.braiding]
  erw [monomial_comp_monomial, monomial_comp_monomial]
  · refine monomial_congr _ _ (fun _ => rfl) fun _ => ?_
    simp
  all_goals first | exact fun _ => rfl | exact fun _ => mul_comm _ _

/-- The functor from the official braided category to that of the proofs that keeps bases and
matrices. -/
def comparison : Official β ⥤ Canon.PointedBraided β :=
  VecG.comparison (mulAbelianCocycles₃.toCocycle (abelianCocycle β))

noncomputable instance : (comparison β).Monoidal :=
  inferInstanceAs (VecG.comparison (mulAbelianCocycles₃.toCocycle (abelianCocycle β))).Monoidal

noncomputable instance : (comparison β).Braided where
  braided X Y := (braiding_comp β X Y).symm

instance : (comparison β).Additive where

instance : (comparison β).Linear k where

instance : (comparison β).IsEquivalence :=
  inferInstanceAs (VecG.comparison (mulAbelianCocycles₃.toCocycle (abelianCocycle β))).IsEquivalence

end Published3.Links.PointedBraided
