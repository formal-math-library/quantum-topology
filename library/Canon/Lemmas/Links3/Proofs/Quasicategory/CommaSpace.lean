/-
The comma space of a map and the comma object of the map and the identity.
-/
import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.CobordismProgram.Models.DiscreteCones
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CommaSpace

/-!
# The comma space of a map

A point of `SSet.commaSpace f` is a point of the source of `f` with a path that starts at its image.
The end of the path is free, so this is the comma object `SSet.comma f (𝟙 Y)`.

## Main definitions

* `Published3.Links.CommaObject.commaIso`: the isomorphism.

## Main results

* `Published3.Links.CommaObject.existsUnique_commaIso`: it is the only one that respects the paths
  and their ends.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open CobordismGeneral.Localisation (comp_evVertex toEHomStdSimplexZero_cancel)

noncomputable section

namespace Published3.Links.CommaObject

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- A family of paths lies over a family of pairs exactly when the paths start at the images of the
first members and end at the second ones. -/
theorem comp_lift_evVertex_iff {W : SSet.{u}} (a : W ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (b : W ⟶ X ⊗ Y) :
    a ≫ lift (Y.evVertex 0) (Y.evVertex 1) =
        b ≫ ((f ≫ Y.toEHomStdSimplexZero) ⊗ₘ (𝟙 Y ≫ Y.toEHomStdSimplexZero)) ↔
      atTime 0 W ≫ uncurry a = (b ≫ fst _ _) ≫ f ∧ atTime 1 W ≫ uncurry a = b ≫ snd _ _ := by
  have h₀ : a ≫ lift (Y.evVertex 0) (Y.evVertex 1) ≫ fst _ _ =
      (atTime 0 W ≫ uncurry a) ≫ Y.toEHomStdSimplexZero :=
    (congrArg (a ≫ ·) (CartesianMonoidalCategory.lift_fst _ _)).trans (comp_evVertex a 0)
  have h₁ : a ≫ lift (Y.evVertex 0) (Y.evVertex 1) ≫ snd _ _ =
      (atTime 1 W ≫ uncurry a) ≫ Y.toEHomStdSimplexZero :=
    (congrArg (a ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans (comp_evVertex a 1)
  have k₀ : b ≫ ((f ≫ Y.toEHomStdSimplexZero) ⊗ₘ (𝟙 Y ≫ Y.toEHomStdSimplexZero)) ≫ fst _ _ =
      ((b ≫ fst _ _) ≫ f) ≫ Y.toEHomStdSimplexZero :=
    (congrArg (b ≫ ·) (CartesianMonoidalCategory.tensorHom_fst _ _)).trans (by simp)
  have k₁ : b ≫ ((f ≫ Y.toEHomStdSimplexZero) ⊗ₘ (𝟙 Y ≫ Y.toEHomStdSimplexZero)) ≫ snd _ _ =
      (b ≫ snd _ _) ≫ Y.toEHomStdSimplexZero :=
    (congrArg (b ≫ ·) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (by simp)
  constructor
  · intro h
    exact ⟨toEHomStdSimplexZero_cancel (h₀.symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst _ _) h).trans ((Category.assoc _ _ _).trans k₀)))),
      toEHomStdSimplexZero_cancel (h₁.symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) h).trans ((Category.assoc _ _ _).trans k₁))))⟩
  · rintro ⟨e₀, e₁⟩
    exact CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (h₀.trans ((congrArg (· ≫ Y.toEHomStdSimplexZero) e₀).trans
        (k₀.symm.trans (Category.assoc _ _ _).symm))))
      ((Category.assoc _ _ _).trans (h₁.trans ((congrArg (· ≫ Y.toEHomStdSimplexZero) e₁).trans
        (k₁.symm.trans (Category.assoc _ _ _).symm))))

/-- The comma space is the pullback of the two ends of a path along `f` and the identity. -/
theorem isPullback_commaSpace :
    IsPullback (commaSpace.path f) (lift (commaSpace.start f) (commaSpace.finish f))
      (lift (Y.evVertex 0) (Y.evVertex 1))
      ((f ≫ Y.toEHomStdSimplexZero) ⊗ₘ (𝟙 Y ≫ Y.toEHomStdSimplexZero)) := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => commaSpace.ofCylinder
    (s.snd ≫ fst _ _) (uncurry s.fst) ((comp_lift_evVertex_iff f _ _).1 s.condition).1)
      (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · refine (comp_lift_evVertex_iff f _ _).2 ⟨?_, ?_⟩
    · simpa [commaSpace.cylinder] using
        commaSpace.atTime_zero_cylinder (𝟙 (commaSpace f : SSet.{u}))
    · simpa [commaSpace.cylinder] using
        commaSpace.atTime_one_cylinder (𝟙 (commaSpace f : SSet.{u}))
  · exact (curry_uncurry s.fst :)
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← commaSpace.atTime_one_cylinder,
        commaSpace.cylinder_ofCylinder]
      exact ((comp_lift_evVertex_iff f _ _).1 s.condition).2
  · refine commaSpace.hom_ext ?_ ?_
    · rw [commaSpace.ofCylinder_start, ← h₂, Category.assoc, CartesianMonoidalCategory.lift_fst]
    · rw [commaSpace.cylinder_ofCylinder, commaSpace.cylinder]
      exact congrArg uncurry h₁

/-- The comma space of a map as the comma object of the map and the identity. -/
def commaIso : (commaSpace f : SSet.{u}) ≅ comma f (𝟙 Y) :=
  (isPullback_commaSpace f).isoPullback

/-- **Comma spaces.** There is exactly one isomorphism from the comma space of a map to the comma
object of the map and the identity that keeps the paths and their two ends. -/
theorem existsUnique_commaIso : ∃! e : (commaSpace f : SSet.{u}) ≅ comma f (𝟙 Y),
    e.hom ≫ comma.toArrow f (𝟙 Y) = commaSpace.path f ∧
      e.hom ≫ comma.toProd f (𝟙 Y) = lift (commaSpace.start f) (commaSpace.finish f) := by
  have h₁ : (commaIso f).hom ≫ comma.toArrow f (𝟙 Y) = commaSpace.path f :=
    (isPullback_commaSpace f).isoPullback_hom_fst
  have h₂ : (commaIso f).hom ≫ comma.toProd f (𝟙 Y) =
      lift (commaSpace.start f) (commaSpace.finish f) :=
    (isPullback_commaSpace f).isoPullback_hom_snd
  exact ⟨commaIso f, ⟨h₁, h₂⟩, fun e he =>
    Iso.ext (pullback.hom_ext (he.1.trans h₁.symm) (he.2.trans h₂.symm))⟩

end Published3.Links.CommaObject

end
