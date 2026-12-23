import Canon.Published3.QuantumInvariant.ImageColour
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Absorb

/-!
# The image of the Kirby colour

The proofs on the dichromatic invariant write the image of the Kirby colour under a functor in
families of simple objects of the two categories. When the family of the source has one object of
each class, this is the official image of the colour whose coefficients are the dimensions.

## Main result

* `Published3.Links.ImageColour.imageWeight_eq_imageColour`.
-/

open CategoryTheory MonoidalCategory

universe w v u v' u' i i'

namespace Published3.Links.ImageColour

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Canon.PivotalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Canon.IsFiniteSemisimpleSpherical k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] (F : C ⥤ D)

/-- **The image of the Kirby colour.** Let `J₀` be a family with one simple object of each class of
the source. The coefficient in the proofs of a simple object `J s` of the target is the official
coefficient of its class in the image of the colour of the dimensions. -/
theorem imageWeight_eq_imageColour {ι₀ : Type i'} [Fintype ι₀] {J₀ : ι₀ → C} [∀ x, Simple (J₀ x)]
    (hJ₀ : Function.Bijective fun x => TensorCat.SimpleClass.mk (J₀ x)) {ι : Type i} (J : ι → D)
    (s : ι) [Simple (J s)] :
    HandleCalculus.imageWeight (k := k) F J₀ J s =
      imageColour F (fun b => Canon.qdim k b.out) (TensorCat.SimpleClass.mk (J s)) := by
  rw [HandleCalculus.imageWeight, imageColour, ← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective _ hJ₀ fun x => ?_
  obtain ⟨e⟩ : Nonempty (J₀ x ≅ (TensorCat.SimpleClass.mk (J₀ x)).out) :=
    Quotient.exact (Quotient.out_eq (TensorCat.SimpleClass.mk (J₀ x))).symm
  obtain ⟨e'⟩ : Nonempty (J s ≅ (TensorCat.SimpleClass.mk (J s)).out) :=
    Quotient.exact (Quotient.out_eq (TensorCat.SimpleClass.mk (J s))).symm
  rw [Canon.qdim, Canon.qdim, Canon.catDim_congr e,
    (Linear.homCongr k e' (F.mapIso e)).finrank_eq]

end Published3.Links.ImageColour
