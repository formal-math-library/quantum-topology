/-
Tests of the braided category of endomorphisms of the unit of a monoidal bicategory.
-/
import Canon.HigherFusion.BraidedDelooping
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingSwap
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided.Gray
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.AbelianCocycleCategory

/-!
# Tests of the endomorphisms of the unit

The braiding is not symmetric in general, so its direction matters.  With the convention of
`HigherFusion.braidedDelooping`, the delooping of a braided category `B` has as composite `f ≫ g`
the tensor product of `B`, and `f` slides past `g` from `(f ⊗ 1) ≫ (1 ⊗ g)` to `(1 ⊗ g) ≫ (f ⊗ 1)`
by the inverse of the braiding of `g` and `f`.  In the order of functions this slide goes the other
way, from `(1 ⊗ g) ∘ (f ⊗ 1)` to `(f ⊗ 1) ∘ (1 ⊗ g)`, so it is the inverse of the interchange, and
the endomorphisms of the unit are `B` with its own braiding.  For the semion the generator braids
with itself by `i` and not by `-i`.

For a linear Gray category, where associators and unitors are equalities, this is the braided
category of endomorphisms of the unit that the library has there.
-/

namespace AdditionalLemmas.EndUnitSanity

universe w v u

open CategoryTheory MonoidalCategory HigherFusion Supplements TensorCat
  TensorCat.AbelianCocycleCategory

/-- For a linear Gray category this is the braided category `Ω`. -/
theorem eq_gray {k : Type w} [Field k] {ι : Type} (C : LinearGrayCat.{w, u} k ι) (i : ι) :
    endUnitBraided (C.monoidalBicategory i) = C.endUnitBraided i :=
  EndUnit.endUnitBraided_monoidalBicategory C i

/-- In the delooping of `B` the braiding of `f` and `g` is their braiding in `B`. -/
theorem braiding_deloop {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    (f g : EndMonoidal (braidedDelooping B).tensorUnit.unit) :
    (((endUnitBraided (braidedDelooping B)).braiding f g).hom : (f : B) ⊗ g ⟶ (g : B) ⊗ f) =
      (β_ (f : B) (g : B)).hom := by
  change _ = (β_ (f : B) (g : B)).symm.inv
  letI := reverseBraiding B
  exact congrArg Iso.inv (Iso.ext (endSwap_deloop (B := B) _ g f))

/-- In the delooping of the semion the generator braids with itself by `i`. -/
theorem braiding_semion :
    (((endUnitBraided (braidedDelooping (AbelianCocycleCategory ℂ VecG.semion))).braiding
        (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom :
          delta VecG.semion VecG.genTwo ⊗ delta VecG.semion VecG.genTwo ⟶
            delta VecG.semion VecG.genTwo ⊗ delta VecG.semion VecG.genTwo) =
      Complex.I • 𝟙 (delta VecG.semion VecG.genTwo ⊗ delta VecG.semion VecG.genTwo) := by
  have h : (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom =
      (VecG.semion.1.2 VecG.genTwo VecG.genTwo : ℂ) • 𝟙 _ :=
    VecG.braiding_single_self VecG.semion VecG.genTwo
  rw [VecG.semion_braid, if_pos ⟨rfl, rfl⟩] at h
  have h' : (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom =
      Complex.I • 𝟙 _ :=
    h.trans (by simp [VecG.imagUnit])
  exact (braiding_deloop (B := AbelianCocycleCategory ℂ VecG.semion)
    (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).trans h'

end AdditionalLemmas.EndUnitSanity
