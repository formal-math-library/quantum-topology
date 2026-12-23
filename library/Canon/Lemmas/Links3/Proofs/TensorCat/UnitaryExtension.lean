import Canon.Bridge.Proofs.TensorCat.PositiveTwist
import Canon.Lemmas.Links3.Proofs.Category.UnitaryBraided
import Canon.Lemmas.Links3.Proofs.TensorCat.ModularExtension
import Canon.Published3.ModularExtension.Unitary

/-!
# Unitary minimal modular extensions

A minimal modular extension in the sense of the proofs, `Canon.MinimalModularExtension`, has a
ribbon structure. It is unitary if it admits a dagger, positive as in a C*-category, that makes it a
unitary braided category and all simple objects have positive dimensions. The official
`Published3.IsUnitaryExtension` takes this dagger as an argument.

## Main results

* `Published3.Links.ModularExtension.isUnitaryExtension_iff`: the two notions agree.
-/

universe v u

open CategoryTheory TensorCat

namespace Published3.Links.ModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- **Unitary extensions.** A minimal modular extension of the proofs has positive dimensions and a
unitary structure with unitary braiding for which every `f† ∘ f` is also `g† ∘ g` for an
endomorphism `g`, exactly when some dagger makes it a unitary extension in the official sense, for
the twist of its ribbon structure. -/
theorem isUnitaryExtension_iff (M : Canon.MinimalModularExtension B) :
    letI := M.ribbon
    haveI : IsFusion ℂ M.carrier := IsFusion.of_otherFusionCategory ℂ M.carrier
    ((∃ U : Canon.MonoidalUnitaryStructure M.carrier,
        (∀ (X Y : M.carrier) (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ U.dagger f = g ≫ U.dagger g) ∧
        ∀ X Y : M.carrier, U.dagger (β_ X Y).hom = (β_ X Y).inv) ∧
      Canon.HasPositiveDimensions M.carrier) ↔ ∃ _D : DaggerCategory M.carrier,
      IsUnitaryExtension M.incl (otherTwist M.carrier) := by
  let _ := M.ribbon
  have := M.isModular
  have : IsFusion ℂ M.carrier := IsFusion.of_otherFusionCategory ℂ M.carrier
  have hpos : Canon.HasPositiveDimensions M.carrier ↔
      IsPositiveTwist (RingHom.id ℂ) (otherTwist M.carrier) := by
    refine ⟨isPositiveTwist_otherTwist, fun h X hX => ?_⟩
    obtain ⟨r, hr, hd⟩ := ((isPositiveTwist_iff_forall_simple _ _).1 h).2 X hX
    refine ⟨r, hr, ?_⟩
    rw [← hd]
    exact (catDim_toOtherRibbonCategory (otherTwist M.carrier) (isRibbon_otherTwist M.carrier)
      X).trans (endScalar_smul_id_eq IsFusion.unit_end _).symm
  refine (and_congr (Iff.trans ?_ (UnitaryFusion.isUnitary_iff M.carrier)) hpos).trans
    ⟨fun ⟨⟨D, hD⟩, h⟩ => ⟨D, isMinimalExtension_incl M, hD, h⟩,
      fun ⟨D, h⟩ => ⟨⟨D, h.isUnitaryBraidedFusion⟩, h.isPositiveTwist⟩⟩
  first
    | exact Iff.rfl
    | exact ⟨fun ⟨U, h, h'⟩ => ⟨U, h', h⟩, fun ⟨U, h', h⟩ => ⟨U, h, h'⟩⟩
    | exact ⟨fun ⟨U, h, h'⟩ => ⟨⟨U, h⟩, h'⟩, fun ⟨⟨U, h⟩, h'⟩ => ⟨U, h, h'⟩⟩
    | exact ⟨fun ⟨U, h, h'⟩ => ⟨⟨U, h'⟩, h⟩, fun ⟨⟨U, h'⟩, h⟩ => ⟨U, h, h'⟩⟩
    | (refine Iff.trans ?_ (UnitaryFusion.isUnitary_iff M.carrier).symm
       exact ⟨fun ⟨U, h, h'⟩ => ⟨(UnitaryFusion.equiv M.carrier ⟨U, h⟩).1,
          (UnitaryFusion.equiv M.carrier ⟨U, h⟩).2, by intros; apply h'⟩,
        fun ⟨D, hD⟩ => ⟨((UnitaryFusion.equiv M.carrier).symm ⟨D, hD.1⟩).1,
          ((UnitaryFusion.equiv M.carrier).symm ⟨D, hD.1⟩).2, fun X Y => by apply hD.2⟩⟩)

end Published3.Links.ModularExtension
