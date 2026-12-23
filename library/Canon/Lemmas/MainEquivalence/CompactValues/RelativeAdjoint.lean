import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Universal arrows from the values of an exact functor to it

Let `H : C ⥤ D` be an exact functor that preserves coproducts, and suppose that every value `H X`
has a universal arrow to `H`.  Then the targets of these arrows are the values of an exact functor
`B : C ⥤ C` that preserves coproducts, and `B X` is compact as soon as `H X` is.  If `H` is
pullback along a chart `f`, then `B` is `f_! f^*`, although `f_!` itself need not exist.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_of_isUniversalArrowTo`: targets of universal arrows
  from compact objects are compact.
* `SatakeTheory.MainEquivalence.exists_functor_of_universalArrows`: the functor `B`.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D]

/-- **The target of a universal arrow from a compact object** to a functor that preserves coproducts
is compact. -/
theorem factorsFiniteSums_of_isUniversalArrowTo [HasCoproducts.{w} D] (H : C ⥤ D) [H.Additive]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {X : D} {Y : C} {η : X ⟶ H.obj Y}
    (hη : H.IsUniversalArrowTo η) (hX : factorsFiniteSums.{w} D X) :
    factorsFiniteSums.{w} C Y := fun J Z _ f => by
  obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict H Z hX (η ≫ H.map f)
  exact ⟨s, (hη _).1 (by simpa using hs)⟩

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- **Universal arrows from the values of an exact functor** to it come from an exact functor that
preserves coproducts. -/
theorem exists_functor_of_universalArrows (H : C ⥤ D) [H.CommShift ℤ] [H.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H]
    (h : ∀ X, ∃ (Y : C) (η : H.obj X ⟶ H.obj Y), H.IsUniversalArrowTo η) :
    ∃ (B : C ⥤ C) (_ : B.CommShift ℤ) (η : H ⟶ B ⋙ H), B.IsTriangulated ∧
      (∀ J : Type w, PreservesColimitsOfShape (Discrete J) B) ∧
      ∀ X, H.IsUniversalArrowTo (η.app X) := by
  let P := H.leftAdjointObjIsDefined
  let H' : C ⥤ P.FullSubcategory := P.lift H fun X =>
    (H.leftAdjointObjIsDefined_iff_exists_universal _).2 (h X)
  let adj : H.partialLeftAdjoint ⊣ H' := Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => H.partialLeftAdjointHomEquiv.trans
        (P.fullyFaithfulι.homEquiv (X := X) (Y := H'.obj Y)).symm
      homEquiv_naturality_left_symm := fun f g =>
        (H.partialLeftAdjointHomEquiv_comp_symm g.hom f).symm
      homEquiv_naturality_right := fun f g =>
        P.ι.map_injective (H.partialLeftAdjointHomEquiv_comp f g) }
  let _ := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  refine ⟨H' ⋙ H.partialLeftAdjoint, inferInstance,
    { app := fun X => (adj.unit.app (H'.obj X)).hom
      naturality := fun X Y f => congrArg (·.hom) (adj.unit.naturality (H'.map f)) },
    inferInstance, fun J => ?_, fun X W => ?_⟩
  · have : PreservesColimitsOfShape (Discrete J) (H' ⋙ P.ι) :=
      preservesColimitsOfShape_of_natIso (P.liftCompιIso H _).symm
    have := preservesColimitsOfShape_of_reflects_of_preserves H' P.ι (J := Discrete J)
    have := adj.leftAdjoint_preservesColimits
    infer_instance
  · have e : (fun φ : H.partialLeftAdjoint.obj (H'.obj X) ⟶ W =>
        (adj.unit.app (H'.obj X)).hom ≫ H.map φ) =
        P.fullyFaithfulι.homEquiv ∘ adj.homEquiv (H'.obj X) W :=
      funext fun φ => congrArg (·.hom) (adj.homEquiv_unit (H'.obj X) W φ).symm
    exact e ▸ P.fullyFaithfulι.homEquiv.bijective.comp (adj.homEquiv _ _).bijective

end SatakeTheory.MainEquivalence
