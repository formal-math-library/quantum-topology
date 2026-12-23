/-
The categories that categorify a group ring.
-/
import Canon.Lemmas.Checks.GroupRingCategorifications
import Canon.Lemmas.TensorCat.CategorificationIff
import Canon.Lemmas.TensorCat.Equivalence.Tensor

/-!
# The categories that categorify a group ring

Over an algebraically closed field a category is a categorification of the group ring `ℤ[G]`, with
the group elements as its basis, exactly when `G` is finite and it is a category `Vec_G^ω` of graded
vector spaces.

## Main results

* `TensorCat.isCategorification_groupRing_iff`: the criterion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

universe w x v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {G : Type x} [Group G]
  {i : MonoidAlgebra ℤ G ≃+* GrothendieckRing C}

/-- **The categorifications of a group ring are the categories `Vec_G^ω`.**  A category `C` with an
isomorphism `i` from `ℤ[G]` to its Grothendieck ring is a categorification of the group ring, with
the group elements as its basis, exactly when `G` is finite and for some 3-cocycle `ω` a tensor
equivalence from `Vec_G^ω` to `C` takes the one-dimensional object of each degree `g` to an object
of class `i g`. -/
theorem isCategorification_groupRing_iff :
    IsCategorification k C (Set.range (MonoidAlgebra.of ℤ G)) i ↔
      Finite G ∧ ∃ (ω : groupCohomology.mulCocycles₃ G kˣ) (F : VecG k ω ⥤ C) (_ : F.Monoidal)
        (_ : F.IsEquivalence), IsTensorFunctor k F ∧ ∀ g,
          i (MonoidAlgebra.of ℤ G g) = GrothendieckRing.mk (F.obj (VecG.single k ω g)) := by
  constructor
  · intro h
    exact ⟨(Set.finite_range_iff MonoidAlgebra.of_injective).1 h.finite,
      Checks.GroupRingCategorification.exists_isGradedSpaces
        { carrier := C
          isMultifusion := h.isMultifusion
          iso := i
          map_basis := (BundledBasedRing.range_basis_groupRing G).symm ▸ h.image_eq }⟩
  · rintro ⟨_, ω, F, _, _, hF, hmk⟩
    have : IsFusion k (VecG k ω) := VecG.isFusion
    have : IsMultifusion k C := IsTensorEquivalent.isMultifusion ⟨F, _, hF, ‹_›⟩
    refine ⟨inferInstance, inferInstance, this, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨F.obj (VecG.single k ω g), simple_obj F _, hmk g⟩
    · rintro _ ⟨Y, _, rfl⟩
      have : Simple (F.inv.obj Y) := simple_obj F.inv Y
      obtain ⟨j, _⟩ := VecG.exists_iso_single_of_simple (F.inv.obj Y)
      exact ⟨_, ⟨_, rfl⟩, (hmk _).trans (GrothendieckRing.mk_eq_of_iso
        (F.mapIso (asIso (VecG.incl _ j)) ≪≫ F.asEquivalence.counitIso.app Y))⟩

end TensorCat
