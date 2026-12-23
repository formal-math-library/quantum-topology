import Canon.Lemmas.MainEquivalence.Contraction.HomologyElements

/-!
# Complexes on which an element is locally nilpotent

The complexes of modules over a ring on whose cohomology a given element is locally nilpotent form a
triangulated subcategory with coproducts.

## Main results

* `DerivedCategory.powerTorsion_single`: complexes that are a module.
-/

noncomputable section

universe u

open CategoryTheory Category Limits Pretriangulated
open scoped ZeroObject

namespace DerivedCategory

variable {A : Type u} [Ring A] [HasDerivedCategory.{u} (ModuleCat.{u} A)] (x : A)

instance : (powerTorsion x).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ j f => by
    obtain ⟨s, hs⟩ := h₃ j (f ≫ (shiftFunctor _ j).map T.mor₂)
    obtain ⟨g, hg⟩ : ∃ g, scalarArrow (x ^ s) ≫ f =
        g ≫ ((Triangle.shiftFunctor _ j).obj T).mor₁ :=
      Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT j) _ (by
        show (scalarArrow (x ^ s) ≫ f) ≫ (j.negOnePow • (shiftFunctor _ j).map T.mor₂) = 0
        rw [Linear.comp_units_smul, assoc, hs, smul_zero])
    obtain ⟨t, ht⟩ := h₁ j g
    refine ⟨t + s, ?_⟩
    rw [pow_add, scalarArrow_mul, assoc, hg]
    exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht).trans zero_comp)

instance : (powerTorsion x).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun j _ =>
    ⟨0, ((shiftFunctor _ j).map_isZero (isZero_zero _)).eq_of_tgt _ _⟩⟩

instance (J : Type u) : (powerTorsion x).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := fun X ⟨p⟩ j f => by
    obtain ⟨s, g, rfl⟩ : ∃ (s : Finset J) (g : ∀ i, freeObject A ⟶ (p.diag.obj ⟨i⟩)⟦j⟧),
        f = ∑ i ∈ s, g i ≫ (shiftFunctor _ j).map (p.ι.app ⟨i⟩) :=
      exists_sum_comp_ι factorsFiniteSums_free
        (isColimitOfPreserves (shiftFunctor _ j) p.isColimit) f
    choose t ht using fun i => p.prop_diag_obj ⟨i⟩ j (g i)
    refine ⟨s.sup t, ?_⟩
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Nat.sub_add_cancel (Finset.le_sup (f := t) hi), pow_add, scalarArrow_mul, assoc,
      ← assoc (scalarArrow (x ^ t i)), ht, zero_comp, comp_zero]

variable {x}

/-- Modules on which an element is locally nilpotent, as complexes. -/
theorem powerTorsion_single {M : ModuleCat.{u} A} (h : ∀ m : M, ∃ c : ℕ, x ^ c • m = 0) :
    powerTorsion x ((singleFunctor _ 0).obj M) :=
  powerTorsion_iff.2 fun j m => by
    obtain hj | rfl | hj := lt_trichotomy j 0
    · have := ModuleCat.subsingleton_of_isZero (isZero_of_isGE ((singleFunctor _ 0).obj M) 0 j hj)
      exact ⟨0, Subsingleton.elim _ _⟩
    · let e := (singleHomologyIso M).toLinearEquiv
      obtain ⟨c, hc⟩ := h (e m)
      exact ⟨c, e.injective (by rw [map_smul, hc, map_zero])⟩
    · have := ModuleCat.subsingleton_of_isZero (isZero_of_isLE ((singleFunctor _ 0).obj M) 0 j hj)
      exact ⟨0, Subsingleton.elim _ _⟩

end DerivedCategory

end
