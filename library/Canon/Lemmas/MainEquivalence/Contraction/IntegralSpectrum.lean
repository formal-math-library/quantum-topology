import Canon.Lemmas.Algebra.Homology.DerivedCategory.ArrowGeneration
import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization
import Canon.Lemmas.MainEquivalence.Contraction.RootProduct

/-!
# Complexes with integral spectrum

Let `θ` be an element of a ring `A`. A complex of modules has integral spectrum if every class in
its cohomology is killed by a product of elements `θ - d`, for `d` integral. Such complexes form a
triangulated subcategory closed under coproducts.

## Main definitions

* `DerivedCategory.scalarArrow`: right multiplications, as arrows of the free module.
* `DerivedCategory.integralSpectrum`: the complexes with integral spectrum.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated Triangulated
open scoped ZeroObject

universe u

namespace DerivedCategory

variable {A : Type u} [Ring A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- Right multiplication by an element, as an arrow of the free module. -/
def scalarArrow (a : A) : freeObject A ⟶ freeObject A :=
  (singleFunctor _ 0).map (FilteredAlgebra.rightScalar (MulOpposite.op a))

theorem scalarArrow_one : scalarArrow (1 : A) = 𝟙 _ := by
  rw [scalarArrow, MulOpposite.op_one, FilteredAlgebra.rightScalar_one,
    CategoryTheory.Functor.map_id]

theorem scalarArrow_mul (a b : A) : scalarArrow (a * b) = scalarArrow a ≫ scalarArrow b := by
  rw [scalarArrow, MulOpposite.op_mul, FilteredAlgebra.rightScalar_mul, Functor.map_comp]
  rfl

theorem scalarArrow_add (a b : A) : scalarArrow (a + b) = scalarArrow a + scalarArrow b := by
  rw [scalarArrow, MulOpposite.op_add, FilteredAlgebra.rightScalar_add, Functor.map_add]
  rfl

theorem scalarArrow_zero : scalarArrow (0 : A) = 0 := by
  rw [scalarArrow, MulOpposite.op_zero, FilteredAlgebra.rightScalar_zero, Functor.map_zero]

theorem surjective_scalarArrow : Function.Surjective (scalarArrow (A := A)) := fun f => by
  obtain ⟨a, rfl⟩ := (scalarEquiv A).surjective f
  exact ⟨a.unop, rfl⟩

theorem injective_scalarArrow : Function.Injective (scalarArrow (A := A)) := fun _ _ h =>
  MulOpposite.op_injective ((scalarEquiv A).injective h)

/-- The complexes with integral spectrum: each class in the cohomology is killed by a product of
elements `θ - d`, for `d` integral. -/
def integralSpectrum (θ : A) : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) := fun X =>
  ∀ (j : ℤ) (f : freeObject A ⟶ X⟦j⟧), ∃ s : List ℤ, scalarArrow (rootProduct θ s) ≫ f = 0

variable (θ : A)

instance : (integralSpectrum θ).IsClosedUnderIsomorphisms where
  of_iso e hX j f := by
    obtain ⟨s, hs⟩ := hX j (f ≫ (shiftFunctor _ j).map e.inv)
    refine ⟨s, ?_⟩
    rw [← cancel_mono ((shiftFunctor _ j).map e.inv), assoc, hs, zero_comp]

instance : (integralSpectrum θ).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX j f => by
    let e := (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} A)) n j (n + j) rfl).app X
    obtain ⟨s, hs⟩ := hX (n + j) (f ≫ e.inv)
    refine ⟨s, ?_⟩
    rw [← cancel_mono e.inv, assoc, hs, zero_comp]⟩

instance : (integralSpectrum θ).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ j f => by
    obtain ⟨s, hs⟩ := h₃ j (f ≫ (shiftFunctor _ j).map T.mor₂)
    obtain ⟨g, hg⟩ : ∃ g, scalarArrow (rootProduct θ s) ≫ f =
        g ≫ ((Triangle.shiftFunctor _ j).obj T).mor₁ :=
      Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT j) _ (by
        show (scalarArrow (rootProduct θ s) ≫ f) ≫
          (j.negOnePow • (shiftFunctor _ j).map T.mor₂) = 0
        rw [Linear.comp_units_smul, assoc, hs, smul_zero])
    obtain ⟨t, ht⟩ := h₁ j g
    refine ⟨t ++ s, ?_⟩
    rw [rootProduct_append, scalarArrow_mul, assoc, hg]
    exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht).trans zero_comp)

instance : (integralSpectrum θ).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun j _ =>
    ⟨[], ((shiftFunctor _ j).map_isZero (isZero_zero _)).eq_of_tgt _ _⟩⟩

instance (J : Type u) : (integralSpectrum θ).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := fun X ⟨p⟩ j f => by
    classical
    obtain ⟨s, g, hg⟩ : ∃ (s : Finset J) (g : ∀ i, freeObject A ⟶ (p.diag.obj ⟨i⟩)⟦j⟧),
        f = ∑ i ∈ s, g i ≫ (shiftFunctor _ j).map (p.ι.app ⟨i⟩) :=
      exists_sum_comp_ι factorsFiniteSums_free
        (isColimitOfPreserves (shiftFunctor _ j) p.isColimit) f
    choose t ht using fun i => p.prop_diag_obj ⟨i⟩ j (g i)
    have key (s : Finset J) : ∃ r : List ℤ, ∀ i ∈ s, scalarArrow (rootProduct θ r) ≫ g i = 0 := by
      induction s using Finset.induction with
      | empty => exact ⟨[], fun i hi => absurd hi (Finset.notMem_empty i)⟩
      | insert i s hi ih =>
        obtain ⟨r, hr⟩ := ih
        refine ⟨r ++ t i, fun l hl => ?_⟩
        obtain rfl | hl := Finset.mem_insert.1 hl
        · rw [rootProduct_append, scalarArrow_mul, assoc, ht, comp_zero]
        · rw [rootProduct_append, (commute_rootProduct θ r (t i)).eq, scalarArrow_mul, assoc,
            hr l hl, comp_zero]
    obtain ⟨r, hr⟩ := key s
    refine ⟨r, ?_⟩
    rw [hg, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [← assoc, hr i hi, zero_comp]

end DerivedCategory

end
