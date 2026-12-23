import Canon.Lemmas.MainEquivalence.Contraction.PositivePart

/-!
# Complexes with integral spectrum in terms of their homology

Arrows from the free module to a complex are the elements of its homology in degree zero. So a
complex has integral spectrum if and only if every element of its homology is killed by a product
of the `θ - d`, and an element of the ring acts locally nilpotently on it if and only if it does on
its homology.

## Main definitions

* `DerivedCategory.homologyElement`: the elements of the homology.

## Main results

* `DerivedCategory.integralSpectrum_iff`, `DerivedCategory.powerTorsion_iff`
-/

noncomputable section

open CategoryTheory Category

universe u

namespace DerivedCategory

variable {A : Type u} [Ring A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- Arrows from the free module are elements of the homology. -/
def homologyElement (X : DerivedCategory (ModuleCat.{u} A)) :
    (freeObject A ⟶ X) ≃+ (homologyFunctor (ModuleCat.{u} A) 0).obj X :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun f => ((singleHomologyIso (ModuleCat.of A A)).inv ≫
      (homologyFunctor _ 0).map f).hom (1 : A)) fun f g => by
        rw [Functor.map_add, Preadditive.comp_add]
        rfl)
    ⟨fun f g h => (existsUnique_map_homologyFunctor _).unique
        (ModuleCat.hom_ext (LinearMap.ext_ring h)) rfl,
      fun x => by
        obtain ⟨f, hf, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of A A) (Y := X)
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A _ x))
        exact ⟨f, (congrArg (fun g => g.hom (1 : A)) hf).trans (one_smul A x)⟩⟩

theorem homologyElement_scalarArrow {X : DerivedCategory (ModuleCat.{u} A)} (a : A)
    (f : freeObject A ⟶ X) :
    homologyElement X (scalarArrow a ≫ f) = a • homologyElement X f := by
  have h := singleHomologyIso_inv_naturality (FilteredAlgebra.rightScalar (MulOpposite.op a))
  have h' : (singleHomologyIso (ModuleCat.of A A)).inv ≫
      (homologyFunctor _ 0).map (scalarArrow a ≫ f) =
        FilteredAlgebra.rightScalar (MulOpposite.op a) ≫
          (singleHomologyIso (ModuleCat.of A A)).inv ≫ (homologyFunctor _ 0).map f := by
    rw [Functor.map_comp, ← assoc, ← assoc, h]
    rfl
  refine (congrArg (fun g => g.hom (1 : A)) h').trans ?_
  refine Eq.trans ?_ (((singleHomologyIso (ModuleCat.of A A)).inv ≫
    (homologyFunctor _ 0).map f).hom.map_smul a (1 : A))
  change ((singleHomologyIso (ModuleCat.of A A)).inv ≫ (homologyFunctor _ 0).map f).hom _ = _
  congr 1
  change (1 : A) • a = a • (1 : A)
  rw [one_smul, smul_eq_mul, mul_one]

/-- Being killed by one element of a family means the same for arrows from the free module and for
elements of the homology. -/
theorem forall_exists_scalarArrow_iff {ι : Sort*} (a : ι → A)
    {X : DerivedCategory (ModuleCat.{u} A)} :
    (∀ (j : ℤ) (f : freeObject A ⟶ X⟦j⟧), ∃ i, scalarArrow (a i) ≫ f = 0) ↔
      ∀ (j : ℤ) (x : (homologyFunctor (ModuleCat.{u} A) j).obj X), ∃ i, a i • x = 0 := by
  refine forall_congr' fun j => ?_
  have e : (homologyFunctor (ModuleCat.{u} A) 0).obj (X⟦j⟧) ≃ₗ[A]
      (homologyFunctor (ModuleCat.{u} A) j).obj X :=
    (((homologyFunctor (ModuleCat.{u} A) 0).shiftIso j 0 j (add_zero j)).app X).toLinearEquiv
  refine ⟨fun h x => ?_, fun h f => ?_⟩
  · obtain ⟨i, hi⟩ := h ((homologyElement _).symm (e.symm x))
    refine ⟨i, e.symm.injective ?_⟩
    have := congrArg (homologyElement _) hi
    rw [homologyElement_scalarArrow, AddEquiv.apply_symm_apply, map_zero] at this
    rw [map_smul, this, map_zero]
  · obtain ⟨i, hi⟩ := h (e (homologyElement _ f))
    refine ⟨i, (homologyElement _).injective (e.injective ?_)⟩
    rw [homologyElement_scalarArrow, map_smul, hi, map_zero, map_zero]

theorem integralSpectrum_iff {θ : A} {X : DerivedCategory (ModuleCat.{u} A)} :
    integralSpectrum θ X ↔ ∀ (j : ℤ) (x : (homologyFunctor (ModuleCat.{u} A) j).obj X),
      ∃ s, rootProduct θ s • x = 0 :=
  forall_exists_scalarArrow_iff (rootProduct θ)

theorem powerTorsion_iff {a : A} {X : DerivedCategory (ModuleCat.{u} A)} :
    powerTorsion a X ↔ ∀ (j : ℤ) (x : (homologyFunctor (ModuleCat.{u} A) j).obj X),
      ∃ c : ℕ, a ^ c • x = 0 :=
  forall_exists_scalarArrow_iff fun c : ℕ => a ^ c

end DerivedCategory

end
