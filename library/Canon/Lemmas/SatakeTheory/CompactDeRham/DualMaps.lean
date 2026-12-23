import Canon.Lemmas.LanglandsSatake.Semisimple.CompactDeRhamExact

/-!
# Compactly supported cohomology and maps in the derived category

With perfect traces the cohomology `H_c^j(Z, M)` is, on the components of each dimension `n`, dual
to the maps from the extension by zero `M_Z` to `O_n⟦n - j⟧` in the derived category.

## Main results

* `SatakeTheory.exists_intExt_homEquiv`: extensions as maps in the derived category.
* `SatakeTheory.exists_compactDeRham_dualEquiv`: compactly supported cohomology.
-/

universe w' w u v t

open CategoryTheory Abelian DerivedCategory LanglandsStatement AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsSatake

noncomputable section

namespace SatakeTheory

section IntExt

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] [HasDerivedCategory.{w'} C]

/-- Extensions in an integer degree are maps in the derived category. -/
theorem exists_intExt_homEquiv (O : C) (i : ℤ) :
    ∃ e : ∀ A : C, IntExt A O i ≃ₗ[k]
        ((singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj O)⟦i⟧),
      ∀ {A B : C} (f : A ⟶ B) (φ : IntExt B O i),
        e A (IntExt.precomp (k := k) f O i φ) = (singleFunctor C 0).map f ≫ e B φ := by
  by_cases h : 0 ≤ i
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨fun A => (intExtEquiv (k := k) A O rfl).trans (Ext.homLinearEquiv (R := k)),
      fun {A B} f φ => ?_⟩
    change ((Ext.mk₀ f).comp (φ ⟨m, rfl⟩) (zero_add m)).hom = _ ≫ (φ ⟨m, rfl⟩).hom
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
  · have h0 : ∀ A : C, Subsingleton (IntExt A O i) := fun A =>
      ⟨fun a b => funext fun m => absurd m.2 (by omega)⟩
    have h1 : ∀ A : C, Subsingleton
        ((singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj O)⟦i⟧) := fun A =>
      subsingleton_hom_shift_of_neg A O (not_le.1 h)
    exact ⟨fun A => 0, fun f φ => Subsingleton.elim _ _⟩

end IntExt

section Trace

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  {O : SheafOfModules.{u} R} {n : ℕ} (τ : Ext.{u} O O (2 * n) →ₗ[k] k)
  (hτ : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))
  {Z : Set T} (hZ : IsLocallyClosed Z) (j : ℤ)

include hτ in
/-- With a perfect trace, the equivariant maps are dual to maps in the derived category. -/
theorem exists_equivariant_dualEquiv :
    ∃ e : ∀ M : SheafOfModules.{u} R,
        (SupportDual.equivariantFunctor k O hZ n j).obj M ≃ₗ[k] Module.Dual k
          ((singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶
            ((singleFunctor _ 0).obj O)⟦(n : ℤ) - j⟧),
      ∀ {M N : SheafOfModules.{u} R} (f : M ⟶ N)
        (x : (SupportDual.equivariantFunctor k O hZ n j).obj M)
        (φ : (singleFunctor _ 0).obj ((extendByZero hZ).obj N) ⟶
            ((singleFunctor _ 0).obj O)⟦(n : ℤ) - j⟧),
        e N (((SupportDual.equivariantFunctor k O hZ n j).map f).hom x) φ =
          e M x ((singleFunctor _ 0).map ((extendByZero hZ).map f) ≫ φ) := by
  obtain ⟨e, he⟩ := exists_intExt_homEquiv k O ((n : ℤ) - j)
  refine ⟨fun M =>
    (LinearEquiv.ofBijective _ (SupportDual.bijective_functional (M := M) τ hτ hZ j)).trans
      (e ((extendByZero hZ).obj M)).symm.dualMap, fun {M N} f x φ => ?_⟩
  refine congrArg (SupportDual.functional τ hZ j x) ?_
  refine ((LinearEquiv.symm_apply_eq _).2 ?_).symm
  exact (congrArg _ (LinearEquiv.apply_symm_apply _ φ).symm).trans (he _ _).symm

end Trace

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
  [P.IsClosedUnderIsomorphisms]
  (hO : ∀ n (a : ℤ), P (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧))
  (hd : ∀ n, HasNatDuality P k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
    (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧))
  {Z : Set X.left} (hZ : IsLocallyClosed Z) (j : ℤ)

include hO hd in
/-- Compactly supported cohomology is dual, on each part, to the maps to the shifts of the
structure module. -/
theorem exists_compactDeRham_dualEquiv :
    ∃ e : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X),
        (compactDeRham X hZ j).obj M ≃ₗ[k] ∀ n : ℕ, Module.Dual k
          ((singleFunctor _ 0).obj ((extendByZero hZ).obj M) ⟶
            ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦(n : ℤ) - j⟧),
      ∀ ⦃M N : SheafOfModules.{u} (differentialOperatorSheaf X)⦄ (f : M ⟶ N)
        (x : (compactDeRham X hZ j).obj M) (n : ℕ)
        (φ : (singleFunctor _ 0).obj ((extendByZero hZ).obj N) ⟶
            ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦(n : ℤ) - j⟧),
        e N (((compactDeRham X hZ j).map f).hom x) n φ =
          e M x n ((singleFunctor _ 0).map ((extendByZero hZ).map f) ≫ φ) := by
  have key := fun n => (exists_perfect_trace_self P hO hd n).elim fun τ hτ =>
    exists_equivariant_dualEquiv τ hτ hZ j
  choose e he using key
  exact ⟨fun M => LinearEquiv.piCongrRight fun n => e n M, fun _ _ f x n φ => he n f (x n) φ⟩

end SatakeTheory
