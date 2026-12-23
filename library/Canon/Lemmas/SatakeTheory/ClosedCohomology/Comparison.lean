import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Cohomology
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Duality

/-!
# The cohomology of a closed subset by duality

The classes of a closed subset `Z` of a smooth proper variety pair with the extensions with
supports in `Z` of the parts of the structure sheaf, and are the functionals on these.

## Main results

* `SatakeTheory.exists_endEquiv_equivariant`: endomorphisms of positive degree as functionals.
* `SatakeTheory.exists_pairedEquiv`: the classes of `Z` as functionals.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

section Generic

/-- Bijectivity of a family of maps, by functionals. -/
theorem bijective_of_functionals {ι V : Type*} {E D : ι → Type*} {F : ∀ n, E n → D n}
    (hF : ∀ n, Function.Bijective (F n)) {Φ : V → ∀ n, E n} {Λ : V → ∀ n, D n}
    (hΛ : Function.Bijective Λ) (h : ∀ x n, F n (Φ x n) = Λ x n) : Function.Bijective Φ := by
  have hP : Function.Bijective fun (y : ∀ n, E n) n => F n (y n) :=
    (Equiv.piCongrRight fun n => Equiv.ofBijective (F n) (hF n)).bijective
  refine (Function.Bijective.of_comp_iff' hP Φ).1 ?_
  convert hΛ
  exact funext fun x => funext fun n => h x n

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  {K : DerivedCategory (SheafOfModules.{u} R)} {O : ℕ → SheafOfModules.{u} R} {Z : Set T}
  {hZ : IsLocallyClosed Z} {κ : ∀ n, (singleFunctor _ 0).obj ((extendByZero hZ).obj (O n)) ⟶ K}
  {p : ∀ n, (singleFunctor _ 0).obj (O n) ⟶ K} {a : ℤ}

/-- Endomorphisms of positive degree as functionals on extensions with supports. -/
theorem exists_endEquiv_equivariant
    (hκ : ∀ n : ℕ, Function.Bijective
      fun β : K ⟶ ((singleFunctor _ 0).obj (O n))⟦(n : ℤ) - (a - n)⟧ => κ n ≫ β)
    (hp : Function.Bijective fun (x : K ⟶ K⟦a⟧) (n : ℕ) => p n ≫ x)
    {t : ∀ n, Module.Dual k ((singleFunctor _ 0).obj (O n) ⟶
      ((singleFunctor _ 0).obj (O n))⟦((2 * n : ℕ) : ℤ)⟧)}
    (ht : ∀ n, Function.Bijective fun y : (singleFunctor _ 0).obj (O n) ⟶ K⟦a⟧ =>
      (t n).comp (Linear.leftComp k _ y))
    (ht' : ∀ n, Function.Bijective fun y : (singleFunctor _ 0).obj (O n) ⟶
      ((singleFunctor _ 0).obj (O n))⟦((2 * n : ℕ) : ℤ)⟧ => (t n).comp (Linear.leftComp k _ y)) :
    ∃ Φ : ShiftedHom K K a ≃ₗ[k]
        ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n (a - n)).obj (O n),
      ∀ (x : ShiftedHom K K a) (n : ℕ)
        (β : ShiftedHom K ((singleFunctor _ 0).obj (O n)) ((n : ℤ) - (a - n))),
        (Φ x n).1 (extOfHom k _ _ _ (κ n ≫ β)) = Ext.homEquiv.symm (p n ≫ x.comp β
          (show _ = ((2 * n : ℕ) : ℤ) by push_cast; ring)) := by
  choose Ψ hΨ hΨ' using fun n : ℕ => exists_endPairing (k := k) (κ n) (p n) (N := 2 * n)
    (show (n : ℤ) - (a - n) + a = ((2 * n : ℕ) : ℤ) by push_cast; ring) (hκ n)
  let E := fun n : ℕ => (extOfHom k ((extendByZero hZ).obj (O n)) (O n) ((n : ℤ) - (a - n))).comp
    (Linear.leftComp k _ (κ n))
  have hE : ∀ n, Function.Bijective (E n) := fun n =>
    (bijective_extOfHom (k := k) _ _ _).comp (hκ n)
  obtain ⟨Λ, hΛ⟩ := exists_endEquiv_dual (k := k) p
    (fun n : ℕ => show (n : ℤ) - (a - n) + a = ((2 * n : ℕ) : ℤ) by push_cast; ring) hp t ht E hE
  let Φ : ShiftedHom K K a →ₗ[k]
      ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n (a - n)).obj (O n) :=
    LinearMap.pi fun n => LinearMap.codRestrict (SupportDual.equivariant (k := k) (O n) (O n) hZ n
      (a - n)) (Ψ n) fun x f b => hΨ' n x f b
  refine ⟨LinearEquiv.ofBijective Φ (bijective_of_functionals
    (fun n => SupportDual.bijective_functional (M := O n)
      ((t n).comp (Ext.homLinearEquiv (R := k)).toLinearMap)
        (bijective_yonedaMap_of_trace (t n) (ht' n)) hZ (a - n)) Λ.bijective
      fun x n => LinearMap.ext fun b => ?_), fun x n β => hΨ n x β⟩
  obtain ⟨β, rfl⟩ := (hE n).2 b
  refine (congrArg (fun z => t n (Ext.homLinearEquiv (R := k) z)) (hΨ n x β)).trans ?_
  exact (congrArg (t n) (Ext.homEquiv.apply_symm_apply _)).trans (hΛ x n β).symm

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}

/-- **The cohomology of a closed subset by duality.** -/
theorem exists_pairedEquiv [IsAlgClosed k]
    {κ : ∀ n, (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) ⟶ constantComplex X hZ}
    (hκ : ∀ n, (singleFunctor _ 0).map (restrictToClosed (structureModuleOfDim X n) hZ) ≫ κ n =
      (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
        toConstantComplex X hZ) (a : ℕ) :
    ∃ Φ : closedCohomology X hZ a ≃ₗ[k] Paired.closedCohomology X hZ a,
      ∀ (x : ShiftedHom (constantComplex X hZ) (constantComplex X hZ) (a : ℤ)) (n : ℕ)
        (β : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj (structureModuleOfDim X n))
          ((n : ℤ) - ((a : ℤ) - n))),
        (Φ x n).1 (extOfHom k _ _ _ (κ n ≫ β)) = Ext.homEquiv.symm
          (((singleFunctor _ 0).map (sectionsSupportedInι (structureModule X)
            (dimensionLocus X n)) ≫ toConstantComplex X hZ) ≫ x.comp β
              (show _ = ((2 * n : ℕ) : ℤ) by push_cast; ring)) := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  have hN : holonomicComplexes X ((constantComplex X hZ)⟦(a : ℤ)⟧) :=
    (holonomicComplexes X).le_shift _ _ (holonomicComplexes_constantComplex X hZ)
  have hN' := (supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift
    (a : ℤ) _ (supportOutside_constantComplex X hZ)
  choose t ht using exists_trace (X := X)
  have h₁ := fun n : ℕ => bijective_closedPart_comp hZ (hκ n) ((n : ℤ) - ((a : ℤ) - n))
  have h₂ := bijective_parts hN hN'
  simp only [← Category.assoc] at h₂
  have h₃ := fun n => ht n _ hN
  have h₄ := fun n => ht n _ (holonomicComplexes_shift_structureModuleOfDim X n ((2 * n : ℕ) : ℤ))
  have key := exists_endEquiv_equivariant (hZ := hZ.isLocallyClosed) (O := structureModuleOfDim X)
    h₁ h₂ h₃ h₄
  obtain ⟨Φ, hΦ⟩ := key
  exact ⟨Φ, hΦ⟩

end SatakeTheory

end
