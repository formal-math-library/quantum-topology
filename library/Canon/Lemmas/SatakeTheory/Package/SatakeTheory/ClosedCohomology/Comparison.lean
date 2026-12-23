import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Duality

/-!
# The cohomology of a closed subset by duality

The classes of a closed subset `Z` of a smooth proper variety pair with the extensions with
supports in `Z` of the parts of the structure sheaf, and are the functionals on these.

## Main results

* `SatakeTheory.exists_endEquiv_equivariant`: endomorphisms of positive degree as functionals.
* `SatakeTheory.exists_pairedEquiv`: the classes of `Z` as functionals.
-/

universe w' v' w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

open ClassicalLanglands LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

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

/-- Composition with `f` is bijective on the maps to `N`. -/
def IsBijectiveBefore {C : Type*} [Category C] {A K : C} (f : A ⟶ K) (N : C) : Prop :=
  Function.Bijective fun g : K ⟶ N => f ≫ g

/-- Composition with a family of maps `f` is bijective on the maps to `N`. -/
def IsBijectiveFamily {C ι : Type*} [Category C] {A : ι → C} {K : C} (f : ∀ i, A i ⟶ K) (N : C) :
    Prop :=
  Function.Bijective fun (g : K ⟶ N) (i : ι) => f i ≫ g

/-- The pairing of the maps `A ⟶ N` and `N ⟶ B` by a functional `t` is perfect on the left. -/
def IsPerfectAt {k C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C] {A B : C}
    (t : Module.Dual k (A ⟶ B)) (N : C) : Prop :=
  Function.Bijective fun y : A ⟶ N => t.comp (Linear.leftComp k B y)

/-- One functional pairs the maps from `A` to `N` and to `N'` with those from there to `B`. -/
def HasPerfectAt (k : Type*) {C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
    (A B N N' : C) : Prop :=
  ∃ t : Module.Dual k (A ⟶ B), IsPerfectAt t N ∧ IsPerfectAt t N'

/-- An equivalence with a property, for other names of its data. -/
theorem exists_equiv_of_heq {k : Type*} [Field k] {C C' : Type w'} [cC : Category.{v'} C]
    [cC' : Category.{v'} C'] [pC : Preadditive C] [pC' : Preadditive C'] [lC : Linear k C]
    [lC' : Linear k C'] [sC : HasShift C ℤ] [sC' : HasShift C' ℤ] {K : C} {K' : C'} {a : ℤ}
    {B B' : ModuleCat.{v} k} {P : ShiftedHom K K a → B → Prop}
    {P' : ShiftedHom K' K' a → B' → Prop}
    (h : ∃ Φ : ShiftedHom K K a ≃ₗ[k] B, ∀ x, P x (Φ x)) (hC : C = C')
    (hc : HEq cC cC') (hp : HEq pC pC') (hl : HEq lC lC') (hs : HEq sC sC') (hK : HEq K K')
    (hB : B = B') (hP : HEq P P') :
    ∃ Φ : ModuleCat.of k (ShiftedHom K' K' a) ≃ₗ[k] B', ∀ x : ShiftedHom K' K' a, P' x (Φ x) := by
  subst hC hB
  cases hc
  cases hp
  cases hl
  cases hs
  cases hK
  cases hP
  exact h

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  {K : DerivedCategory (SheafOfModules.{u} R)} {O : ℕ → SheafOfModules.{u} R} {Z : Set T}
  {hZ : IsLocallyClosed Z} {κ : ∀ n, (singleFunctor _ 0).obj ((extendByZero hZ).obj (O n)) ⟶ K}
  {p : ∀ n, (singleFunctor _ 0).obj (O n) ⟶ K} {a : ℤ}

variable (k κ p) in
/-- The functionals `y` on extensions with supports are the composition with `x`. -/
def IsComposition (x : ShiftedHom K K a)
    (y : ∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n (a - n)).obj (O n)) : Prop :=
  ∀ (n : ℕ) (β : ShiftedHom K ((singleFunctor _ 0).obj (O n)) ((n : ℤ) - (a - n))),
    (y n).1 (extOfHom k _ _ _ (κ n ≫ β)) = Ext.homEquiv.symm (p n ≫ x.comp β
      (show _ = ((2 * n : ℕ) : ℤ) by push_cast; ring))

variable (k κ p a) in
/-- The endomorphisms of positive degree are the functionals on extensions with supports. -/
def HasCompositionEquiv : Prop :=
  ∃ Φ : ShiftedHom K K a ≃ₗ[k]
      ModuleCat.of k (∀ n : ℕ, (SupportDual.equivariantFunctor k (O n) hZ n (a - n)).obj (O n)),
    ∀ x, IsComposition k κ p x (Φ x)

/-- Endomorphisms of positive degree as functionals on extensions with supports. -/
theorem exists_endEquiv_equivariant
    (hκ : ∀ n : ℕ, IsBijectiveBefore (κ n) (((singleFunctor _ 0).obj (O n))⟦(n : ℤ) - (a - n)⟧))
    (hp : IsBijectiveFamily p (K⟦a⟧))
    (ht : ∀ n, HasPerfectAt k ((singleFunctor _ 0).obj (O n))
      (((singleFunctor _ 0).obj (O n))⟦((2 * n : ℕ) : ℤ)⟧) (K⟦a⟧)
      (((singleFunctor _ 0).obj (O n))⟦((2 * n : ℕ) : ℤ)⟧)) : HasCompositionEquiv k κ p a := by
  choose t ht ht' using ht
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

/-- The functional `y` on extensions with supports in `Z` is composition with the class `x`. -/
def IsPaired {a : ℕ} (x : closedCohomology X hZ a) (y : Paired.closedCohomology X hZ a) : Prop :=
  ∃ κ : ∀ n, (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) ⟶ constantComplex X hZ,
    (∀ n, (singleFunctor _ 0).map (restrictToClosed (structureModuleOfDim X n) hZ) ≫ κ n =
      (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
          toConstantComplex X hZ) ∧
    IsComposition k κ (fun n =>
      (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
          toConstantComplex X hZ) x y

/-- **The cohomology of a closed subset by duality.** -/
theorem exists_pairedEquiv [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] {Z : Set X.left} (hZ : IsClosed Z) (a : ℕ) :
    ∃ Φ : closedCohomology X hZ a ≃ₗ[k] Paired.closedCohomology X hZ a, ∀ x, IsPaired x (Φ x) := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  have hN : holonomicComplexes X ((constantComplex X hZ)⟦(a : ℤ)⟧) :=
    (holonomicComplexes X).le_shift _ _ (holonomicComplexes_constantComplex X hZ)
  have hN' := (supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift
    (a : ℤ) _ (supportOutside_constantComplex X hZ)
  choose κ hκ using exists_closedPart (X := X) hZ
  have h₁ (n : ℕ) : IsBijectiveBefore (κ n) _ :=
    bijective_closedPart_comp hZ (hκ n) ((n : ℤ) - ((a : ℤ) - n))
  have h₂ := bijective_parts hN hN'
  simp only [← Category.assoc] at h₂
  have h₂' : IsBijectiveFamily _ _ := h₂
  have h₃ (n : ℕ) : HasPerfectAt k _ _ _ _ := (exists_trace (X := X) n).imp fun t ht =>
    ⟨ht _ hN, ht _ (holonomicComplexes_shift_structureModuleOfDim X n ((2 * n : ℕ) : ℤ))⟩
  have key := exists_endEquiv_equivariant (hZ := hZ.isLocallyClosed)
    (O := structureModuleOfDim X) h₁ h₂' h₃
  have key' := exists_equiv_of_heq (K' := constantComplex X hZ)
    (B' := Paired.closedCohomology X hZ a) key rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl rfl
    HEq.rfl
  exact key'.imp fun Φ h x => ⟨κ, hκ, h x⟩

end SatakePackage.SatakeTheory

end
