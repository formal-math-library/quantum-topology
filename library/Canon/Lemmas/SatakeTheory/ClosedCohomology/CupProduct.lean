import Canon.Lemmas.SatakeTheory.ClosedCohomology.Comparison
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaApex
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateExcision
import Canon.Lemmas.SatakeTheory.PinningPart2.CupProduct.Unique

/-!
# Cup products with the classes of a closed subset, in both descriptions

The classes of a closed subset `Z` of a smooth proper variety are the functionals on extensions with
supports in `Z`, and on a holonomic module on `Z` the cup product with a class is the one given by
its functional.

## Main results

* `SatakeTheory.exists_equiv_isCupProduct_iff`: the comparison.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

section Generic

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {Z : Set T} (hZ : IsClosed Z)

/-- Restriction of a class to a closed subset, in integer degrees. -/
theorem precomp_restrictToClosed_intMap
    [PreservesFiniteLimits (extendByZero (R := R) hZ.isLocallyClosed)]
    [PreservesFiniteColimits (extendByZero (R := R) hZ.isLocallyClosed)]
    {B A : SheafOfModules.{u} R} {i : ℤ} (h : IntExt B A i) :
    IntExt.precomp (k := k) (restrictToClosed B hZ) _ i
      (intMap (k := k) (extendByZero (R := R) hZ.isLocallyClosed) B A i h) =
      IntExt.postcomp (k := k) B (restrictToClosed A hZ) i h :=
  funext fun m => (Strata.comp_restrictToClosed_eq hZ (h m)).symm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  {K : DerivedCategory (SheafOfModules.{u} R)} {O M : SheafOfModules.{u} R}
  {κ : (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj O) ⟶ K}
  {p : (singleFunctor _ 0).obj O ⟶ K}
  (hκ : (singleFunctor _ 0).map (restrictToClosed O hZ) ≫ κ = p)

include hκ in
/-- The restriction to a closed subset of a class that comes from a complex on it. -/
theorem intMap_extOfHom
    [PreservesFiniteLimits (extendByZero (R := R) hZ.isLocallyClosed)]
    [PreservesFiniteColimits (extendByZero (R := R) hZ.isLocallyClosed)] {i : ℤ}
    (g : K ⟶ ((singleFunctor _ 0).obj M)⟦i⟧) :
    intMap (k := k) (extendByZero (R := R) hZ.isLocallyClosed) O M i (extOfHom k O M i (p ≫ g)) =
      extOfHom k _ _ i (κ ≫ g ≫ ((singleFunctor _ 0).map (restrictToClosed M hZ))⟦i⟧' ) := by
  have hinj : Function.Injective (IntExt.precomp (k := k) (restrictToClosed O hZ)
      ((extendByZero hZ.isLocallyClosed).obj M) i) := fun a b h => funext fun m =>
    (bijective_restrictToClosed_comp hZ
      (fun x hx => isZero_stalkAb_extendByZero hZ.isLocallyClosed M hx) O m.1).1 (congrFun h m)
  refine hinj ?_
  rw [precomp_restrictToClosed_intMap, ← extOfHom_postcomp, ← extOfHom_precomp, ← hκ]
  simp only [Category.assoc]

/-- **The cup product of a class that comes from a complex on `Z`.** -/
theorem endPairing_restriction
    [PreservesFiniteLimits (extendByZero (R := R) hZ.isLocallyClosed)]
    [PreservesFiniteColimits (extendByZero (R := R) hZ.isLocallyClosed)]
    {P : DerivedCategory (SheafOfModules.{u} R)} {p : (singleFunctor _ 0).obj O ⟶ P} {p' : P ⟶ K}
    (hκ : (singleFunctor _ 0).map (restrictToClosed O hZ) ≫ κ = p ≫ p') {a i j q s : ℤ} {N : ℕ}
    (h : j + a = N) {x : ShiftedHom K K a}
    {y : IntExt ((extendByZero hZ.isLocallyClosed).obj O) O j →ₗ[k] Ext O O N}
    (hy : ∀ β : ShiftedHom K ((singleFunctor _ 0).obj O) j,
      y (extOfHom k _ O j (κ ≫ β)) = Ext.homEquiv.symm ((p ≫ p') ≫ x.comp β h))
    (g : ShiftedHom K ((singleFunctor _ 0).obj M) i) (hs : i + a = s) (hj : i + q = j)
    (hq : s + q = N) (b : IntExt ((extendByZero hZ.isLocallyClosed).obj M) O q) :
    y (intComp (k := k) _ _ O i q j hj (intMap (k := k) (extendByZero (R := R) hZ.isLocallyClosed)
      O M i (extOfHom k O M i (p ≫ p' ≫ g))) b) =
      IntExt.comp (k := k) O M s q N hq (extOfHom k O M s (p ≫ p' ≫ x.comp g hs))
        (IntExt.precomp (k := k) (restrictToClosed M hZ) O q b) := by
  have h₁ := endPairing_intComp (k := k) (M := M) h hy (restrictToClosed M hZ) g hs hj b
  rwa [← intMap_extOfHom (k := k) hZ hκ, Category.assoc, Category.assoc] at h₁

omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)] in
/-- The value of the restriction of a class to a closed subset. -/
theorem equivariantOfExt_apply (O M : SheafOfModules.{u} R) (n : ℕ) (e : ℤ)
    (h : IntExt O M ((n : ℤ) + e))
    (b : IntExt ((extendByZero hZ.isLocallyClosed).obj M) O ((n : ℤ) - e)) :
    (((SupportDual.equivariantOfExt (k := k) O hZ n e).app M).hom h).1 b =
      IntExt.comp (k := k) O M _ _ (2 * n) (by push_cast; ring) h
        (IntExt.precomp (k := k) (restrictToClosed M hZ) O _ b) :=
  rfl

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}
  {κ : ∀ n, (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj
    (structureModuleOfDim X n)) ⟶ constantComplex X hZ}
  (hκ : ∀ n, (singleFunctor _ 0).map (restrictToClosed (structureModuleOfDim X n) hZ) ≫ κ n =
    (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
      toConstantComplex X hZ) {a : ℕ} {x : closedCohomology X hZ a}
  {y : Paired.closedCohomology X hZ a}
  (hy : ∀ (n : ℕ) (β : ShiftedHom (constantComplex X hZ)
      ((singleFunctor _ 0).obj (structureModuleOfDim X n)) ((n : ℤ) - ((a : ℤ) - n))),
    (y n).1 (extOfHom k _ _ _ (κ n ≫ β)) = Ext.homEquiv.symm
      (((singleFunctor _ 0).map (sectionsSupportedInι (structureModule X)
        (dimensionLocus X n)) ≫ toConstantComplex X hZ) ≫
          ShiftedHom.comp (C := DerivedCategory _) x β
            (show _ = ((2 * n : ℕ) : ℤ) by push_cast; ring)))
  {e : ℤ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

include hκ hy in
/-- A class that comes from `Z` has the composite as its cup product. -/
theorem isCupProduct_ambientClass
    (g : ∀ n : ℕ, ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) ((n : ℤ) + e)) :
    Paired.IsCupProduct y (e := e) (M := M) (fun n => ambientClass n (g n))
      fun n => ambientClass n (closedCup x (g n) _ (add_assoc _ _ _)) := by
  have := (exact_extendByZero X hZ).1
  have := (exact_extendByZero X hZ).2
  refine funext fun n => Subtype.ext (LinearMap.ext fun b => ?_)
  exact (endPairing_restriction (k := k) hZ (hκ n) _ (hy n) (g n) (add_assoc (n : ℤ) e a)
    (show (n : ℤ) + e + ((n : ℤ) - (e + a)) = (n : ℤ) - ((a : ℤ) - n) by ring)
    (show (n : ℤ) + (e + a) + ((n : ℤ) - (e + a)) = ((2 * n : ℕ) : ℤ) by push_cast; ring) b).symm

include hκ hy in
/-- **Cup products with the classes of a closed subset, in both descriptions.** -/
theorem isCupProduct_iff [IsAlgClosed k] (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)
    {h : (pointPushforward X e).obj M} {h' : (pointPushforward X (e + a)).obj M} :
    IsCupProduct x h h' ↔ Paired.IsCupProduct y h h' := by
  choose g hg using fun n => exists_ambientClass (hZ := hZ) hM hsupp n (h n)
  have key : ∀ g : ∀ n : ℕ, ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M)
      ((n : ℤ) + e), (∀ n, ambientClass n (g n) = h n) → (Paired.IsCupProduct y h h' ↔
        h' = fun n => ambientClass n (closedCup x (g n) _ (add_assoc _ _ _))) := fun g hg => by
    have h₁ := isCupProduct_ambientClass hκ hy g
    rw [funext hg] at h₁
    exact ⟨fun h₂ => (existsUnique_isCupProduct hM hsupp y h).unique h₂ h₁, fun h₂ => h₂ ▸ h₁⟩
  refine ⟨fun H => (key g hg).2 (funext fun n => ((H n).2 (g n) (hg n)).symm), fun H n =>
    ⟨⟨g n, hg n⟩, fun g' hg' => ?_⟩⟩
  have h₁ := congrFun ((key (Function.update g n g') fun m => ?_).1 H) n
  · rw [Function.update_self] at h₁
    exact h₁.symm
  · by_cases hm : m = n
    · subst hm
      rwa [Function.update_self]
    · rw [Function.update_of_ne hm, hg]

/-- **The cohomology of a closed subset and its cup products, in both descriptions.** -/
theorem exists_equiv_isCupProduct_iff [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [Smooth X.hom] [IsProper X.hom] {Z : Set X.left} (hZ : IsClosed Z) (a : ℕ) :
    ∃ Φ : closedCohomology X hZ a ≃ₗ[k] Paired.closedCohomology X hZ a,
      ∀ (x : closedCohomology X hZ a) (M : SheafOfModules.{u} (differentialOperatorSheaf X)),
        IsHolonomicDModule M →
        (∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) →
        ∀ (e : ℤ) (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M),
          IsCupProduct x h h' ↔ Paired.IsCupProduct (Φ x) h h' := by
  choose κ hκ using exists_closedPart (X := X) hZ
  obtain ⟨Φ, hΦ⟩ := exists_pairedEquiv hκ a
  exact ⟨Φ, fun x M hM hsupp e h h' => isCupProduct_iff hκ (hΦ x) hM hsupp⟩

end SatakeTheory

end
