import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Comparison
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Unique
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateExcision
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaApex

/-!
# Cup products with the classes of a closed subset, in both descriptions

The classes of a closed subset `Z` of a smooth proper variety are the functionals on extensions with
supports in `Z`, and on a holonomic module on `Z` the cup product with a class is the one given by
its functional.

## Main results

* `SatakeTheory.exists_ambientClass`: the classes of a holonomic module on `Z` come from `Z`.
* `SatakeTheory.exists_equiv_isCupProduct_iff`: the comparison.
-/

universe w' v' w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

open ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

section Generic

/-- An equation between values of maps out of products of extension functors, for other names of
their data. -/
theorem app_eq_of_heq {k : Type u} [Field k] {C C' : Type w'} [cC : Category.{v'} C]
    [cC' : Category.{v'} C'] [aC : Abelian C] [aC' : Abelian C'] [lC : Linear k C]
    [lC' : Linear k C'] [HasExt.{u} C] [HasExt.{u} C'] {O : ℕ → C} {O' : ℕ → C'} {i j : ℕ → ℤ}
    {G : C ⥤ ModuleCat.{u} k} {G' : C' ⥤ ModuleCat.{u} k}
    {α : moduleProduct (fun n => IntExt.functor k (O n) (i n)) ⟶ G}
    {β : moduleProduct (fun n => IntExt.functor k (O n) (j n)) ⟶ G}
    {α' : moduleProduct (fun n => IntExt.functor k (O' n) (i n)) ⟶ G'}
    {β' : moduleProduct (fun n => IntExt.functor k (O' n) (j n)) ⟶ G'} {M : C} {M' : C'}
    {a : ∀ n, IntExt (O n) M (i n)} {b : ∀ n, IntExt (O n) M (j n)}
    {a' : ∀ n, IntExt (O' n) M' (i n)} {b' : ∀ n, IntExt (O' n) M' (j n)}
    (h : (α.app M).hom a = (β.app M).hom b) (hC : C = C') (hc : HEq cC cC') (ha : HEq aC aC')
    (hl : HEq lC lC') (hO : HEq O O') (hG : HEq G G') (hα : HEq α α') (hβ : HEq β β')
    (hM : HEq M M') (ha : HEq a a') (hb : HEq b b') : (α'.app M').hom a' = (β'.app M').hom b' := by
  subst hC
  cases hc
  cases ‹HEq aC aC'›
  cases hl
  cases hO
  cases hG
  cases hα
  cases hβ
  cases hM
  cases ha
  cases hb
  exact h

/-- A relation with unique values that holds for the values `c` of all `g` is the one given by `c`,
if every argument comes from some `g`. -/
theorem iff_of_existsUnique {G A B : ℕ → Type*} {f : ∀ n, G n → A n} {c : ∀ n, G n → B n}
    {Q : (∀ n, A n) → (∀ n, B n) → Prop} (hf : ∀ n, Function.Surjective (f n))
    (hQ : ∀ g : ∀ n, G n, Q (fun n => f n (g n)) fun n => c n (g n)) (hu : ∀ a, ∃! b, Q a b)
    (h : ∀ n, A n) (h' : ∀ n, B n) :
    (∀ n, (∃ g, f n g = h n) ∧ ∀ g, f n g = h n → c n g = h' n) ↔ Q h h' := by
  choose g hg using fun n => hf n (h n)
  have key (g : ∀ n, G n) (hg : ∀ n, f n (g n) = h n) : Q h h' ↔ h' = fun n => c n (g n) := by
    have h₁ := hQ g
    rw [funext hg] at h₁
    exact ⟨fun h₂ => (hu h).unique h₂ h₁, fun h₂ => h₂ ▸ h₁⟩
  refine ⟨fun H => (key g hg).2 (funext fun n => ((H n).2 (g n) (hg n)).symm), fun H n =>
    ⟨⟨g n, hg n⟩, fun g' hg' => ?_⟩⟩
  have h₁ := congrFun ((key (Function.update g n g') fun m => ?_).1 H) n
  · rw [Function.update_self] at h₁
    exact h₁.symm
  · by_cases hm : m = n
    · subst hm
      rwa [Function.update_self]
    · rw [Function.update_of_ne hm, hg]

/-- The class of a map that factors through two complexes. -/
def factoredClass {C : Type*} [Category C] [Abelian C] [HasExt C] [HasDerivedCategory C] {A M : C}
    {P K : DerivedCategory C} (s : (singleFunctor C 0).obj A ⟶ P) (t : P ⟶ K) {i : ℤ}
    (g : ShiftedHom K ((singleFunctor C 0).obj M) i) : IntExt A M i :=
  fun m => Ext.homEquiv.symm (m.2.symm ▸ s ≫ t ≫ g)

/-- Every class comes from a complex whose maps give all maps in the derived category. -/
theorem exists_factoredClass {k C : Type*} [Field k] [Category C] [Abelian C] [Linear k C]
    [HasExt C] [HasDerivedCategory C] {A M : C} {P K : DerivedCategory C}
    {s : (singleFunctor C 0).obj A ⟶ P} {t : P ⟶ K} {i : ℤ}
    (hs : ∀ φ, ∃ g : K ⟶ ((singleFunctor C 0).obj M)⟦i⟧, s ≫ t ≫ g = φ) (h : IntExt A M i) :
    ∃ g : ShiftedHom K ((singleFunctor C 0).obj M) i, factoredClass s t g = h := by
  obtain ⟨φ, rfl⟩ := (bijective_extOfHom (k := k) _ _ i).2 h
  exact (hs φ).imp fun _ hg => congrArg (extOfHom k A M i) hg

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

/-- **The cup product of classes that come from a complex on `Z`, on all parts.** -/
theorem restriction_factoredClass [(extendByZero (R := R) hZ.isLocallyClosed).Linear k]
    {B : ℕ → SheafOfModules.{u} R} {P : DerivedCategory (SheafOfModules.{u} R)}
    {κ : ∀ n, (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj (B n)) ⟶ K}
    {p : ∀ n, (singleFunctor _ 0).obj (B n) ⟶ P} {p' : P ⟶ K}
    (hκ : ∀ n, (singleFunctor _ 0).map (restrictToClosed (B n) hZ) ≫ κ n = p n ≫ p') {a : ℕ}
    {x : ShiftedHom K K (a : ℤ)} {y : ∀ n : ℕ, (SupportDual.equivariantFunctor k (B n)
      hZ.isLocallyClosed n ((a : ℤ) - n)).obj (B n)}
    (hy : IsComposition k κ (fun n => p n ≫ p') x y) {e : ℤ}
    (g : ∀ n : ℕ, ShiftedHom K ((singleFunctor _ 0).obj M) ((n : ℤ) + e)) :
    ((moduleProductMap fun n => SupportDual.equivariantOfExt (k := k) (B n) hZ n (e + a)).app
        M).hom (fun n => factoredClass (p n) p' (x.comp (g n) (add_assoc (n : ℤ) e a))) =
      ((moduleProductMap fun n => supportCupMap hZ.isLocallyClosed (B n) n e (y n)).app M).hom
        fun n => factoredClass (p n) p' (g n) := by
  have := (exact_extendByZero_sheaf (R := R) hZ.isLocallyClosed).1
  have := (exact_extendByZero_sheaf (R := R) hZ.isLocallyClosed).2
  refine funext fun n => Subtype.ext (LinearMap.ext fun b => ?_)
  exact (endPairing_restriction (k := k) hZ (hκ n) _ (hy n) (g n) (add_assoc (n : ℤ) e a)
    (show (n : ℤ) + e + ((n : ℤ) - (e + a)) = (n : ℤ) - ((a : ℤ) - n) by ring)
    (show (n : ℤ) + (e + a) + ((n : ℤ) - (e + a)) = ((2 * n : ℕ) : ℤ) by push_cast; ring) b).symm

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z} {a : ℕ} {x : closedCohomology X hZ a}
  {y : Paired.closedCohomology X hZ a} {e : ℤ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A class that factors through `Z` has the composite as its cup product. -/
theorem IsPaired.isCupProduct (h : IsPaired x y)
    (g : ∀ n : ℕ, ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) ((n : ℤ) + e)) :
    Paired.IsCupProduct y (e := e) (M := M) (fun n => factoredClass
      ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n))) (toConstantComplex X hZ)
      (g n)) fun n => factoredClass
      ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n))) (toConstantComplex X hZ)
      (closedCup x (g n) _ (add_assoc _ _ _)) :=
  h.elim fun _ h => app_eq_of_heq (restriction_factoredClass hZ h.1 h.2 g) rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- A surjective map to a product is surjective on each factor. -/
theorem exists_apply_eq_of_surjective {ι A : Type*} {B : ι → Type*} [∀ i, Nonempty (B i)]
    {f : A → ∀ i, B i} (hf : Function.Surjective f) (i : ι) (b : B i) : ∃ a, f a i = b := by
  classical
  obtain ⟨a, ha⟩ := hf (Function.update (fun i => Classical.arbitrary (B i)) i b)
  exact ⟨a, by rw [ha, Function.update_self]⟩

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- A module that is zero off `Z` as a complex that vanishes off `Z`. -/
theorem supportOutside_of_isZeroOn (hZ : IsClosed Z)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) :
    supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
      ((singleFunctor _ 0).obj M) :=
  supportOutside_single_of_isZero_stalkAb (R := differentialOperatorSheaf X) (M := M)
    fun x hx => Semipurity.isZero_stalkAb_of_isZeroOn
    (hsupp ⟨Zᶜ, hZ.isOpen_compl⟩ disjoint_compl_left) (x := x) hx

/-- Every class of a holonomic module on `Z` comes from `Z`. -/
theorem exists_ambientClass (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) (n : ℕ) {i : ℤ}
    (h : IntExt (structureModuleOfDim X n) M i) :
    ∃ g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) i,
      ambientClass n g = h := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  have hN : holonomicComplexes X (((singleFunctor _ 0).obj M)⟦i⟧) :=
    (holonomicComplexes X).le_shift i _ (LanglandsStatement.holonomicComplexes_single (X := X) hM)
  have hN' := (supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift i _
    (supportOutside_of_isZeroOn hZ hsupp)
  exact exists_factoredClass (k := k)
    (exists_apply_eq_of_surjective (bijective_parts hN hN').2 n) h

/-- **Cup products with the classes of a closed subset, in both descriptions.** -/
theorem isCupProduct_iff [IsAlgClosed k] (hxy : IsPaired x y) (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)
    {h : (pointPushforward X e).obj M} {h' : (pointPushforward X (e + a)).obj M} :
    IsCupProduct x h h' ↔ Paired.IsCupProduct y h h' := by
  have hf (n : ℕ) := exists_ambientClass (hZ := hZ) hM hsupp n (i := (n : ℤ) + e)
  have hQ := hxy.isCupProduct (M := M) (e := e)
  have hu := existsUnique_isCupProduct (e := e) hM hsupp y
  exact iff_of_existsUnique (f := fun n g => ambientClass n g)
    (c := fun n g => ambientClass n (closedCup x g _ (add_assoc _ _ _)))
    (Q := Paired.IsCupProduct y) hf hQ hu h h'

/-- **The cohomology of a closed subset and its cup products, in both descriptions.** -/
theorem exists_equiv_isCupProduct_iff [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [Smooth X.hom] [IsProper X.hom] {Z : Set X.left} (hZ : IsClosed Z) (a : ℕ) :
    ∃ Φ : closedCohomology X hZ a ≃ₗ[k] Paired.closedCohomology X hZ a,
      ∀ (x : closedCohomology X hZ a) (M : SheafOfModules.{u} (differentialOperatorSheaf X)),
        IsHolonomicDModule M →
        (∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) →
        ∀ (e : ℤ) (h : (pointPushforward X e).obj M) (h' : (pointPushforward X (e + a)).obj M),
          IsCupProduct x h h' ↔ Paired.IsCupProduct (Φ x) h h' :=
  (exists_pairedEquiv X hZ a).imp fun _ hΦ x _ hM hsupp _ _ _ => isCupProduct_iff (hΦ x) hM hsupp

end SatakePackage.SatakeTheory

end
