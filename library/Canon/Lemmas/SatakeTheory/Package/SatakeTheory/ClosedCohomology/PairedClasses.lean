import Canon.LanglandsStatement.CompactSupportDeRham
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The classes of a closed subset as functionals

The cohomology of a closed subset `Z` of a smooth proper variety is dual to the extensions with
supports in `Z`. Here its classes are functionals on these extensions, and the cup product with a
class is evaluation on composites. `SatakeTheory.exists_equiv_isCupProduct_iff` compares them with
`SatakeTheory.closedCohomology`.

## Main definitions

* `SatakeTheory.Paired.closedCohomology`: the classes of `Z` as functionals.
* `SatakeTheory.Paired.closedCup`, `SatakeTheory.Paired.IsCupProduct`: cup products with them.
-/

universe t w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

open ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakePackage.SatakeTheory

section Algebra

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- Composition of extensions in integer degrees. -/
def intComp (A B D : C) (p q r : ℤ) (h : p + q = r) :
    IntExt A B p →ₗ[k] IntExt B D q →ₗ[k] IntExt A D r :=
  LinearMap.mk₂ k
    (fun a b m => if h' : 0 ≤ p ∧ 0 ≤ q then
      (a ⟨p.toNat, Int.toNat_of_nonneg h'.1⟩).comp (b ⟨q.toNat, Int.toNat_of_nonneg h'.2⟩)
        (show p.toNat + q.toNat = m.1 by have := m.2; omega)
      else 0)
    (fun a a' b => funext fun m => by simp only [Pi.add_apply]; split_ifs <;> simp)
    (fun c a b => funext fun m => by simp only [Pi.smul_apply]; split_ifs <;> simp)
    (fun a b b' => funext fun m => by simp only [Pi.add_apply]; split_ifs <;> simp)
    (fun c a b => funext fun m => by simp only [Pi.smul_apply]; split_ifs <;> simp)

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The image of an extension under an exact functor, in integer degrees. -/
def intMap (A B : C) (i : ℤ) : IntExt A B i →ₗ[k] IntExt (F.obj A) (F.obj B) i :=
  LinearMap.pi fun m => F.mapExtLinearMap k A B m.1 ∘ₗ LinearMap.proj m

/-- Images of extensions commute with composition with a map. -/
theorem intMap_postcomp (A : C) {B B' : C} (f : B ⟶ B') (i : ℤ) (a : IntExt A B i) :
    intMap (k := k) F A B' i (IntExt.postcomp (k := k) A f i a) =
      IntExt.postcomp (k := k) (F.obj A) (F.map f) i (intMap (k := k) F A B i a) :=
  funext fun m => by
    simp [intMap, IntExt.postcomp, Functor.mapExtLinearMap_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀]

/-- Composition in integer degrees is balanced for a map in the middle. -/
theorem intComp_postcomp (A : C) {B B' : C} (f : B ⟶ B') (E : C) (p q r : ℤ) (h : p + q = r)
    (a : IntExt A B p) (b : IntExt B' E q) :
    intComp (k := k) A B' E p q r h (IntExt.postcomp (k := k) A f p a) b =
      intComp (k := k) A B E p q r h a (IntExt.precomp (k := k) f E q b) :=
  funext fun m => by
    simp only [intComp, LinearMap.mk₂_apply]
    split_ifs with h'
    · exact Ext.comp_assoc_of_second_deg_zero _ _ _ _
    · rfl

/-- Composition in integer degrees commutes with composition with a map on the right. -/
theorem intComp_postcomp_right (A B : C) {E E' : C} (f : E ⟶ E') (p q r : ℤ) (h : p + q = r)
    (a : IntExt A B p) (b : IntExt B E q) :
    intComp (k := k) A B E' p q r h a (IntExt.postcomp (k := k) B f q b) =
      IntExt.postcomp (k := k) A f r (intComp (k := k) A B E p q r h a b) :=
  funext fun m => by
    simp only [intComp, IntExt.postcomp, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h'
    · exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
    · simp

/-- Evaluation of a functional on composites with the image of an extension under an exact
functor. -/
def evalCup (O M : C) (Y : D) (p q r : ℤ) (h : p + q = r) {E : Type*} [AddCommGroup E] [Module k E]
    (x : IntExt (F.obj O) Y r →ₗ[k] E) : IntExt O M p →ₗ[k] IntExt (F.obj M) Y q →ₗ[k] E :=
  (intComp (k := k) (F.obj O) (F.obj M) Y p q r h ∘ₗ intMap F O M p).compr₂ x

/-- Evaluation on composites keeps the compatibility with a map on the right. -/
theorem evalCup_postcomp (O M : C) {Y : D} (p q r : ℤ) (h : p + q = r) {E : Type*}
    [AddCommGroup E] [Module k E] (x : IntExt (F.obj O) Y r →ₗ[k] E) (f : Y ⟶ Y) (g : E → E)
    (hx : ∀ b, x (IntExt.postcomp (k := k) _ f _ b) = g (x b)) (a : IntExt O M p)
    (b : IntExt (F.obj M) Y q) :
    evalCup F O M Y p q r h x a (IntExt.postcomp (k := k) _ f _ b) =
      g (evalCup F O M Y p q r h x a b) :=
  (congrArg x (intComp_postcomp_right _ _ f _ _ _ h _ b)).trans (hx _)

/-- Evaluation on composites is natural. -/
theorem evalCup_naturality (O : C) {M N : C} (f : M ⟶ N) (Y : D) (p q r : ℤ) (h : p + q = r)
    {E : Type*} [AddCommGroup E] [Module k E] (x : IntExt (F.obj O) Y r →ₗ[k] E)
    (a : IntExt O M p) (b : IntExt (F.obj N) Y q) :
    evalCup F O N Y p q r h x (IntExt.postcomp (k := k) O f p a) b =
      evalCup F O M Y p q r h x a (IntExt.precomp (k := k) (F.map f) Y q b) :=
  congrArg x ((congrArg (fun z => intComp (k := k) _ _ _ _ _ _ h z b)
    (intMap_postcomp F _ f _ a)).trans (intComp_postcomp _ _ _ _ _ _ h _ b))

omit [Abelian C] [Linear k C] [HasExt C] in
/-- Linear maps that commute with the maps of two functors, as a map of functors. -/
def mapOfLinear {F G : C ⥤ ModuleCat.{w} k} (η : ∀ M, F.obj M →ₗ[k] G.obj M)
    (h : ∀ (M N : C) (f : M ⟶ N) (a : F.obj M), η N ((F.map f).hom a) = (G.map f).hom (η M a)) :
    F ⟶ G where
  app M := ModuleCat.ofHom (η M)
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext (h M N f))

end Algebra

section Supports

variable {k : Type t} [CommRing k] {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z : Set X} (hZ : IsLocallyClosed Z)

/-- Extension by zero of sheaves of modules is exact. -/
theorem exact_extendByZero_sheaf : PreservesFiniteLimits (extendByZero (R := R) hZ) ∧
    PreservesFiniteColimits (extendByZero (R := R) hZ) :=
  ((extendByZero (R := R) hZ).exact_tfae.out 0 3).1 fun _ h => shortExact_map_extendByZero hZ h

variable [Linear k (SheafOfModules.{u} R)] [HasExt.{w} (SheafOfModules.{u} R)]
  [(extendByZero (R := R) hZ).Linear k] (O : SheafOfModules.{u} R) {a : ℕ} (n : ℕ) (e : ℤ)
  (x : SupportDual.equivariant (k := k) O O hZ n ((a : ℤ) - n))

/-- The functional on extensions with supports that a functional `x` and an extension of a module
by `O` give: `x` is evaluated on composites. -/
def supportCup (M : SheafOfModules.{u} R) :
    IntExt O M ((n : ℤ) + e) →ₗ[k] SupportDual.equivariant (k := k) O M hZ n (e + a) :=
  letI := (exact_extendByZero_sheaf (R := R) hZ).1
  letI := (exact_extendByZero_sheaf (R := R) hZ).2
  LinearMap.codRestrict _ (evalCup (extendByZero (R := R) hZ) O M O ((n : ℤ) + e)
    ((n : ℤ) - (e + a)) ((n : ℤ) - ((a : ℤ) - n)) (by omega) x.1) fun h f b =>
      evalCup_postcomp _ O M _ _ _ _ x.1 f (fun y => y.comp (Ext.mk₀ f) (add_zero _)) (x.2 f) h b

/-- These functionals are natural in the module. -/
theorem supportCup_naturality {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : IntExt O M ((n : ℤ) + e)) :
    supportCup hZ O n e x N (IntExt.postcomp (k := k) _ f _ h) =
      ((SupportDual.equivariantFunctor k O hZ n (e + a)).map f).hom (supportCup hZ O n e x M h) :=
  have := (exact_extendByZero_sheaf (R := R) hZ).1
  have := (exact_extendByZero_sheaf (R := R) hZ).2
  Subtype.ext (LinearMap.ext fun b => evalCup_naturality _ O f _ _ _ _ _ x.1 h b)

/-- Evaluation on composites, as a map of functors. -/
def supportCupMap : IntExt.functor k O ((n : ℤ) + e) ⟶
    SupportDual.equivariantFunctor k O hZ n (e + a) :=
  mapOfLinear (supportCup hZ O n e x) fun _ _ f => supportCup_naturality hZ O n e x f

end Supports

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} (hZ : IsClosed Z)

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- Extension by zero of D-modules from a closed subset is exact. -/
theorem exact_extendByZero :
    PreservesFiniteLimits (extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed) ∧
      PreservesFiniteColimits
        (extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed) :=
  exact_extendByZero_sheaf hZ.isLocallyClosed

namespace Paired

/-- The classes of degree `a` of a closed subset `Z` of a smooth proper `X`, by duality: on the
components of dimension `n` of `X`, compactly supported de Rham cohomology in degree `a - n` of the
`*`-restriction of the structure module to `Z`. -/
def closedCohomology (a : ℕ) : ModuleCat.{u} k :=
  ModuleCat.of k (∀ n : ℕ, (SupportDual.equivariantFunctor (R := differentialOperatorSheaf X) k
    (structureModuleOfDim X n) hZ.isLocallyClosed n ((a : ℤ) - n)).obj (structureModuleOfDim X n))

variable {X hZ}

/-- The component of the cup product on the components of dimension `n`: the map that sends an
extension `ψ` of the restriction of `M` by `O_n` to the value of the class on the composite of
the restriction of `h` with `ψ`. -/
def closedCupPart {a : ℕ} (x : closedCohomology X hZ a) (e : ℤ) (n : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IntExt (structureModuleOfDim X n) M ((n : ℤ) + e) →ₗ[k]
      SupportDual.equivariant (k := k) (structureModuleOfDim X n) M hZ.isLocallyClosed n
        (e + a) :=
  supportCup hZ.isLocallyClosed (structureModuleOfDim X n) n e (x n) M

/-- The cup product `H^e(X, -) ⟶ H_c^{e+a}(Z, -)` with a class `x` of degree `a` of a closed
subset `Z`: the restriction of a class `h` of `M` to `Z` is composed with an extension of `M_Z`
by the structure module, and `x` is evaluated on the composite. -/
def closedCup {a : ℕ} (x : closedCohomology X hZ a) (e : ℤ) :
    pointPushforward X e ⟶ compactDeRham X hZ.isLocallyClosed (e + a) :=
  moduleProductMap fun n =>
    supportCupMap hZ.isLocallyClosed (structureModuleOfDim X n) n e (x n)

/-- An element `h'` of `H^{e+a}(X, M)` is the cup product of `h` in `H^e(X, M)` with the class `x`
of degree `a` on the closed subset `Z`: its restriction to `Z` is `x ∪ h`. For a holonomic `M`
supported on `Z` restriction is bijective, so that `h'` is then unique. -/
def IsCupProduct {a : ℕ} (x : closedCohomology X hZ a) {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (h : (pointPushforward X e).obj M)
    (h' : (pointPushforward X (e + a)).obj M) : Prop :=
  ((deRhamRestriction X hZ (e + a)).app M).hom h' = ((closedCup x e).app M).hom h

/-- Cup product with the class zero is zero. -/
theorem closedCup_zero {a : ℕ} {e : ℤ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : (pointPushforward X e).obj M) :
    ((closedCup (0 : closedCohomology X hZ a) e).app M).hom h = 0 :=
  funext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)

/-- Cup products add in the class. -/
theorem IsCupProduct.add {a : ℕ} {x y : closedCohomology X hZ a} {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {h : (pointPushforward X e).obj M}
    {u v : (pointPushforward X (e + a)).obj M} (hu : IsCupProduct x h u)
    (hv : IsCupProduct y h v) : IsCupProduct (x + y) h (u + v) :=
  (map_add _ u v).trans ((congrArg₂ (· + ·) hu hv).trans
    (funext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)))

/-- Cup products scale in the class. -/
theorem IsCupProduct.smul {a : ℕ} {x : closedCohomology X hZ a} {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {h : (pointPushforward X e).obj M}
    {u : (pointPushforward X (e + a)).obj M} (hu : IsCupProduct x h u) (c : k) :
    IsCupProduct (c • x) h (c • u) :=
  (map_smul _ c u).trans ((congrArg (c • ·) hu).trans
    (funext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)))

end Paired

end SatakePackage.SatakeTheory
