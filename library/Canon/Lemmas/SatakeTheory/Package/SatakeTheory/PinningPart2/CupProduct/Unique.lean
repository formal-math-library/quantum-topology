import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.CompactDeRham.Restriction

/-!
# Cup products on a module that lives on the closed subset

A holonomic module on a smooth proper variety that is zero off a closed subset `Z` has as its
cohomology the compactly supported cohomology of its restriction to `Z`. So a class has exactly
one cup product with a class of `Z`, linearly in both and naturally in the module.

## Main results

* `SatakeTheory.bijective_deRhamRestriction_of_isZeroOff`
* `SatakeTheory.existsUnique_isCupProduct`, `SatakeTheory.cupLinear`
* `SatakeTheory.Paired.IsCupProduct.map`
-/

universe t w v u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

noncomputable section

namespace SatakePackage.SatakeTheory

/-- A map into a product is bijective when it is a bijective one followed componentwise by
bijective maps. -/
theorem bijective_of_forall_eq_comp {ι : Type*} {P : Type*} {B C : ι → Type*} {h : P → ∀ i, C i}
    {f : P → ∀ i, B i} {g : ∀ i, B i → C i} (hg : ∀ i, Function.Bijective (g i))
    (hf : Function.Bijective f) (H : ∀ x i, h x i = g i (f x i)) : Function.Bijective h := by
  rw [show h = (fun y i => g i (y i)) ∘ f from funext fun x => funext fun i => H x i]
  exact (Function.Bijective.piMap hg).comp hf

section Algebra

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- Composition with a map before an extension keeps the compatibility with a map after it. -/
theorem lcomp_precomp_postcomp {A B O : C} (f : A ⟶ B) (q : ℤ) {E : Type*} [AddCommGroup E]
    [Module k E] (φ : IntExt A O q →ₗ[k] E) (g : O ⟶ O) (G : E → E)
    (hφ : ∀ b, φ (IntExt.postcomp (k := k) A g q b) = G (φ b)) (b : IntExt B O q) :
    LinearMap.lcomp k E (IntExt.precomp (k := k) f O q) φ (IntExt.postcomp (k := k) B g q b) =
      G (LinearMap.lcomp k E (IntExt.precomp (k := k) f O q) φ b) := by
  simp only [LinearMap.lcomp_apply, IntExt.precomp_postcomp]
  exact hφ _

/-- Composition with a map and then with its inverse changes no extension. -/
theorem apply_precomp_precomp {A B O : C} {f : A ⟶ B} {g : B ⟶ A} (h : f ≫ g = 𝟙 A) (q : ℤ)
    {E : Type*} [AddCommGroup E] [Module k E] (φ : IntExt A O q →ₗ[k] E) (b : IntExt A O q) :
    φ (IntExt.precomp (k := k) f O q (IntExt.precomp (k := k) g O q b)) = φ b := by
  rw [← IntExt.precomp_comp, h, IntExt.precomp_id]

/-- Composites with an extension after a composite of maps. -/
theorem comp_precomp_eq {O M A B : C} (r : M ⟶ A) (f : A ⟶ B) {s : M ⟶ B} (h : r ≫ f = s)
    (p q : ℤ) (m : ℕ) (hm : p + q = m) (a : IntExt O M p) (b : IntExt B O q) :
    IntExt.comp (k := k) O M p q m hm a (IntExt.precomp (k := k) s O q b) =
      IntExt.comp (k := k) O M p q m hm a
        (IntExt.precomp (k := k) r O q (IntExt.precomp (k := k) f O q b)) := by
  rw [← IntExt.precomp_comp, h]

end Algebra

/-- A map of products of functors is bijective at an object if and only if the map of the products
is. The functors are variables, so that they are not compared by unfolding. -/
theorem bijective_app_iff_of_heq {C : Type*} [Category* C] {R : Type u} [Ring R]
    {F G : ℕ → C ⥤ ModuleCat.{u} R} (η : ∀ n, F n ⟶ G n) {P Q : C ⥤ ModuleCat.{u} R} {d : P ⟶ Q}
    (hP : P = moduleProduct F) (hQ : Q = moduleProduct G) (h : d ≍ moduleProductMap η) (M : C) :
    Function.Bijective (d.app M).hom ↔
      Function.Bijective fun (x : ∀ n, (F n).obj M) n => ((η n).app M).hom (x n) := by
  subst hP hQ
  cases h
  exact Iff.rfl

section Supports

variable {k : Type t} [CommRing k] {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{w} (SheafOfModules.{u} R)] {O M : SheafOfModules.{u} R} {Z Z' : Set X}

/-- Between extensions by zero that a map compares, restriction to one subset is restriction to
the other followed by the map. -/
def supportTransport {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'}
    (f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M) (n : ℕ) (j : ℤ) :
    SupportDual.equivariant (k := k) O M hZ n j →ₗ[k]
      SupportDual.equivariant (k := k) O M hZ' n j :=
  (LinearMap.lcomp k _ (IntExt.precomp f O _)).restrict fun φ hφ g b =>
    lcomp_precomp_postcomp f _ φ g (fun y => y.comp (Ext.mk₀ g) (add_zero _)) (hφ g) b

/-- An isomorphism of extensions by zero compares the duals bijectively. -/
theorem bijective_supportTransport {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'}
    (f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M) [IsIso f] (n : ℕ) (j : ℤ) :
    Function.Bijective (supportTransport (k := k) (O := O) f n j) :=
  Function.bijective_iff_has_inverse.2 ⟨supportTransport (inv f) n j,
    fun φ => Subtype.ext (LinearMap.ext fun b =>
      apply_precomp_precomp (IsIso.hom_inv_id f) _ φ.1 b),
    fun φ => Subtype.ext (LinearMap.ext fun b =>
      apply_precomp_precomp (IsIso.inv_hom_id f) _ φ.1 b)⟩

/-- Restriction to a closed subset is restriction to another one followed by the map comparing
them. -/
theorem equivariantOfExt_eq_supportTransport (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (f : (extendByZero hZ.isLocallyClosed).obj M ⟶ (extendByZero hZ'.isLocallyClosed).obj M)
    (hf : restrictToClosed M hZ ≫ f = restrictToClosed M hZ') (n : ℕ) (e : ℤ)
    (a : IntExt O M ((n : ℤ) + e)) :
    ((SupportDual.equivariantOfExt (k := k) O hZ' n e).app M).hom a =
      supportTransport f n e (((SupportDual.equivariantOfExt (k := k) O hZ n e).app M).hom a) :=
  Subtype.ext (LinearMap.ext fun b => comp_precomp_eq _ f hf _ _ (2 * n) (by push_cast; ring) a b)

/-- Restriction to a closed subset is bijective if restriction to one with an isomorphic extension
by zero is. -/
theorem bijective_equivariantOfExt (O : ℕ → SheafOfModules.{u} R) (hZ : IsClosed Z)
    (hZ' : IsClosed Z')
    (f : (extendByZero hZ.isLocallyClosed).obj M ⟶ (extendByZero hZ'.isLocallyClosed).obj M)
    [IsIso f] (hf : restrictToClosed M hZ ≫ f = restrictToClosed M hZ') (e : ℤ)
    (h : Function.Bijective fun (x : ∀ n : ℕ, (IntExt.functor k (O n) ((n : ℤ) + e)).obj M) n =>
      ((SupportDual.equivariantOfExt (k := k) (O n) hZ n e).app M).hom (x n)) :
    Function.Bijective fun (x : ∀ n : ℕ, (IntExt.functor k (O n) ((n : ℤ) + e)).obj M) n =>
      ((SupportDual.equivariantOfExt (k := k) (O n) hZ' n e).app M).hom (x n) :=
  bijective_of_forall_eq_comp (fun n => bijective_supportTransport f n e) h
    fun x n => equivariantOfExt_eq_supportTransport hZ hZ' f hf n e (x n)

end Supports

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left}

variable [IsAlgClosed k] (hZ : IsClosed Z)

/-- **Restriction to a closed subset is bijective on the holonomic modules zero off it.** -/
theorem bijective_deRhamRestriction_of_isZeroOff
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) (e : ℤ) :
    Function.Bijective ((deRhamRestriction X hZ e).app M).hom := by
  have hU : IsClosed (Set.univ : Set X.left) := isClosed_univ
  have : IsIso (restrictToClosed M hU) := isIso_restrictToClosed_univ M
  have : IsIso (restrictToClosed M hZ) := isIso_restrictToClosed hZ fun x hx =>
    Semipurity.isZero_stalkAb_of_isZeroOn
      (hsupp ⟨Zᶜ, hZ.isOpen_compl⟩ disjoint_compl_left) (x := x) hx
  exact (bijective_app_iff_of_heq (fun n => SupportDual.equivariantOfExt (k := k)
      (R := differentialOperatorSheaf X) (structureModuleOfDim X n) hZ n e)
      (P := pointPushforward X e) (Q := compactDeRham X hZ.isLocallyClosed e)
      (d := deRhamRestriction X hZ e) rfl rfl HEq.rfl M).2
    (bijective_equivariantOfExt _ hU hZ (inv (restrictToClosed M hU) ≫ restrictToClosed M hZ)
      (IsIso.hom_inv_id_assoc _ _) e ((bijective_app_iff_of_heq
        (fun n => SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X)
          (structureModuleOfDim X n) hU n e) (P := pointPushforward X e)
          (Q := compactDeRham X hU.isLocallyClosed e) (d := deRhamRestriction X hU e) rfl rfl
          HEq.rfl M).1
        (bijective_deRhamRestriction_univ X hM hU rfl e)))

variable {hZ} {a : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}

/-- **A class has exactly one cup product on a holonomic module zero off the subset.** -/
theorem existsUnique_isCupProduct (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)
    (x : Paired.closedCohomology X hZ a) (h : (pointPushforward X e).obj M) :
    ∃! h', Paired.IsCupProduct x h h' :=
  (bijective_deRhamRestriction_of_isZeroOff hZ hM hsupp (e + a)).existsUnique _

/-- Cup product with a class, as a linear map on the cohomology of a holonomic module zero off the
subset. -/
def cupLinear (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)
    (x : Paired.closedCohomology X hZ a) (e : ℤ) :
    (pointPushforward X e).obj M →ₗ[k] (pointPushforward X (e + a)).obj M :=
  (LinearEquiv.ofBijective _
    (bijective_deRhamRestriction_of_isZeroOff hZ hM hsupp (e + a))).symm.toLinearMap ∘ₗ
      ((Paired.closedCup x e).app M).hom

/-- It is the cup product. -/
theorem isCupProduct_iff_eq_cupLinear (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)
    (x : Paired.closedCohomology X hZ a) (h : (pointPushforward X e).obj M)
    (h' : (pointPushforward X (e + a)).obj M) :
    Paired.IsCupProduct x h h' ↔ h' = cupLinear hM hsupp x e h :=
  ((LinearEquiv.ofBijective _
    (bijective_deRhamRestriction_of_isZeroOff hZ hM hsupp (e + a))).eq_symm_apply).symm

omit [IsAlgClosed k] in
/-- Maps of modules carry cup products to cup products. -/
theorem Paired.IsCupProduct.map {x : Paired.closedCohomology X hZ a}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    {h : (pointPushforward X e).obj M} {h' : (pointPushforward X (e + a)).obj M}
    (hc : Paired.IsCupProduct x h h') :
    Paired.IsCupProduct x (((pointPushforward X e).map f).hom h)
      (((pointPushforward X (e + a)).map f).hom h') :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((deRhamRestriction X hZ (e + a)).naturality f)) h').trans
    ((congrArg ((compactDeRham X hZ.isLocallyClosed (e + a)).map f).hom hc).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          ((Paired.closedCup x e).naturality f)) h).symm)

end SatakePackage.SatakeTheory

end
