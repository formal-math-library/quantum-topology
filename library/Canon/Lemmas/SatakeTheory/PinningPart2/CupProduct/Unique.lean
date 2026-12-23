import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.CompactDeRham.Restriction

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

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left}

/-- Between extensions by zero that a map compares, restriction to one subset is restriction to
the other followed by the map. -/
def supportTransport {O M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Z' : Set X.left}
    {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'}
    (f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M) (n : ℕ) (j : ℤ) :
    SupportDual.equivariant (k := k) O M hZ n j →ₗ[k]
      SupportDual.equivariant (k := k) O M hZ' n j :=
  (LinearMap.lcomp k _ (IntExt.precomp f O _)).restrict fun φ hφ g b => by
    simp only [LinearMap.lcomp_apply, IntExt.precomp_postcomp]
    exact hφ g _

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- An isomorphism of extensions by zero compares the duals bijectively. -/
theorem bijective_supportTransport {O M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {Z' : Set X.left} {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'}
    (f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M) [IsIso f] (n : ℕ) (j : ℤ) :
    Function.Bijective (supportTransport (k := k) (O := O) f n j) := by
  refine Function.bijective_iff_has_inverse.2 ⟨supportTransport (inv f) n j, ?_, ?_⟩ <;>
    intro φ <;> refine Subtype.ext (LinearMap.ext fun b => congrArg (φ.1 : _ →ₗ[k] _) ?_) <;>
    rw [← IntExt.precomp_comp] <;> simp [IntExt.precomp_id]

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- Restriction to a closed subset is restriction to another one followed by the map comparing
them. -/
theorem equivariantOfExt_eq_supportTransport
    {O M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Z' : Set X.left} (hZ : IsClosed Z)
    (hZ' : IsClosed Z')
    (f : (extendByZero hZ.isLocallyClosed).obj M ⟶ (extendByZero hZ'.isLocallyClosed).obj M)
    (hf : restrictToClosed M hZ ≫ f = restrictToClosed M hZ') (n : ℕ) (e : ℤ)
    (a : IntExt O M ((n : ℤ) + e)) :
    ((SupportDual.equivariantOfExt (k := k) O hZ' n e).app M).hom a =
      supportTransport f n e (((SupportDual.equivariantOfExt (k := k) O hZ n e).app M).hom a) :=
  Subtype.ext (LinearMap.ext fun b => congrArg
    (IntExt.comp (k := k) O M _ _ (2 * n) (by push_cast; ring) a)
    (by rw [← IntExt.precomp_comp, hf]))

/-- A map into a product is bijective when it is a bijective one followed componentwise by
bijective maps. -/
theorem bijective_of_forall_eq_comp {ι : Type*} {P : Type*} {B C : ι → Type*} {h : P → ∀ i, C i}
    {f : P → ∀ i, B i} {g : ∀ i, B i → C i} (hg : ∀ i, Function.Bijective (g i))
    (hf : Function.Bijective f) (H : ∀ x i, h x i = g i (f x i)) : Function.Bijective h := by
  rw [show h = (fun y i => g i (y i)) ∘ f from funext fun x => funext fun i => H x i]
  exact (Function.Bijective.piMap hg).comp hf

/-- Restriction from the cohomology of the variety, read on each part. -/
theorem deRhamRestriction_app_apply {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hZ : IsClosed Z) (e : ℤ) (x : (pointPushforward X e).obj M) (n : ℕ) :
    ((deRhamRestriction X hZ e).app M).hom x n =
      ((SupportDual.equivariantOfExt (k := k) (structureModuleOfDim X n) hZ n e).app M).hom (x n) :=
  rfl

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
  exact bijective_of_forall_eq_comp
    (g := fun n => supportTransport (k := k) (O := structureModuleOfDim X n)
      (inv (restrictToClosed M hU) ≫ restrictToClosed M hZ) n e)
    (fun n => bijective_supportTransport _ n e) (bijective_deRhamRestriction_univ X hM hU rfl e)
    fun x n => (deRhamRestriction_app_apply hZ e x n).trans
      ((equivariantOfExt_eq_supportTransport hU hZ _ (IsIso.hom_inv_id_assoc _ _) n e (x n)).trans
        (congrArg _ (deRhamRestriction_app_apply hU e x n).symm))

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

end SatakeTheory

end
