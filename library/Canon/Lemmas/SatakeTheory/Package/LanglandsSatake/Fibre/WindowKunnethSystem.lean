import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LinearSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothKunneth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowKunneth

/-!
# Quasi-coherent modules in the system of external products of smooth spaces

The quasi-coherent modules on quasi-compact separated smooth spaces are closed under the external
products of the system, and there the products of their classes out of the point are bijective:
the Künneth inputs of the monoidal structure on the classes of windows, in the terms of the
system.

## Main definitions

* `LanglandsSatake.KunnethBijective`

## Main results

* `LanglandsSatake.quasicoherentModules_ext`
* `LanglandsSatake.kunnethBijective_smoothExternalSystem`
-/

noncomputable section

universe w u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra

open SmoothSpace

attribute [local instance 10000] hasSheafify_smooth wEqualsLocallyBijective_smooth

variable {k : Type u} [Field k] [CharZero k]

/-- External products of quasi-coherent modules in the system are quasi-coherent. -/
theorem quasicoherentModules_ext {P Q : SmoothSpace k} {A : P.Modules} {B : Q.Modules}
    (hA : quasicoherentModules P A) (hB : quasicoherentModules Q B) :
    quasicoherentModules (((smoothExternalSystem k).tensor.obj P).obj Q)
      ((((smoothExternalSystem k).ext P Q).obj A).obj B) :=
  quasicoherentModules_externalProduct hA hB

/-- The Künneth formula out of the point for any spelling of the external product. -/
theorem bijective_product_of_heq_externalProduct {P Q : SmoothSpace k}
    [HasExt.{w} P.Modules] [HasExt.{w} Q.Modules] [EnoughInjectives P.Modules]
    [EnoughInjectives Q.Modules] {R : Over (Spec (CommRingCat.of k))}
    [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf R))]
    (hR : R = (P.toOver ⨯ Q.toOver))
    {F : SheafOfModules.{u} (differentialOperatorSheaf P.toOver) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Q.toOver) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf R)}
    (hF : HEq F (externalProduct P.toOver Q.toOver))
    [∀ X, (F.obj X).Additive] [∀ X, (F.obj X).Linear k]
    [∀ X, PreservesFiniteLimits (F.obj X)] [∀ X, PreservesFiniteColimits (F.obj X)]
    [∀ Y, (F.flip.obj Y).Additive] [∀ Y, (F.flip.obj Y).Linear k]
    [∀ Y, PreservesFiniteLimits (F.flip.obj Y)] [∀ Y, PreservesFiniteColimits (F.flip.obj Y)]
    (p : P ⟶ point k) (q : Q ⟶ point k) {A : P.Modules} {B : Q.Modules}
    (hA : quasicoherentModules P A) (hB : quasicoherentModules Q B) (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) F A
      (((smoothPullbackSystem k).pull q).obj (SmoothSpace.pointModule k)) B
      (((smoothPullbackSystem k).pull p).obj (SmoothSpace.pointModule k)) n) := by
  subst hR
  obtain rfl := eq_of_heq hF
  have := hA.1
  have := hA.2.1
  have := hB.1
  have := hB.2.1
  exact bijective_product_pullPointModule p q hA.2.2 hB.2.2 n

section Generic

universe t v v' u' u''

variable (R : Type t) [Field R] {V : Type u'} [Category.{v'} V] {M : V → Type u''}
  [∀ P, Category.{v} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, Linear R (M P)]
  {Φ : PullbackSystem M} (E : ExternalSystem Φ)
  [∀ {P Q : V} (A : M P), Functor.Linear R ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear R ((E.ext P Q).flip.obj B)]

/-- The products of classes out of a point are bijective on the members of a class of modules. -/
def KunnethBijective {pt : V} (O : M pt) (good : ∀ P : V, ObjectProperty (M P)) : Prop :=
  ∀ {P Q : V} (p : P ⟶ pt) (q : Q ⟶ pt) {A : M P} {B : M Q}, good P A → good Q B → ∀ n,
    Function.Bijective (ExtExternal.product (k := R) (E.ext P Q) A
      ((Φ.pull q).obj O) B ((Φ.pull p).obj O) n)

section Point

variable {R E} {N : AssociatorSystem E} (U : PointProducts N) {pt : V} {O : M pt}
  {good : ∀ P : V, ObjectProperty (M P)} (hpt : U.pt = pt) (hO : HEq U.O O)

include hpt hO

/-- The Künneth formula out of the point of a system with products whose unit is `O`. -/
theorem KunnethBijective.bijective_product (h : KunnethBijective R E O good) {P Q : V} {A : M P}
    {B : M Q} (hA : good P A) (hB : good Q B) (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := R) (E.ext P Q) A
      ((Φ.pull (U.terminal.from Q)).obj U.O) B ((Φ.pull (U.terminal.from P)).obj U.O) n) := by
  subst hpt
  obtain rfl := eq_of_heq hO
  exact h _ _ hA hB n

/-- The classes out of the point of a system vanish in large degrees, when those out of `O` do. -/
theorem exists_bound_of_point (hb : ∀ {P : V} (p : P ⟶ pt) {A : M P}, good P A → ∃ d, ∀ n, d ≤ n →
      Subsingleton (Ext.{w} ((Φ.pull p).obj O) A n)) {P : V} {A : M P} (hA : good P A) :
    ∃ d, ∀ n, d ≤ n → Subsingleton (Ext.{w} ((Φ.pull (U.terminal.from P)).obj U.O) A n) := by
  subst hpt
  obtain rfl := eq_of_heq hO
  exact hb _ hA

end Point

end Generic

variable [∀ P : SmoothSpace k, HasExt.{w} P.Modules]
  [∀ P : SmoothSpace k, EnoughInjectives P.Modules]

/-- The Künneth formula out of the point in any system that spells the external products. -/
private theorem kunnethBijective_of_heq (E : ExternalSystem (smoothPullbackSystem k))
    [E.IsLinearObj k] [E.IsLinearFlip k]
    (hE : ∀ P Q, ((E.tensor.obj P).obj Q).toOver = (P.toOver ⨯ Q.toOver))
    (hext : ∀ P Q, HEq (E.ext P Q) (externalProduct P.toOver Q.toOver)) :
    KunnethBijective k E (SmoothSpace.pointModule k) quasicoherentModules :=
  fun {P Q} p q {A B} hA hB n =>
  @bijective_product_of_heq_externalProduct k _ _ P Q _ _ _ _
    ((E.tensor.obj P).obj Q).toOver (‹∀ P : SmoothSpace k, HasExt.{w} P.Modules› _) (hE P Q)
    (E.ext P Q) (hext P Q) _ _ _ _ _ _ _ _ p q A B hA hB n

variable [(smoothExternalSystem k).IsLinearObj k] [(smoothExternalSystem k).IsLinearFlip k]

/-- **The Künneth formula out of the point** for quasi-coherent modules, in the system. -/
theorem kunnethBijective_smoothExternalSystem :
    KunnethBijective k (smoothExternalSystem k) (SmoothSpace.pointModule k) quasicoherentModules :=
  kunnethBijective_of_heq (smoothExternalSystem k) (fun _ _ => rfl) fun _ _ => HEq.rfl

end SatakePackage.LanglandsSatake

end
