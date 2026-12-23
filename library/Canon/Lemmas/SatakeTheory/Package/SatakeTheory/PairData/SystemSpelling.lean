import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.ReadingSpelling
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.SliceReading

/-!
# Modules on products of varieties in the system of smooth spaces

The inverse images, the products, the cuts and the products of classes of varieties are those of
the system of smooth spaces on the spaces equal to them.

## Main results

* `SatakeTheory.modulePullback_heq`, `SatakeTheory.externalProduct_heq_systemExt`
* `SatakeTheory.cutTarget_heq`, `SatakeTheory.cut_heq`
* `SatakeTheory.lift_productClasses_heq_bottomProducts`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsSatake SatakePackage.LanglandsSatake

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

section Spaces

universe u

attribute [local instance] hasModuleExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  {S T : SmoothSpace k} (hS : X = S.toOver) (hT : Y = T.toOver)

omit [CharZero k] in
/-- Inverse images along equal maps agree. -/
theorem modulePullback_heq {X' Y' : Over (Spec (CommRingCat.of k))} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : HEq f g) : HEq (modulePullback f) (modulePullback g) := by
  subst hX hY; cases h; exact HEq.rfl

include hS hT

/-- Products of modules are those of the system. -/
theorem externalProduct_heq_systemExt [Smooth X.hom] [Smooth Y.hom] [Smooth (X ⨯ Y).hom] :
    HEq (externalProduct X Y) ((smoothExternalSystem k).ext S T) := by
  subst hS hT; exact HEq.rfl

/-- A product of two modules is that of the system. -/
theorem externalProduct_obj_heq [Smooth X.hom] [Smooth Y.hom] [Smooth (X ⨯ Y).hom]
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y)} {A' : S.Modules} {B' : T.Modules}
    (hA : HEq A A') (hB : HEq B B') : HEq (((externalProduct X Y).obj A).obj B)
      ((((smoothExternalSystem k).ext S T).obj A').obj B') := by
  subst hS hT; cases hA; cases hB; exact HEq.rfl

omit hT

omit [CharZero k] in
/-- The targets of cuts are those of the system. -/
theorem cutTarget_heq {s : Γ(X.left, ⊤)} {s' : Γ(S.toOver.left, ⊤)} (hs : HEq s s') :
    HEq (cutTarget s) (cutTarget s') := by
  subst hS; cases hs; exact HEq.rfl

/-- The cuts are those of the system. -/
theorem cut_heq [Smooth X.hom] {s : Γ(X.left, ⊤)} {s' : Γ(S.toOver.left, ⊤)} (hs : HEq s s') :
    HEq (fun R => cut.{u} s R) (fun R => cut.{u} s' R) := by
  subst hS; cases hs; exact HEq.rfl

end Spaces

section Bottom

universe w v v' v'' u u' u'' t

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''}
  [Category.{v''} C] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)}
  {T₁ : V} {X₁ X₁' : M T₁} {A B : C} {a : ℕ}
  {source : F.obj A →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n}
  {bottom : F.obj B →ₗ[k] ∀ n,
    Ext.{w} ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) (obj B 0 a) n}
  {𝓐 𝓑 𝓟 : Type u} [Category.{v} 𝓐] [Category.{v} 𝓑] [Category.{v} 𝓟] [Abelian 𝓐] [Abelian 𝓑]
  [Abelian 𝓟] [Linear k 𝓐] [Linear k 𝓑] [Linear k 𝓟] [HasExt.{w} 𝓐] [HasExt.{w} 𝓑] [HasExt.{w} 𝓟]
  (eA : (⟨𝓐⟩ : LinearCategory k) = ⟨M T₁⟩) (eB : (⟨𝓑⟩ : LinearCategory k) = ⟨M (space 0 a)⟩)
  (eP : (⟨𝓟⟩ : LinearCategory k) = ⟨M ((E.tensor.obj T₁).obj (space 0 a))⟩)
  {G : 𝓐 ⥤ 𝓑 ⥤ 𝓟} [∀ X, (G.obj X).Additive] [∀ X, (G.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (G.obj X)] [∀ X, PreservesFiniteColimits (G.obj X)]
  [∀ Y, (G.flip.obj Y).Additive] [∀ Y, (G.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (G.flip.obj Y)] [∀ Y, PreservesFiniteColimits (G.flip.obj Y)]
  (hG : HEq G (E.ext T₁ (space 0 a)))
  {X Y : 𝓐} (hX : HEq X X₁) (hY : HEq Y X₁') {Z W : 𝓑}
  (hZ : HEq Z ((Φ.pull (U.terminal.from (space 0 a))).obj U.O)) (hW : HEq W (obj B 0 a))
  {src : F.obj A →ₗ[k] ∀ n, Ext.{w} X Y n} (hsrc : HEq src source)
  {bot : F.obj B →ₗ[k] ∀ n, Ext.{w} Z W n} (hbot : HEq bot bottom)

include eA eB eP hG hX hY hZ hW hsrc hbot in
/-- Products of classes in any spelling of the categories are those with the bottom classes. -/
theorem lift_productClasses_heq_bottomProducts :
    HEq (fun x : F.obj A ⊗[k] F.obj B =>
        TensorProduct.lift ((productClasses k G X Y Z W).compl₂ bot) (src.rTensor _ x))
      (bottomProducts source bottom) := by
  cases eA; cases eB; cases eP; cases hG; cases hX; cases hY; cases hZ; cases hW; cases hsrc
  cases hbot
  exact HEq.rfl

end Bottom

end SatakePackage.SatakeTheory

end
