import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConstantClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.PullbackComposition

/-!
# Classes of products off a fibre are products

Let `p : Z ⟶ Y` be a map whose inverse image reaches all classes of `N` on `Z`, as the projection
from the product with a line does, and `s` a function on `Z`. Where `s` is invertible every class
of the inverse image of `N` is pulled back from `Y` in the degrees where the cut has none, so in
degree `m + 1` when restriction to the cut is surjective in degree `m` and `N` has no classes
there. Hence the Gysin map of the inverse image followed by a direct image reaches every class when
that of the direct image does.

## Main results

* `LanglandsSatake.surjective_mapExactFunctor_modulePullback_of_invertible`
-/

noncomputable section

universe w₁ w₂ v₁ v₂ u u₁ u₂

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Transport

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C] [HasExt.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D]

/-- Isomorphic exact functors reach the same classes. -/
theorem surjective_mapExactFunctor_of_natIso {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ≅ G) {X Y : C} {n : ℕ}
    (h : Function.Surjective fun a : Ext.{w₁} X Y n => a.mapExactFunctor F) :
    Function.Surjective fun a : Ext.{w₁} X Y n => a.mapExactFunctor G := fun b => by
  obtain ⟨a, ha⟩ := h
    ((Ext.mk₀ (e.hom.app X)).comp (b.comp (Ext.mk₀ (e.inv.app Y)) (add_zero n)) (zero_add n))
  refine ⟨a, ?_⟩
  dsimp only at ha ⊢
  have hn := ExtExternal.mapExactFunctor_naturality e.hom a
  rw [ha] at hn
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app, Ext.comp_mk₀_id] at hn
  have hn' := congrArg (fun c => (Ext.mk₀ (e.inv.app X)).comp c (zero_add n)) hn
  simpa using hn'.symm

end Transport

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {V Z Y : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth Z.hom] [Smooth Y.hom] (p : Z ⟶ Y) (s : Γ(Z.left, ⊤))
  [PreservesFiniteLimits (modulePullback p)] [PreservesFiniteColimits (modulePullback p)]
  {O₀ N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

variable (ι : V ⟶ Z) [IsOpenImmersion ι.left] (hι : ι.left.opensRange = Z.left.basicOpen s)

include hι

/-- **Where `s` is invertible every class of an inverse image is an inverse image**, in the
degrees where the cut has none. -/
theorem surjective_mapExactFunctor_modulePullback_of_invertible {q : V ⟶ Y} (hq : ι ≫ p = q)
    [PreservesFiniteLimits (modulePullback q)] [PreservesFiniteColimits (modulePullback q)]
    (hK : isQuasicoherentDModule Z ((modulePullback p).obj N))
    [Mono ((localisationUnit s).app ((modulePullback p).obj N))] {n : ℕ}
    (hp : Function.Surjective fun y : Ext O₀ N n => y.mapExactFunctor (modulePullback p))
    (hcut : Subsingleton (Ext ((modulePullback p).obj O₀)
      ((cutTarget s).obj ((modulePullback p).obj N)) n)) :
    Function.Surjective fun y : Ext O₀ N n => y.mapExactFunctor (modulePullback q) := by
  have := comp_preservesFiniteLimits (modulePullback p) (restrictDModules ι)
  have := comp_preservesFiniteColimits (modulePullback p) (restrictDModules ι)
  have : (modulePullback p ⋙ restrictDModules ι).Additive := inferInstance
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  let e : modulePullback p ⋙ restrictDModules ι ≅ modulePullback q :=
    Functor.isoWhiskerLeft (modulePullback p) (sheafTensorTransferIso ι).symm ≪≫
      transferPullbackCompIso ι p ≪≫ transferPullbackCongr hq
  refine surjective_mapExactFunctor_of_natIso e fun b => ?_
  obtain ⟨a', ha'⟩ := surjective_mapExactFunctor_restrictDModules ι s hι hK hcut b
  obtain ⟨a, rfl⟩ := hp a'
  exact ⟨a, (ExtAction.mapExactFunctor_comp_functor _ _ a).trans ha'⟩

end SatakePackage.LanglandsSatake

end
