import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SlicePairFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances

/-!
# The fibre of a family of pairs at a slice of smooth spaces

The fibre of a family of pairs at a slice, with its classes, for bifunctors between the categories
of D-modules on smooth spaces.

## Main results

* `LanglandsSatake.exists_smoothPairFibre`: the fibre of the family of pairs and its classes.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.isGrothendieckAbelian

variable {k : Type u} [Field k] [CharZero k] {T X Y W W₀ : SmoothSpace k}
  {B : T.Modules ⥤ Y.Modules ⥤ W.Modules}
  [∀ L, (B.obj L).Additive] [∀ L, (B.obj L).Linear k]
  [∀ L, PreservesFiniteLimits (B.obj L)] [∀ L, PreservesFiniteColimits (B.obj L)]
  [∀ N, (B.flip.obj N).Additive] [∀ N, (B.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B.flip.obj N)] [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  {B₀ : X.Modules ⥤ Y.Modules ⥤ W₀.Modules}
  [∀ L, (B₀.obj L).Additive] [∀ L, (B₀.obj L).Linear k]
  [∀ L, PreservesFiniteLimits (B₀.obj L)] [∀ L, PreservesFiniteColimits (B₀.obj L)]
  [∀ N, (B₀.flip.obj N).Additive] [∀ N, (B₀.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B₀.flip.obj N)] [∀ N, PreservesFiniteColimits (B₀.flip.obj N)]
  {p : T.toOver ⟶ X.toOver} {g : W.toOver ⟶ W₀.toOver}
  (π : modulePullback p ⋙ B ≅ B₀ ⋙ (Functor.whiskeringRight _ _ _).obj (modulePullback g))
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  {s : Γ(T.toOver.left, ⊤)} [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)] [(sliceImage p s).Linear k]
  {s' : Γ(W.toOver.left, ⊤)} [(modulePullback g ⋙ cutTarget s').Additive]
  [(modulePullback g ⋙ cutTarget s').Linear k]
  [PreservesFiniteLimits (modulePullback g ⋙ cutTarget s')]
  [PreservesFiniteColimits (modulePullback g ⋙ cutTarget s')]
  (lam : cutTarget s ⋙ B ≅ B ⋙ (Functor.whiskeringRight _ _ _).obj (cutTarget s'))
  {K : T.Modules} {M O₀ : X.Modules}
  (θ : (cutTarget s).obj K ≅ (sliceImage p s).obj M)
  (hγ : ∀ m, Function.Bijective
    (gysinClass (sliceImage p s) (sliceClass p s) (N := M) (m := m) rfl))
  {N N' : Y.Modules} (e : structureModule X.toOver ≅ O₀)
  (hlam : ∀ L, ((cut.{u} s L).mapExactFunctor (B.flip.obj N)).comp
      (Ext.mk₀ ((lam.hom.app L).app N)) (add_zero 1) = cut s' ((B.obj L).obj N))
  (hp : ∀ m, Function.Bijective fun y : Ext.{u} ((B₀.obj (structureModule X.toOver)).obj N)
      ((B₀.obj M).obj N') m =>
    (Ext.mk₀ ((B.flip.obj N).map (transferPullbackEvalIso p).inv ≫
      (π.hom.app (structureModule X.toOver)).app N)).comp (y.mapExactFunctor (modulePullback g))
        (zero_add m))
  (hcut : ∀ m, Function.Bijective fun x : Ext.{u} ((B.obj (structureModule T.toOver)).obj N)
    ((modulePullback g).obj ((B₀.obj M).obj N')) m => x.comp (cut s' _) rfl)

omit [∀ L, (B.obj L).Linear k] [∀ N, (B.flip.obj N).Linear k] [∀ L, (B₀.obj L).Linear k]
  [∀ N, (B₀.flip.obj N).Additive] [∀ N, (B₀.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B₀.flip.obj N)] [∀ N, PreservesFiniteColimits (B₀.flip.obj N)] in
include hlam hp hcut in
/-- **The fibre of the family of pairs at a slice**: following by its class is injective, and its
classes are cuts followed by isomorphisms. -/
theorem exists_smoothPairFibre
    (hK : ∀ m, Function.Bijective fun x : Ext.{u} ((B.obj (structureModule T.toOver)).obj N)
      ((B.obj K).obj N') m => x.comp (cut s' _) rfl) :
    ∃ P : ProductFibre.{u, u} k B B₀ ((sliceFactorFibre p s θ hγ).ofUnitIso e) N N',
      P.push = modulePullback g ⋙ cutTarget s' ∧
      (∀ m, Function.Injective fun x : Ext.{u} ((B.obj (structureModule T.toOver)).obj N)
          ((B.obj K).obj N') m => x.comp (P.cls N') (add_comm m 1)) ∧
      (∃ a : (B.obj (structureModule T.toOver)).obj N ⟶ (modulePullback g).obj ((B₀.obj O₀).obj N),
        IsIso a ∧ HEq ((((sliceFactorFibre p s θ hγ).ofUnitIso e).γ.mapExactFunctor
            (B.flip.obj N)).comp (Ext.mk₀ ((P.exchange.app O₀).app N)) (add_zero 1))
          ((Ext.mk₀ a).comp (cut s' _) (zero_add 1))) ∧
      ∃ b : (cutTarget s').obj ((B.obj K).obj N') ⟶
          (modulePullback g ⋙ cutTarget s').obj ((B₀.obj M).obj N'),
        IsIso b ∧ HEq (P.cls N') ((cut s' ((B.obj K).obj N')).comp (Ext.mk₀ b) (add_zero 1)) :=
  Exists.elim (exists_sliceProductFibre π lam θ hγ hlam hp hcut e) fun P h =>
    ⟨P, h.1, fun m => (h.2.1 m (hK m)).1, h.2.2⟩

end SatakePackage.LanglandsSatake

end
