import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairingFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SlicesTransport

/-!
# Slices of the families of an object and of a pair on windows of families

The data from which one window gives the transport of a pair are collected for families of spaces,
modules and classes with named types: the slices of the family of an object at two points, shared
by every second object, and the family of a product with its exchange at the first point and its
products at the second one.  At concrete families each of them is then given field by field.

## Main definitions

* `LanglandsSatake.PairingWindows.ObjectSlices`, `LanglandsSatake.PairingWindows.PairFamilySlices`
* `LanglandsSatake.PairingWindows.IsPairFamily`: their relations.

## Main results

* `LanglandsSatake.PairingWindows.IsPairFamily.exists_pairTransport`: the transport with readings.
-/

noncomputable section

universe w v v' v'' u u' u'' t

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake.PairingWindows

open _root_.LanglandsSatake

open SatakePackage

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} (U : PointProducts N) {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  (F : C ⥤ ModuleCat.{t} k) {space : ℕ → ℕ → V} (obj : C → ∀ a b, M (space a b))

/-- **The slices of the family of an object** on the window from `a` to `b`, at two points. -/
structure ObjectSlices (A : C) (a b : ℕ) where
  /-- The space of the family. -/
  T : V
  /-- The space of the slice at the second point. -/
  T₁ : V
  /-- The source of the classes of the family. -/
  unit : M T
  /-- The family. -/
  family : M T
  /-- The source on the second slice. -/
  unit₁ : M T₁
  /-- The module on the second slice. -/
  module₁ : M T₁
  fibre₀ : FactorFibre.{t, w} k unit family ((Φ.pull (U.terminal.from (space a b))).obj U.O)
    (obj A a b)
  fibre₁ : FactorFibre.{t, w} k unit family unit₁ module₁
  surjective₁ : ∀ n, Function.Surjective fun x : Ext.{w} unit family n =>
    x.comp fibre₁.cls (add_comm n 1)
  /-- The classes of the object on the second slice. -/
  source : F.obj A →ₗ[k] ∀ n, Ext.{w} unit₁ module₁ n
  /-- Inverse image to the family of pairs from the first slice. -/
  G₀ : M ((E.tensor.obj (space a b)).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))
  /-- Inverse image to the family of pairs from the second slice. -/
  G₁ : M ((E.tensor.obj T₁).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))
  /-- The targets of the cuts at the first point. -/
  C₀ : M ((E.tensor.obj T).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))
  /-- The targets of the cuts at the second point. -/
  C₁ : M ((E.tensor.obj T).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))
  [additive₀ : (G₀ ⋙ C₀).Additive]
  [leftExact₀ : PreservesFiniteLimits (G₀ ⋙ C₀)]
  [rightExact₀ : PreservesFiniteColimits (G₀ ⋙ C₀)]
  [additive₁ : (G₁ ⋙ C₁).Additive]
  [leftExact₁ : PreservesFiniteLimits (G₁ ⋙ C₁)]
  [rightExact₁ : PreservesFiniteColimits (G₁ ⋙ C₁)]
  /-- The cuts at the first point. -/
  c₀ : ∀ X, Ext.{w} X (C₀.obj X) 1
  /-- The cuts at the second point. -/
  c₁ : ∀ X, Ext.{w} X (C₁.obj X) 1

instance {A : C} {a b : ℕ} (D : ObjectSlices (k := k) U F obj A a b) : (D.G₀ ⋙ D.C₀).Additive :=
  D.additive₀

instance {A : C} {a b : ℕ} (D : ObjectSlices (k := k) U F obj A a b) :
    PreservesFiniteLimits (D.G₀ ⋙ D.C₀) :=
  D.leftExact₀

instance {A : C} {a b : ℕ} (D : ObjectSlices (k := k) U F obj A a b) :
    PreservesFiniteColimits (D.G₀ ⋙ D.C₀) :=
  D.rightExact₀

instance {A : C} {a b : ℕ} (D : ObjectSlices (k := k) U F obj A a b) : (D.G₁ ⋙ D.C₁).Additive :=
  D.additive₁

instance {A : C} {a b : ℕ} (D : ObjectSlices (k := k) U F obj A a b) :
    PreservesFiniteLimits (D.G₁ ⋙ D.C₁) :=
  D.leftExact₁

instance {A : C} {a b : ℕ} (D : ObjectSlices (k := k) U F obj A a b) :
    PreservesFiniteColimits (D.G₁ ⋙ D.C₁) :=
  D.rightExact₁

variable {U F obj}

/-- **The family of a product** over the slices of the family of its first factor. -/
structure PairFamilySlices {A : C} {a b : ℕ} (mult : MultFamily E space)
    (D : ObjectSlices (k := k) U F obj A a b) (B : C) where
  /-- The space of the family of the product. -/
  space₀ : V
  /-- The space of its slice at the second point. -/
  space₁ : V
  /-- The source of its classes. -/
  unit : M space₀
  /-- The family of the product. -/
  family : M space₀
  /-- The source on its slice. -/
  unit₁ : M space₁
  /-- Its module on the slice. -/
  module₁ : M space₁
  fibre₁ : FactorFibre.{t, w} k unit family unit₁ module₁
  /-- The direct image from the window at the first point. -/
  push : M (space 0 b) ⥤ M space₀
  [additive : push.Additive]
  [linear : push.Linear k]
  [leftExact : PreservesFiniteLimits push]
  [rightExact : PreservesFiniteColimits push]
  γ : Ext.{w} unit (push.obj ((Φ.pull (U.terminal.from (space 0 b))).obj U.O)) 1
  gysin_bijective : ∀ n,
    Function.Bijective (gysinClass push γ (N := obj (A ⊗ B) 0 b) (m := n) rfl)
  /-- The multiplication of the family. -/
  map : (E.tensor.obj D.T).obj (space 0 a) ⟶ space₀
  θ : push ⋙ Φ.pull map ⟶ Φ.pull (mult 0 a b) ⋙ D.G₀ ⋙ D.C₀
  /-- The moved classes. -/
  moved : ∀ n, Ext.{w} ((Φ.pull map).obj family)
    (((E.ext D.T (space 0 a)).obj D.family).obj (obj B 0 a)) n
  kunneth : F.obj A ⊗[k] F.obj B ≃ₗ[k] ∀ n, Ext.{w} unit₁ module₁ n

variable {A B : C} {a b : ℕ} {mult : MultFamily E space}

section Instances

variable {D : ObjectSlices (k := k) U F obj A a b} (L : PairFamilySlices mult D B)

instance : L.push.Additive :=
  L.additive

instance : L.push.Linear k :=
  L.linear

instance : PreservesFiniteLimits L.push :=
  L.leftExact

instance : PreservesFiniteColimits L.push :=
  L.rightExact

end Instances

variable (psi : PsiFamily mult obj)
  (bottom : ∀ A b, F.obj A →ₗ[k] ∀ n,
    Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n)

/-- A fibre of the family of pairs whose classes are cuts followed by isomorphisms. -/
def HasCutFibre {T T' : V} {X X' : M T} {Z Z' : M T'} (P : FactorFibre.{t, w} k X X' Z Z')
    {Y : V} {Q Q' : M Y} {G : M ((E.tensor.obj T').obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
    {G' : M ((E.tensor.obj T).obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
    (c : ∀ R, Ext.{w} R (G'.obj R) 1) : Prop :=
  ∃ P' : ProductFibre.{t, w} k (E.ext T Y) (E.ext T' Y) P Q Q',
    P'.push = G ⋙ G' ∧
    (∀ n, Function.Injective fun x : Ext.{w} (((E.ext T Y).obj X).obj Q)
      (((E.ext T Y).obj X').obj Q') n => x.comp (P'.cls Q') (add_comm n 1)) ∧
    (∃ r : ((E.ext T Y).obj X).obj Q ⟶ G.obj (((E.ext T' Y).obj Z).obj Q),
      IsIso r ∧ HEq ((P.γ.mapExactFunctor ((E.ext T Y).flip.obj Q)).comp
          (Ext.mk₀ ((P'.exchange.app Z).app Q)) (add_zero 1))
        ((Ext.mk₀ r).comp (c _) (zero_add 1))) ∧
    ∃ r : G'.obj (((E.ext T Y).obj X').obj Q') ⟶ (G ⋙ G').obj (((E.ext T' Y).obj Z').obj Q'),
      IsIso r ∧ HEq (P'.cls Q') ((c _).comp (Ext.mk₀ r) (add_zero 1))

/-- **The relations of the family of a product**: fibres of the family of pairs at both points,
exchanges at the first and products at the second one. -/
structure IsPairFamily {D : ObjectSlices (k := k) U F obj A a b}
    (L : PairFamilySlices mult D B)
    (Good : ((∀ n, Ext.{w} L.unit₁ L.module₁ n) → F.obj A ⊗[k] F.obj B) → Prop)
    (GoodCls : Ext.{w} L.family (L.push.obj (obj (A ⊗ B) 0 b)) 1 → Prop) : Prop where
  fibre₀ : HasCutFibre (G := D.G₀) D.fibre₀
    (Q := (Φ.pull (U.terminal.from (space 0 a))).obj U.O) (Q' := obj B 0 a) D.c₀
  fibre₁ : HasCutFibre (G := D.G₁) D.fibre₁
    (Q := (Φ.pull (U.terminal.from (space 0 a))).obj U.O) (Q' := obj B 0 a) D.c₁
  exchange : ∀ (r : ((E.ext D.T (space 0 a)).obj D.unit).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶
      D.G₀.obj (((E.ext (space a b) (space 0 a)).obj
        ((Φ.pull (U.terminal.from (space a b))).obj U.O)).obj
          ((Φ.pull (U.terminal.from (space 0 a))).obj U.O)))
    (v : ((E.ext (space a b) (space 0 a)).obj
        ((Φ.pull (U.terminal.from (space a b))).obj U.O)).obj
          ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶
      (Φ.pull (mult 0 a b)).obj ((Φ.pull (U.terminal.from (space 0 b))).obj U.O)),
    IsIso r → IsIso v →
    ∃ u : ((E.ext D.T (space 0 a)).obj D.unit).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶ (Φ.pull L.map).obj L.unit, IsIso u ∧
      ((Ext.mk₀ r).comp (D.c₀ _) (zero_add 1)).comp (Ext.mk₀ ((D.G₀ ⋙ D.C₀).map v)) (add_zero 1) =
        (Ext.mk₀ u).comp ((L.γ.mapExactFunctor (Φ.pull L.map)).comp (Ext.mk₀ (L.θ.app _))
          (add_zero 1)) (zero_add 1)
  special : ∀ r : D.C₀.obj (((E.ext D.T (space 0 a)).obj D.family).obj (obj B 0 a)) ⟶
      (D.G₀ ⋙ D.C₀).obj (((E.ext (space a b) (space 0 a)).obj (obj A a b)).obj (obj B 0 a)),
    IsIso r → ∃ cls, GoodCls cls ∧
      (∀ n, (L.moved n).comp ((D.c₀ _).comp (Ext.mk₀ r) (add_zero 1)) (add_comm n 1) =
        ((cls.mapExactFunctor (Φ.pull L.map)).comp (Ext.mk₀ (L.θ.app _)) (add_zero 1)).comp
          ((psi A B 0 a b n).mapExactFunctor (D.G₀ ⋙ D.C₀)) rfl) ∧
      Function.Bijective (fibreRestrict k L.push L.gysin_bijective cls)
  injective_moved : Function.Injective fun x : ∀ n, Ext.{w} L.unit L.family n =>
    gradedComp (gradedMap (Φ.pull L.map) x) L.moved
  bijective₁ : Function.Bijective L.fibre₁.restrict
  products : ∀ (u : ((E.ext D.T (space 0 a)).obj D.unit).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶ (Φ.pull L.map).obj L.unit)
    (r : ((E.ext D.T (space 0 a)).obj D.unit).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶
      D.G₁.obj (((E.ext D.T₁ (space 0 a)).obj D.unit₁).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O)))
    (r' : D.C₁.obj (((E.ext D.T (space 0 a)).obj D.family).obj (obj B 0 a)) ⟶
      (D.G₁ ⋙ D.C₁).obj (((E.ext D.T₁ (space 0 a)).obj D.module₁).obj (obj B 0 a))),
    IsIso u → IsIso r → IsIso r' →
    ∃ φ, Good φ ∧ ∀ ξ z,
      (∀ n, (gradedPre u (gradedComp (gradedMap (Φ.pull L.map) ξ) L.moved) n).comp
          ((D.c₁ _).comp (Ext.mk₀ r') (add_zero 1)) (add_comm n 1) =
        gysinClass (D.G₁ ⋙ D.C₁) ((Ext.mk₀ r).comp (D.c₁ _) (zero_add 1)) (m := n) rfl (z n)) →
      z = TensorProduct.lift
          ((productClasses k (E.ext D.T₁ (space 0 a)) D.unit₁ D.module₁ _ _).compl₂
        (bottom B a)) (D.source.rTensor (F.obj B) (φ (L.fibre₁.restrict ξ)))

/-- The transport for pairings on windows. -/
private theorem exists_pairTransport_aux (W : PairingWindows U C)
    (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b) {A B : C} {a b : ℕ}
    (D : ObjectSlices (k := k) U F W.obj A a b) (L : PairFamilySlices W.mult D B)
    {Good : ((∀ n, Ext.{w} L.unit₁ L.module₁ n) → F.obj A ⊗[k] F.obj B) → Prop}
    {GoodCls : Ext.{w} L.family (L.push.obj (W.obj (A ⊗ B) 0 b)) 1 → Prop}
    (hL : IsPairFamily W.psi bottom L Good GoodCls)
    (hiota : ∀ P Q, IsIso (U.iota P Q))
    (hcomp : ∀ {P Q R : V} (g : P ⟶ Q) (f : Q ⟶ R) (g' : P ⟶ R) (e : g ≫ f = g') (K : M R),
      IsIso ((Φ.compMap g f g' e).app K))
    (hB : Function.Bijective (bottom B a)) (hAB : Function.Bijective (bottom (A ⊗ B) b)) :
    ∃ φ, Good φ ∧ ∃ cls, GoodCls cls ∧ ∃ e : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{w} L.unit L.family n,
      (haveI := L.additive; haveI := L.linear; haveI := L.leftExact; haveI := L.rightExact
      ∀ x, fibreRestrict k L.push L.gysin_bijective cls (e x) = bottom (A ⊗ B) b x) ∧
      ∃ S : PairTransport (factorTransport k D.fibre₀ D.fibre₁ D.surjective₁ D.source)
        (W.bottomBox k bottom A B a b) (W.pair k A B 0 a b ∘ₗ bottom (A ⊗ B) b),
        (∀ x, S.res₀ (S.family x) = W.pair k A B 0 a b (bottom (A ⊗ B) b x)) ∧
          ∀ x, S.res₁ (S.family x) =
            S.box₁ (D.source.rTensor (F.obj B) (φ (L.fibre₁.restrict (e x)))) :=
  haveI := L.additive
  haveI := L.linear
  haveI := L.leftExact
  haveI := L.rightExact
  haveI := D.additive₀
  haveI := D.leftExact₀
  haveI := D.rightExact₀
  haveI := D.additive₁
  haveI := D.leftExact₁
  haveI := D.rightExact₁
  exists_pairTransport_of_cuts W (bottom := bottom)
    D.fibre₀ D.fibre₁ D.surjective₁ D.source L.fibre₁ L.push L.γ L.gysin_bijective (Φ.pull L.map)
    L.moved D.c₀ D.c₁ hL.fibre₀ hL.fibre₁ L.θ hL.exchange hL.special (hiota _ _)
    (hcomp _ _ _ _ _) hB hAB hL.bijective₁ L.kunneth hL.injective_moved hL.products

variable {psi bottom} {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) (he : IsEvenFamily psi) (hn : IsNaturalFamily hom psi)
  (ha : IsAssociativeFamily hom h psi)
  {D : ObjectSlices (k := k) U F obj A a b} {L : PairFamilySlices mult D B}
  {Good : ((∀ n, Ext.{w} L.unit₁ L.module₁ n) → F.obj A ⊗[k] F.obj B) → Prop}
  {GoodCls : Ext.{w} L.family (L.push.obj (obj (A ⊗ B) 0 b)) 1 → Prop}

/-- **The transport of a pair with its readings** from the family of a product. -/
theorem IsPairFamily.exists_pairTransport (hL : IsPairFamily psi bottom L Good GoodCls)
    (hiota : ∀ P Q, IsIso (U.iota P Q))
    (hcomp : ∀ {P Q R : V} (g : P ⟶ Q) (f : Q ⟶ R) (g' : P ⟶ R) (e : g ≫ f = g') (K : M R),
      IsIso ((Φ.compMap g f g' e).app K))
    (hB : Function.Bijective (bottom B a)) (hAB : Function.Bijective (bottom (A ⊗ B) b)) :
    ∃ φ, Good φ ∧ ∃ cls, GoodCls cls ∧ ∃ e : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{w} L.unit L.family n,
      (∀ x, fibreRestrict k L.push L.gysin_bijective cls (e x) = bottom (A ⊗ B) b x) ∧
      ∃ S : PairTransport (factorTransport k D.fibre₀ D.fibre₁ D.surjective₁ D.source)
        ((ofFamilies U mult hom h psi he hn ha).bottomBox k bottom A B a b)
        ((ofFamilies U mult hom h psi he hn ha).pair k A B 0 a b ∘ₗ bottom (A ⊗ B) b),
        (∀ x, S.res₀ (S.family x) =
          (ofFamilies U mult hom h psi he hn ha).pair k A B 0 a b (bottom (A ⊗ B) b x)) ∧
          ∀ x, S.res₁ (S.family x) =
            S.box₁ (D.source.rTensor (F.obj B) (φ (L.fibre₁.restrict (e x)))) :=
  exists_pairTransport_aux (ofFamilies U mult hom h psi he hn ha) bottom D L hL hiota hcomp hB hAB

end SatakePackage.LanglandsSatake.PairingWindows

end
