/-
The balanced pairs of the proofs on the Morita theory of tensor categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.TensorCat.RelativeDeligneTensorProduct

/-!
# Balanced pairs and relative Deligne tensor products

The proofs construct the relative Deligne tensor product of two module categories from the category
of balanced pairs `(m, n)`, the pure tensors, with the pairing `(f, g) ↦ f ⊠ g` and the balancing
`(m c, n) ⟶ (m, c n)`. Here the official notion is expressed by these pairs: a balanced functor
`B : M × N → P` is a relative Deligne tensor product exactly when the right exact linear functors
out of `P` are, by restriction, the linear functors out of balanced pairs that are right exact in
each half. In an official composite of bimodule categories the left action on pure tensors is the
one on balanced pairs.

## Main results

* `Published3.Links.BalancedPairs.isRelativeDeligneTensorProduct_iff`,
  `Published3.Links.BalancedPairs.isRelativeDeligneTensorProduct_iff_pair`: the pairing, pairs of
  morphisms and the balancing.
* `Published3.Links.BalancedPairs.exists_leftLinear`: the left action.
-/

universe w v u

namespace Published3.Links.BalancedPairs

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Canon.BalancedPair

section Extend

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [∀ c : C, (actionRight M c).Additive] [∀ c : C, (actionRight M c).Linear k]
  [∀ c : C, (actionLeft N c).Additive] [∀ c : C, (actionLeft N c).Linear k]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] (F : Canon.BalancedFunctor k C M N L)

/-- The functor that extends a balanced functor takes the balancing of pairs to the balancing. -/
theorem extend_map_balanceHom (m : M) (c : C) (n : N) :
    (extend F).map (balanceHom k m c n) = (F.balance m c n).hom :=
  (extendMap_homMk (x := ⟨m ⊙ᵣ c, n⟩) (y := ⟨m, c ⊙ₗ n⟩) F c (𝟙 (m ⊙ᵣ c)) (𝟙 (c ⊙ₗ n))).trans
    ((congrArg₂ (fun a b => a ≫ (F.balance m c n).hom ≫ b)
      (congr_app (F.toFunctor.map_id (m ⊙ᵣ c)) n) ((F.toFunctor.obj m).map_id (c ⊙ₗ n))).trans
        ((Category.id_comp _).trans (Category.comp_id _)))

end Extend

section Universal

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C]
  (M : Type u) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  (N : Type u) [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [∀ c : C, (actionRight M c).Additive] [∀ c : C, (actionRight M c).Linear k]
  [∀ c : C, (actionLeft N c).Additive] [∀ c : C, (actionLeft N c).Linear k]

/-- The linear functors on balanced pairs that are right exact in each half. -/
def halfExact (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    ObjectProperty (Canon.BalancedPair k C M N ⥤ L) := fun G =>
  (G.Additive ∧ G.Linear k) ∧
    (∀ m, TensorCat.IsRightExactLinear k ((pairing k C M N).obj m ⋙ G)) ∧
    ∀ n, TensorCat.IsRightExactLinear k ((pairing k C M N).flip.obj n ⋙ G)

/-- A linear functor on balanced pairs that is right exact in each half, restricted along the
pairing, with the image of the balancing of pairs, as a balanced functor. -/
noncomputable def restrictPairing (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    (halfExact k C M N L).FullSubcategory ⥤ TensorCat.BalancedFunctor k C M N L where
  obj G := .ofOther (toBalanced G.obj
    (fun m => TensorCat.isRightExactLinear_iff_other.1 (G.property.2.1 m))
    fun n => TensorCat.isRightExactLinear_iff_other.1 (G.property.2.2 n))
  map η :=
    { natTrans := Functor.whiskerLeft (pairing k C M N)
        ((Functor.whiskeringRight N _ L).map η.hom)
      comm := fun m c n => η.hom.naturality (balanceHom k m c n) }

variable {k C M N}

section Restrict

variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The functor that extends a balanced functor to balanced pairs, restricted along the pairing, is
that balanced functor. -/
noncomputable def pairingExtendIso (B : TensorCat.BalancedFunctor k C M N L) :
    pairing k C M N ⋙ (Functor.whiskeringRight N _ L).obj (extend B.toOther) ≅ B.functor :=
  NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => Iso.refl _) fun {n n'} g => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine (extendMap_pair (x := ⟨m, n⟩) (y := ⟨m, n'⟩) B.toOther (𝟙 m) g).trans ?_
      exact (congrArg (· ≫ _) (congr_app (B.functor.map_id m) n)).trans (Category.id_comp _))
    fun {m m'} f => NatTrans.ext (funext fun n => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine (extendMap_pair (x := ⟨m, n⟩) (y := ⟨m', n⟩) B.toOther f (𝟙 n)).trans ?_
      exact (congrArg (_ ≫ ·) ((B.functor.obj m').map_id n)).trans (Category.comp_id _))

omit [RigidCategory C] in
/-- The linear functor on balanced pairs that extends a balanced functor is right exact in each
half. -/
theorem halfExact_extend (B : TensorCat.BalancedFunctor k C M N L) :
    halfExact k C M N L (extend B.toOther) :=
  ⟨⟨inferInstance, inferInstance⟩, fun m => TensorCat.isRightExactLinear_iff_other.2
    (.of_iso ((pairingExtendIso B).app m).symm (B.toOther.rightExactLinear_left m)), fun n =>
    TensorCat.isRightExactLinear_iff_other.2 (.of_iso
      (((flipFunctor M N L).mapIso (pairingExtendIso B)).app n).symm
      (B.toOther.rightExactLinear_right n))⟩

/-- A transformation of functors on balanced pairs is determined on the pairing. -/
instance : (restrictPairing k C M N L).Faithful where
  map_injective h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun x =>
    congr_app (congr_app (congrArg TensorCat.BalancedFunctor.Hom.natTrans h) x.fst) x.snd

/-- Every balanced transformation is natural on balanced pairs. -/
instance : (restrictPairing k C M N L).Full where
  map_surjective {G G'} η := by
    obtain ⟨⟨_, _⟩, -⟩ := G.property
    obtain ⟨⟨_, _⟩, -⟩ := G'.property
    exact ⟨ObjectProperty.homMk
      { app := fun x => (η.natTrans.app x.fst).app x.snd
        naturality := fun x y a => natural_of_bifunctor η.natTrans η.comm a }, rfl⟩

/-- Every balanced functor extends to balanced pairs. -/
instance : (restrictPairing k C M N L).EssSurj where
  mem_essImage B := ⟨⟨extend B.toOther, halfExact_extend B⟩,
    ⟨(TensorCat.BalancedFunctor.otherEquivalence k C M N L).inverse.mapIso
      (Canon.BalancedFunctor.isoOfComm (G := B.toOther) (pairingExtendIso B) fun m c n =>
        (Category.comp_id _).trans ((extend_map_balanceHom B.toOther m c n).trans
          (Category.id_comp _).symm))⟩⟩

end Restrict

variable {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]

/-- The right exact linear functors out of `P`, restricted along a linear functor from balanced
pairs to `P` that is right exact in each half. -/
noncomputable def restrict {Φ : Canon.BalancedPair k C M N ⥤ P} (hΦ : halfExact k C M N P Φ)
    (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    (TensorCat.rightExactLinear k P L).FullSubcategory ⥤ (halfExact k C M N L).FullSubcategory :=
  (halfExact k C M N L).lift ((TensorCat.rightExactLinear k P L).ι ⋙
    (Functor.whiskeringLeft _ P L).obj Φ) fun G => by
      obtain ⟨⟨_, _⟩, h₁, h₂⟩ := hΦ
      obtain ⟨_, _, _⟩ := G.property
      exact ⟨⟨inferInstanceAs (Φ ⋙ G.obj).Additive, inferInstanceAs ((Φ ⋙ G.obj).Linear k)⟩,
        fun m => (h₁ m).comp G.property, fun n => (h₂ n).comp G.property⟩

/-- Restricting first to balanced pairs and then along the pairing is composing with the balanced
functor. -/
noncomputable def restrictIso {Φ : Canon.BalancedPair k C M N ⥤ P} (hΦ : halfExact k C M N P Φ)
    {B : TensorCat.BalancedFunctor k C M N P}
    (e : pairing k C M N ⋙ (Functor.whiskeringRight N _ P).obj Φ ≅ B.functor)
    (he : ∀ m c n, Φ.map (balanceHom k m c n) ≫ (e.hom.app m).app (c ⊙ₗ n) =
      (e.hom.app (m ⊙ᵣ c)).app n ≫ (B.balancing m c n).hom)
    (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    restrict hΦ L ⋙ restrictPairing k C M N L ≅ B.postcompFunctor L :=
  NatIso.ofComponents
    (fun G => (TensorCat.BalancedFunctor.otherEquivalence k C M N L).inverse.mapIso
    (Canon.BalancedFunctor.isoOfComm (F := ((restrictPairing k C M N L).obj
      ((restrict hΦ L).obj G)).toOther) (G := (B.postcomp G.obj G.property).toOther)
      (Functor.isoWhiskerRight e ((Functor.whiskeringRight N P L).obj G.obj)) fun m c n =>
        (G.obj.map_comp _ _).symm.trans ((congrArg G.obj.map (he m c n)).trans
          (G.obj.map_comp _ _)))) fun θ => TensorCat.BalancedFunctor.Hom.ext <|
    NatTrans.ext <| funext fun m => NatTrans.ext <| funext fun n =>
      (θ.hom.naturality ((e.hom.app m).app n)).symm

/-- Let `Φ` be a linear functor from balanced pairs to `P` that takes the pairing to the balanced
functor `B` and the balancing of pairs to that of `B`. Then `B` is a **relative Deligne tensor
product** exactly when, for every linear abelian category `L`, the right exact linear functors
`P ⥤ L` are, by restriction along `Φ`, the linear functors from balanced pairs to `L` that are right
exact in each half. -/
theorem isRelativeDeligneTensorProduct_iff {Φ : Canon.BalancedPair k C M N ⥤ P}
    (hΦ : halfExact k C M N P Φ) (B : TensorCat.BalancedFunctor k C M N P)
    (e : pairing k C M N ⋙ (Functor.whiskeringRight N _ P).obj Φ ≅ B.functor)
    (he : ∀ m c n, Φ.map (balanceHom k m c n) ≫ (e.hom.app m).app (c ⊙ₗ n) =
      (e.hom.app (m ⊙ᵣ c)).app n ≫ (B.balancing m c n).hom) :
    TensorCat.IsRelativeDeligneTensorProduct k B ↔
      ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L], (restrict hΦ L).IsEquivalence := by
  have key (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] :
      (B.postcompFunctor L).IsEquivalence ↔ (restrict hΦ L).IsEquivalence := by
    have : (restrictPairing k C M N L).IsEquivalence := { }
    constructor
    · intro h
      have := Functor.isEquivalence_of_iso (restrictIso hΦ e he L).symm
      exact Functor.isEquivalence_of_comp_right _ (restrictPairing k C M N L)
    · intro h
      exact Functor.isEquivalence_of_iso (restrictIso hΦ e he L)
  exact ⟨fun h L _ _ _ => (key L).1 (h.2 L), fun h =>
    ⟨⟨inferInstance, rfl⟩, fun L _ _ _ => (key L).2 (h L)⟩⟩

/-- Let `Φ` be a linear functor from balanced pairs to `P` that takes a pair of morphisms to its
value under the balanced functor `B` and the balancing of pairs to that of `B`. Then `B` is a
**relative Deligne tensor product** exactly when, for every linear abelian category `L`, the right
exact linear functors `P ⥤ L` are, by restriction along `Φ`, the linear functors from balanced pairs
to `L` that are right exact in each half. -/
theorem isRelativeDeligneTensorProduct_iff_pair {Φ : Canon.BalancedPair k C M N ⥤ P}
    (hΦ : halfExact k C M N P Φ) (B : TensorCat.BalancedFunctor k C M N P)
    (e : ∀ m n, Φ.obj ⟨m, n⟩ ≅ (B.functor.obj m).obj n)
    (hpair : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      Φ.map (pair f g : (⟨m, n⟩ : Canon.BalancedPair k C M N) ⟶ ⟨m', n'⟩) ≫ (e m' n').hom =
        (e m n).hom ≫ (B.functor.map f).app n ≫ (B.functor.obj m').map g)
    (hbal : ∀ m c n, Φ.map (balanceHom k m c n) ≫ (e m (c ⊙ₗ n)).hom =
      (e (m ⊙ᵣ c) n).hom ≫ (B.balancing m c n).hom) :
    TensorCat.IsRelativeDeligneTensorProduct k B ↔
      ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L], (restrict hΦ L).IsEquivalence :=
  isRelativeDeligneTensorProduct_iff hΦ B
    (NatIso.ofComponents (fun m => NatIso.ofComponents (e m) fun {n _} g =>
        (hpair (𝟙 m) g).trans (congrArg ((e m n).hom ≫ ·) ((congrArg (· ≫ _)
          (congr_app (B.functor.map_id m) n)).trans (Category.id_comp _))))
      fun {m m'} f => NatTrans.ext (funext fun n => (hpair f (𝟙 n)).trans
        (congrArg ((e m n).hom ≫ ·) ((congrArg (_ ≫ ·)
          ((B.functor.obj m').map_id n)).trans (Category.comp_id _))))) hbal

end Universal

section LeftAction

attribute [local instance] leftAction

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction C M] [Canon.BimoduleCategory k A C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [MonoidalRightAction E N] [Canon.BimoduleCategory k C E N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
  [MonoidalRightAction E P] [Canon.BimoduleCategory k A E P]
  (F : Canon.BimoduleBalancedFunctor k A C E M N P)

/-- The left comparison of a balanced functor is natural in both objects together. -/
theorem leftIso_naturality (a : A) {m m' : M} (f : m ⟶ m') {n n' : N} (g : n ⟶ n') :
    a ⊴ₗ ((F.toFunctor.map f).app n ≫ (F.toFunctor.obj m').map g) ≫ (F.leftIso a m' n').hom =
      (F.leftIso a m n).hom ≫ (F.toFunctor.map (a ⊴ₗ f)).app n ≫
        (F.toFunctor.obj (a ⊙ₗ m')).map g := by
  rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, F.leftIso_naturality_right,
    reassoc_of% (F.leftIso_naturality_middle a f n)]

variable [∀ c : C, (actionRight M c).Additive] [∀ c : C, (actionRight M c).Linear k]
  [∀ c : C, (actionLeft N c).Additive] [∀ c : C, (actionLeft N c).Linear k]

/-- The linear functor on balanced pairs that extends a balanced functor, at a pair of morphisms. -/
theorem extend_map_pair {x y : Canon.BalancedPair k C M N} (f : x.fst ⟶ y.fst)
    (g : x.snd ⟶ y.snd) : (extend F.toBalancedFunctor).map (pair f g) =
      (F.toFunctor.map f).app x.snd ≫ (F.toFunctor.obj y.fst).map g :=
  extendMap_pair F.toBalancedFunctor f g

/-- The value at a morphism of first halves. -/
theorem extend_map_pair_id {m m' : M} (f : m ⟶ m') (n : N) : (extend F.toBalancedFunctor).map
    (pair f (𝟙 n) : (⟨m, n⟩ : Canon.BalancedPair k C M N) ⟶ ⟨m', n⟩) = (F.toFunctor.map f).app n :=
  (extend_map_pair F (x := ⟨m, n⟩) (y := ⟨m', n⟩) f (𝟙 n)).trans
    ((congrArg (_ ≫ ·) ((F.toFunctor.obj m').map_id n)).trans (Category.comp_id _))

/-- The value at a balancing of pairs after the outer action. -/
theorem extend_map_actFstMap_balanceHom (a : A) (m : M) (c : C) (n : N) :
    (extend F.toBalancedFunctor).map (actFstMap a (balanceHom k m c n)) =
      (F.toFunctor.map (Canon.BimoduleCategory.middle k a m c).inv).app n ≫
        (F.balance (a ⊙ₗ m) c n).hom := by
  rw [balanceHom, actFstMap_homMk]
  refine (extendMap_homMk (x := ⟨a ⊙ₗ m ⊙ᵣ c, n⟩) (y := ⟨a ⊙ₗ m, c ⊙ₗ n⟩) F.toBalancedFunctor c _
    (𝟙 (c ⊙ₗ n))).trans ((congrArg₂ (fun u v => u ≫ (F.balance (a ⊙ₗ m) c n).hom ≫ v) ?_
      ((F.toFunctor.obj (a ⊙ₗ m)).map_id (c ⊙ₗ n))).trans
        (congrArg (_ ≫ ·) (Category.comp_id _)))
  rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp]

/-- The linear functor on balanced pairs that extends a balanced functor compatible with the outer
actions commutes with the left actions, by the comparison of that functor. -/
@[instance_reducible]
noncomputable def extendLeftLinear : (extend F.toBalancedFunctor).LeftLinear A :=
  Canon.leftLinearOfIso (fun a x => F.leftIso a x.fst x.snd)
    (fun f x => (F.leftIso_naturality_left f x.fst x.snd).trans
      (congrArg (_ ≫ ·) (extend_map_pair_id F (f ⊵ₗ x.fst) x.snd).symm))
    (fun a x y p => by
      obtain ⟨_, _, _⟩ := Canon.BimoduleCategory.left_actionLeft (k := k) (D := E) (M := P) a
      let T := actionLeft (Canon.BalancedPair k C M N) a
      have : T.Additive := ⟨fun {y z f g} => map_add (actFstMap a) f g⟩
      have : T.Linear k := ⟨fun {y z} f r => map_smul (actFstMap a) r f⟩
      refine natural_of_balance (extend F.toBalancedFunctor ⋙ actionLeft P a)
        (T ⋙ extend F.toBalancedFunctor) (fun x => (F.leftIso a x.fst x.snd).hom)
        (fun {y z} f g => ?_) (fun m c n => ?_) p
      · exact (congrArg (fun b => a ⊴ₗ b ≫ (F.leftIso a z.fst z.snd).hom)
          (extend_map_pair F f g)).trans ((leftIso_naturality F a f g).trans
            (congrArg (_ ≫ ·) ((congrArg (extend F.toBalancedFunctor).map
              (actFstMap_pair a f g)).trans
                (extend_map_pair F (x := actFst a y) (y := actFst a z) (a ⊴ₗ f) g)).symm))
      · exact (congrArg (fun b => a ⊴ₗ b ≫ (F.leftIso a m (c ⊙ₗ n)).hom)
          (extend_map_balanceHom F.toBalancedFunctor m c n)).trans
            ((F.leftIso_balance a m c n).trans
              (congrArg (_ ≫ ·) (extend_map_actFstMap_balanceHom F a m c n).symm)))
    (fun a b x => (congrArg (_ ≫ ·) (extend_map_pair_id F
      (actionAssocIso a b x.fst).hom x.snd)).trans (F.leftIso_assoc a b x.fst x.snd))
    fun x => ((congrArg (_ ≫ ·) (extend_map_pair_id F
      (MonoidalLeftAction.actionUnitIso x.fst).hom x.snd)).trans
        (F.leftIso_unit x.fst x.snd)).symm

end LeftAction

section Composite

attribute [local instance] leftAction

variable {k : Type w} [Field k] {A B D : TensorCat.FinTensorCat.{w, w, w + 1} k}
  {M : TensorCat.FinBimodCat k A B} {N : TensorCat.FinBimodCat k B D}
  {P : TensorCat.FinBimodCat k A D}

/-- The right action on a finite bimodule category is additive. -/
instance (b : B.toOther.carrier) : (actionRight M.toOther.carrier b).Additive :=
  (Canon.BimoduleCategory.right_actionRight (k := k) (C := A.toOther.carrier) b).1

/-- The right action on a finite bimodule category is linear. -/
instance (b : B.toOther.carrier) : (actionRight M.toOther.carrier b).Linear k :=
  (Canon.BimoduleCategory.right_actionRight (k := k) (C := A.toOther.carrier) b).2

/-- The left action on a finite bimodule category is additive. -/
instance (b : B.toOther.carrier) : (actionLeft N.toOther.carrier b).Additive :=
  (Canon.BimoduleCategory.left_actionLeft (k := k) (D := D.toOther.carrier) b).1

/-- The left action on a finite bimodule category is linear. -/
instance (b : B.toOther.carrier) : (actionLeft N.toOther.carrier b).Linear k :=
  (Canon.BimoduleCategory.left_actionLeft (k := k) (D := D.toOther.carrier) b).2

/-- In a composite of finite bimodule categories the **left action on pure tensors** is the left
action on balanced pairs. -/
theorem exists_leftLinear (c : TensorCat.FinBimodCat.Composite M N P) :
    ∃ _ : (extend c.toOther.toBalancedFunctor).LeftLinear A.toOther.carrier,
      ∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
        Functor.LaxLeftLinear.μₗ (extend c.toOther.toBalancedFunctor) a ⟨m, n⟩ =
          Functor.LaxLeftLinear.μₗ (c.functor.functor.flip.obj n) a m :=
  ⟨extendLeftLinear c.toOther, fun _ _ _ => rfl⟩

end Composite

end Published3.Links.BalancedPairs
