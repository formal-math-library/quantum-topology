/-
Maps of bimodules described on named generators.
-/
import Canon.Lemmas.Morita.Ext
import Canon.Lemmas.Morita.Monoidal
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Canon.CategoryTheory.Bicategory.Monoidal.Basic

/-!
# Named generators of bimodules

In a composite of tensor products and relative tensor products of bimodules, tuples of elements
of the factors name pure tensors, and the bimodules of structure cells contribute one marked
element each. The structure isomorphisms between such composites only regroup and permute the
names, so an equation between two pastings of them can be checked on the names.

* `Morita.Alg2.Names M`: a family of elements of `M` that generates it as a left module.
* `Morita.Alg2.NameMap f`, `Morita.Alg2.NameIso e`: a 2-cell sends named elements to named
  elements along a given map of names; found by instance search for composites, whiskerings,
  coherence cells and tensor products.
* `Morita.Alg2.ext_names`, `Morita.Alg2.ext_marked`: 2-cells with the same map of names are
  equal, in particular any two such 2-cells into a bimodule with a single name.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C D A' B' C' : Alg2.{u} k}

/-- A family of named elements of a bimodule that generates it as a left module. -/
class Names (M : A ⟶ B) where
  /-- The names. -/
  Name : Type u
  /-- The element with a given name. -/
  gen : Name → M.carrier
  induction : ∀ {motive : M.carrier → Prop}, motive 0 →
    (∀ x y, motive x → motive y → motive (x + y)) →
    (∀ a i, motive (M.str.lsmul a (gen i))) → ∀ x, motive x

/-- Every element as its own name. -/
@[reducible]
def Names.all (M : A ⟶ B) : Names M where
  Name := M.carrier
  gen := id
  induction {motive} _ _ h x := by
    simpa only [map_one, Module.End.one_apply, id_eq] using h 1 x

/-- A single name, for an element that generates the bimodule as a left module. -/
@[reducible]
def Names.marked {M : A ⟶ B} (g : M.carrier) (h : ∀ x : M.carrier, ∃ a : A, M.str.lsmul a g = x) :
    Names M where
  Name := PUnit
  gen _ := g
  induction {motive} _ _ hg x := by
    obtain ⟨a, rfl⟩ := h x
    exact hg a PUnit.unit

@[reducible]
instance namesId (A : Alg2.{u} k) : Names (𝟙 A) :=
  Names.marked (1 : A.carrier) fun x => ⟨x, @mul_one A.carrier _ x⟩

@[reducible]
instance namesComp (M : A ⟶ B) (N : B ⟶ C) [Names M] [Names N] : Names (M ≫ N) where
  Name := Names.Name M × Names.Name N
  gen p := tmul M.str N.str (Names.gen p.1) (Names.gen p.2)
  induction {motive} zero add h z := by
    induction z using Tensor.induction_on with
    | zero => exact zero
    | add z w hz hw => exact add z w hz hw
    | tmul x y =>
      refine Names.induction (M := N) (motive := fun y => ∀ x, motive (tmul M.str N.str x y))
        (fun x => ?_) (fun y y' hy hy' x => ?_) (fun b j x => ?_) y x
      · rw [map_zero]; exact zero
      · rw [map_add]; exact add _ _ (hy x) (hy' x)
      · rw [← tmul_rsmul]
        refine Names.induction (M := M)
          (motive := fun x => motive (tmul M.str N.str x (Names.gen j))) ?_
          (fun x x' hx hx' => ?_) (fun a i => ?_) (M.str.rsmul (op b) x)
        · rw [map_zero, LinearMap.zero_apply]; exact zero
        · rw [map_add, LinearMap.add_apply]; exact add _ _ hx hx'
        · exact h a (i, j)

@[reducible]
instance namesTensorHom (M : A ⟶ B) (M' : A' ⟶ B') [Names M] [Names M'] :
    Names (tensorHom M M') where
  Name := Names.Name M × Names.Name M'
  gen p := Names.gen p.1 ⊗ₜ[k] Names.gen p.2
  induction {motive} zero add h z := by
    induction z using TensorProduct.induction_on with
    | zero => exact zero
    | add z w hz hw => exact add z w hz hw
    | tmul x y =>
      refine Names.induction (M := M) (motive := fun x => ∀ y, motive (x ⊗ₜ[k] y))
        (fun y => ?_) (fun x x' hx hx' y => ?_) (fun a i y => ?_) x y
      · rw [TensorProduct.zero_tmul]; exact zero
      · rw [TensorProduct.add_tmul]; exact add _ _ (hx y) (hx' y)
      · refine Names.induction (M := M')
          (motive := fun y => motive (M.str.lsmul a (Names.gen i) ⊗ₜ[k] y)) ?_
          (fun y y' hy hy' => ?_) (fun a' j => ?_) y
        · rw [TensorProduct.tmul_zero]; exact zero
        · rw [TensorProduct.tmul_add]; exact add _ _ hy hy'
        · exact h (a ⊗ₜ[k] a') (i, j)

@[reducible]
instance namesTensorMap (M : A ⟶ B) (M' : A' ⟶ B') [Names M] [Names M'] :
    Names ((tensor k).map (M ×ₘ M')) :=
  namesTensorHom M M'

/-- 2-cells out of a bimodule agree if they agree on its named elements. -/
theorem hom₂_ext_names {M N : A ⟶ B} [Names M] {f g : M ⟶ N}
    (h : ∀ i, f (Names.gen i) = g (Names.gen i)) : f = g :=
  hom₂_ext_apply fun x => by
    refine Names.induction (motive := fun x => f x = g x) ?_ (fun x y hx hy => ?_)
      (fun a i => ?_) x
    · rw [map_zero, map_zero]
    · rw [map_add, map_add, hx, hy]
    · rw [map_lsmul, map_lsmul, h]

/-- A 2-cell described on names. -/
class NameMap {M N : A ⟶ B} [Names M] [Names N] (f : M ⟶ N) where
  /-- The map of names. -/
  map : Names.Name M → Names.Name N
  map_gen : ∀ i, f (Names.gen i) = Names.gen (map i)

/-- An invertible 2-cell described on names. -/
class NameIso {M N : A ⟶ B} [Names M] [Names N] (e : M ≅ N) where
  /-- The map of names. -/
  map : Names.Name M ≃ Names.Name N
  map_gen : ∀ i, e.hom (Names.gen i) = Names.gen (map i)

/-- Two 2-cells with the same map of names are equal. -/
theorem ext_names {M N : A ⟶ B} [Names M] [Names N] (f g : M ⟶ N) [NameMap f] [NameMap g]
    (h : ∀ i, NameMap.map f i = NameMap.map g i) : f = g :=
  hom₂_ext_names fun i => by rw [NameMap.map_gen, NameMap.map_gen, h i]

/-- Two 2-cells described on names, into a bimodule with a single name, are equal. -/
theorem ext_marked {M N : A ⟶ B} [Names M] [Names N] [Subsingleton (Names.Name N)] (f g : M ⟶ N)
    [NameMap f] [NameMap g] : f = g :=
  ext_names f g fun _ => Subsingleton.elim _ _

instance unique_nameId (A : Alg2.{u} k) : Unique (Names.Name (𝟙 A)) :=
  inferInstanceAs (Unique PUnit)

instance unique_nameComp (M : A ⟶ B) (N : B ⟶ C) [Names M] [Names N] [Unique (Names.Name M)]
    [Unique (Names.Name N)] : Unique (Names.Name (M ≫ N)) where
  default := ((default, default) : Names.Name M × Names.Name N)
  uniq _ := Prod.ext (Unique.uniq _ _) (Unique.uniq _ _)

instance unique_nameTensorMap (M : A ⟶ B) (M' : A' ⟶ B') [Names M] [Names M']
    [Unique (Names.Name M)] [Unique (Names.Name M')] :
    Unique (Names.Name ((tensor k).map (M ×ₘ M'))) where
  default := ((default, default) : Names.Name M × Names.Name M')
  uniq _ := Prod.ext (Unique.uniq _ _) (Unique.uniq _ _)

/-- An isomorphism of bimodules with single names that carries the one name to the other. -/
@[reducible]
def NameIso.ofMarked {M N : A ⟶ B} [Names M] [Names N] [Unique (Names.Name M)]
    [Unique (Names.Name N)] (e : M ≅ N)
    (h : e.hom (Names.gen default) = Names.gen (default : Names.Name N)) : NameIso e where
  map := Equiv.ofUnique _ _
  map_gen i := by rw [Unique.eq_default i, h]; rfl

section Category

variable {L M N : A ⟶ B} [Names L] [Names M] [Names N]

instance nameMapId : NameMap (𝟙 M) := ⟨id, fun _ => rfl⟩

instance nameMapComp (f : L ⟶ M) (g : M ⟶ N) [NameMap f] [NameMap g] : NameMap (f ≫ g) where
  map i := NameMap.map g (NameMap.map f i)
  map_gen i := by rw [comp₂_apply, NameMap.map_gen, NameMap.map_gen]

instance nameMapHom (e : M ≅ N) [NameIso e] : NameMap e.hom :=
  ⟨NameIso.map e, NameIso.map_gen⟩

instance nameMapInv (e : M ≅ N) [NameIso e] : NameMap e.inv where
  map := (NameIso.map e).symm
  map_gen j := by
    conv_lhs => rw [← (NameIso.map e).apply_symm_apply j, ← NameIso.map_gen]
    exact hom_inv_apply e _

instance nameIsoRefl : NameIso (Iso.refl M) := ⟨.refl _, fun _ => rfl⟩

instance nameIsoTrans (e : L ≅ M) (e' : M ≅ N) [NameIso e] [NameIso e'] : NameIso (e ≪≫ e') where
  map := (NameIso.map e).trans (NameIso.map e')
  map_gen i := by rw [Iso.trans_hom, comp₂_apply, NameIso.map_gen, NameIso.map_gen]; rfl

instance nameIsoSymm (e : M ≅ N) [NameIso e] : NameIso e.symm where
  map := (NameIso.map e).symm
  map_gen := NameMap.map_gen (f := e.inv)

end Category

section Whisker

variable {M M' : A ⟶ B} {N N' : B ⟶ C} [Names M] [Names M'] [Names N] [Names N']

instance nameMapWhiskerLeft (f : N ⟶ N') [NameMap f] : NameMap (M ◁ f) where
  map p := (p.1, NameMap.map f p.2)
  map_gen p := (whiskerLeft_tmul M f _ _).trans
    (congrArg (tmul M.str N'.str (Names.gen p.1)) (NameMap.map_gen p.2))

instance nameMapWhiskerRight (f : M ⟶ M') [NameMap f] : NameMap (f ▷ N) where
  map p := (NameMap.map f p.1, p.2)
  map_gen p := (whiskerRight_tmul f N _ _).trans
    (congrArg (fun x => tmul M'.str N.str x (Names.gen p.2)) (NameMap.map_gen p.1))

instance nameIsoWhiskerLeft (e : N ≅ N') [NameIso e] : NameIso (whiskerLeftIso M e) where
  map := Equiv.prodCongr (.refl _) (NameIso.map e)
  map_gen p := NameMap.map_gen (f := M ◁ e.hom) p

instance nameIsoWhiskerRight (e : M ≅ M') [NameIso e] : NameIso (whiskerRightIso e N) where
  map := Equiv.prodCongr (NameIso.map e) (.refl _)
  map_gen p := NameMap.map_gen (f := e.hom ▷ N) p

instance nameIsoAssociator (P : C ⟶ D) [Names P] : NameIso (α_ M N P) where
  map := Equiv.prodAssoc _ _ _
  map_gen _ := associator_hom_tmul M N P _ _ _

instance nameIsoLeftUnitor : NameIso (λ_ M) where
  map := Equiv.punitProd _
  map_gen p := (leftUnitor_hom_tmul M (1 : A.carrier) _).trans (by rw [map_one]; rfl)

instance nameIsoRightUnitor : NameIso (ρ_ M) where
  map := Equiv.prodPUnit _
  map_gen p := (rightUnitor_hom_tmul M _ (1 : B.carrier)).trans
    (show M.str.rsmul (1 : B.carrierᵐᵒᵖ) _ = _ by rw [map_one]; rfl)

end Whisker

section Tensor

instance nameMapTensorHom₂ {M N : A ⟶ B} {M' N' : A' ⟶ B'} [Names M] [Names N] [Names M']
    [Names N'] (f : M ⟶ N) (f' : M' ⟶ N') [NameMap f] [NameMap f'] :
    NameMap (tensorHom₂ f f') where
  map p := (NameMap.map f p.1, NameMap.map f' p.2)
  map_gen p := (tensorHom₂_tmul f f' _ _).trans
    (congrArg₂ (fun x y => x ⊗ₜ[k] y) (NameMap.map_gen p.1) (NameMap.map_gen p.2))

instance nameMapTensorMap₂ {M N : A ⟶ B} {M' N' : A' ⟶ B'} [Names M] [Names N] [Names M']
    [Names N'] (f : M ⟶ N) (f' : M' ⟶ N') [NameMap f] [NameMap f'] :
    NameMap ((tensor k).map₂ (f ×ₘ f' : (M ×ₘ M') ⟶ (N ×ₘ N'))) :=
  nameMapTensorHom₂ f f'

variable {E : Bicategory.Equivalence (tensorLeftAssoc (tensor k)) (tensorRightAssoc (tensor k))}

instance nameIsoTensorHomIso {M N : A ⟶ B} {M' N' : A' ⟶ B'} [Names M] [Names N] [Names M']
    [Names N'] (e : M ≅ N) (e' : M' ≅ N') [NameIso e] [NameIso e'] :
    NameIso ((TensorAssociator.mk (tensor k) E).tensorHomIso e e') where
  map := Equiv.prodCongr (NameIso.map e) (NameIso.map e')
  map_gen p := NameMap.map_gen (f := tensorHom₂ e.hom e'.hom) p

instance nameIsoTensorIdIso (A A' : Alg2.{u} k) :
    NameIso ((TensorAssociator.mk (tensor k) E).tensorIdIso A A') where
  map := Equiv.punitProd _
  map_gen _ := rfl

instance nameIsoTensorator (M : A ⟶ B) (N : B ⟶ C) (M' : A' ⟶ B') (N' : B' ⟶ C') [Names M]
    [Names N] [Names M'] [Names N'] : NameIso (tensorator (tensor k) M N M' N') where
  map := Equiv.prodProdProdComm _ _ _ _
  map_gen _ := tensorComp_inv_tmul M N M' N' _ _ _ _

instance nameIsoTensorMap₂Iso {M N : A ⟶ B} {M' N' : A' ⟶ B'} [Names M] [Names N] [Names M']
    [Names N'] (e : M ≅ N) (e' : M' ≅ N') [NameIso e] [NameIso e'] :
    NameIso ((tensor k).map₂Iso (CategoryTheory.Iso.prod e e' : (M ×ₘ M') ≅ (N ×ₘ N'))) where
  map := Equiv.prodCongr (NameIso.map e) (NameIso.map e')
  map_gen p := NameMap.map_gen (f := tensorHom₂ e.hom e'.hom) p

instance nameMapTensorMap₂Prod {M N : A ⟶ B} {M' N' : A' ⟶ B'} [Names M] [Names N] [Names M']
    [Names N'] (e : M ≅ N) (e' : M' ≅ N') [NameIso e] [NameIso e'] :
    NameMap ((tensor k).map₂ (CategoryTheory.Iso.prod e e' : (M ×ₘ M') ≅ (N ×ₘ N')).hom) :=
  nameMapTensorHom₂ e.hom e'.hom

@[reducible]
instance namesTensorMapId (A A' : Alg2.{u} k) : Names ((tensor k).map (𝟙 (A, A'))) :=
  namesTensorHom (𝟙 A) (𝟙 A')

@[reducible]
instance namesTensorMapComp (M : A ⟶ B) (N : B ⟶ C) (M' : A' ⟶ B') (N' : B' ⟶ C') [Names M]
    [Names N] [Names M'] [Names N'] : Names ((tensor k).map ((M ×ₘ M') ≫ (N ×ₘ N'))) :=
  namesTensorHom (M ≫ N) (M' ≫ N')

instance nameIsoTensorMapId (A A' : Alg2.{u} k) : NameIso ((tensor k).mapId (A, A')) where
  map := Equiv.punitProd _
  map_gen _ := rfl

instance nameIsoTensorMapComp (M : A ⟶ B) (N : B ⟶ C) (M' : A' ⟶ B') (N' : B' ⟶ C') [Names M]
    [Names N] [Names M'] [Names N'] : NameIso ((tensor k).mapComp (M ×ₘ M') (N ×ₘ N')) where
  map := Equiv.prodProdProdComm _ _ _ _
  map_gen _ := tensorComp_hom_tmul M N M' N' _ _ _ _

end Tensor

section Coherence

variable {L L' M N : A ⟶ B} [Names L] [Names L'] [Names M] [Names N]

instance nameMapBicategoricalComp [BicategoricalCoherence L' M]
    [NameIso (BicategoricalCoherence.iso (f := L') (g := M))] (f : L ⟶ L') (g : M ⟶ N)
    [NameMap f] [NameMap g] : NameMap (f ⊗≫ g) :=
  nameMapComp f (BicategoricalCoherence.iso.hom ≫ g)

instance nameIsoCoherenceRefl : NameIso (BicategoricalCoherence.refl M).iso := nameIsoRefl

variable [BicategoricalCoherence M N] [NameIso (BicategoricalCoherence.iso (f := M) (g := N))]

instance nameIsoCoherenceWhiskerLeft (P : C ⟶ A) [Names P] :
    NameIso (BicategoricalCoherence.whiskerLeft P M N).iso :=
  nameIsoWhiskerLeft _

instance nameIsoCoherenceWhiskerRight (P : B ⟶ C) [Names P] :
    NameIso (BicategoricalCoherence.whiskerRight M N P).iso :=
  nameIsoWhiskerRight _

instance nameIsoCoherenceLeft : NameIso (BicategoricalCoherence.left M N).iso :=
  nameIsoTrans _ _

instance nameIsoCoherenceLeft' : NameIso (BicategoricalCoherence.left' M N).iso :=
  nameIsoTrans _ _

instance nameIsoCoherenceRight : NameIso (BicategoricalCoherence.right M N).iso :=
  nameIsoTrans _ _

instance nameIsoCoherenceRight' : NameIso (BicategoricalCoherence.right' M N).iso :=
  nameIsoTrans _ _

end Coherence

section Coherence

variable (M : A ⟶ B) [Names M]

variable (N : B ⟶ C) (P : C ⟶ D) (Q : A ⟶ D) [Names N] [Names P] [Names Q]

instance nameIsoCoherenceAssoc [BicategoricalCoherence (M ≫ N ≫ P) Q]
    [NameIso (BicategoricalCoherence.iso (f := M ≫ N ≫ P) (g := Q))] :
    NameIso (BicategoricalCoherence.assoc M N P Q).iso :=
  nameIsoTrans _ _

instance nameIsoCoherenceAssoc' [BicategoricalCoherence Q (M ≫ N ≫ P)]
    [NameIso (BicategoricalCoherence.iso (f := Q) (g := M ≫ N ≫ P))] :
    NameIso (BicategoricalCoherence.assoc' M N P Q).iso :=
  nameIsoTrans _ _

end Coherence

end Alg2

end Morita
