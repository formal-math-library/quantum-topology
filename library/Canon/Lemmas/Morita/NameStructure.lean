/-
The structure cells of a tensor product on the Morita bicategory, described on names.
-/
import Canon.Lemmas.Morita.Names
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Structure cells that only regroup names

For an associator, unitors, a braiding and their coherence cells on the Morita bicategory with
the tensor product `⊗[k]`, the classes of this file record that each component carries one marked
generator and that the cells regroup names or send marked elements to marked elements.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Morita

namespace Alg2

open Bimodule

set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 2000000

variable {k : Type u} [CommRing k] {A B C D A' B' C' D' : Alg2.{u} k}

/-- The tensor product over `k` with an associator. -/
abbrev assocData (E : Bicategory.Equivalence (tensorLeftAssoc (tensor k))
    (tensorRightAssoc (tensor k))) : TensorAssociator (Alg2.{u} k) :=
  ⟨tensor k, E⟩

variable {E : Bicategory.Equivalence (tensorLeftAssoc (tensor k)) (tensorRightAssoc (tensor k))}

instance nameIsoTensorNat {a b a' b' c d c' d' : Alg2.{u} k} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    [Names u] [Names u'] [Names x] [Names x'] [Names v] [Names v'] [Names y] [Names y']
    (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') [NameIso σ] [NameIso τ] :
    NameIso ((assocData E).tensorNat σ τ) :=
  inferInstanceAs (NameIso (tensorator (tensor k) u x' v y' ≪≫ (assocData E).tensorHomIso σ τ ≪≫
    (tensorator (tensor k) x u' y v').symm))

/-! ### The associator -/

/-- An associator with marked generators, whose cells regroup names. -/
class AssocNames (E : Bicategory.Equivalence (tensorLeftAssoc (tensor k))
    (tensorRightAssoc (tensor k))) where
  /-- The marked element of a component. -/
  base (A B C : Alg2.{u} k) : ((assocData E).assocApp A B C).carrier
  /-- The marked element of a component of the inverse. -/
  invBase (A B C : Alg2.{u} k) : ((assocData E).assocInvApp A B C).carrier
  generates (A B C : Alg2.{u} k) : ∀ x, ∃ a, ((assocData E).assocApp A B C).str.lsmul a
    (base A B C) = x
  invGenerates (A B C : Alg2.{u} k) : ∀ x, ∃ a, ((assocData E).assocInvApp A B C).str.lsmul a
    (invBase A B C) = x
  nat_apply {A A' B B' C C' : Alg2.{u} k} (M : A ⟶ A') (N : B ⟶ B') (P : C ⟶ C') (m : M.carrier)
    (n : N.carrier) (p : P.carrier) :
    ((assocData E).assocNat M N P).hom
        (tmul (tensorHom (tensorHom M N) P).str ((assocData E).assocApp A' B' C').str
          ((m ⊗ₜ[k] n) ⊗ₜ[k] p) (base A' B' C')) =
      tmul ((assocData E).assocApp A B C).str (tensorHom M (tensorHom N P)).str (base A B C)
        (m ⊗ₜ[k] (n ⊗ₜ[k] p))
  counit_apply (A B C : Alg2.{u} k) :
    ((assocData E).assocCounitIso A B C).hom
        (tmul ((assocData E).assocInvApp A B C).str ((assocData E).assocApp A B C).str
          (invBase A B C) (base A B C)) =
      (1 : A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier))

section Associator

variable [AssocNames E]

@[reducible]
instance namesAssocApp (A B C : Alg2.{u} k) : Names ((assocData E).assocApp A B C) :=
  Names.marked (AssocNames.base A B C) (AssocNames.generates A B C)

@[reducible]
instance namesAssocInvApp (A B C : Alg2.{u} k) : Names ((assocData E).assocInvApp A B C) :=
  Names.marked (AssocNames.invBase A B C) (AssocNames.invGenerates A B C)

instance unique_nameAssocApp (A B C : Alg2.{u} k) :
    Unique (Names.Name ((assocData E).assocApp A B C)) :=
  inferInstanceAs (Unique PUnit)

instance unique_nameAssocInvApp (A B C : Alg2.{u} k) :
    Unique (Names.Name ((assocData E).assocInvApp A B C)) :=
  inferInstanceAs (Unique PUnit)

instance nameIsoAssocNat (M : A ⟶ A') (N : B ⟶ B') (P : C ⟶ C') [Names M] [Names N] [Names P] :
    NameIso ((assocData E).assocNat M N P) where
  map :=
    { toFun := fun x => (PUnit.unit, x.1.1.1, x.1.1.2, x.1.2)
      invFun := fun y => (((y.2.1, y.2.2.1), y.2.2.2), PUnit.unit) }
  map_gen _ := AssocNames.nat_apply M N P _ _ _

instance nameIsoAssocCounit (A B C : Alg2.{u} k) : NameIso ((assocData E).assocCounitIso A B C) :=
  NameIso.ofMarked _ (AssocNames.counit_apply A B C)

end Associator

/-- A pentagonator that sends marked elements to marked elements. -/
class PentagonNames [AssocNames E] (π : Pentagonator (assocData E)) where
  app_apply (A B C D : Alg2.{u} k) :
    (π.app A B C D).hom (Names.gen default) = Names.gen default

section Pentagonator

variable [AssocNames E] {π : Pentagonator (assocData E)} [PentagonNames π]

instance nameIsoPentagonator (A B C D : Alg2.{u} k) : NameIso (π.app A B C D) :=
  NameIso.ofMarked _ (PentagonNames.app_apply A B C D)

end Pentagonator

/-! ### The unitors -/

section Unitors

variable {l : Bicategory.Equivalence
    ((Bicategory.Prod.sectR (of k k) (Alg2.{u} k)).toPseudofunctor.comp (tensor k))
    (Pseudofunctor.id (Alg2.{u} k))}
  {r : Bicategory.Equivalence
    ((Bicategory.Prod.sectL (Alg2.{u} k) (of k k)).toPseudofunctor.comp (tensor k))
    (Pseudofunctor.id (Alg2.{u} k))}

/-- The unit `k` with two unitors. -/
abbrev unitData (E : Bicategory.Equivalence (tensorLeftAssoc (tensor k))
    (tensorRightAssoc (tensor k))) (l : Bicategory.Equivalence
      ((Bicategory.Prod.sectR (of k k) (Alg2.{u} k)).toPseudofunctor.comp (tensor k))
      (Pseudofunctor.id (Alg2.{u} k)))
    (r : Bicategory.Equivalence
      ((Bicategory.Prod.sectL (Alg2.{u} k) (of k k)).toPseudofunctor.comp (tensor k))
      (Pseudofunctor.id (Alg2.{u} k))) : TensorUnit (assocData E) :=
  ⟨of k k, l, r⟩

/-- Unitors with marked generators, whose cells regroup names. -/
class UnitNames (E : Bicategory.Equivalence (tensorLeftAssoc (tensor k))
    (tensorRightAssoc (tensor k))) (l : Bicategory.Equivalence
      ((Bicategory.Prod.sectR (of k k) (Alg2.{u} k)).toPseudofunctor.comp (tensor k))
      (Pseudofunctor.id (Alg2.{u} k)))
    (r : Bicategory.Equivalence
      ((Bicategory.Prod.sectL (Alg2.{u} k) (of k k)).toPseudofunctor.comp (tensor k))
      (Pseudofunctor.id (Alg2.{u} k))) where
  /-- The marked element of a component of the left unitor. -/
  leftBase (A : Alg2.{u} k) : ((unitData E l r).lApp A).carrier
  /-- The marked element of a component of the right unitor. -/
  rightBase (A : Alg2.{u} k) : ((unitData E l r).rApp A).carrier
  leftGenerates (A : Alg2.{u} k) :
    ∀ x, ∃ a, ((unitData E l r).lApp A).str.lsmul a (leftBase A) = x
  rightGenerates (A : Alg2.{u} k) :
    ∀ x, ∃ a, ((unitData E l r).rApp A).str.lsmul a (rightBase A) = x
  leftNat_apply {A A' : Alg2.{u} k} (M : A ⟶ A') (m : M.carrier) :
    ((unitData E l r).lNat M).hom
        (tmul (tensorHom (𝟙 (of k k)) M).str ((unitData E l r).lApp A').str
          ((1 : k) ⊗ₜ[k] m) (leftBase A')) =
      tmul ((unitData E l r).lApp A).str M.str (leftBase A) m

variable [UnitNames E l r]

@[reducible]
instance namesLeftUnitor (A : Alg2.{u} k) : Names ((unitData E l r).lApp A) :=
  Names.marked (UnitNames.leftBase A) (UnitNames.leftGenerates A)

@[reducible]
instance namesRightUnitor (A : Alg2.{u} k) : Names ((unitData E l r).rApp A) :=
  Names.marked (UnitNames.rightBase A) (UnitNames.rightGenerates A)

instance unique_nameLeftUnitor (A : Alg2.{u} k) :
    Unique (Names.Name ((unitData E l r).lApp A)) :=
  inferInstanceAs (Unique PUnit)

instance unique_nameRightUnitor (A : Alg2.{u} k) :
    Unique (Names.Name ((unitData E l r).rApp A)) :=
  inferInstanceAs (Unique PUnit)

instance nameIsoLeftNat (M : A ⟶ A') [Names M] : NameIso ((unitData E l r).lNat M) where
  map :=
    { toFun := fun x => (PUnit.unit, x.1.2)
      invFun := fun y => ((PUnit.unit, y.2), PUnit.unit) }
  map_gen _ := UnitNames.leftNat_apply M _

/-- 2-unitors whose middle cells send marked elements to marked elements. -/
class TwoUnitorNames [AssocNames E] (ν : TwoUnitors (unitData E l r)) where
  middle_apply (A B : Alg2.{u} k) : (ν.middleApp A B).hom (Names.gen default) = Names.gen default

variable [AssocNames E] {ν : TwoUnitors (unitData E l r)} [TwoUnitorNames ν]

instance nameIsoTwoUnitorMiddle (A B : Alg2.{u} k) : NameIso (ν.middleApp A B) :=
  NameIso.ofMarked _ (TwoUnitorNames.middle_apply A B)

end Unitors

/-! ### The braiding -/

section Braiding

/-- A braiding with marked generators, whose cells exchange names. -/
class BraidNames (β : Braiding (assocData E)) where
  /-- The marked element of a component. -/
  base (A B : Alg2.{u} k) : (β.bApp A B).carrier
  /-- The marked element of a component of the inverse. -/
  invBase (A B : Alg2.{u} k) : (β.bInvApp A B).carrier
  generates (A B : Alg2.{u} k) : ∀ x, ∃ a, (β.bApp A B).str.lsmul a (base A B) = x
  invGenerates (A B : Alg2.{u} k) : ∀ x, ∃ a, (β.bInvApp A B).str.lsmul a (invBase A B) = x
  nat_apply {A A' B B' : Alg2.{u} k} (M : A ⟶ A') (N : B ⟶ B') (m : M.carrier) (n : N.carrier) :
    (β.bNat M N).hom (tmul (tensorHom M N).str (β.bApp A' B').str (m ⊗ₜ[k] n) (base A' B')) =
      tmul (β.bApp A B).str (tensorHom N M).str (base A B) (n ⊗ₜ[k] m)
  counit_apply (A B : Alg2.{u} k) :
    (β.bCounitIso A B).hom
        (tmul (β.bInvApp A B).str (β.bApp A B).str (invBase A B) (base A B)) =
      (1 : B.carrier ⊗[k] A.carrier)

variable {β : Braiding (assocData E)} [BraidNames β]

@[reducible]
instance namesBraiding (A B : Alg2.{u} k) : Names (β.bApp A B) :=
  Names.marked (BraidNames.base A B) (BraidNames.generates A B)

@[reducible]
instance namesBraidingInv (A B : Alg2.{u} k) : Names (β.bInvApp A B) :=
  Names.marked (BraidNames.invBase A B) (BraidNames.invGenerates A B)

instance unique_nameBraiding (A B : Alg2.{u} k) : Unique (Names.Name (β.bApp A B)) :=
  inferInstanceAs (Unique PUnit)

instance unique_nameBraidingInv (A B : Alg2.{u} k) : Unique (Names.Name (β.bInvApp A B)) :=
  inferInstanceAs (Unique PUnit)

instance nameIsoBraidNat (M : A ⟶ A') (N : B ⟶ B') [Names M] [Names N] :
    NameIso (β.bNat M N) where
  map :=
    { toFun := fun x => (PUnit.unit, x.1.2, x.1.1)
      invFun := fun y => ((y.2.2, y.2.1), PUnit.unit) }
  map_gen _ := BraidNames.nat_apply M N _ _

instance nameIsoBraidCounit (A B : Alg2.{u} k) : NameIso (β.bCounitIso A B) :=
  NameIso.ofMarked _ (BraidNames.counit_apply A B)

/-- Hexagonators that send marked elements to marked elements. -/
class HexagonNames [AssocNames E] (H : Hexagonators β) where
  hexR_apply (A B C : Alg2.{u} k) : (H.hexR A B C).hom (Names.gen default) = Names.gen default
  hexS_apply (A B C : Alg2.{u} k) : (H.hexS A B C).hom (Names.gen default) = Names.gen default

variable [AssocNames E] {H : Hexagonators β} [HexagonNames H]

instance nameIsoHexR (A B C : Alg2.{u} k) : NameIso (H.hexR A B C) :=
  NameIso.ofMarked _ (HexagonNames.hexR_apply A B C)

instance nameIsoHexS (A B C : Alg2.{u} k) : NameIso (H.hexS A B C) :=
  NameIso.ofMarked _ (HexagonNames.hexS_apply A B C)

/-- A syllepsis that sends marked elements to marked elements. -/
class SyllepsisNames (σ : Syllepsis β) where
  app_apply (A B : Alg2.{u} k) :
    (σ.app A B).hom (BraidNames.base A B) = BraidNames.invBase B A

variable {σ : Syllepsis β} [SyllepsisNames σ]

instance nameIsoSyllepsis (A B : Alg2.{u} k) : NameIso (σ.app A B) :=
  NameIso.ofMarked _ (SyllepsisNames.app_apply A B)

instance nameIsoFullTwist (A B : Alg2.{u} k) : NameIso (σ.fullTwistIso A B) := by
  delta Syllepsis.fullTwistIso; infer_instance

end Braiding

end Alg2

end Morita
