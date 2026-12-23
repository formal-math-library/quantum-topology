/-
From cone functors on complexes to the twists on the bounded derived category.
-/
import Canon.Lemmas.Homology.ConeTwist
import Canon.Zigzag.TwistFunctor

/-!
# Descent of the relations of the twists

The twist at `i` is induced by the cone functor of the multiplication, so the relations between
cone functors that hold after passing to the derived category give the relations of the twists on
the bounded derived category, and a splitting for an exact functor `H` with a natural
transformation from the identity makes the twist an equivalence.

## Main results

* `ZigzagAlgebra.nonempty_twist_comm`, `ZigzagAlgebra.nonempty_twist_braid`: the relations.
* `ZigzagAlgebra.isEquivalence_twist`: the twist is an equivalence.
-/

universe u v w

open CategoryTheory Limits CochainComplex

noncomputable section

namespace ZigzagAlgebra

/-- An isomorphism of functors into a full subcategory from one of their composites with the
inclusion. -/
def isoOfIncl {C : Type v} [Category.{w} C] {P : ObjectProperty C}
    {F G : P.FullSubcategory ⥤ P.FullSubcategory} (e : F ⋙ P.ι ≅ G ⋙ P.ι) : F ≅ G :=
  NatIso.ofComponents (fun X => P.isoMk (e.app X)) fun f =>
    ObjectProperty.hom_ext _ (e.hom.naturality f)

variable {k : Type u} [Field k] {m : ℕ}

/-- The twists commute when both composites of their tensor functors vanish. -/
theorem nonempty_twist_comm (i j : Fin m)
    (h : ∀ M, IsZero ((projectiveTensor (k := k) j).obj ((projectiveTensor i).obj M)))
    (h' : ∀ M, IsZero ((projectiveTensor (k := k) i).obj ((projectiveTensor j).obj M))) :
    Nonempty (twist (k := k) i ⋙ twist j ≅ twist j ⋙ twist i) := by
  obtain ⟨α⟩ := nonempty_commIso (evaluation (k := k) i) (evaluation j) h h'
  let β : twistDerived (k := k) i ⋙ twistDerived j ≅ twistDerived j ⋙ twistDerived i :=
    DerivedCategory.liftIso
      (DerivedCategory.factorsComp (twistDerivedFactors i) (twistDerivedFactors j))
      (DerivedCategory.factorsComp (twistDerivedFactors j) (twistDerivedFactors i)) α
  exact ⟨isoOfIncl (Functor.isoWhiskerLeft DerivedCategory.Bounded.ι β :)⟩

/-- The twists satisfy the braid relation when their tensor functors split. -/
theorem nonempty_twist_braid (i j : Fin m)
    (s : BraidSplitting (evaluation (k := k) i) (evaluation j))
    (s' : BraidSplitting (evaluation (k := k) j) (evaluation i)) :
    Nonempty (twist (k := k) i ⋙ twist j ⋙ twist i ≅ twist j ⋙ twist i ⋙ twist j) := by
  obtain ⟨α⟩ := nonempty_braidIso s s'
  let β : twistDerived (k := k) i ⋙ twistDerived j ⋙ twistDerived i ≅
      twistDerived j ⋙ twistDerived i ⋙ twistDerived j :=
    DerivedCategory.liftIso
      (DerivedCategory.factorsComp (twistDerivedFactors i)
        (DerivedCategory.factorsComp (twistDerivedFactors j) (twistDerivedFactors i)))
      (DerivedCategory.factorsComp (twistDerivedFactors j)
        (DerivedCategory.factorsComp (twistDerivedFactors i) (twistDerivedFactors j))) α
  exact ⟨isoOfIncl (Functor.isoWhiskerLeft DerivedCategory.Bounded.ι β :)⟩

section Inverse

variable (H : ModuleCat k m ⥤ ModuleCat k m) [H.Additive] [H.PreservesHomology]
  (η : 𝟭 (ModuleCat k m) ⟶ H)

/-- The cone functor of `η` carries quasi-isomorphisms to isomorphisms of the derived category. -/
theorem isInvertedBy_coneFunctor_fromId :
    (HomologicalComplex.quasiIso (ModuleCat k m) (ComplexShape.up ℤ)).IsInvertedBy
      (coneFunctor (fromId H η) ⋙ DerivedCategory.Q) := fun K L f hf => by
  have hf' : QuasiIso f := hf
  have : QuasiIso ((𝟭 (CochainComplex (ModuleCat k m) ℤ)).map f) := hf'
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat k m) _).2
    (DerivedCategory.quasiIso_mappingCone_map _ _ _ _ ((fromId H η).naturality f).symm)

/-- The cone functor of `η` on the derived category. -/
def fromIdDerived : DerivedCategory (ModuleCat k m) ⥤ DerivedCategory (ModuleCat k m) :=
  Localization.lift (coneFunctor (fromId H η) ⋙ DerivedCategory.Q)
    (isInvertedBy_coneFunctor_fromId H η) (DerivedCategory.Q (C := ModuleCat k m))

/-- The cone functor of `η` on the derived category is given on complexes by the cone. -/
def fromIdDerivedFactors :
    DerivedCategory.Q ⋙ fromIdDerived H η ≅ coneFunctor (fromId H η) ⋙ DerivedCategory.Q :=
  Localization.fac _ _ _

/-- The cone functor of `η` preserves bounded objects. -/
theorem bounded_fromIdDerived (X : DerivedCategory (ModuleCat k m))
    (hX : DerivedCategory.TStructure.t.bounded X) :
    DerivedCategory.TStructure.t.bounded ((fromIdDerived H η).obj X) := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hX
  obtain ⟨K, _, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE X a b
  refine ObjectProperty.prop_of_iso _
    ((fromIdDerived H η).mapIso e ≪≫ (fromIdDerivedFactors H η).app K).symm ?_
  have hge : (mappingCone ((fromId H η).app K)).IsStrictlyGE (a - 1) := by
    rw [isStrictlyGE_iff]
    intro n hn
    rw [mappingCone.isZero_X_iff]
    exact ⟨K.isZero_of_isStrictlyGE a _ (by lia),
      H.map_isZero (K.isZero_of_isStrictlyGE a _ (by lia))⟩
  have hle : (mappingCone ((fromId H η).app K)).IsStrictlyLE b := by
    rw [isStrictlyLE_iff]
    intro n hn
    rw [mappingCone.isZero_X_iff]
    exact ⟨K.isZero_of_isStrictlyLE b _ (by lia),
      H.map_isZero (K.isZero_of_isStrictlyLE b _ (by lia))⟩
  exact ⟨⟨a - 1, ⟨⟨_, Iso.refl _, hge⟩⟩⟩, ⟨b, ⟨⟨_, Iso.refl _, hle⟩⟩⟩⟩

/-- The cone functor of `η` on the bounded derived category. -/
def fromIdTwist : BoundedDerived k m ⥤ BoundedDerived k m :=
  ObjectProperty.lift _ (DerivedCategory.Bounded.ι ⋙ fromIdDerived H η)
    fun X => bounded_fromIdDerived H η X.obj X.2

/-- A shift of a bounded object is bounded. -/
theorem bounded_shift (n : ℤ) (X : DerivedCategory (ModuleCat k m))
    (hX : DerivedCategory.TStructure.t.bounded X) :
    DerivedCategory.TStructure.t.bounded (X⟦n⟧) :=
  (ObjectProperty.IsStableUnderShift.isStableUnderShiftBy
    (P := (DerivedCategory.TStructure.t (C := ModuleCat k m)).bounded) n).le_shift X hX

/-- The shift on the bounded derived category, as a self-equivalence. -/
def boundedShift (n : ℤ) : BoundedDerived k m ≌ BoundedDerived k m :=
  CategoryTheory.Equivalence.mk
    (ObjectProperty.lift _ (DerivedCategory.Bounded.ι ⋙ shiftFunctor _ n)
      fun X => bounded_shift n X.obj X.2)
    (ObjectProperty.lift _ (DerivedCategory.Bounded.ι ⋙ shiftFunctor _ (-n))
      fun X => bounded_shift (-n) X.obj X.2)
    (isoOfIncl (Functor.isoWhiskerLeft DerivedCategory.Bounded.ι
      (shiftEquiv (DerivedCategory (ModuleCat k m)) n).unitIso :))
    (isoOfIncl (Functor.isoWhiskerLeft DerivedCategory.Bounded.ι
      (shiftEquiv (DerivedCategory (ModuleCat k m)) n).counitIso :))

/-- A splitting makes the twist an equivalence. -/
theorem isEquivalence_twist (i : Fin m) (s : InverseSplitting (evaluation (k := k) i) η) :
    (twist (k := k) i).IsEquivalence := by
  obtain ⟨α⟩ := nonempty_compInvIso s
  obtain ⟨β⟩ := nonempty_invCompIso s
  let c : DerivedCategory.Q ⋙ shiftFunctor (DerivedCategory (ModuleCat k m)) (1 : ℤ) ≅
      shiftFunctor (CochainComplex (ModuleCat k m) ℤ) (1 : ℤ) ⋙ DerivedCategory.Q :=
    (DerivedCategory.Q.commShiftIso (1 : ℤ)).symm
  let γ : twistDerived (k := k) i ⋙ fromIdDerived H η ≅ shiftFunctor _ (1 : ℤ) :=
    DerivedCategory.liftIso
      (DerivedCategory.factorsComp (twistDerivedFactors i) (fromIdDerivedFactors H η)) c α
  let δ : fromIdDerived H η ⋙ twistDerived (k := k) i ≅ shiftFunctor _ (1 : ℤ) :=
    DerivedCategory.liftIso
      (DerivedCategory.factorsComp (fromIdDerivedFactors H η) (twistDerivedFactors i)) c β
  let e := boundedShift (k := k) (m := m) 1
  let T := twist (k := k) i
  let G := fromIdTwist H η
  let γ' : T ⋙ G ≅ e.functor :=
    isoOfIncl (Functor.isoWhiskerLeft DerivedCategory.Bounded.ι γ :)
  let δ' : G ⋙ T ≅ e.functor :=
    isoOfIncl (Functor.isoWhiskerLeft DerivedCategory.Bounded.ι δ :)
  let left : T ⋙ (G ⋙ e.inverse) ≅ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ' _ ≪≫ e.unitIso.symm
  let right : (e.inverse ⋙ G) ⋙ T ≅ 𝟭 _ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ δ' ≪≫ e.counitIso
  let ε : G ⋙ e.inverse ≅ e.inverse ⋙ G :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight right.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ left ≪≫ Functor.rightUnitor _
  exact (CategoryTheory.Equivalence.mk T (G ⋙ e.inverse) left.symm
    (Functor.isoWhiskerRight ε _ ≪≫ right)).isEquivalence_functor

end Inverse

end ZigzagAlgebra
