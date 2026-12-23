import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.Links3.Proofs.QuantumGroup.TiltingFour
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Lemmas.Tilting.AdditiveSpherical
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.FPDim
import Canon.Tilting.Semisimplification

/-!
# The abelian quotient of the tilting modules of quantum `sl₂`

A proof divides the tilting modules of quantum `sl₂` by their negligible morphisms and gives the
quotient the structure of an abelian category.  The quotient is equivalent, as a linear category, to
the official semisimplified category of tilting modules, which is therefore abelian.

## Main definitions

* `Published3.Links.RankOneQuotient.toRankOneTilting`: the official tilting modules as those of the
  proof.

## Main results

* `Published3.Links.RankOneQuotient.exists_semisimplification_equivalence`
* `Published3.Links.RankOneQuotient.exists_abelian_semisimplification`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.CartanDatum
open Canon.LusztigSpecialisation

namespace Published3.Links.RankOneQuotient

attribute [local instance] rankOneRightRigid rankOnePivotal

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

/-- Reading the official tilting modules as those of the proof, on the same spaces. -/
abbrev toRankOneTilting : (Tilting.isTilting (typeA 1) ζ).FullSubcategory ⥤ RankOneTilting ζ :=
  TensorCat.restrictSubcategory (RestrictedUq.otherFunctor (typeA 1) ζ)
    (Tilting.isTilting_iff_otherFunctor (typeA 1) ζ)

/-- The sum of the positive roots is the simple root. -/
private theorem twoRho_eq : (typeA 1).twoRho = Finsupp.single 0 1 := by
  rw [← twoRho_toOther _ Fact.out]
  change (Canon.CartanDatum.typeA 1).twoRho = _
  rw [Canon.CartanDatum.twoRho, Canon.CartanDatum.positiveRoots_A1, finsum_mem_singleton]

/-- The left trace of the proof is the official right trace. -/
private theorem catTrace_toRankOneTilting {X : (Tilting.isTilting (typeA 1) ζ).FullSubcategory}
    (f : X ⟶ X) :
    ((Canon.catTrace (toRankOneTilting.map f)).hom.hom.hom.hom (1 : k) : k) =
      Hopf.quantumTraceB X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice (typeA 1)) k ζ
        (typeA 1).twoRho) f.hom.1 := by
  refine (FourthRoot.catTrace_apply (toRankOneTilting.map f).hom).trans ?_
  rw [Hopf.quantumTraceB, ← RestrictedUq.otherFunctor_obj_action (typeA 1) ζ X.obj,
    RestrictedUq.otherEquiv_K, twoRho_eq]
  rfl

/-- The right trace of the proof is the official left trace. -/
private theorem rightCatTrace_toRankOneTilting {X : (Tilting.isTilting (typeA 1) ζ).FullSubcategory}
    (f : X ⟶ X) :
    ((Canon.rightCatTrace (toRankOneTilting.map f)).hom.hom.hom.hom (1 : k) : k) =
      Hopf.quantumTraceB X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice (typeA 1)) k ζ
        (-(typeA 1).twoRho)) f.hom.1 := by
  refine (FourthRoot.rightCatTrace_apply (toRankOneTilting.map f).hom).trans ?_
  rw [Hopf.quantumTraceB, ← RestrictedUq.otherFunctor_obj_action (typeA 1) ζ X.obj,
    RestrictedUq.otherEquiv_K, twoRho_eq]
  rfl

variable (ζ) in
/-- If the category of tilting modules of the proof is spherical, then so is the official one. -/
theorem isSpherical_isTilting [Canon.IsSpherical (RankOneTilting ζ)] :
    CategoryTheory.IsSpherical (Tilting.isTilting (typeA 1) ζ).FullSubcategory where
  leftTrace_eq_rightTrace f := by
    rw [RestrictedUq.leftTrace_eq_smul, RestrictedUq.rightTrace_eq_smul,
      ← catTrace_toRankOneTilting, ← rightCatTrace_toRankOneTilting, Canon.IsSpherical.trace_eq]

/-- A morphism is negligible officially exactly if its class vanishes in the quotient of the
proof. -/
private theorem mem_negligible_iff [Canon.IsSpherical (RankOneTilting ζ)]
    {X Y : (Tilting.isTilting (typeA 1) ζ).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (TensorIdeal.negligible k (Tilting.isTilting (typeA 1) ζ).FullSubcategory).hom X Y ↔
      (Canon.NegligibleQuotient.functor (RankOneTilting ζ)).map (toRankOneTilting.map f) = 0 := by
  have := isSpherical_isTilting ζ
  have : (toRankOneTilting (ζ := ζ)).IsEquivalence := TiltingFour.tilting_equivalence ζ
  have key (g : Y ⟶ X) : PivotalCategoryB.leftTrace (f ≫ g) = 0 ↔
      Canon.catTrace (toRankOneTilting.map g ≫ toRankOneTilting.map f) = 0 := by
    rw [PivotalCategoryB.leftTrace_comp_comm, IsSpherical.leftTrace_eq_rightTrace,
      RestrictedUq.rightTrace_eq_smul, ← catTrace_toRankOneTilting, ← toRankOneTilting.map_comp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext
        (LinearMap.ext_ring ?_)))
      have := congrArg (fun φ => (φ.hom.1 (1 : k) : k)) h
      exact (mul_one _).symm.trans this
    · rw [h]
      exact zero_smul k _
  rw [← (Canon.NegligibleQuotient.functor _).map_zero, Canon.NegligibleQuotient.map_eq_map_iff,
    sub_zero, TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  refine ⟨fun h g => ?_, fun h g => (key g).2 (h _)⟩
  obtain ⟨g, rfl⟩ := toRankOneTilting.map_surjective g
  exact (key g).1 (h g)

variable (ζ) in
/-- The tilting modules in characteristic zero are those of which the semisimplified category is
the quotient. -/
theorem isTilting_eq_tiltingModules :
    Tilting.isTilting (typeA 1) ζ = Tilting.IsRibbonStructure.tiltingModules (typeA 1) ζ := by
  first
  | exact Fact.out
  | exact Eq.symm Fact.out
  | exact?
  | (ext M; exact?)

/-- Equal classes of representations have the same negligible morphisms. -/
private theorem mem_negligible_iff_of_eq {I R : Type*} [Fintype I]
    {C : QuantumGroup.CartanDatum I} [Field R] [Algebra ℚ R] {z : Rˣ}
    {P Q : ObjectProperty (Hopf.FDRep R (RestrictedUq (RootDatum.rootLattice C) R z))}
    [hm : P.IsMonoidal] [Fact C.IsFiniteType] [hd : Fact (∀ M, P M → P Mᘁ)] (h : P = Q)
    {X Y : Q.FullSubcategory} (f : X ⟶ Y) :
    haveI : Q.IsMonoidal := h ▸ hm
    haveI : Fact (∀ M, Q M → Q Mᘁ) := h ▸ hd
    f ∈ (TensorIdeal.negligible R Q.FullSubcategory).hom X Y ↔
      (ObjectProperty.ιOfLE h.ge).map f ∈ (TensorIdeal.negligible R P.FullSubcategory).hom
        ((ObjectProperty.ιOfLE h.ge).obj X) ((ObjectProperty.ιOfLE h.ge).obj Y) := by
  subst h
  exact Iff.rfl

/-- A morphism lies in the ideal of the semisimplified category exactly if its class vanishes in the
quotient of the proof. -/
private theorem mem_semisimplification_negligible_iff [Canon.IsSpherical (RankOneTilting ζ)]
    {X Y : (Tilting.IsRibbonStructure.tiltingModules (typeA 1) ζ).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (Tilting.semisimplification.negligible (typeA 1) ζ).hom X Y ↔
      (Canon.NegligibleQuotient.functor (RankOneTilting ζ)).map (toRankOneTilting.map
        ((ObjectProperty.ιOfLE (isTilting_eq_tiltingModules ζ).ge).map f)) = 0 :=
  (mem_negligible_iff_of_eq (C := typeA 1) (z := ζ) (isTilting_eq_tiltingModules ζ) f).trans
    (mem_negligible_iff _)

variable (ζ) in
/-- **The quotients by negligible morphisms.**  If the category of tilting modules of the proof is
spherical, its quotient is equivalent to the official semisimplified category, as a linear category
and compatibly with the projections from the tilting modules. -/
theorem exists_semisimplification_equivalence [Canon.IsSpherical (RankOneTilting ζ)] :
    ∃ F : Tilting.semisimplification (typeA 1) ζ ⥤ Canon.NegligibleQuotient (RankOneTilting ζ),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
      Tilting.semisimplification.functor (typeA 1) ζ ⋙ F =
        ObjectProperty.ιOfLE (isTilting_eq_tiltingModules ζ).ge ⋙
          toRankOneTilting ⋙ Canon.NegligibleQuotient.functor (RankOneTilting ζ) := by
  have h : (toRankOneTilting (ζ := ζ)).IsEquivalence := TiltingFour.tilting_equivalence ζ
  have : (toRankOneTilting (ζ := ζ)).Additive := ⟨rfl⟩
  have : (toRankOneTilting (ζ := ζ)).Linear k := ⟨fun _ _ => rfl⟩
  have : (Canon.NegligibleQuotient.functor (RankOneTilting ζ)).Linear k := ⟨fun _ _ => rfl⟩
  let P := Canon.NegligibleQuotient.functor (RankOneTilting ζ)
  let I := Tilting.semisimplification.negligible (typeA 1) ζ
  let E : (Tilting.IsRibbonStructure.tiltingModules (typeA 1) ζ).FullSubcategory ⥤
      (Tilting.isTilting (typeA 1) ζ).FullSubcategory :=
    ObjectProperty.ιOfLE (isTilting_eq_tiltingModules ζ).ge
  have : E.Additive := ⟨rfl⟩
  have : E.Linear k := ⟨fun _ _ => rfl⟩
  refine ⟨I.lift (E ⋙ toRankOneTilting ⋙ P)
      fun f => (mem_semisimplification_negligible_iff f).1,
    I.lift_isEquivalence _ _ (fun f => (mem_semisimplification_negligible_iff f).2) (fun g => ?_)
      fun Y => ⟨⟨(toRankOneTilting.objPreimage Y.as).obj,
        (isTilting_eq_tiltingModules ζ).le _ (toRankOneTilting.objPreimage Y.as).property⟩,
        ⟨P.mapIso (toRankOneTilting.objObjPreimageIso Y.as)⟩⟩,
    I.lift_additive _ _, I.lift_linear _ _, I.quotientFunctor_comp_lift _ _⟩
  obtain ⟨g, rfl⟩ := P.map_surjective g
  obtain ⟨f, rfl⟩ := toRankOneTilting.map_surjective g
  exact ⟨ObjectProperty.homMk f.hom, rfl⟩

section Abelian

variable [Canon.IsAdditiveSpherical k (RankOneTilting ζ)]
  [IsNormalMonoCategory (Canon.NegligibleQuotient (RankOneTilting ζ))]
  [IsNormalEpiCategory (Canon.NegligibleQuotient (RankOneTilting ζ))]
  [HasFiniteProducts (Canon.NegligibleQuotient (RankOneTilting ζ))]
  [HasKernels (Canon.NegligibleQuotient (RankOneTilting ζ))]
  [HasCokernels (Canon.NegligibleQuotient (RankOneTilting ζ))]

variable (ζ) in
/-- **The abelian structures.**  The official semisimplified category of tilting modules is an
abelian category, and it is equivalent to the abelian category of the proof by an additive
functor. -/
theorem exists_abelian_semisimplification :
    ∃ (A : Abelian (Tilting.semisimplification (typeA 1) ζ))
      (F : Tilting.semisimplification (typeA 1) ζ ⥤ Canon.NegligibleQuotient (RankOneTilting ζ)),
      A.toPreadditive = (Tilting.semisimplification (typeA 1) ζ).preadditive ∧ F.IsEquivalence ∧
        @Functor.Additive _ _ _ _ A.toPreadditive (rankOneQuotientAbelian (ζ := ζ)).toPreadditive
          F := by
  obtain ⟨F, hF, hA, -⟩ := exists_semisimplification_equivalence ζ
  have : HasFiniteProducts (Tilting.semisimplification (typeA 1) ζ) :=
    ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence F⟩
  let := rankOneQuotientAbelian (ζ := ζ)
  exact ⟨abelianOfEquivalence F, F, rfl, hF, hA⟩

end Abelian

end Published3.Links.RankOneQuotient
