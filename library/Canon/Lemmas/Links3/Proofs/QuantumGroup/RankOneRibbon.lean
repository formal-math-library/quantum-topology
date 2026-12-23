import Canon.Bridge.Proofs.QuantumGroup.RibbonTransfer
import Canon.Lemmas.FurtherTheory.TiltingRibbon.RibbonExistence
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RankOneTilting
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Pivotal

/-!
# The ribbon structure on the tilting modules of quantum `sl₂`

At the parameter `s ^ 2` the tilting modules of quantum `sl₂` are braided by the R-matrix, and the
pivotal element `K` then gives them a twist.  The proofs have a formula for this braiding on weight
vectors, `Canon.LusztigSpecialisation.IsRankOneBraiding`, and the ribbon category
`Canon.LusztigSpecialisation.rMatrixRibbonOf`.  The braiding, the twist and the pivotal structure
are the official ones, read through the equivalence `Published3.Links.RankOneTilting.toRankOne`,
which does not change the spaces.

## Main results

* `Published3.Links.RankOneRibbon.isPivotalFunctor_tiltingPivotal`
* `Published3.Links.RankOneRibbon.isRankOneBraiding_iff`
* `Published3.Links.RankOneRibbon.rankOneTwist_eq`
* `Published3.Links.RankOneRibbon.isRibbonStructure_iff`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup QuantumGroup.CartanDatum Canon.LusztigSpecialisation

namespace Published3.Links.RankOneRibbon

section Parameter

variable {k : Type} [Field k] (s : kˣ)

/-- The official parameter `s` is a square root of the value at which the quantum group is
taken. -/
theorem sq_eq : s ^ 2 = s ^ (typeA 1).index := (zpow_natCast s 2).symm

/-- The official parameter is the root of the parameter that the proofs use. -/
theorem zpow_div : s ^ ((typeA 1).index / ((typeA 1).toOther.weightDenominator : ℤ)) = s := by
  rw [show (typeA 1).toOther.weightDenominator = 2 from Canon.NaturalModule.weightDenominator_A1]
  exact zpow_one s

end Parameter

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] {s : kˣ}

/-- A module of the proofs as a representation of the official quantum group on the same space. -/
def rep {ζ : kˣ} (X : Canon.FinDimModule k
    (Canon.LusztigSpecialisation (Canon.CartanDatum.typeA 1) ζ)) :
    RestrictedUq (RootDatum.rootLattice (typeA 1)) k ζ →ₐ[k] Module.End k X :=
  X.action.comp (RestrictedUq.otherEquiv (typeA 1) k ζ).toAlgHom

/-- A map between the tensor products of two modules of type one is the commutor of the R-matrix of
the proofs exactly when it is the official braiding. -/
theorem isRMatrixCommutor_iff {X Y : Canon.FinDimModule k
    (Canon.LusztigSpecialisation (Canon.CartanDatum.typeA 1) (s ^ (typeA 1).index))}
    (hX : IsTypeOne (Canon.CartanDatum.typeA 1) (s ^ (typeA 1).index) X)
    (hY : IsTypeOne (Canon.CartanDatum.typeA 1) (s ^ (typeA 1).index) Y)
    (c : X ⊗[k] Y →ₗ[k] Y ⊗[k] X) :
    IsRMatrixCommutor (Canon.CartanDatum.typeA 1) (s ^ (typeA 1).index) s [0] X Y c ↔
      c = RestrictedUq.braiding (typeA 1) s (rep X) (rep Y) [0] := by
  have h := RestrictedUq.isRMatrixCommutor_iff_eq_braiding (C := typeA 1) (s := s) ⟨0, rfl⟩
    isLongestWord_typeA_one X Y hX hY (c := c)
  rw [zpow_div] at h
  exact h

/-- **The braiding.**  A braiding of the tilting modules has the formula of the proofs exactly when
it is the official braiding of every two of them. -/
theorem isRankOneBraiding_iff [BraidedCategory (RankOneTilting (s ^ (typeA 1).index))] :
    IsRankOneBraiding (s ^ (typeA 1).index) s ↔
      ∀ X Y : RankOneTilting (s ^ (typeA 1).index), tiltingMap (β_ X Y).hom =
        RestrictedUq.braiding (typeA 1) s (rep X.obj) (rep Y.obj) [0] := by
  refine ⟨fun hβ X Y => ?_, fun h => isRankOneBraiding_of_commutor (sq_eq s) fun X Y =>
    (isRMatrixCommutor_iff X.property.1 Y.property.1 _).2 (h X Y)⟩
  refine Eq.trans ?_ ((isRMatrixCommutor_iff X.property.1 Y.property.1 _).1
    (isRMatrixCommutor_rMatrixSwap X.property.1 Y.property.1 (sq_eq s)))
  refine ext_weight_tmul X.property.1 Y.property.1 fun μ x hx ν y hy => ?_
  obtain ⟨B, hB⟩ := exists_forall_dividedE_smul_eq_zero hx (0 : Fin 1)
  exact (hβ X Y μ ν x hx y hy B hB).trans
    (rMatrixSwap_tmul X.property.1 Y.property.1 hx hy hB).symm

/-- **The twist.**  For a braiding by the R-matrix the balancing of the pivotal element acts on each
tilting module as the official twist. -/
theorem rankOneTwist_eq [BraidedCategory (RankOneTilting (s ^ (typeA 1).index))]
    (hβ : IsRankOneBraiding (s ^ (typeA 1).index) s) (X : RankOneTilting (s ^ (typeA 1).index)) :
    tiltingMap (rankOneTwist (s ^ (typeA 1).index) X).hom =
      RestrictedUq.twist (typeA 1) s (rep X.obj) [0] := by
  have h := (RestrictedUq.isInverseRibbonAction_iff_eq_twist (C := typeA 1) (s := s) ⟨0, rfl⟩
    isLongestWord_typeA_one X.obj X.property.1
      (θ := tiltingMap (rankOneTwist (s ^ (typeA 1).index) X).hom)).1
  rw [zpow_div] at h
  exact h (isInverseRibbonAction_rMatrixRibbonOf (sq_eq s) hβ X)

local instance : Fact (typeA 1).IsFiniteType :=
  ⟨isFiniteType_typeA 1⟩

/-- Reading a representation as a module does not change the action of the official quantum
group. -/
theorem rep_otherFunctor {ζ : kˣ}
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (typeA 1)) k ζ)) :
    rep ((RankOneTilting.toModules ζ).obj M) = M.ρ :=
  RestrictedUq.otherRep_otherFunctor M

open RankOneTilting (toRankOne)

/-- **The pivotal structure.**  Reading representations as modules is a pivotal functor from the
official category of tilting modules to that of the proofs, with the pivotal structure of `K`. -/
theorem isPivotalFunctor_tiltingPivotal (ζ : kˣ) :
    letI := Canon.DualClosed.rightRigidCategory (tiltingModules (Canon.CartanDatum.typeA 1) ζ)
    letI := (SharedLemmasB.Spherical.pivotalEquiv (RankOneTilting ζ)).symm (tiltingPivotal ζ)
    TensorCat.IsPivotalFunctor (toRankOne ζ) :=
  RankOneTilting.isPivotalFunctor_toRankOne ζ

/-- **The ribbon structure.**  Isomorphisms `X ⊗ Y ≅ Y ⊗ X` and an automorphism of the identity
functor are the official ribbon structure on the tilting modules exactly when they act as the
braiding and the twist of the ribbon category of the proofs. -/
theorem isRibbonStructure_iff [BraidedCategory (RankOneTilting (s ^ (typeA 1).index))]
    (hβ : IsRankOneBraiding (s ^ (typeA 1).index) s)
    (c : ∀ X Y : (Tilting.isTilting (typeA 1) (s ^ (typeA 1).index)).FullSubcategory,
      X ⊗ Y ≅ Y ⊗ X)
    (θ : 𝟭 (Tilting.isTilting (typeA 1) (s ^ (typeA 1).index)).FullSubcategory ≅ 𝟭 _) :
    letI := Canon.DualClosed.rightRigidCategory
      (tiltingModules (Canon.CartanDatum.typeA 1) (s ^ (typeA 1).index))
    letI := rMatrixRibbonOf (sq_eq s) hβ
    Tilting.IsRibbonStructure (typeA 1) s c θ ↔
      (∀ X Y, (c X Y).hom.hom.1 = tiltingMap (β_ ((toRankOne _).obj X) ((toRankOne _).obj Y)).hom) ∧
        ∀ X, (θ.hom.app X).hom.1 =
          tiltingMap (Canon.RibbonCategory.twist ((toRankOne _).obj X)).hom := by
  let := Canon.DualClosed.rightRigidCategory
    (tiltingModules (Canon.CartanDatum.typeA 1) (s ^ (typeA 1).index))
  let := rMatrixRibbonOf (sq_eq s) hβ
  have key : ∀ {c θ}, Tilting.IsRibbonStructure (typeA 1) (L := (typeA 1).index) s c θ →
      (∀ X Y, (c X Y).hom.hom.1 = tiltingMap (β_ ((toRankOne _).obj X) ((toRankOne _).obj Y)).hom) ∧
        ∀ X, (θ.hom.app X).hom.1 =
          tiltingMap (Canon.RibbonCategory.twist ((toRankOne _).obj X)).hom := by
    refine fun h => ⟨fun X Y => ?_, fun X => ?_⟩
    · refine (h.hom_val isLongestWord_typeA_one X Y).trans
        (Eq.trans ?_ (isRankOneBraiding_iff.1 hβ ((toRankOne _).obj X) ((toRankOne _).obj Y)).symm)
      exact (congrArg₂ (fun ρ σ => RestrictedUq.braiding (typeA 1) s ρ σ [0])
        (rep_otherFunctor X.obj) (rep_otherFunctor Y.obj)).symm
    · refine (FurtherTheory.TiltingRibbon.hom_app_val h isLongestWord_typeA_one X).trans
        (Eq.trans ?_ (rankOneTwist_eq hβ ((toRankOne _).obj X)).symm)
      exact (congrArg (fun ρ => RestrictedUq.twist (typeA 1) s ρ [0]) (rep_otherFunctor X.obj)).symm
  refine ⟨key, fun h => ?_⟩
  obtain ⟨c₀, θ₀, h₀⟩ := FurtherTheory.TiltingRibbon.exists_isRibbonStructure (typeA 1) s
    (T := Tilting.isTilting (typeA 1) (s ^ (typeA 1).index))
  have hc : c = c₀ := funext fun X => funext fun Y => Iso.ext (ObjectProperty.hom_ext _
    (Subtype.ext ((h.1 X Y).trans ((key h₀).1 X Y).symm)))
  have hθ : θ = θ₀ := Iso.ext (NatTrans.ext (funext fun X => ObjectProperty.hom_ext _
    (Subtype.ext ((h.2 X).trans ((key h₀).2 X).symm))))
  rwa [hc, hθ]

end Published3.Links.RankOneRibbon

end
