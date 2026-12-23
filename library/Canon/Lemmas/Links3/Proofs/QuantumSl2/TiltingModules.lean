/-
The tilting modules of quantum `sl₂` given by matrices are those of the proofs.
-/
import Canon.Bridge.Proofs.QuantumGroup.RibbonTransfer
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Lemmas.Links3.Proofs.QuantumSl2.CrossingMatrix
import Canon.Lemmas.Links3.QuantumSl2.TiltingBraiding
import Canon.Lemmas.Links3.QuantumSl2.TiltingEquivalence
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Tilting
import Canon.QuantumSl2.Verlinde

/-!
# Tilting modules of quantum `sl₂` given by matrices

The official tilting modules of quantum `sl₂` in `QuantumSl2.TiltingCat` are given by the matrices
of the divided powers.  The proofs use the tilting modules of Lusztig's quantum group of type `A₁`.
The column vectors over the weight basis are such a module, and this is an equivalence of linear
monoidal categories.  At `q = s ^ 2` it carries the braiding by the R-matrix to that of the proofs.

## Main definitions

* `Published3.Links.MatrixTilting.toRankOne`: the equivalence.

## Main results

* `Published3.Links.MatrixTilting.toRankOne_map_braiding`: it respects the braidings.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal
open QuantumGroup QuantumGroup.CartanDatum QuantumSl2 Published3.QuantumSl2
open Canon.LusztigSpecialisation

namespace Published3.Links.MatrixTilting

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- The official tilting modules are those of the proofs. -/
theorem tilting_iff (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (typeA 1)) k ζ)) :
    Tilting.quantumGroupCategory.tilting (typeA 1) ζ M ↔
      tiltingModules (Canon.CartanDatum.typeA 1) ζ
        ((RestrictedUq.otherFunctor (typeA 1) ζ).obj M) := by
  rw [Tilting.quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType _ _
    (isFiniteType_of_fin_one _)]
  exact Tilting.isTilting_iff_otherFunctor (typeA 1) ζ M

/-- Representations as modules of the proofs, on the same spaces. -/
abbrev reading : (Tilting.quantumGroupCategory.tilting (typeA 1) ζ).FullSubcategory ⥤
    RankOneTilting ζ :=
  TensorCat.restrictSubcategory (RestrictedUq.otherFunctor (typeA 1) ζ) (tilting_iff ζ)

/-- Every tilting module of the proofs is read from one. -/
instance : (reading ζ).IsEquivalence :=
  TensorCat.isEquivalence_restrictSubcategory _ _ fun Y hY => by
    obtain ⟨M, hM, e⟩ := Tilting.exists_otherFunctor_obj_iso (typeA 1) ζ Y hY
    exact ⟨M, (tilting_iff ζ M).2 ((Tilting.isTilting_iff_otherFunctor _ _ M).1 hM), e⟩

/-- The reading does not change sums. -/
instance : (reading ζ).Additive :=
  have h : (TensorCat.restrictSubcategory (Q := tiltingModules (typeA 1).toOther ζ)
      (RestrictedUq.otherFunctor (typeA 1) ζ) (tilting_iff ζ)).Additive :=
    TensorCat.additive_restrictSubcategory _ _
  h

/-- The reading does not change multiples. -/
instance : (reading ζ).Linear k :=
  have h : (TensorCat.restrictSubcategory (Q := tiltingModules (typeA 1).toOther ζ)
      (RestrictedUq.otherFunctor (typeA 1) ζ) (tilting_iff ζ)).Linear k :=
    TensorCat.linear_restrictSubcategory _ _
  h

/-- The reading does not change tensor products. -/
instance : (reading ζ).Monoidal :=
  have : (tiltingModules (typeA 1).toOther ζ).IsMonoidal :=
    inferInstanceAs (tiltingModules (Canon.CartanDatum.typeA 1) ζ).IsMonoidal
  TensorCat.restrictSubcategoryMonoidal (Q := tiltingModules (typeA 1).toOther ζ)
    (RestrictedUq.otherFunctor (typeA 1) ζ) (tilting_iff ζ)

/-- The tilting modules given by matrices as modules of the proofs. -/
abbrev toRankOne : TiltingCat ζ ⥤ RankOneTilting ζ :=
  toRep ζ ⋙ reading ζ

variable {ζ} {s : kˣ}

/-- The weight spaces of a representation are those of the module of the proofs. -/
theorem weight_mem (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (typeA 1)) k ζ))
    {x : Fin 1 → ℤ} {v : M.V} (hv : v ∈ RestrictedUq.weightSpace M.ρ x) :
    v ∈ Canon.LusztigSpecialisation.weightSpace (typeA 1).toOther ζ
      ((RestrictedUq.otherFunctor (typeA 1) ζ).obj M) x :=
  ((congrArg (fun ρ => RestrictedUq.weightSpace ρ x)
    (RestrictedUq.otherRep_otherFunctor M)).symm.trans
      (RestrictedUq.weightSpace_otherRep (typeA 1) ζ _ x)).le hv

/-- The divided powers of `E` act on a representation as on the module of the proofs. -/
theorem action_E (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (typeA 1)) k ζ)) (t : ℕ) :
    ((RestrictedUq.otherFunctor (typeA 1) ζ).obj M).action (ofForm (Canon.CartanDatum.typeA 1) ζ
      (Canon.lusztigForm.dividedE (Canon.CartanDatum.typeA 1) 0 t)) =
        M.ρ (RestrictedUq.E _ k ζ default t) := by
  rw [← RestrictedUq.otherFunctor_obj_action, RestrictedUq.otherEquiv_E]
  rfl

/-- The divided powers of `F` act on a representation as on the module of the proofs. -/
theorem action_F (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (typeA 1)) k ζ)) (t : ℕ) :
    ((RestrictedUq.otherFunctor (typeA 1) ζ).obj M).action (ofForm (Canon.CartanDatum.typeA 1) ζ
      (Canon.lusztigForm.dividedF (Canon.CartanDatum.typeA 1) 0 t)) =
        M.ρ (RestrictedUq.F _ k ζ default t) := by
  rw [← RestrictedUq.otherFunctor_obj_action, RestrictedUq.otherEquiv_F]
  rfl

/-- A braiding with the formula of the proofs has the official formula. -/
theorem isRankOneBraiding_of_other [BraidedCategory (RankOneTilting ζ)]
    (hβ : IsRankOneBraiding ζ s)
    (X Y : (Tilting.quantumGroupCategory.tilting (typeA 1) ζ).FullSubcategory) :
    RestrictedUq.IsRankOneBraiding s X.obj.ρ Y.obj.ρ
      (tiltingMap (β_ ((reading ζ).obj X) ((reading ζ).obj Y)).hom) := by
  intro x y v w N hv hw hN
  refine (hβ ((reading ζ).obj X) ((reading ζ).obj Y) x y v (weight_mem _ hv) w
    (weight_mem _ hw) N fun t ht => ?_).trans (Finset.sum_congr rfl fun t _ => ?_)
  · exact (LinearMap.congr_fun (action_E X.obj t) v).trans (hN t ht)
  · have hd : ζ ^ (typeA 1).d default = ζ := pow_one ζ
    have hc : Canon.rankOneRCoeff ζ t = Sl2RMatrix.quasiCoeff ζ t * qFactorial ζ t := by
      rw [SlTwoCrossing.rankOneRCoeff_eq, quasiCoeff_eq_sub_pow,
        Nat.choose_two_right]
    rw [hd, ← hc]
    exact congrArg₂ (fun a b => (Canon.rankOneRCoeff ζ t *
      ((s ^ ((x default + 2 * (t : ℤ)) * (y default - 2 * (t : ℤ))) : kˣ) : k)) • (a ⊗ₜ[k] b))
        (LinearMap.congr_fun (action_F Y.obj t) w) (LinearMap.congr_fun (action_E X.obj t) v)


/-- The comparison of the tensor products is the one in coordinates. -/
theorem tiltingMap_μ (X Y : TiltingCat ζ) : tiltingMap (μ (toRankOne ζ) X Y) =
    (tensorEquivFun X.obj.obj Y.obj.obj).toLinearMap :=
  rfl

/-- The braidings agree. -/
theorem toRankOne_map_braiding [BraidedCategory (RankOneTilting (s ^ 2))]
    (hβ : IsRankOneBraiding (s ^ 2) s) (X Y : TiltingCat (s ^ 2)) :
    μ (toRankOne (s ^ 2)) X Y ≫ (toRankOne (s ^ 2)).map (β_ X Y).hom =
      (β_ ((toRankOne (s ^ 2)).obj X) ((toRankOne (s ^ 2)).obj Y)).hom ≫
        μ (toRankOne (s ^ 2)) Y X := by
  have h := eq_of_isRankOneBraiding (isRankOneBraiding_of_other hβ
      ((toRep (s ^ 2)).obj X) ((toRep (s ^ 2)).obj Y))
    (isRankOneBraiding_braidingMatrix
      (isLusztigAction_action X)
      (isLusztigAction_action Y) X.property.isGenuine Y.property.isGenuine)
    (isTypeOne_action X) (isTypeOne_action Y)
  refine ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext fun t => ?_)))
  exact ((tensorEquivFun Y.obj.obj X.obj.obj).eq_symm_apply.1
    (LinearMap.congr_fun h t)).symm

end Published3.Links.MatrixTilting

end
