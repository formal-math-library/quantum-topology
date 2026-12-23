/-
The tilting modules of quantum sl₂ at a level, and their quotient by negligible morphisms.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.TiltingFour
import Canon.Lemmas.Tilting.AdditiveSpherical
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneSpherical
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tilting

/-!
# Tilting modules of quantum `sl₂` at a level

At level `k` the proofs use the tilting modules of Lusztig's quantum `sl₂` at `exp (π i / (k + 2))`
and divide them by the morphisms that are negligible for the pivotal structure of a twist.  The
official tilting modules are representations of the restricted quantum group, with the pivotal
structure of `K_{2ρ}`.  Both are the same spaces, with the same traces, so the two categories are
equivalent and so are their quotients, compatibly with the projections.

## Main definitions

* `Published3.Links.LevelTilting.toLevel`: an official tilting module as one of the proofs.

## Main results

* `Published3.Links.LevelTilting.exists_equivalence`: the categories of tilting modules.
* `Published3.Links.LevelTilting.exists_quotient_equivalence`: the quotient functors.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.CartanDatum
open Canon.Sl2Level (param)

namespace Published3.Links.LevelTilting

variable (k : ℕ)

/-- The parameter at level `k`. -/
theorem val_param : (param k : ℂ) = Complex.exp (Real.pi * Complex.I / (k + 2)) := by
  rw [param, Units.val_pow_eq_pow_val, Canon.CartanDatum.levelRoot, Units.val_mk0,
    Canon.NaturalModule.weightDenominator_A1, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- A tilting module of the restricted quantum group as one of Lusztig's quantum group, on the same
space. -/
abbrev toLevel : (Tilting.isTilting (typeA 1) (param k)).FullSubcategory ⥤
    Canon.Sl2Level.Tilting k :=
  TensorCat.restrictSubcategory
    (Q := Canon.LusztigSpecialisation.tiltingModules (Canon.CartanDatum.typeA 1) (param k))
    (RestrictedUq.otherFunctor (typeA 1) (param k))
    (Tilting.isTilting_iff_otherFunctor (typeA 1) (param k))

instance : (toLevel k).IsEquivalence :=
  TensorCat.isEquivalence_restrictSubcategory _ _
    (Tilting.exists_otherFunctor_obj_iso (typeA 1) (param k))

instance : (toLevel k).Additive :=
  have h : (TensorCat.restrictSubcategory (RestrictedUq.otherFunctor (typeA 1) (param k))
      (Tilting.isTilting_iff_otherFunctor (typeA 1) (param k))).Additive :=
    TensorCat.additive_restrictSubcategory _ _
  h

instance : (toLevel k).Linear ℂ :=
  have h : (TensorCat.restrictSubcategory (RestrictedUq.otherFunctor (typeA 1) (param k))
      (Tilting.isTilting_iff_otherFunctor (typeA 1) (param k))).Linear ℂ :=
    TensorCat.linear_restrictSubcategory _ _
  h

instance : (toLevel k).Monoidal :=
  have : (Canon.LusztigSpecialisation.tiltingModules (typeA 1).toOther (param k)).IsMonoidal :=
    inferInstanceAs
      (Canon.LusztigSpecialisation.tiltingModules (Canon.CartanDatum.typeA 1) (param k)).IsMonoidal
  TensorCat.restrictSubcategoryMonoidal (RestrictedUq.otherFunctor (typeA 1) (param k))
    (Tilting.isTilting_iff_otherFunctor (typeA 1) (param k))

/-- The trace of the twist and that of `K_{2ρ}` vanish together. -/
theorem catTrace_toLevel_eq_zero_iff
    {X : (Tilting.isTilting (typeA 1) (param k)).FullSubcategory} (f : X ⟶ X) :
    Canon.catTrace ((toLevel k).map f) = 0 ↔ PivotalCategoryB.rightTrace f = 0 := by
  have key : ∀ P : Canon.PivotalCategory (Canon.Sl2Level.Tilting k),
      P = Canon.LusztigSpecialisation.tiltingPivotal (param k) →
        (letI := P
        ((Canon.catTrace ((toLevel k).map f)).hom.hom.hom.hom (1 : ℂ) : ℂ)) =
          Hopf.quantumTraceB X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice (typeA 1)) ℂ (param k)
            (typeA 1).twoRho) f.hom.1 := by
    rintro _ rfl
    refine (Canon.LusztigSpecialisation.FourthRoot.catTrace_apply _).trans ?_
    rw [twoRho_typeA_one, ← TiltingFour.otherEquiv_K]
    exact congrArg (fun u => LinearMap.trace ℂ X.obj.V (u * f.hom.1))
      (RestrictedUq.otherFunctor_obj_action (typeA 1) (param k) X.obj _)
  have h := key _ (Canon.Sl2Level.pivotalCategory_eq k)
  rw [RestrictedUq.rightTrace_eq_smul]
  constructor
  · intro h0
    rw [← h, h0]
    exact zero_smul ℂ _
  · intro h0
    have h1 := TensorCat.smul_id_injective ℂ
      (RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero (typeA 1) (param k)
        (Tilting.isTilting (typeA 1) (param k))) (h0.trans (zero_smul ℂ _).symm)
    exact ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext
      (LinearMap.ext_ring (h.trans h1))))

/-- The negligible morphisms are the same. -/
theorem isNegligible_toLevel_iff {X Y : (Tilting.isTilting (typeA 1) (param k)).FullSubcategory}
    (f : X ⟶ Y) : Canon.IsNegligible ((toLevel k).map f) ↔
      f ∈ (TensorIdeal.negligible ℂ
        (Tilting.isTilting (typeA 1) (param k)).FullSubcategory).hom X Y := by
  have := Tilting.isSpherical_isTilting (typeA 1) (param k)
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  have h (g : Y ⟶ X) : Canon.catTrace ((toLevel k).map g ≫ (toLevel k).map f) = 0 ↔
      PivotalCategoryB.leftTrace (f ≫ g) = 0 := by
    rw [← (toLevel k).map_comp, catTrace_toLevel_eq_zero_iff, PivotalCategoryB.leftTrace_comp_comm,
      CategoryTheory.IsSpherical.leftTrace_eq_rightTrace]
  refine ⟨fun hf g => (h g).1 (hf _), fun hf g => ?_⟩
  obtain ⟨g, rfl⟩ := (toLevel k).map_surjective g
  exact (h g).2 (hf g)

variable {ζ : ℂˣ} (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / (k + 2)))

include hζ

/-- **Tilting modules at a level.** The category of the proofs at level `k` is equivalent, as a
linear monoidal category, to the official tilting modules of quantum `sl₂` at
`exp (π i / (k + 2))`. -/
theorem exists_equivalence :
    ∃ (F : (Tilting.isTilting (typeA 1) ζ).FullSubcategory ⥤ Canon.Sl2Level.Tilting k)
      (_ : F.Monoidal), F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ := by
  obtain rfl : ζ = param k := Units.ext (hζ.trans (val_param k).symm)
  exact ⟨toLevel k, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **The quotient functor at a level.** Linear monoidal equivalences of the tilting modules and of
the quotients carry the official quotient functor, for the ideal of negligible morphisms, to the
projection of the proofs. -/
theorem exists_quotient_equivalence :
    let I := TensorIdeal.negligible ℂ (Tilting.isTilting (typeA 1) ζ).FullSubcategory
    ∃ (F : (Tilting.isTilting (typeA 1) ζ).FullSubcategory ⥤ Canon.Sl2Level.Tilting k)
      (G : I.Quotient ⥤ Canon.Sl2Level k) (_ : F.Monoidal) (_ : G.Monoidal),
      (F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ) ∧
        (G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ) ∧
          I.quotientMonoidalFunctor.1 ⋙ G = F ⋙ Canon.Sl2Level.proj k := by
  obtain rfl : ζ = param k := Units.ext (hζ.trans (val_param k).symm)
  intro I
  let P := Canon.Sl2Level.proj k
  let _ : P.Monoidal := Canon.NegligibleQuotient.functorMonoidal
  have : P.Linear ℂ := Canon.NegligibleQuotient.functor_linear ℂ
  have h {X Y : (Tilting.isTilting (typeA 1) (param k)).FullSubcategory} (f : X ⟶ Y) :
      (toLevel k ⋙ P).map f = 0 ↔ f ∈ I.hom X Y := by
    rw [← isNegligible_toLevel_iff, Functor.comp_map, ← P.map_zero,
      Canon.NegligibleQuotient.map_eq_map_iff, sub_zero]
  refine ⟨toLevel k, I.lift (toLevel k ⋙ P) fun f => (h f).2, inferInstance,
    I.liftMonoidal (toLevel k ⋙ P) fun f => (h f).2, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨I.lift_isEquivalence _ _ (fun f => (h f).1) (fun g => ?_) (fun Y => ?_), inferInstance,
      inferInstance⟩, I.quotientFunctor_comp_lift _ _⟩
  · obtain ⟨g, rfl⟩ := P.map_surjective g
    obtain ⟨f, rfl⟩ := (toLevel k).map_surjective g
    exact ⟨f, rfl⟩
  · exact ⟨(toLevel k).objPreimage Y.as, ⟨P.mapIso ((toLevel k).objObjPreimageIso Y.as)⟩⟩

end Published3.Links.LevelTilting

end
