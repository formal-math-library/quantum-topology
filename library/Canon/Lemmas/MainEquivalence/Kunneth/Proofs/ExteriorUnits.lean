import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorSheaves

/-!
# Exterior products with structure sheaves

The exterior products with one sheaf are the products of the inverse images with its class.  The
exterior products with a structure sheaf are the inverse images.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `MainEquivalence.nonempty_exteriorSheaves_obj_iso`: products with one sheaf.
* `MainEquivalence.nonempty_exteriorSheaves_structureSheaf_iso`,
  `MainEquivalence.nonempty_exteriorSheaves_obj_structureSheaf_iso`: structure sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor
open CartesianMonoidalCategory (fst snd lift lift_fst_assoc lift_snd_assoc comp_lift_assoc)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W T : Prestack k} [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {m}
  (hm' : (qcohMonoidal hm (prod W T)).IsTensorProduct m)

include hm'

/-- The exterior products with a sheaf on `T`. -/
theorem nonempty_exteriorSheaves_obj_iso (N : (QCoh T : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh T) (isStableCategory_qcoh W)
        (isStableCategory_qcoh (prod W T)) (exteriorSheaves m)).obj (hoObj N) ≅
      sheafPullback (prod.fst W T) ⋙
        Tori.tensorClass (pullbackClass (prod.snd W T) (sheafClass N))) := by
  let K := (underlyingPullback (prod.snd W T)).app _ N
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh W)
    (hD := isStableCategory_qcoh (prod W T)) (Operators.areNaturallyEquivalent_tensor_comm hm'
      (SSet.const K) (underlyingPullback (prod.fst W T)))
  obtain ⟨j⟩ := Tori.nonempty_twist_iso_tensorClass hm hm' K
  have e₁ : lift (SSet.const N) (𝟙 (QCoh W : SSet.{u + 1})) ≫ exteriorSheaves m =
      lift (SSet.const K) (underlyingPullback (prod.fst W T)) ≫ m := by
    rw [exteriorSheaves, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, SSet.const_comp,
      Category.id_comp]
  have e₂ : lift (underlyingPullback (prod.fst W T)) (SSet.const K) ≫ m =
      underlyingPullback (prod.fst W T) ≫ lift (𝟙 _) (SSet.const K) ≫ m := by
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  rw [pullbackClass_sheafClass]
  exact ⟨eqToIso ((StableHomotopy.map₂_obj _ N).trans (congrArg (StableHomotopy.map _ _) e₁)) ≪≫
    i ≪≫ eqToIso ((congrArg (StableHomotopy.map _ _) e₂).trans
      (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _)) ≪≫
        Functor.isoWhiskerLeft _ j⟩

/-- The exterior products with the structure sheaf are the pullbacks. -/
theorem nonempty_exteriorSheaves_structureSheaf_iso :
    Nonempty ((StableHomotopy.map₂ (isStableCategory_qcoh T) (isStableCategory_qcoh W)
        (isStableCategory_qcoh (prod W T)) (exteriorSheaves m)).obj (hoObj (structureSheaf T)) ≅
      sheafPullback (prod.fst W T)) := by
  obtain ⟨i⟩ := nonempty_exteriorSheaves_obj_iso hm' (structureSheaf T)
  obtain ⟨j⟩ := Tori.nonempty_tensorClass_one_iso (Y := prod W T)
  rw [sheafClass_structureSheaf, map_one] at i
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ j ≪≫ Functor.rightUnitor _⟩

/-- The exterior products of the structure sheaf are the pullbacks. -/
theorem nonempty_exteriorSheaves_obj_structureSheaf_iso
    (N : StableHomotopy (isStableCategory_qcoh T)) :
    Nonempty (((StableHomotopy.map₂ (isStableCategory_qcoh T) (isStableCategory_qcoh W)
        (isStableCategory_qcoh (prod W T)) (exteriorSheaves m)).obj N).obj
          (hoObj (structureSheaf W)) ≅ (sheafPullback (prod.snd W T)).obj N) := by
  obtain ⟨N, rfl⟩ : ∃ y : (QCoh T : SSet.{u + 1}) _⦋0⦌, hoObj y = N :=
    SSet.Truncated.HomotopyCategory.mk_surjective N
  have e : sheafClass ((exteriorSheaves m).app (op ⦋0⦌) (N, structureSheaf W)) =
      sheafClass ((underlyingPullback (prod.snd W T)).app _ N) :=
    (Prestack.sheafClass_tensorProduct hm hm' _ _).trans ((congrArg₂ (· * ·) rfl
      ((pullbackClass_sheafClass _ _).symm.trans ((congrArg _ (sheafClass_structureSheaf W)).trans
        (map_one _)))).trans (mul_one _))
  exact sheafClass_eq_iff.1 e

end MainEquivalence
