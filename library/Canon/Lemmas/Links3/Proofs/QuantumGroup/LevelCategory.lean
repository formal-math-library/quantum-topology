import Canon.Bridge.Proofs.QuantumGroup.TiltingEquivalence
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Lemmas.Tilting.LowRank.IntegerWeight
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Integer

/-!
# The category of quantum `sl₂` at a level

`Canon.Sl2Level k` is the category of quantum `sl₂` at the level `k` in the proofs: the tilting
modules of Lusztig's quantum group at `q = exp (π i / (k + 2))` modulo negligible morphisms. The
official category `Tilting.quantumGroupCategory` of the Cartan datum `A₁` at this `q` is equivalent
to it: the tilting modules, the negligible morphisms and the two quotient functors correspond. So do
the objects with integer weights, which form `PSU(2)_k`.

## Main definitions

* `Published3.Links.LevelCategory.tiltingFunctor k`: the equivalence of the tilting modules.
* `Published3.Links.LevelCategory.levelFunctor k`: the monoidal equivalence of the categories at the
  level `k`.

## Main results

* `Published3.Links.LevelCategory.isNegligible_map_iff`: the negligible morphisms agree.
* `Published3.Links.LevelCategory.integer_levelFunctor_obj_iff`: the objects with integer weights
  agree.
-/

open CategoryTheory MonoidalCategory QuantumGroup CartanDatum

namespace Published3.Links.LevelCategory

open Canon.Sl2Level (param)
open Canon.LusztigSpecialisation (tiltingModules tiltingPivotal tiltingMap pivotalElement)

noncomputable section

variable (k : ℕ)

/-- The objects of the official category are the tilting modules of the proofs. -/
theorem tilting_iff
    (M : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ (param k))) :
    Tilting.quantumGroupCategory.tilting (typeA 1) (param k) M ↔
      tiltingModules (Canon.CartanDatum.typeA 1) (param k)
        ((RestrictedUq.otherFunctor (typeA 1) (param k)).obj M) := by
  rw [Tilting.quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType _ _
    (isFiniteType_of_fin_one _)]
  exact Tilting.isTilting_iff_otherFunctor (typeA 1) (param k) M

/-- Official tilting modules, read as tilting modules of the proofs on the same spaces. -/
abbrev tiltingFunctor :
    (Tilting.quantumGroupCategory.tilting (typeA 1) (param k)).FullSubcategory ⥤
      Canon.Sl2Level.Tilting k :=
  TensorCat.restrictSubcategory (RestrictedUq.otherFunctor (typeA 1) (param k)) (tilting_iff k)

instance : (tiltingFunctor k).IsEquivalence :=
  TensorCat.isEquivalence_restrictSubcategory _ _ fun Y hY => by
    obtain ⟨M, hM, e⟩ := Tilting.exists_otherFunctor_obj_iso (typeA 1) (param k) Y hY
    exact ⟨M, (tilting_iff k M).2 ((Tilting.isTilting_iff_otherFunctor _ _ M).1 hM), e⟩

variable {k}

/-- For the pivotal structure of `K`, the categorical value of an endomorphism of a tilting module
vanishes exactly when its quantum value does. -/
theorem catTrace_eq_zero_iff {X : Canon.Sl2Level.Tilting k} (f : X ⟶ X) :
    letI := tiltingPivotal (param k)
    Canon.catTrace f = 0 ↔ LinearMap.trace ℂ X.obj
      (X.obj.action (pivotalElement (Canon.CartanDatum.typeA 1) (param k)) ∘ₗ
        f.hom.hom.hom.hom) = 0 := by
  let _ := tiltingPivotal (param k)
  have h : (Canon.catTrace f).hom.hom.hom.hom (1 : ℂ) = LinearMap.trace ℂ X.obj
      (X.obj.action (pivotalElement (Canon.CartanDatum.typeA 1) (param k)) ∘ₗ
        f.hom.hom.hom.hom) :=
    Canon.FGModuleCatPivotal.catTrace_eq_trace ℂ X.obj.toFGModuleCat
      (FGModuleCat.ofHom (X.obj.action (pivotalElement (Canon.CartanDatum.typeA 1) (param k)) ∘ₗ
        f.hom.hom.hom.hom))
  rw [← h]
  refine ⟨fun h0 => by rw [h0]; rfl, fun h0 => ?_⟩
  exact ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext_ring h0)))

/-- The pivotal element acts on the image of a representation as the official one. -/
theorem action_pivotalElement
    (M : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ (param k))) :
    ((RestrictedUq.otherFunctor (typeA 1) (param k)).obj M).action
        (pivotalElement (Canon.CartanDatum.typeA 1) (param k)) =
      M.ρ (RestrictedUq.K (RootDatum.rootLattice (typeA 1)) ℂ (param k) (typeA 1).twoRho) := by
  rw [← RestrictedUq.otherFunctor_obj_action, RestrictedUq.otherEquiv_K,
    ← twoRho_toOther _ (isFiniteType_of_fin_one _)]
  rfl

/-- **Negligible morphisms** agree: a morphism of official tilting modules is negligible exactly
when it is negligible in the ribbon category of the proofs. -/
theorem isNegligible_map_iff {X Y : (Tilting.quantumGroupCategory.tilting (typeA 1)
    (param k)).FullSubcategory} (f : X ⟶ Y) :
    Canon.IsNegligible ((tiltingFunctor k).map f) ↔
      f ∈ (Tilting.quantumGroupCategory.negligible (typeA 1) (param k)).hom X Y := by
  have key : ∀ P : Canon.PivotalCategory (Canon.Sl2Level.Tilting k), P = tiltingPivotal (param k) →
      letI := P
      (Canon.IsNegligible ((tiltingFunctor k).map f) ↔
        f ∈ (Tilting.quantumGroupCategory.negligible (typeA 1) (param k)).hom X Y) := by
    rintro P rfl
    let _ := tiltingPivotal (param k)
    have h : ∀ g : Y ⟶ X, Canon.catTrace ((tiltingFunctor k).map (g ≫ f)) = 0 ↔
        Tilting.quantumGroupCategory.trace (typeA 1) (param k) X (f ≫ g) = 0 := fun g => by
      rw [catTrace_eq_zero_iff]
      have e : Y.obj.ρ (RestrictedUq.K (RootDatum.rootLattice (typeA 1)) ℂ (param k)
          (typeA 1).twoRho) ∘ₗ (f.hom.1 ∘ₗ g.hom.1) = f.hom.1 ∘ₗ
            (X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice (typeA 1)) ℂ (param k)
              (typeA 1).twoRho) ∘ₗ g.hom.1) := by
        rw [← LinearMap.comp_assoc, ← f.hom.2, LinearMap.comp_assoc]
      refine Eq.congr_left ((congrArg (LinearMap.trace ℂ Y.obj.V)
        ((congrArg (· ∘ₗ (f.hom.1 ∘ₗ g.hom.1)) (action_pivotalElement Y.obj)).trans e)).trans
          (LinearMap.trace_comp_comm' _ f.hom.1))
    rw [Tilting.quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero _ _
      (isFiniteType_of_fin_one _)]
    refine ⟨fun h0 g => (h g).1 ?_, fun h0 g => ?_⟩
    · rw [Functor.map_comp]
      exact h0 _
    · obtain ⟨g, rfl⟩ := (tiltingFunctor k).map_surjective g
      rw [← Functor.map_comp]
      exact (h g).2 (h0 g)
  exact key _ (Canon.Sl2Level.pivotalCategory_eq k)

/-- A morphism of official tilting modules vanishes in the category of the proofs exactly when it
is negligible. -/
theorem map_eq_zero_iff {X Y : (Tilting.quantumGroupCategory.tilting (typeA 1)
    (param k)).FullSubcategory} (f : X ⟶ Y) :
    (tiltingFunctor k ⋙ Canon.Sl2Level.proj k).map f = 0 ↔
      f ∈ (Tilting.quantumGroupCategory.negligible (typeA 1) (param k)).hom X Y := by
  rw [← isNegligible_map_iff, Functor.comp_map, ← (Canon.Sl2Level.proj k).map_zero,
    Canon.NegligibleQuotient.map_eq_map_iff, sub_zero]

instance : (tiltingFunctor k).Additive :=
  TensorCat.additive_restrictSubcategory (Q := tiltingModules (typeA 1).toOther (param k))
    (RestrictedUq.otherFunctor (typeA 1) (param k)) (tilting_iff k)

variable (k)

/-- **The category at a level**: the functor from the official category of the quantum group `A₁` to
that of the proofs, which reads a tilting module on the same space. -/
abbrev levelFunctor :
    Tilting.quantumGroupCategory (typeA 1) (param k) ⥤ Canon.Sl2Level k :=
  TensorIdeal.lift _ (tiltingFunctor k ⋙ Canon.Sl2Level.proj k) fun {_ _} f hf =>
    (map_eq_zero_iff f).2 hf

instance : (levelFunctor k).IsEquivalence :=
  TensorIdeal.lift_isEquivalence _ _ (fun f hf => (map_eq_zero_iff f).2 hf)
    (fun f hf => (map_eq_zero_iff f).1 hf)
    (fun g => by
      obtain ⟨g, rfl⟩ := (Canon.Sl2Level.proj k).map_surjective g
      obtain ⟨f, rfl⟩ := (tiltingFunctor k).map_surjective g
      exact ⟨f, rfl⟩)
    fun Y => ⟨(tiltingFunctor k).objPreimage Y.as,
      ⟨(Canon.Sl2Level.proj k).mapIso ((tiltingFunctor k).objObjPreimageIso Y.as)⟩⟩

/-- The reading of tilting modules respects tensor products. -/
instance : (tiltingFunctor k).Monoidal :=
  have : (tiltingModules (typeA 1).toOther (param k)).IsMonoidal :=
    inferInstanceAs (tiltingModules (Canon.CartanDatum.typeA 1) (param k)).IsMonoidal
  TensorCat.restrictSubcategoryMonoidal (Q := tiltingModules (typeA 1).toOther (param k))
    (RestrictedUq.otherFunctor (typeA 1) (param k)) (tilting_iff k)

/-- The functor between the two categories at a level respects tensor products. -/
instance : (levelFunctor k).Monoidal :=
  letI : (Canon.Sl2Level.proj k).Monoidal := Canon.NegligibleQuotient.functorMonoidal
  TensorIdeal.liftMonoidal _ (tiltingFunctor k ⋙ Canon.Sl2Level.proj k) fun f hf =>
    (map_eq_zero_iff f).2 hf

variable {k}

/-- The weights of an official tilting module lie in the root lattice exactly when those of the
module of the proofs do. -/
theorem integerTilting_iff
    (X : (Tilting.quantumGroupCategory.tilting (typeA 1) (param k)).FullSubcategory) :
    Canon.Sl2Level.integerTilting k ((tiltingFunctor k).obj X) ↔
      Tilting.quantumGroupCategory.integerWeight.representation (typeA 1) (param k) X.obj := by
  rw [Tilting.quantumGroupCategory.integerWeight.representation_iff _ _ (isFiniteType_of_fin_one _),
    and_iff_right ((Tilting.isTilting_iff_otherFunctor _ _ _).2 ((tilting_iff k _).1 X.property))]
  have h : RestrictedUq.otherRep (typeA 1) (param k)
      ((RestrictedUq.otherFunctor (typeA 1) (param k)).obj X.obj) = X.obj.ρ :=
    AlgHom.ext fun u => RestrictedUq.otherFunctor_obj_action (typeA 1) (param k) X.obj u
  refine forall_congr' fun y => imp_congr ?_ ?_
  · rw [← h]
    exact (RestrictedUq.weightSpace_otherRep_ne_bot_iff (typeA 1) (param k)
      ((RestrictedUq.otherFunctor (typeA 1) (param k)).obj X.obj) y).symm
  · rfl

/-- **The objects with integer weights** agree: the official objects generated by the tilting
modules with weights in the root lattice are those of `PSU(2)_k`. -/
theorem integer_levelFunctor_obj_iff (X : Tilting.quantumGroupCategory (typeA 1) (param k)) :
    (Canon.Sl2Level.integer k).prop ((levelFunctor k).obj X) ↔
      Tilting.quantumGroupCategory.integerWeight (typeA 1) (param k) X := by
  constructor
  · rintro ⟨Y, hY, ⟨e⟩⟩
    let Z := (tiltingFunctor k).objPreimage Y
    let i : (tiltingFunctor k).obj Z ≅ Y := (tiltingFunctor k).objObjPreimageIso Y
    have hZ : Canon.Sl2Level.integerTilting k ((tiltingFunctor k).obj Z) := fun μ hμ => hY μ (by
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
      refine (Submodule.ne_bot_iff _).2 ⟨tiltingMap i.hom v,
        Canon.LusztigSpecialisation.hom_mem_weightSpace i.hom.hom hv, fun h0 => hv0 ?_⟩
      have h1 : tiltingMap i.inv (tiltingMap i.hom v) = v :=
        congrArg (fun f => tiltingMap f v) i.hom_inv_id
      rw [← h1, h0, map_zero])
    exact ⟨(Tilting.quantumGroupCategory.functor (typeA 1) (param k)).obj Z,
      (integerTilting_iff Z).1 hZ, ⟨(levelFunctor k).preimageIso
        (e.symm ≪≫ (Canon.Sl2Level.proj k).mapIso i.symm)⟩⟩
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    exact ⟨(tiltingFunctor k).obj Z.as, (integerTilting_iff Z.as).2 hZ,
      ⟨((levelFunctor k).mapIso e).symm⟩⟩

end

end Published3.Links.LevelCategory
