/-
Weyl modules of quantum `sl₂` as tilting modules, and their classes.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RankOneWeylModule
import Canon.Lemmas.Links3.Proofs.QuantumGroup.Tilting
import Canon.Lemmas.Links3.Proofs.QuantumGroup.TiltingFour
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Quotient
import Canon.Published3.QuantumGroup.WeylVector
import Canon.Tilting.QuantumGroupHighestWeight

/-!
# Weyl modules of quantum `sl₂` and their classes modulo negligible morphisms

Some proofs on quantum `sl₂` at a unit `ζ` of a field of characteristic zero name its algebra, the
highest weight vectors of its Weyl modules, the Weyl modules of small weight as tilting modules, and
the classes of these modulo negligible morphisms.  Each is the official notion for the Cartan datum
of type `A₁`.

## Main results

* `existsUnique_algEquiv_rankOneAlgebra`: the algebra.
* `existsUnique_equiv_weylVector`: the highest weight vectors.
* `nonempty_iso_weylTilting_iff`: the Weyl modules as tilting modules.
* `hasHighestWeight_iff_nonempty_iso_weylClass`: their classes.
-/

noncomputable section

open CategoryTheory QuantumGroup Canon.LusztigSpecialisation
open Canon (NegligibleQuotient qNat)
open Tilting (quantumGroupCategory IsIndecomposableTilting)

namespace Published3.Links.WeylClass

variable {k : Type} [Field k] [CharZero k] (ζ : kˣ)

/-- **The algebra.**  There is exactly one isomorphism from the restricted quantum group of type
`A₁` to the algebra of the proofs that takes `E^(r)`, `F^(r)` and `K_μ` to `E^(r)`, `F^(r)` and
`K_μ`. -/
theorem existsUnique_algEquiv_rankOneAlgebra :
    ∃! e : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ ≃ₐ[k] RankOneAlgebra ζ,
      (∀ r, e (RestrictedUq.E _ k ζ 0 r) = ofForm _ ζ (Canon.lusztigForm.dividedE _ 0 r)) ∧
      (∀ r, e (RestrictedUq.F _ k ζ 0 r) = ofForm _ ζ (Canon.lusztigForm.dividedF _ 0 r)) ∧
        ∀ μ, e (RestrictedUq.K _ k ζ μ) = ofForm _ ζ (Canon.lusztigForm.K _ μ) := by
  let f : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ ≃ₐ[k] RankOneAlgebra ζ :=
    RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ
  have hE : ∀ r, f (RestrictedUq.E _ k ζ 0 r) = ofForm _ ζ (Canon.lusztigForm.dividedE _ 0 r) :=
    RestrictedUq.otherEquiv_E (CartanDatum.typeA 1) k ζ 0
  have hF : ∀ r, f (RestrictedUq.F _ k ζ 0 r) = ofForm _ ζ (Canon.lusztigForm.dividedF _ 0 r) :=
    RestrictedUq.otherEquiv_F (CartanDatum.typeA 1) k ζ 0
  have hK : ∀ μ, f (RestrictedUq.K _ k ζ μ) = ofForm _ ζ (Canon.lusztigForm.K _ μ) :=
    RestrictedUq.otherEquiv_K (CartanDatum.typeA 1) k ζ
  refine ⟨f, ⟨hE, hF, hK⟩, fun e ⟨hE', hF', hK'⟩ => AlgEquiv.ext fun u => ?_⟩
  refine DFunLike.congr_fun (RestrictedUq.algHom_ext _ k ζ (f := e.toAlgHom) (g := f.toAlgHom)
    (fun i r => ?_) (fun i r => ?_) fun μ => (hK' μ).trans (hK μ).symm) u
  · obtain rfl := Subsingleton.elim i 0
    exact (hE' r).trans (hE r).symm
  · obtain rfl := Subsingleton.elim i 0
    exact (hF' r).trans (hF r).symm

/-- **The highest weight vectors.**  There is exactly one linear bijection from the official Weyl
module of highest weight `j` to that of the proofs that takes the official highest weight vector to
that of the proofs and respects the actions. -/
theorem existsUnique_equiv_weylVector (j : ℕ) :
    ∃! e : Tilting.WeylModule (CartanDatum.typeA 1) k ζ (fun _ => (j : ℤ)) ≃ₗ[k] rankOneWeyl ζ j,
      e (weylVector (CartanDatum.typeA 1) k ζ fun _ => (j : ℤ)) = rankOneTop ζ j ∧
        ∀ u w, e (u • w) =
          (rankOneWeyl ζ j).action (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) (e w) :=
  existsUnique_weylModule_equiv_rankOneWeyl ζ j

variable {ζ} {ℓ : ℕ} (hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0)

/-- The objects of the official category of quantum `sl₂` are the modules that the proofs call
tilting. -/
theorem tilting_iff
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ)) :
    quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ M ↔
      tiltingModules (Canon.CartanDatum.typeA 1) ζ ((TiltingFour.toModules ζ).obj M) := by
  rw [quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType _ ζ
    (CartanDatum.isFiniteType_typeA 1)]
  exact Tilting.isTilting_iff_otherFunctor (CartanDatum.typeA 1) ζ M

variable (ζ) in
/-- Reading the official tilting modules of quantum `sl₂` as those of the proofs, on the same
spaces. -/
abbrev toTilting :
    (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory ⥤ RankOneTilting ζ :=
  TensorCat.restrictSubcategory (TiltingFour.toModules ζ) tilting_iff

/-- The reading is an equivalence. -/
theorem isEquivalence_toTilting : (toTilting ζ).IsEquivalence :=
  have := (TiltingFour.modules_equivalence ζ).1
  TensorCat.isEquivalence_restrictSubcategory _ _ fun Y hY => by
    obtain ⟨M, hM, h⟩ := Tilting.exists_otherFunctor_obj_iso (CartanDatum.typeA 1) ζ Y hY
    exact ⟨M, (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType _ ζ
      (CartanDatum.isFiniteType_typeA 1)).ge M hM, h⟩

/-- **The Weyl modules as tilting modules.**  Let the quantum integers `[1], …, [ℓ - 1]` be non-zero
and `j < ℓ`.  An official tilting module, read as one of the proofs, is the Weyl module of weight
`j` of the proofs exactly when it is the official one. -/
theorem nonempty_iso_weylTilting_iff {j : ℕ} (hj : j < ℓ)
    (M : (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory) :
    Nonempty ((toTilting ζ).obj M ≅ weylTilting hne j hj) ↔
      ∃ e : Tilting.WeylModule (CartanDatum.typeA 1) k ζ (fun _ => (j : ℤ)) ≃ₗ[k] M.obj.V,
        ∀ u w, e (u • w) = M.obj.ρ u (e w) := by
  obtain ⟨e, ⟨-, he⟩, -⟩ := existsUnique_equiv_weylVector ζ j
  have hact := RestrictedUq.otherFunctor_obj_action (CartanDatum.typeA 1) ζ M.obj
  constructor
  · rintro ⟨i⟩
    let g : M.obj.V ≃ₗ[k] rankOneWeyl ζ j := LinearEquiv.ofLinearMap
      (i.hom.hom.hom.hom.hom : M.obj.V →ₗ[k] rankOneWeyl ζ j) i.inv.hom.hom.hom.hom
      (congrArg (fun f => f.hom.hom.hom.hom) i.inv_hom_id)
      (congrArg (fun f => f.hom.hom.hom.hom) i.hom_inv_id)
    have hg : ∀ u w, g (M.obj.ρ u w) =
        (rankOneWeyl ζ j).action (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) (g w) :=
      fun u w => by
        rw [← hact u]
        exact Canon.FinDimModule.comm_apply i.hom.hom
          (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) w
    refine ⟨e.trans g.symm, fun u w => g.injective ?_⟩
    rw [hg, LinearEquiv.trans_apply, LinearEquiv.trans_apply, g.apply_symm_apply,
      g.apply_symm_apply, he]
  · rintro ⟨e', he'⟩
    have : Module.Finite k (WeylModule (Canon.CartanDatum.typeA 1) ζ fun _ => j) :=
      finite_weylModule ζ (0 : Fin 1)
    refine ⟨ObjectProperty.isoMk _ (Canon.FinDimModule.isoMk
      (LinearEquiv.toFGModuleCatIso (e'.symm.trans e)) fun a => LinearMap.ext fun v => ?_)⟩
    obtain ⟨u, rfl⟩ := (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ).surjective a
    obtain ⟨w, rfl⟩ := e'.surjective v
    refine (congrArg (fun f : Module.End k M.obj.V => e (e'.symm (f (e' w)))) (hact u)).trans ?_
    change e (e'.symm (M.obj.ρ u (e' w))) = (rankOneWeyl ζ j).action
      (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) (e (e'.symm (e' w)))
    rw [← he', e'.symm_apply_apply, e'.symm_apply_apply, he]

/-! ### Classes modulo negligible morphisms -/

attribute [local instance] rankOneRightRigid rankOnePivotal

/-- The trace of the proofs of an endomorphism vanishes exactly when the official one does. -/
theorem catTrace_toTilting_map_eq_zero_iff
    {X : (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory} (f : X ⟶ X) :
    Canon.catTrace ((toTilting ζ).map f) = 0 ↔
      quantumGroupCategory.trace (CartanDatum.typeA 1) ζ X f = 0 := by
  have h : ((Canon.catTrace ((toTilting ζ).map f)).hom.hom.hom.hom (1 : k) : k) =
      quantumGroupCategory.trace (CartanDatum.typeA 1) ζ X f := by
    refine (FourthRoot.catTrace_apply ((TiltingFour.toModules ζ).map f.hom)).trans ?_
    have h : Algebra.lsmul k k ((TiltingFour.toModules ζ).obj X.obj) (FourthRoot.kGen ζ) =
        X.obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
          (CartanDatum.typeA 1).twoRho) := by
      rw [← TiltingFour.otherEquiv_K k ζ, CartanDatum.twoRho_typeA_one]
      exact RestrictedUq.otherFunctor_obj_action (CartanDatum.typeA 1) ζ X.obj _
    rw [h]
    rfl
  rw [← h]
  refine ⟨fun h0 => by rw [h0]; rfl, fun h0 => ?_⟩
  exact ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext_ring h0)))

/-- A homomorphism of tilting modules is negligible for the proofs exactly when its official quantum
traces vanish. -/
theorem isNegligible_toTilting_map_iff
    {X Y : (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory} (f : X ⟶ Y) :
    Canon.IsNegligible ((toTilting ζ).map f) ↔
      ∀ g : Y ⟶ X, quantumGroupCategory.trace (CartanDatum.typeA 1) ζ X (f ≫ g) = 0 := by
  have := isEquivalence_toTilting (ζ := ζ)
  simp only [quantumGroupCategory.trace_comp_comm _ _ f,
    ← catTrace_toTilting_map_eq_zero_iff, Functor.map_comp]
  refine ⟨fun h g => h _, fun h g => ?_⟩
  obtain ⟨g, rfl⟩ := (toTilting ζ).map_surjective g
  exact h g

instance : (toTilting ζ).Additive :=
  have := (TiltingFour.modules_equivalence ζ).2.1
  TensorCat.additive_restrictSubcategory _ _

/-- The class of a homomorphism of tilting modules vanishes when it is officially negligible. -/
theorem functor_map_eq_zero
    {X Y : (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory}
    (f : X ⟶ Y) (hf : f ∈ (quantumGroupCategory.negligible (CartanDatum.typeA 1) ζ).hom X Y) :
    (toTilting ζ ⋙ NegligibleQuotient.functor (RankOneTilting ζ)).map f = 0 := by
  refine ((NegligibleQuotient.map_eq_map_iff ((toTilting ζ).map f) 0).2 ?_).trans
    (Functor.map_zero _ _ _)
  rw [sub_zero, isNegligible_toTilting_map_iff]
  exact quantumGroupCategory.trace_comp_eq_zero_of_mem_negligible _ ζ hf

variable (ζ) in
/-- Reading the official category of quantum `sl₂` as the quotient of the tilting modules of the
proofs by the negligible morphisms. -/
def toQuotient : quantumGroupCategory (CartanDatum.typeA 1) ζ ⥤
    NegligibleQuotient (RankOneTilting ζ) :=
  TensorIdeal.lift (quantumGroupCategory.negligible (CartanDatum.typeA 1) ζ)
    (toTilting ζ ⋙ NegligibleQuotient.functor (RankOneTilting ζ)) functor_map_eq_zero

/-- The reading of the quotient is an equivalence when the parameter is a square. -/
theorem isEquivalence_toQuotient {s : kˣ} (hs : s ^ 2 = ζ) : (toQuotient ζ).IsEquivalence := by
  have := isEquivalence_toTilting (ζ := ζ)
  refine TensorIdeal.lift_isEquivalence _ _ functor_map_eq_zero (fun {X Y} f hf => ?_)
    (fun g => ?_) fun Y => ?_
  · have h := (NegligibleQuotient.map_eq_map_iff ((toTilting ζ).map f) 0).1
      (hf.trans (Functor.map_zero _ _ _).symm)
    rw [sub_zero, isNegligible_toTilting_map_iff] at h
    refine (quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero_of_exists_zpow_eq
      (CartanDatum.typeA 1) ζ (CartanDatum.isFiniteType_typeA 1) ⟨s, ?_⟩ f).2 h
    exact (congrArg (s ^ ·) (Matrix.det_fin_one _)).trans hs
  · obtain ⟨g, rfl⟩ := (NegligibleQuotient.functor (RankOneTilting ζ)).map_surjective g
    obtain ⟨f, rfl⟩ := (toTilting ζ).map_surjective g
    exact ⟨f, rfl⟩
  · exact ⟨(toTilting ζ).objPreimage Y.as,
      ⟨(NegligibleQuotient.functor _).mapIso ((toTilting ζ).objObjPreimageIso Y.as)⟩⟩

/-- A Weyl module of small weight comes from an official indecomposable tilting module of that
highest weight. -/
theorem exists_isIndecomposableTilting {j : ℕ} (hj : j < ℓ) :
    ∃ M : (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory,
      IsIndecomposableTilting (CartanDatum.typeA 1) ζ (fun _ => (j : ℤ)) M.obj ∧
        Nonempty ((toTilting ζ).obj M ≅ weylTilting hne j hj) := by
  let M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ) :=
    { V := rankOneWeyl ζ j
      ρ := (rankOneWeyl ζ j).action.comp
        (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ).toAlgHom }
  have hM : (TiltingFour.toModules ζ).obj M = rankOneWeyl ζ j :=
    congrArg (Canon.FinDimModule.mk (rankOneWeyl ζ j).toFGModuleCat) (AlgHom.ext fun u =>
      congrArg (rankOneWeyl ζ j).action
        ((RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ).apply_symm_apply u))
  have ht := (weylTilting hne j hj).property
  refine ⟨⟨M, (tilting_iff M).2 (hM ▸ ht)⟩, ?_, ⟨ObjectProperty.isoMk _ (eqToIso hM)⟩⟩
  refine (isIndecomposableTilting_iff (CartanDatum.typeA 1) ζ M (CartanDatum.isFiniteType_typeA 1)
    fun _ => j).1 ?_
  change IsTypeOne (Canon.CartanDatum.typeA 1) ζ ((TiltingFour.toModules ζ).obj M) ∧
    IsHighestWeightTilting (Canon.CartanDatum.typeA 1) ζ ((TiltingFour.toModules ζ).obj M)
      fun _ => j
  rw [hM]
  refine ⟨ht.1, ht.2, ⟨⟨⟨rankOneTop ζ j, 0, rankOneTop_ne_zero j⟩⟩, fun p q hpq => ?_⟩,
    isGreatestWeight_weylModule Canon.CartanDatum.TypeA.isFiniteType⟩
  by_contra! h
  refine rankOneTop_ne_zero (ζ := ζ) j (Submodule.disjoint_def.1 hpq.disjoint _ ?_ ?_)
  · exact rankOneTop_mem_of_ne_bot (fun m hm => hne m (by omega)) h.1
  · exact rankOneTop_mem_of_ne_bot (fun m hm => hne m (by omega)) h.2

/-- **The classes of the Weyl modules.**  Let the parameter be a square, the quantum integers
`[1], …, [ℓ - 1]` be non-zero, and `a ≤ ℓ - 2`.  An object of the official category of quantum `sl₂`
has highest weight `a` exactly when it is read as the class of the Weyl module of weight `a`. -/
theorem hasHighestWeight_iff_nonempty_iso_weylClass {s : kˣ} (hs : s ^ 2 = ζ) (a : Fin (ℓ - 1))
    (S : quantumGroupCategory (CartanDatum.typeA 1) ζ) :
    quantumGroupCategory.HasHighestWeight (CartanDatum.typeA 1) ζ (fun _ => ((a : ℕ) : ℤ)) S ↔
      Nonempty ((toQuotient ζ).obj S ≅ weylClass hne a) := by
  have := isEquivalence_toQuotient hs
  obtain ⟨M, hM, ⟨i⟩⟩ := exists_isIndecomposableTilting hne (lt_of_lt_of_le a.2 (Nat.sub_le ℓ 1))
  have i' : (toQuotient ζ).obj ((quantumGroupCategory.functor _ ζ).obj M) ≅ weylClass hne a :=
    (NegligibleQuotient.functor _).mapIso i
  constructor
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    obtain ⟨e'⟩ := Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType
      (CartanDatum.typeA 1) ζ (CartanDatum.isFiniteType_typeA 1) hZ hM
    exact ⟨(toQuotient ζ).mapIso (e ≪≫ (quantumGroupCategory.functor _ ζ).mapIso
      (ObjectProperty.isoMk _ e')) ≪≫ i'⟩
  · rintro ⟨e⟩
    exact ⟨(quantumGroupCategory.functor _ ζ).obj M, hM,
      ⟨(toQuotient ζ).preimageIso (e ≪≫ i'.symm)⟩⟩

end Published3.Links.WeylClass
