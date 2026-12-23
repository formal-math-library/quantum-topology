import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangePolynomialAt
import Canon.Lemmas.MainEquivalence.CompactValues.FlatObjects
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictionAdjoint
import Mathlib.LinearAlgebra.TensorProduct.Vanishing

/-!
# Flat algebras as modules

Along a flat map `Q → C` of semifree dg algebras the maps from the shifts of the algebra obey base
change.  So `C` is a flat object of the derived category of `Q`, and the maps from a compact object
to the value of an exact functor at `C` are combinations of those to the value at `Q`.

## Main results

* `SatakeTheory.MainEquivalence.isSemilinearBaseChange_extendScalarsHom`: base change of maps.
* `SatakeTheory.MainEquivalence.flatObjects_restrict_freeModule`: flat algebras are flat objects.
* `SatakeTheory.MainEquivalence.exists_sum_comp_map_eq_of_isFlatMap`: values at flat algebras.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat Pretriangulated

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

open TensorProduct

variable {R S M N : Type*} [CommRing R] [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {g : M →ₛₗ[φ] N}

/-- The elements of a base change are combinations of values. -/
theorem exists_sum_smul_eq (hg : g.IsSemilinearBaseChange) (x : N) :
    ∃ (n : ℕ) (s : Fin n → S) (m : Fin n → M), ∑ i, s i • g (m i) = x := by
  let := φ.toAlgebra
  obtain ⟨z, rfl⟩ := ((isSemilinearBaseChange_iff g).1 hg).2 x
  obtain ⟨n, s, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  exact ⟨n, s, m, (map_sum g.tensorLift (fun i => s i ⊗ₜ[R] m i) Finset.univ).symm⟩

/-- Along a flat map the relations between values come from relations. -/
theorem exists_relations (hg : g.IsSemilinearBaseChange) (hφ : φ.Flat) {κ : Type*} [Fintype κ]
    {s : κ → S} {m : κ → M} (h : ∑ i, s i • g (m i) = 0) :
    ∃ (n : ℕ) (a : κ → Fin n → R) (y : Fin n → S),
      (∀ i, ∑ j, φ (a i j) * y j = s i) ∧ ∀ j, ∑ i, a i j • m i = 0 := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  have h₀ : ∑ i, s i ⊗ₜ[R] m i = 0 := ((isSemilinearBaseChange_iff g).1 hg).1
    ((map_sum g.tensorLift _ _).trans (h.trans (map_zero _).symm))
  obtain ⟨n, a, y, hy, ha⟩ := vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))
    (by simpa using congrArg (TensorProduct.comm R S M) h₀)
  exact ⟨n, a, y, fun i => ((hy i).trans
    (Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _)).symm, ha⟩

end LinearMap.IsSemilinearBaseChange

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat _root_.MainEquivalence
open Triangulated.CompactThick

attribute [local instance] DivisionRing.toRatAlgebra linearModules

variable {k : Type u} [Field k] [CharZero k] {Q C : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (φ : Q.1 ⟶ C.1) (X Y : StableHomotopy (isStableCategory_moduleCategory Q))

/-- Extension of scalars is additive. -/
instance additive_extendScalars : (extendScalars φ).Additive :=
  have := isLeftAdjoint_extendScalars φ
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (extendScalars φ)
  Functor.additive_of_preservesBinaryBiproducts _

/-- Extension of scalars on maps. -/
def extendScalarsHom : (X ⟶ Y) →ₛₗ[(zeroHomologyMap φ).toRingHom]
    ((extendScalars φ).obj X ⟶ (extendScalars φ).obj Y) where
  toFun f := (extendScalars φ).map f
  map_add' _ _ := (extendScalars φ).map_add
  map_smul' r f := by
    have h : r • f = (r • 𝟙 X) ≫ f := by rw [Linear.smul_comp, Category.id_comp]
    rw [h, Functor.map_comp, extendScalars_smul_id, Linear.smul_comp, Category.id_comp]
    rfl

/-- A semifree module in the derived category. -/
abbrev derivedModule (M : SemifreeModule Q.1.obj) :
    StableHomotopy (isStableCategory_moduleCategory Q) :=
  hoObj (moduleObject Q M)

/-- The maps from the shifts of the algebra are the homology, before and after extension of
scalars. -/
theorem exists_homologyEquiv (n : ℤ) (M : SemifreeModule Q.1.obj) :
    ∃ (e : (derivedModule ((SemifreeModule.unit Q.1.obj).shift n) ⟶ derivedModule M)
        ≃ₗ[zeroHomology Q.1] M.toDGModule.homology n)
      (e' : ((extendScalars φ).obj (derivedModule ((SemifreeModule.unit Q.1.obj).shift n)) ⟶
        (extendScalars φ).obj (derivedModule M)) ≃ₗ[zeroHomology C.1]
        (M.baseChange φ.hom).toDGModule.homology n),
      ∀ f, e' ((extendScalars φ).map f) = SemifreeModule.baseChangeHomology φ M n (e f) := by
  let := hoPreadditive (isStableCategory_moduleCategory Q)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory Q)) :=
    inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory Q)))
  let := hoPreadditive (isStableCategory_moduleCategory C)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory C)) :=
    inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory C)))
  let := moduleCategoryLinear Q
  let := moduleCategoryLinear C
  let G := (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  let ε := moduleBaseChangeUnitShiftIso φ n
  let β : G.obj (SSet.hoObj (moduleObject Q M)) ≅
      (SSet.hoObj (moduleObject C (M.baseChange φ.hom)) : SSet.hoFunctor.obj (moduleCategory C)) :=
    eqToIso (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M))
  let e' := (Linear.homCongr (zeroHomology C.1) ε.symm β).trans
    (hoUnitHomologyEquiv n (M.baseChange φ.hom))
  refine ⟨hoUnitHomologyEquiv n M, e', fun f => ?_⟩
  have hend : ∀ {X Y X' Y' : SSet.hoFunctor.obj (moduleCategory C)} (hX : X = X') (hY : Y = Y')
      (g : X' ⟶ Y'), (eqToHom hX ≫ g ≫ eqToHom hY.symm) ≫ eqToHom hY = eqToHom hX ≫ g := by
    rintro X Y _ _ rfl rfl g
    simp
  have hmid : ∀ {A X X' B : SSet.hoFunctor.obj (moduleCategory C)} (hX : X = X') (p : A ⟶ X')
      (q : X' ⟶ B), (p ≫ eqToHom hX.symm) ≫ eqToHom hX ≫ q = p ≫ q := by
    rintro A X _ B rfl p q
    simp
  let U := (SemifreeModule.unit Q.1.obj).shift n
  obtain ⟨f, rfl⟩ : ∃ f', f = moduleClass (R := Q) f' := by
    obtain ⟨f', h⟩ := exists_moduleClass_eq (R := Q) (P := U) (Q := M) f
    exact ⟨f', h.symm⟩
  have hmap : G.map (moduleClass f) ≫ β.hom =
      eqToHom (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U)) ≫
        moduleClass (SemifreeModule.baseChangeHom φ.hom f) :=
    (congrArg (· ≫ β.hom) (mapHomotopyCategory_baseChange_moduleClass φ f)).trans
      (hend (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
        (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M)) _)
  have key : ε.hom ≫ G.map (moduleClass f) ≫ β.hom = moduleClass
      (SemifreeModule.toUnitShiftBaseChange n φ ≫ SemifreeModule.baseChangeHom φ.hom f) := by
    rw [hmap, ← moduleClass_comp]
    exact hmid (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
      (moduleClass (SemifreeModule.toUnitShiftBaseChange n φ))
      (moduleClass (SemifreeModule.baseChangeHom φ.hom f))
  refine (congrArg (hoUnitHomologyEquiv n _) ((Linear.homCongr_apply _ _ _ _).trans
    ((Category.assoc _ _ _).trans key))).trans ?_
  refine ((hoUnitHomologyEquiv_moduleClass n _).trans ?_).trans (congrArg
    (SemifreeModule.baseChangeHomology φ M n) (hoUnitHomologyEquiv_moduleClass n f)).symm
  refine congrArg QuotientAddGroup.mk (Subtype.ext ((DGModule.comp_apply _ _ _).trans ?_))
  exact (congrArg (SemifreeModule.baseChangeHom φ.hom f).toLinearMap
    (SemifreeModule.toUnitShiftBaseChange_gen n φ PUnit.unit)).trans
      (SemifreeModule.baseChangeHom_gen φ.hom f PUnit.unit)

variable {φ X Y}

/-- Base change of maps passes to isomorphic sources. -/
theorem isSemilinearBaseChange_extendScalarsHom_of_iso
    {X' : StableHomotopy (isStableCategory_moduleCategory Q)}
    (h : (extendScalarsHom φ X Y).IsSemilinearBaseChange) (e : X ≅ X') :
    (extendScalarsHom φ X' Y).IsSemilinearBaseChange := by
  refine h.of_equiv _ (RingHom.id _) (RingHom.id _)
    (Linear.homCongr (zeroHomology Q.1) e (Iso.refl Y)).toAddEquiv.toAddMonoidHom
    (Linear.homCongr (zeroHomology C.1) ((extendScalars φ).mapIso e)
      (Iso.refl _)).toAddEquiv.toAddMonoidHom
    Function.surjective_id (LinearEquiv.surjective _) (LinearEquiv.bijective _) (fun _ => rfl)
    (fun r m => LinearEquiv.map_smul _ r m) (fun s x => LinearEquiv.map_smul _ s x) fun m => ?_
  refine (Linear.homCongr_apply _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (extendScalars φ).map (Linear.homCongr_apply _ _ _ _).symm)
  rw [Functor.map_comp, Functor.map_comp, Iso.refl_hom, Iso.refl_hom,
    CategoryTheory.Functor.map_id]
  rfl

/-- Base change of maps to semifree modules. -/
theorem isSemilinearBaseChange_extendScalarsHom_derivedModule (hφ : IsFlatMap φ) (n : ℤ)
    (M : SemifreeModule Q.1.obj) :
    (extendScalarsHom φ (derivedModule ((SemifreeModule.unit Q.1.obj).shift n))
      (derivedModule M)).IsSemilinearBaseChange := by
  obtain ⟨e, e', he⟩ := exists_homologyEquiv φ n M
  exact (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hφ M n).of_equiv _
    (RingHom.id _) (RingHom.id _) e.symm.toAddEquiv.toAddMonoidHom
    e'.symm.toAddEquiv.toAddMonoidHom Function.surjective_id e.symm.surjective e'.symm.bijective
    (fun _ => rfl) (fun r m => e.symm.map_smul r m) (fun s x => e'.symm.map_smul s x) fun m =>
      e'.symm_apply_eq.2 ((congrArg _ (e.apply_symm_apply m)).symm.trans (he _).symm)

/-- **Flat base change of maps** from the shifts of the algebra. -/
theorem isSemilinearBaseChange_extendScalarsHom (hφ : IsFlatMap φ) (n : ℤ) :
    (extendScalarsHom φ ((freeModule Q)⟦n⟧) Y).IsSemilinearBaseChange := by
  obtain ⟨M, rfl⟩ := exists_hoObj_eq Y
  obtain ⟨ι⟩ := nonempty_shift_freeModule_iso Q n
  exact isSemilinearBaseChange_extendScalarsHom_of_iso
    (isSemilinearBaseChange_extendScalarsHom_derivedModule hφ n M) ι.symm

/-- The endomorphisms of the algebra are its scalars. -/
theorem exists_smul_id_eq (f : freeModule Q ⟶ freeModule Q) :
    ∃ r : zeroHomology Q.1, r • 𝟙 _ = f := by
  obtain ⟨r, hr⟩ := (bijective_scalarEnd_unitObject (R := Q)).2 f
  exact ⟨r, (smul_id_eq_scalarEnd r (freeModule Q)).trans hr⟩

/-- Extension of scalars carries the algebra to the algebra. -/
theorem nonempty_extendScalars_freeModule_iso (φ : Q.1 ⟶ C.1) :
    Nonempty ((extendScalars φ).obj (freeModule Q) ≅ freeModule C) := by
  obtain ⟨j⟩ := nonempty_extendScalars_shift_iso φ 0
  exact ⟨(extendScalars φ).mapIso ((shiftFunctorZero _ ℤ).symm.app _) ≪≫ j ≪≫
    (shiftFunctorZero _ ℤ).app _⟩

variable {ρ : StableHomotopy (isStableCategory_moduleCategory C) ⥤
    StableHomotopy (isStableCategory_moduleCategory Q)}

/-- **Flat algebras are flat objects.** -/
theorem flatObjects_restrict_freeModule (hφ : IsFlatMap φ) (adj : extendScalars φ ⊣ ρ) :
    flatObjects (finiteCoordinates (freeModule Q)) (ρ.obj (freeModule C)) (freeModule Q) := by
  intro n
  obtain ⟨j⟩ := nonempty_extendScalars_freeModule_iso φ
  have key (X Y) (f : X ⟶ Y) (g : Y ⟶ ρ.obj (freeModule C)) :
      (adj.homEquiv _ _).symm (f ≫ g) = (extendScalars φ).map f ≫ (adj.homEquiv _ _).symm g :=
    adj.homEquiv_naturality_left_symm f g
  have hsum {X} {κ : Type} [Fintype κ] (f : κ → (X ⟶ ρ.obj (freeModule C))) :
      (adj.homEquiv _ _).symm (∑ i, f i) = ∑ i, (adj.homEquiv _ _).symm (f i) := by
    simp only [adj.homEquiv_counit, Functor.map_sum, Preadditive.sum_comp]
  refine flatAt_of_coordinates (fun f => ?_) fun κ _ t c h => ?_
  · obtain ⟨m, s, t, hx⟩ := (isSemilinearBaseChange_extendScalarsHom hφ n).exists_sum_smul_eq
      ((adj.homEquiv _ _).symm f ≫ j.inv)
    refine ⟨Fin m, inferInstance, t, fun i => adj.homEquiv _ _ (s i • j.hom),
      (adj.homEquiv _ _).symm.injective ?_⟩
    rw [hsum]
    simp only [key, Equiv.symm_apply_apply]
    have h := congrArg (· ≫ j.hom) hx
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => Linear.comp_smul _ _ _ _ _ _
  · choose s hs using fun i => exists_smul_id_eq (j.inv ≫ (adj.homEquiv _ _).symm (c i))
    have hs' i : (adj.homEquiv _ _).symm (c i) = s i • j.hom := by
      refine (j.inv_comp_eq.1 (hs i).symm).trans ?_
      rw [Linear.comp_smul, Category.comp_id]
    obtain ⟨m, a, y, hy, ha⟩ := (isSemilinearBaseChange_extendScalarsHom hφ
      n).exists_relations hφ.flat_zeroHomologyMap (s := s) (m := t) (by
        have h' := congrArg ((adj.homEquiv _ _).symm · ≫ j.inv) h
        rw [hsum] at h'
        simp only [key, hs', Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul,
          Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
        refine h'.trans ?_
        rw [adj.homEquiv_counit, Functor.map_zero, zero_comp, zero_comp])
    refine ⟨Fin m, inferInstance, fun i l => a i l • 𝟙 _, fun l => adj.homEquiv _ _ (y l • j.hom),
      fun i => (adj.homEquiv _ _).symm.injective ?_, fun l => ?_⟩
    · rw [hsum, hs', ← hy, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [key, Equiv.symm_apply_apply, extendScalars_smul_id, Linear.smul_comp, Category.id_comp,
        smul_smul]
      rfl
    · rw [← ha l]
      exact Finset.sum_congr rfl fun i _ => by rw [Linear.comp_smul, Category.comp_id]

/-- The derived category of modules has coproducts. -/
theorem hasCoproducts_modules (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    HasCoproducts.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
  FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p)

/-- The algebra is compact. -/
theorem factorsFiniteSums_freeModule (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    have := hasCoproducts_modules R
    factorsFiniteSums.{u} (StableHomotopy (isStableCategory_moduleCategory R)) (freeModule R) := by
  have := hasCoproducts_modules R
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
  obtain ⟨i⟩ := nonempty_shift_freeModule_iso R 0
  exact (factorsFiniteSums.{u} (StableHomotopy (isStableCategory_moduleCategory R))).prop_of_iso
    (i.symm ≪≫ (shiftFunctorZero _ ℤ).app _) (factorsFiniteSums_shift_unit R 0)

/-- **Values at flat algebras**: maps from a compact object to the value of an exact functor at a
flat algebra are combinations of maps to the value at the ground algebra. -/
theorem exists_sum_comp_map_eq_of_isFlatMap (hφ : IsFlatMap φ) (adj : extendScalars φ ⊣ ρ)
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{u} D]
    (H : StableHomotopy (isStableCategory_moduleCategory Q) ⥤ D) [H.CommShift ℤ]
    [H.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) H] {P : D}
    (hP : factorsFiniteSums.{u} D P) (x : P ⟶ H.obj (ρ.obj (freeModule C))) :
    ∃ (κ : Type) (_ : Fintype κ) (m : κ → (P ⟶ H.obj (freeModule Q)))
      (c : κ → (freeModule Q ⟶ ρ.obj (freeModule C))), ∑ i, m i ≫ H.map (c i) = x := by
  have := hasCoproducts_modules Q
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_moduleCategory Q)) := by
    obtain ⟨_, hp⟩ := exists_isPresentable_moduleCategory Q
    exact locallySmall_hoFunctor hp.2.1
  exact exists_sum_comp_map_eq (factorsFiniteSums_freeModule Q)
    (fun X hX => isZero_of_forall_hom_eq_zero hX) (flatObjects_restrict_freeModule hφ adj) H hP x

end SatakeTheory.MainEquivalence

end
