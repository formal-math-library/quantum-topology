import Canon.Lemmas.MainEquivalence.Covectors.Proofs.LineTwist

/-!
# Invertible crystals near a prime of a smooth algebra

An invertible crystal on a smooth affine scheme has the structure sheaf as value at the universal
point of a principal open set around each prime, up to a shift. There tensoring with it changes the
modules of crystals by an endomorphism of the operators that keeps functions.

## Main definition and results

* `SatakeTheory.CoarseFunctor.Joint.exists_shift_hasUnitValue_away`: values.
* `SatakeTheory.CoarseFunctor.Joint.moduleAlong`: modules of inverse images.
* `SatakeTheory.CoarseFunctor.Joint.exists_restrictScalars_iso_of_hasUnitValue`: modules of tensor
  products.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet Opposite
open DerivedGeometry DerivedGeometry.SmoothCrystals
open DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.MainEquivalence

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B]

/-- **Along a map of smooth algebras values at universal points change by base change.** -/
theorem nonempty_value_universalDGPoint_iso (f : A →ₐ[k] B) :
    Nonempty (algHomPullback (deRhamSpec k) f ⋙ valueFunctor (universalDGPoint_algebra k B) ≅
      valueFunctor (universalDGPoint_algebra k A) ⋙
        (hoFunctor.map (moduleCategoryBaseChange (modelMap f))).toFunctor) := by
  obtain ⟨z, e, rfl, -, he⟩ := exists_edge_universalDGPoint f
  exact nonempty_valueFunctor_square _ (universalDGPoint_algebra k A) (universalDGPoint_algebra k B)
    e he

/-- Flat restrictions of a sheaf that is connective after base change are connective. -/
theorem homologyVanishes_universalDGPoint {f : A →ₐ[k] B} (hf : f.toRingHom.Flat)
    {a : CommDGAlgCat.zeroHomology (PointModels.standard k A).universalAlg.1}
    (ha : IsUnit (f (PointModels.zeroHomologyAug (Q := PointModels.standard k A) a)))
    {q : (QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
    (hq : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ : (PointModels.standard k A).universalAlg.1 ⟶ S.1), CommDGAlgCat.IsFlatMap φ →
        IsUnit (CommDGAlgCat.zeroHomologyMap φ a) →
          ((moduleOf _ ((Prestack.pointValue (universalDGPoint_algebra k A)).app _
            q)).baseChange φ.hom).toDGModule.HomologyVanishes m) :
    (moduleOf _ ((Prestack.pointValue (universalDGPoint_algebra k B)).app _
      ((underlyingPullback ((deRhamSpec k).map (CommAlgCat.ofHom f).op)).app _
        q))).toDGModule.HomologyVanishes m := by
  obtain ⟨j⟩ := nonempty_value_universalDGPoint_iso f
  obtain ⟨M, hM⟩ :=
    exists_eq_moduleObject ((Prestack.pointValue (universalDGPoint_algebra k A)).app _ q)
  refine homologyVanishes_moduleOf_of_iso (j.app (hoObj q) ≪≫ eqToIso (congrArg hoObj
    ((congrArg _ hM).trans (moduleCategoryBaseChange_moduleObject _ M)))).symm ?_
  have h' := hq _ (modelMap f) (isFlatMap_resolutionMap_degreeZero (CommAlgCat.ofHom f) hf)
    ((isUnit_zeroHomologyMap_modelMap_iff _).2 ha)
  rw [hM, moduleOf_moduleObject] at h'
  rwa [moduleOf_moduleObject]

/-- **Near each prime an invertible crystal is trivial**, up to a shift. -/
theorem exists_shift_hasUnitValue_away (p : Ideal A) [hp : p.IsPrime]
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} (hc : IsUnit c) :
    ∃ (i : ℤ) (q : (QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌),
      Nonempty (tensorClass c ≅ shiftFunctor (StableHomotopy (isStableCategory_qcoh _)) i ⋙
        tensorClass (sheafClass q)) ∧
      ∃ b ∉ p, ∃ (_ : Algebra.Smooth k (Localization.Away b)) (n : ℕ)
        (_ : CoordinateSystem k (Localization.Away b) (Fin n)),
        HasUnitValue (universalDGPoint_algebra k (Localization.Away b))
          ((algHomPullback (deRhamSpec k) (IsScalarTower.toAlgHom k A (Localization.Away b))).obj
            (hoObj q)) := by
  have hR : ∀ n ≠ 0, Subsingleton ((PointModels.standard k A).universalAlg.1.homologyModule n) :=
    fun n hn => subsingleton_homologyModule_resolvedObj (CommAlgCat.of k A) hn
  have smooth (b : A) : Algebra.Smooth k (Localization.Away b) := by
    have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away b) (.powers b)
    have : Algebra.Smooth A (Localization.Away b) :=
      ⟨inferInstance, IsLocalization.Away.finitePresentation b⟩
    exact Algebra.Smooth.comp k A (Localization.Away b)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
  let e (C : Type u) [CommRing C] [Algebra k C] [Algebra.Smooth k C] :=
    PointModels.zeroHomologyEquiv (PointModels.isResolved_standard k C)
  have : IsNoetherianRing (PointModels.standard k A).universalAlg.1.zeroHomology :=
    isNoetherianRing_of_ringEquiv _ (e A).symm
  obtain ⟨i, q, q', h, ht, a, ha, hq⟩ := exists_shift_forall_connective
    (universalDGPoint_algebra k A) hR (p.comap (e A)) hc
  refine ⟨i, q, ht, ?_⟩
  let g : A := e A a
  have hg : g ∉ p := ha
  let B := Localization.Away g
  have := smooth g
  let f : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  have hf : f.toRingHom.Flat := RingHom.flat_algebraMap_iff.2 (IsLocalization.flat B (.powers g))
  let R (s : (QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌) :=
    (underlyingPullback ((deRhamSpec k).map (CommAlgCat.ofHom f).op)).app _ s
  have conn (s) (hs : s ∈ ({q, q'} : Set ((QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k A))) :
      SSet.{u + 1}) _⦋0⦌))) (i) (hi : i < 0) :
      (moduleOf _ ((Prestack.pointValue (universalDGPoint_algebra k B)).app _
        (R s))).toDGModule.HomologyVanishes i :=
    homologyVanishes_universalDGPoint hf (IsLocalization.Away.algebraMap_isUnit g)
      fun S φ hφ hu => hq S φ hφ hu s hs i hi
  let F := (deRhamSpec k).map (CommAlgCat.ofHom f).op
  have h₁ : sheafClass (R q) * sheafClass (R q') = 1 :=
    (congrArg₂ (· * ·) (pullbackClass_sheafClass F q) (pullbackClass_sheafClass F q')).symm.trans
      ((map_mul (pullbackClass F) _ _).symm.trans ((congrArg _ h).trans (map_one _)))
  have hd : Disjoint (Submonoid.powers g : Set A) (p : Set A) :=
    Set.disjoint_left.2 (by
      rintro _ ⟨n, rfl⟩ h
      exact hg (hp.mem_of_pow_mem n h))
  have : (p.map (algebraMap A B)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers g) B p hp hd
  obtain ⟨a₁, ha₁, h₂⟩ := exists_forall_value_iso_unit (universalDGPoint_algebra k B) h₁
    (conn q (.inl rfl)) (conn q' (.inr rfl)) ((p.map (algebraMap A B)).comap (e B))
  obtain ⟨n, a₀, h₃⟩ := IsLocalization.Away.surj g (e B a₁)
  have hu : IsUnit (algebraMap A B g ^ n) := (IsLocalization.Away.algebraMap_isUnit g).pow n
  have h₄ : a₀ ∉ p := fun h₄ => ha₁ ((Ideal.mul_unit_mem_iff_mem (p.map (algebraMap A B)) hu).1
    (h₃ ▸ Ideal.mem_map_of_mem (algebraMap A B) h₄))
  obtain ⟨f₀, hf₀, hc₀⟩ := SatakeTheory.CoarseFunctor.Presentation.exists_mul_coordinates (k := k) p
    (g * a₀)
  let b := f₀ * (g * a₀)
  obtain ⟨d, ⟨c₀⟩⟩ := hc₀ (Localization.Away b)
  have := smooth b
  refine ⟨b, fun hb => ?_, this, d, c₀, ?_⟩
  · exact (hp.mem_or_mem hb).elim hf₀ fun hb => (hp.mem_or_mem hb).elim hg h₄
  have hb := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hb
  let f₁ : B →ₐ[k] Localization.Away b := IsLocalization.liftAlgHom (M := Submonoid.powers g)
    (f := IsScalarTower.toAlgHom k A (Localization.Away b)) (fun ⟨_, n, hn⟩ => by
      subst hn
      rw [map_pow]
      exact hb.2.1.pow n)
  have hf₁ (x : A) : f₁ (algebraMap A B x) = algebraMap A (Localization.Away b) x :=
    IsLocalization.lift_eq _ x
  have h₅ : IsUnit (f₁ (e B a₁)) := by
    refine isUnit_of_mul_isUnit_left (y := f₁ (algebraMap A B g ^ n)) ?_
    rw [← map_mul, h₃, hf₁]
    exact hb.2.2
  obtain ⟨j⟩ := nonempty_value_universalDGPoint_iso f₁
  obtain ⟨l⟩ := h₂ _ (modelMap f₁) ((isUnit_zeroHomologyMap_modelMap_iff _).2 h₅)
  have hff : IsScalarTower.toAlgHom k A (Localization.Away b) = f₁.comp f :=
    AlgHom.ext fun x => (hf₁ x).symm
  rw [hff, algHomPullback_comp]
  exact ⟨j.app (hoObj (R q)) ≪≫ l ≪≫ unitShiftZeroIso⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The module over the operators of an inverse image along a map of algebras. -/
abbrev moduleAlong (f : A →ₐ[k] B) :
    StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (CommAlgCat.of k A)))) ⥤
      ModuleCat.{u} (differentialOperators k B) :=
  algHomPullback (deRhamSpec k) f ⋙ affineModule k B

/-- Squares of functors compose. -/
theorem nonempty_iso_comp_of_squares {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {T : C ⥤ C} {F : C ⥤ D} {T' : D ⥤ D} {M : D ⥤ E} {R : E ⥤ E} (j : T ⋙ F ≅ F ⋙ T')
    (e : T' ⋙ M ≅ M ⋙ R) : Nonempty (T ⋙ F ⋙ M ≅ (F ⋙ M) ⋙ R) :=
  ⟨Functor.isoWhiskerRight j M ≪≫ Functor.isoWhiskerLeft F e⟩

/-- A square of functors and a factorisation, at an object. -/
theorem nonempty_obj_iso_of_factors {C E : Type*} [Category* C] [Category* E]
    {T T' S : C ⥤ C} {M : C ⥤ E} {R : E ⥤ E} (θ : T ≅ S ⋙ T') (e : T' ⋙ M ≅ M ⋙ R) (X : C) :
    Nonempty (M.obj (T.obj X) ≅ R.obj (M.obj (S.obj X))) :=
  ⟨M.mapIso (θ.app X) ≪≫ e.app (S.obj X)⟩

omit [Algebra.Smooth k A] in
/-- Modules along a map of tensor products with a sheaf whose value is the algebra. -/
theorem exists_restrictScalars_iso_of_hasUnitValue (f : A →ₐ[k] B) {n : ℕ}
    (c₀ : CoordinateSystem k B (Fin n))
    {q : (QCoh ((deRhamSpec k).obj (op (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌}
    (hq : HasUnitValue (universalDGPoint_algebra k B)
      ((algHomPullback (deRhamSpec k) f).obj (hoObj q))) :
    ∃ σ : differentialOperators k B →+* differentialOperators k B,
      (∀ r, σ (mulOperator r) = mulOperator r) ∧ Nonempty (tensorClass (sheafClass q) ⋙
        moduleAlong f ≅ moduleAlong f ⋙ ModuleCat.restrictScalars σ) := by
  obtain ⟨σ, hσ, ⟨e⟩⟩ := exists_restrictScalars_iso_affineModule c₀
    (q := (underlyingPullback ((deRhamSpec k).map (CommAlgCat.ofHom f).op)).app _ q) hq
  obtain ⟨j⟩ := nonempty_tensorClass_comp_sheafPullback_iso
    ((deRhamSpec k).map (CommAlgCat.ofHom f).op) (sheafClass q)
  rw [pullbackClass_sheafClass] at j
  exact ⟨σ, hσ, nonempty_iso_comp_of_squares j e⟩

end SatakeTheory.CoarseFunctor.Joint

end
