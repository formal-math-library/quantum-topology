import Canon.InfinityCat.DerivedCategory.Sanity
import Canon.Models.SatakeTheory.GroundLinear.ScalarMultiplication

/-!
# Linear functors see the scalars

An equivalence from the derived ∞-category of a ring `A` to quasi-coherent sheaves is `k`-linear for
at most one structure of a `k`-algebra on `A`.  Over a field, the complex of vector spaces beneath a
complex of `A`-modules is a functor to the sheaves on the point.  It is linear for the structure
that gives the vector spaces and for no other: for the complex numbers not for the conjugate one.

## Main results

* `SatakeTheory.IsGroundLinear.algebra_unique`
* `SatakeTheory.exists_isGroundLinear_not`, with `SatakeTheory.exists_isGroundLinear_not_conj`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack Simplicial SSet
  HomologicalComplex

namespace SatakeTheory

/-- A chain map that multiplies by a scalar does so on homology. -/
theorem homologyMap_smul {A : Type u} [Ring A] {ι : Type*} {c : ComplexShape ι}
    {L : HomologicalComplex (ModuleCat.{u} A) c} {φ : L ⟶ L} {z : A}
    (h : ∀ i (x : L.X i), φ.f i x = z • x) (i : ι) (x : L.homology i) :
    homologyMap φ i x = z • x := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ i)).1 inferInstance x
  have hy : cyclesMap φ i y = z • y := by
    refine (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance ?_
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply, h, map_smul]
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply, hy,
    map_smul]

/-- Homology in degree zero, on fibrant complexes. -/
theorem derivedOfFibrant_comp_homologyZero (A : Type (u + 1)) [Category.{u} A] [Abelian A] :
    derivedOfFibrant A ≫ derivedHomologyZero A = nerveMap ((IsFibrantComplex A).ι ⋙
      EnrichedDGCategory.chainMapCycles A ⋙ cyclesHomologyZero A) := by
  ext n F
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f => HEq.rfl

namespace ActionTuple

/-- The scalars act on the homology in degree zero. -/
theorem homologyZero_fibrantScalars {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
    (M : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory) (c : k) (x) :
    ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ EnrichedDGCategory.chainMapCycles _ ⋙
      cyclesHomologyZero _).map (fibrantScalars M c) x = algebraMap k A c • x := by
  have e : ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ EnrichedDGCategory.chainMapCycles _ ⋙
      cyclesHomologyZero _).map (fibrantScalars M c) = homologyMap
        ((ChainComplex.cochainComplexEquivalence _).functor.map (complexScalars M.obj c)) 0 :=
    congrArg (homologyMap · 0) (CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self _)
  rw [e]
  exact homologyMap_smul (fun _ _ => rfl) 0 x

/-- A fibrant complex whose homology in degree zero is the ring. -/
theorem exists_homologyZero_iso (A : Type u) [Ring A] :
    ∃ M : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory,
      Nonempty (ModuleCat.of A A ≅ ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙
        EnrichedDGCategory.chainMapCycles _ ⋙ cyclesHomologyZero _).obj M) := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u} (ModuleCat.{u} A)
  let K := (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.down ℤ) 0).obj
    (ModuleCat.of A A)
  have := (hη K).2
  exact ⟨R.obj K, ⟨(singleObjHomologySelfIso _ 0 _).symm ≪≫ isoOfQuasiIsoAt (η.app K) 0 ≪≫
    (DerivedCategorySanity.homologyZero_iso _).some.symm⟩⟩

end ActionTuple

open ActionTuple in
attribute [local instance] uliftCategory in
/-- **An equivalence is linear for at most one algebra structure.** -/
theorem IsGroundLinear.algebra_unique {k : Type u} [CommRing k] [Algebra ℚ k] {A : Type u} [Ring A]
    {Y : Prestack k} {E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1})}
    (hE : InfinityCat.IsEquivalence E) {alg₁ alg₂ : Algebra k A}
    (h₁ : @IsGroundLinear k _ A _ alg₁ _ Y E) (h₂ : @IsGroundLinear k _ A _ alg₂ _ Y E) :
    alg₁ = alg₂ := by
  obtain ⟨M, ⟨e⟩⟩ := exists_homologyZero_iso A
  have hb := areNaturallyEquivalent_scalars h₁ h₂ M M (areNaturallyEquivalent_refl _)
  obtain ⟨hD, -, G, hG, -⟩ := hE
  have : Quasicategory (nerve (ModuleCat.{u} A)) := inferInstance
  have hG' : ∀ f : nerve (ULift.{u + 1} (SingleObj k)) ⟶
      nerve (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory,
      AreNaturallyEquivalent (f ≫ derivedOfFibrant (ModuleCat.{u} A))
        ((f ≫ derivedOfFibrant (ModuleCat.{u} A) ≫ E) ≫ G) := fun f => by
    simpa only [Category.assoc, Category.comp_id] using
      hG.comp_left (f ≫ derivedOfFibrant (ModuleCat.{u} A))
  have hb' := ((hG' _).trans ((hb.comp_right G).trans (hG' _).symm)).comp_right
    (derivedHomologyZero (ModuleCat.{u} A))
  rw [Category.assoc, Category.assoc, derivedOfFibrant_comp_homologyZero] at hb'
  let H := (IsFibrantComplex (ModuleCat.{u} A)).ι ⋙
    EnrichedDGCategory.chainMapCycles (ModuleCat.{u} A) ⋙ cyclesHomologyZero (ModuleCat.{u} A)
  obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap
    (A := orbit (@fibrantScalars k _ A _ alg₁ M) ⋙ H)
    (A' := orbit (@fibrantScalars k _ A _ alg₂ M) ⋙ H) hb'
  let s : ULift.{u + 1} (SingleObj k) := ⟨SingleObj.star k⟩
  let φ : H.obj M ⟶ H.obj M := θ.hom.app s
  let ψ : H.obj M ⟶ H.obj M := θ.inv.app s
  have hφ : ∀ y, φ (ψ y) = y := fun y =>
    congrArg (fun f : H.obj M ⟶ H.obj M => f y) (θ.inv_hom_id_app s)
  refine Algebra.algebra_ext _ _ fun c => ?_
  have h : φ (H.map (@fibrantScalars k _ A _ alg₁ M c) (ψ (e.hom (1 : A)))) =
      H.map (@fibrantScalars k _ A _ alg₂ M c) (φ (ψ (e.hom (1 : A)))) :=
    congrArg (fun f : H.obj M ⟶ H.obj M => f (ψ (e.hom (1 : A))))
      (θ.hom.naturality (X := s) (Y := s) c)
  rw [hφ, @homologyZero_fibrantScalars k _ A _ alg₂, @homologyZero_fibrantScalars k _ A _ alg₁,
    map_smul, hφ, ← map_smul, ← map_smul] at h
  simpa using (ConcreteCategory.bijective_of_isIso e.hom).1 h

/-! ### The sheaf of a complex of vector spaces -/

/-- A fibrant complex with a cycle that no element of the ring but zero carries to a boundary. -/
theorem exists_faithful_cycle (A : Type u) [Ring A] :
    ∃ (M : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory) (y : M.obj.X 0),
      M.obj.d 0 (-1) y = 0 ∧ ∀ (z : A) (w : M.obj.X 1), M.obj.d 1 0 w = z • y → z = 0 := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u} (ModuleCat.{u} A)
  let K := (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.down ℤ) 0).obj
    (ModuleCat.of A A)
  let φ : K ⟶ (R.obj K).obj := η.app K
  have : QuasiIso φ := (hη K).2
  let e : K.X 0 ≅ ModuleCat.of A A := singleObjXSelf _ 0 _
  have hd : ∀ i j (x : K.X i), K.d i j x = 0 := fun i j x => by
    rw [single_obj_d]
    rfl
  obtain ⟨-, h⟩ := (moduleCat_quasiIsoAt_iff φ 1 0 (-1) (by simp) (by simp)).1 inferInstance
  refine ⟨R.obj K, φ.f 0 (e.inv (1 : A)), ?_, fun z w hw => ?_⟩
  · exact (ConcreteCategory.congr_hom (φ.comm 0 (-1)) (e.inv (1 : A))).trans
      ((congrArg (φ.f (-1)) (hd 0 (-1) _)).trans (map_zero _))
  · obtain ⟨y, hy⟩ := h (z • e.inv (1 : A)) w (hd _ _ _)
      ((map_smul (φ.f 0).hom z _).trans hw.symm)
    have h0 : e.hom (z • e.inv (1 : A)) = 0 :=
      (congrArg e.hom (hy.trans (hd _ _ _))).trans (map_zero _)
    rw [map_smul, show e.hom (e.inv (1 : A)) = 1 from
      ConcreteCategory.congr_hom e.inv_hom_id (1 : A)] at h0
    simpa using h0

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [Ring A]

open ActionTuple in
/-- **Linearity depends on the algebra structure.**  For two structures of an algebra on a ring some
functor is linear for the first and not for the second. -/
theorem exists_isGroundLinear_not {alg₁ alg₂ : Algebra k A} (hne : alg₁ ≠ alg₂) :
    ∃ E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh (point k) : SSet.{u + 1}),
      @IsGroundLinear k _ A _ alg₁ _ _ E ∧ ¬ @IsGroundLinear k _ A _ alg₂ _ _ E := by
  obtain ⟨E, hE, hv⟩ := @exists_isGroundLinear_vectorModule k _ _ A _ alg₁
  refine ⟨E, hE, fun h₂ => hne (Algebra.algebra_ext _ _ fun c => ?_)⟩
  obtain ⟨M, y, hy, hM⟩ := exists_faithful_cycle A
  let H := (IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ @vectorComplex k _ A _ alg₁ ⋙
    semifreeHomology (groundSemifree k)
  obtain ⟨F, hF⟩ : ∃ F, nerveMap F = derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫
      underlyingEvaluation (point k) (groundPoint k) ≫ moduleHomology (groundSemifree k) :=
    ⟨_, nerveMap_functorOfNerveMap _⟩
  have hv' := hv.comp_right (moduleHomology (groundSemifree k))
  rw [Category.assoc, semifreeModule_moduleHomology] at hv'
  obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap (A := H) (A' := F) (by
    rw [hF]
    exact hv')
  have h : H.map (@fibrantScalars k _ A _ alg₁ M c) = H.map (@fibrantScalars k _ A _ alg₂ M c) := by
    rw [← cancel_mono (θ.hom.app M), θ.hom.naturality, θ.hom.naturality]
    exact congrArg (θ.hom.app M ≫ ·)
      ((@IsGroundLinear.map_eq_smul k _ _ A _ alg₁ E hE F hF M M (𝟙 M) _ c fun _ _ => rfl).trans
        (@IsGroundLinear.map_eq_smul k _ _ A _ alg₂ E h₂ F hF M M (𝟙 M) _ c fun _ _ => rfl).symm)
  have hcycle : ∀ z : A, M.obj.d 0 (-1) (z • y) = 0 := fun z =>
    (map_smul (M.obj.d 0 (-1)).hom z y).trans ((congrArg (z • ·) hy).trans (smul_zero z))
  have h' := (@map_vectorClass k _ A _ alg₁ _ _ (@complexScalars k _ A _ alg₁ M.obj c) y
    hy (hcycle _)).symm.trans
      ((congrArg (fun f => f (@vectorClass k _ A _ alg₁ M.obj y hy)) h).trans
        (@map_vectorClass k _ A _ alg₁ _ _ (@complexScalars k _ A _ alg₂ M.obj c) y hy (hcycle _)))
  obtain ⟨w, hw⟩ := @exists_d_of_vectorClass_eq k _ A _ alg₁ _ _ _ _ _ h'
  exact sub_eq_zero.1 (hM _ w (hw.trans (sub_smul _ _ y).symm))

/-- Some functor on complexes of complex vector spaces is linear for the usual scalars and not for
the conjugate ones. -/
theorem exists_isGroundLinear_not_conj :
    ∃ E : derivedInfinityCategory (ModuleCat.{0} ℂ) ⟶ (QCoh (point ℂ) : SSet.{1}),
      IsGroundLinear (k := ℂ) E ∧ ¬ @IsGroundLinear ℂ _ ℂ _ (starRingEnd ℂ).toAlgebra _ _ E :=
  exists_isGroundLinear_not fun h => by
    have := congrArg (fun a : Algebra ℂ ℂ => @algebraMap ℂ ℂ _ _ a Complex.I) h
    exact self_ne_neg.2 Complex.I_ne_zero (this.trans Complex.conj_I)

end SatakeTheory
