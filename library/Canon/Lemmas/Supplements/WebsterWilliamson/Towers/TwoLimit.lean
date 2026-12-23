import Canon.AlgebraicGeometry.Perverse.Adic.Derived
import Canon.Lemmas.CategoryTheory.LeftAdjointGenerators
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.LevelMaps

/-!
# The constructible complexes are a 2-limit

Let `O` be the ring of integers of a finite extension of the field of `ℓ`-adic numbers. The
category of the constructible complexes with coefficients in `O` is the 2-limit of the categories of
bounded complexes of Weil sheaves of flat modules over the rings `O / ℓ ^ m` with constructible
cohomology sheaves. The transition functors are the derived tensor products with `O / ℓ ^ m`, which
are left adjoint to the restriction of scalars.

## Main definitions

* `WebsterWilliamson.Adic.derivedReduction S F E m`: the derived tensor product with `O / ℓ ^ m`.
* `WebsterWilliamson.Adic.members S F E`: the members of the constructible complexes.

## Main result

* `WebsterWilliamson.Adic.constructibleComplex_twoLimit`
-/

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated

noncomputable section

namespace CategoryTheory

/-- Isomorphisms in the 2-limit of a sequence of categories. -/
def TowerPseudoLimit.isoMk {C : ℕ → Type*} [∀ n, Category* (C n)] {F : ∀ n, C (n + 1) ⥤ C n}
    {K L : TowerPseudoLimit F} (e : ∀ n, K.obj n ≅ L.obj n)
    (h : ∀ n, (F n).map (e (n + 1)).hom ≫ (L.iso n).hom = (K.iso n).hom ≫ (e n).hom) : K ≅ L where
  hom := ⟨fun n ↦ (e n).hom, h⟩
  inv := ⟨fun n ↦ (e n).inv, fun n ↦ by
    rw [← cancel_epi ((F n).map (e (n + 1)).hom), ← Functor.map_comp_assoc, reassoc_of% h]
    simp⟩
  hom_inv_id := Hom.ext (funext fun n ↦ (e n).hom_inv_id)
  inv_hom_id := Hom.ext (funext fun n ↦ (e n).inv_hom_id)

/-- The maps that are universal. -/
theorem Functor.isIso_partialLeftAdjointHomEquiv_symm_iff {C D : Type*} [Category* C] [Category* D]
    {F : D ⥤ C} {X : F.PartialLeftAdjointSource} {Y : D} {u : X.obj ⟶ F.obj Y} :
    IsIso (F.partialLeftAdjointHomEquiv.symm u) ↔
      ∀ Z, Function.Bijective fun f : Y ⟶ Z ↦ u ≫ F.map f := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun Z ↦ ?_
  rw [← Function.Bijective.of_comp_iff' F.partialLeftAdjointHomEquiv.bijective]
  refine iff_of_eq (congrArg _ (funext fun f ↦ ?_))
  simp [partialLeftAdjointHomEquiv_symm_comp]

end CategoryTheory

namespace WebsterWilliamson.Adic

open Supplements Supplements.WebsterWilliamson Supplements.Towers FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The restriction of scalars from `O / ℓ ^ m` to `O / ℓ ^ (m + 1)` for bounded complexes of flat
modules. -/
abbrev flatInflation (m : ℕ) : (flatComplex S F E m).FullSubcategory ⥤
    DerivedCategory (reducedSheaf S F E (m + 1)).FullSubcategory :=
  (flatComplex S F E m).ι ⋙ inflation S F E m

variable {S F E} in
theorem bijective_comp_flatInflation_map {m : ℕ}
    {K : DerivedCategory (reducedSheaf S F E (m + 1)).FullSubcategory}
    {K' : (flatComplex S F E m).FullSubcategory} {u : K ⟶ (flatInflation S F E m).obj K'}
    (hu : ∀ W, TStructure.t.plus W → Function.Bijective fun f : K'.obj ⟶ W ↦
      u ≫ (inflation S F E m).map f) (L : (flatComplex S F E m).FullSubcategory) :
    Function.Bijective fun f : K' ⟶ L ↦ u ≫ (flatInflation S F E m).map f :=
  let ⟨a, _, ha, _⟩ := exists_isGE_isLE_of_boundedComplex L.property.1
  (hu L.obj ⟨a, ⟨ha.ge⟩⟩).comp ((flatComplex S F E m).fullyFaithfulι.homEquiv).bijective

variable [FiniteDimensional ℚ_[ℓ] E]

theorem flatComplex_le_leftAdjointObjIsDefined (m : ℕ) :
    flatComplex S F E (m + 1) ≤ (flatInflation S F E m).leftAdjointObjIsDefined := fun K hK ↦
  let ⟨K', u, hK', hu⟩ := exists_reduction hK
  ((flatInflation S F E m).leftAdjointObjIsDefined_iff_exists_universal K).2
    ⟨⟨K', hK'⟩, u, bijective_comp_flatInflation_map hu⟩

/-- The derived tensor product of the bounded complexes of flat modules over `O / ℓ ^ (m + 1)` with
`O / ℓ ^ m`: the left adjoint of the restriction of scalars. -/
def derivedReduction (m : ℕ) :
    (flatComplex S F E (m + 1)).FullSubcategory ⥤ (flatComplex S F E m).FullSubcategory :=
  ObjectProperty.ιOfLE (flatComplex_le_leftAdjointObjIsDefined S F E m) ⋙
    (flatInflation S F E m).partialLeftAdjoint

section

variable {S F E} {m : ℕ} {K L : (flatComplex S F E (m + 1)).FullSubcategory}
  {K' L' : (flatComplex S F E m).FullSubcategory}

variable (K K') in
/-- The maps from the derived tensor product of `K` to `K'` are the maps from `K` to `K'`. -/
def derivedReductionEquiv :
    ((derivedReduction S F E m).obj K ⟶ K') ≃ (K.obj ⟶ (inflation S F E m).obj K'.obj) :=
  (flatInflation S F E m).partialLeftAdjointHomEquiv
    (X := (ObjectProperty.ιOfLE (flatComplex_le_leftAdjointObjIsDefined S F E m)).obj K)

theorem derivedReductionEquiv_symm_comp (u : K.obj ⟶ (inflation S F E m).obj K'.obj)
    (f : K' ⟶ L') : (derivedReductionEquiv K K').symm u ≫ f =
      (derivedReductionEquiv K L').symm (u ≫ (inflation S F E m).map f.hom) :=
  (flatInflation S F E m).partialLeftAdjointHomEquiv_symm_comp
    (X := (ObjectProperty.ιOfLE (flatComplex_le_leftAdjointObjIsDefined S F E m)).obj K) u f

/-- Maps of derived tensor products. -/
theorem derivedReduction_map_comp_eq_iff {u : K.obj ⟶ (inflation S F E m).obj K'.obj}
    {v : L.obj ⟶ (inflation S F E m).obj L'.obj} {f : K ⟶ L} {g : K' ⟶ L'} :
    (derivedReduction S F E m).map f ≫ (derivedReductionEquiv L L').symm v =
      (derivedReductionEquiv K K').symm u ≫ g ↔
        f.hom ≫ v = u ≫ (inflation S F E m).map g.hom := by
  rw [derivedReductionEquiv_symm_comp, ← Equiv.apply_eq_iff_eq (derivedReductionEquiv K L').symm]
  exact iff_of_eq (congrArg (· = _) ((flatInflation S F E m).partialLeftAdjointHomEquiv_comp_symm v
    ((ObjectProperty.ιOfLE (flatComplex_le_leftAdjointObjIsDefined S F E m)).map f)))

/-- The universal maps are those that give an isomorphism with the derived tensor product. -/
theorem isIso_derivedReductionEquiv_symm {u : K.obj ⟶ (inflation S F E m).obj K'.obj} :
    IsIso ((derivedReductionEquiv K K').symm u) ↔ ∀ W, TStructure.t.plus W →
      Function.Bijective fun f : K'.obj ⟶ W ↦ u ≫ (inflation S F E m).map f := by
  have h {K' : (flatComplex S F E m).FullSubcategory}
      {u : K.obj ⟶ (inflation S F E m).obj K'.obj} : IsIso ((derivedReductionEquiv K K').symm u) ↔
        ∀ L, Function.Bijective fun f : K' ⟶ L ↦ u ≫ (flatInflation S F E m).map f :=
    Functor.isIso_partialLeftAdjointHomEquiv_symm_iff
      (X := (ObjectProperty.ιOfLE (flatComplex_le_leftAdjointObjIsDefined S F E m)).obj K)
  refine ⟨fun hu W hW ↦ ?_, fun hu ↦ h.2 (bijective_comp_flatInflation_map hu)⟩
  obtain ⟨L, v, hL, hv⟩ := exists_reduction K.property
  have := (h (K' := ⟨L, hL⟩)).2 (bijective_comp_flatInflation_map hv)
  let i := (asIso ((derivedReductionEquiv K K').symm u)).symm ≪≫
    asIso ((derivedReductionEquiv K ⟨L, hL⟩).symm v)
  refine bijective_comp_map_of_iso ((flatComplex S F E m).ι.mapIso i) (Iso.refl _)
    ((derivedReductionEquiv K _).symm.injective
      ((derivedReductionEquiv_symm_comp u i.hom).symm.trans ?_)) (hv W hW)
  simp [i]

/-- The derived tensor product of a bounded complex `P` of flat modules with `O / ℓ ^ m` is the
tensor product. -/
theorem nonempty_derivedReduction_obj_iso
    {P : CochainComplex (reducedSheaf S F E (m + 1)).FullSubcategory ℤ} {a b : ℤ}
    (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b) (hP : ∀ i, flatSheaf S F E (m + 1) (P.X i))
    (h : flatComplex S F E (m + 1) (Q.obj P)) :
    Nonempty (((derivedReduction S F E m).obj ⟨_, h⟩).obj ≅
      Q.obj (((sheafReduction S F E m).mapHomologicalComplex _).obj P)) := by
  obtain ⟨h', u, hu⟩ := flatComplex_sheafReduction ha hb hP h.2
  have := (isIso_derivedReductionEquiv_symm (K := ⟨_, h⟩) (K' := ⟨_, h'⟩)).2 hu
  exact ⟨(flatComplex S F E m).ι.mapIso (asIso ((derivedReductionEquiv ⟨_, h⟩ ⟨_, h'⟩).symm u))⟩

end

variable [S.IsAlgebraic] [NeZero (ℓ : k)]

/-- The members of the constructible complexes. -/
def members : (constructibleComplex S F E).FullSubcategory ⥤ TowerPseudoLimit
    (C := fun m ↦ (flatComplex S F E m).FullSubcategory) (derivedReduction S F E) where
  obj K :=
    { obj m := ⟨(level S F E m).obj K.obj, flatComplex_level
        ((congrFun ModuleSystem.triangEnvelope_eq K.obj).mp K.property) m⟩
      iso m := @asIso _ _ _ _
        ((derivedReductionEquiv _ _).symm ((levelTransition S F E m).app K.obj))
          (isIso_derivedReductionEquiv_symm.2 fun _ hW ↦ bijective_levelTransition
            (ModuleSystem.leftOrthogonal_of_triangEnvelope K.property) hW) }
  map f :=
    { app m := ObjectProperty.homMk ((level S F E m).map f.hom)
      comm m := derivedReduction_map_comp_eq_iff.2 ((levelTransition S F E m).naturality f.hom) }
  map_id _ := TowerPseudoLimit.Hom.ext
    (funext fun m ↦ ObjectProperty.hom_ext _ ((level S F E m).map_id _))
  map_comp _ _ := TowerPseudoLimit.Hom.ext
    (funext fun m ↦ ObjectProperty.hom_ext _ ((level S F E m).map_comp _ _))

/-- The category of the constructible complexes is the 2-limit of the categories of bounded
complexes of Weil sheaves of flat modules over the rings `O / ℓ ^ m` with constructible cohomology
sheaves, along the derived tensor products with `O / ℓ ^ m`. A triangle of constructible complexes
is distinguished, if and only if its members are. -/
theorem constructibleComplex_twoLimit :
    (members S F E).IsEquivalence ∧ ∀ Δ : Triangle (constructibleComplex S F E).FullSubcategory,
      Δ ∈ distTriang _ ↔ ∀ m,
        ((constructibleComplex S F E).ι ⋙ level S F E m).mapTriangle.obj Δ ∈ distTriang _ := by
  refine ⟨{
    faithful := ⟨fun {K L} f g h ↦ ?_⟩
    full := ⟨fun {K L} f ↦ ?_⟩
    essSurj := ⟨fun X ↦ ?_⟩ }, fun Δ ↦ ?_⟩
  · exact ObjectProperty.hom_ext _ ((existsUnique_level_map K.property L.property fun m ↦
      (levelTransition S F E m).naturality f.hom).unique (fun _ ↦ rfl)
        fun m ↦ congr((($h).app m).hom).symm)
  · obtain ⟨g, hg, -⟩ := existsUnique_level_map K.property L.property
      (f := fun m ↦ (f.app m).hom) fun m ↦ derivedReduction_map_comp_eq_iff.1 (f.comm m)
    exact ⟨ObjectProperty.homMk g,
      TowerPseudoLimit.Hom.ext (funext fun m ↦ ObjectProperty.hom_ext _ (hg m))⟩
  · obtain ⟨L, hL, i, hi⟩ := exists_constructibleComplex (K := fun m ↦ (X.obj m).obj)
      (u := fun m ↦ derivedReductionEquiv _ _ (X.iso m).hom) (fun m ↦ (X.obj m).property)
        fun m ↦ isIso_derivedReductionEquiv_symm.1 (by
          rw [Equiv.symm_apply_apply]
          infer_instance)
    refine ⟨⟨L, hL⟩, ⟨TowerPseudoLimit.isoMk (fun m ↦ (flatComplex S F E m).isoMk (i m))
      fun m ↦ ?_⟩⟩
    rw [← (derivedReductionEquiv _ _).symm_apply_apply (X.iso m).hom]
    exact derivedReduction_map_comp_eq_iff.2 (hi m)
  · exact (constructibleComplex_distTriang_iff Δ.obj₁.property Δ.obj₂.property
      Δ.obj₃.property).trans (forall_congr' fun m ↦
        distinguished_iff_of_iso ((Functor.mapTriangleCompIso _ _).symm.app Δ))

end WebsterWilliamson.Adic
