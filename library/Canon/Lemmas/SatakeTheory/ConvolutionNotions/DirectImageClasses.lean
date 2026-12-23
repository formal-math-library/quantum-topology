import Canon.Lemmas.LanglandsSatake.Convolution.RepresentingClasses

/-!
# Classes graded by codimension are maps to the direct image

Let `f : X ⟶ Y` be a smooth map of smooth varieties.  The families of classes `f^* W ⟶ N` graded by
codimension with shift `δ` are the maps `W ⟶ (f_* N)[-δ]` in the derived category, naturally in
`W`: on the part of relative dimension `r` the direct image is right adjoint to `f^*` shifted by
`-r`.

## Main results

* `SatakeTheory.exists_codimensionClasses_equiv`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  LanglandsSatake

namespace SatakeTheory

section Parts

universe e w w' v v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{e} C] [HasDerivedCategory.{w} C]
  {ι : Type} {V : ι → C} (b : Bicone V) (d : ι → ℤ)

/-- The components of a sum of families. -/
theorem familyPart_add {P : C} (x y : ∀ n, Abelian.Ext P b.pt n) (i : ι) :
    familyPart b d (x + y) i = familyPart b d x i + familyPart b d y i := by
  unfold familyPart
  split
  · simp [Abelian.Ext.add_comp, Abelian.Ext.add_hom, ShiftedHom.add_comp]
  · rw [add_zero]

variable {b} {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R : DerivedCategory C ⥤ DerivedCategory B} (adj : F.mapDerivedCategory ⊣ R)
  [Fintype ι] (hb : b.IsBilimit)

include adj hb in
/-- **Families with the degrees of the parts are maps to the right adjoint of the sum of the shifted
parts**, naturally. -/
theorem exists_partsClasses_equiv {K : DerivedCategory B}
    (E : R.obj (⨁ fun i => ((singleFunctor C 0).obj (V i))⟦d i⟧) ≅ K) :
    ∃ c : ∀ W : B, partsClasses b d (F.obj W) ≃+ ((singleFunctor B 0).obj W ⟶ K),
      ∀ {W W' : B} (g : W' ⟶ W) (x : partsClasses b d (F.obj W)) (y : partsClasses b d (F.obj W')),
        y.1 = gradedPre (F.map g) x.1 → c W' y = (singleFunctor B 0).map g ≫ c W x := by
  let c (W : B) : partsClasses b d (F.obj W) →+ ((singleFunctor B 0).obj W ⟶ K) :=
    AddMonoidHom.mk' (fun x => adj.homEquiv _ _ ((F.mapDerivedCategorySingleFunctor 0).hom.app W ≫
      biproduct.lift (familyPart b d x.1)) ≫ E.hom) fun x y => by
        rw [← Preadditive.add_comp, ← Adjunction.homAddEquiv_apply, ← Adjunction.homAddEquiv_apply,
          ← Adjunction.homAddEquiv_apply, ← map_add, ← Preadditive.comp_add]
        congr 3
        refine biproduct.hom_ext _ _ fun i => ?_
        rw [Preadditive.add_comp, biproduct.lift_π, biproduct.lift_π, biproduct.lift_π]
        exact familyPart_add b d x.1 y.1 i
  have hc (W : B) : Function.Bijective (c W) := by
    refine ⟨fun x y h => ?_, fun φ => ?_⟩
    · have h1 := (cancel_epi _).1 ((adj.homEquiv _ _).injective ((cancel_mono E.hom).1 h))
      exact Subtype.ext ((bijOn_familyPart d hb).injOn x.2 y.2 (funext fun i => by
        simpa using congrArg (· ≫ biproduct.π _ i) h1))
    · let g := (F.mapDerivedCategorySingleFunctor 0).inv.app W ≫
        (adj.homEquiv _ _).symm (φ ≫ E.inv)
      obtain ⟨z, hz, hzg⟩ := (bijOn_familyPart (P := F.obj W) d hb).surjOn
        (Set.mem_univ fun i => g ≫ biproduct.π _ i)
      have hg : biproduct.lift (familyPart b d z) = g := biproduct.hom_ext _ _ fun i => by
        simpa using congr_fun hzg i
      refine ⟨⟨z, hz⟩, ?_⟩
      change adj.homEquiv _ _ (_ ≫ biproduct.lift (familyPart b d z)) ≫ E.hom = φ
      rw [hg]
      simp [g]
  refine ⟨fun W => AddEquiv.ofBijective (c W) (hc W), fun {W W'} g x y h => ?_⟩
  change adj.homEquiv _ _ (_ ≫ biproduct.lift (familyPart b d y.1)) ≫ E.hom =
    _ ≫ adj.homEquiv _ _ (_ ≫ biproduct.lift (familyPart b d x.1)) ≫ E.hom
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_left, h]
  congr 2
  refine biproduct.hom_ext _ _ fun k => ?_
  have hn := (F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc g (familyPart b d x.1 k)
  simp only [Functor.comp_map] at hn
  simp [familyPart_gradedPre, hn]

end Parts

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) [Smooth f.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The families with the degrees of the parts of relative dimension are the maps
`W ⟶ (f_* N)[-δ]`. -/
theorem exists_partsClasses_directImage_equiv [Fintype {r : ℤ // relativeDimensionPart f r ≠ ⊥}]
    (δ : ℕ) (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ∃ c : ∀ W, partsClasses (partBicone (isClosed_relativeDimensionIndex f)
          (pairwise_disjoint_relativeDimensionIndex f) N) (fun r => r.1 - (δ : ℤ))
          ((transferBimodule f).sheafTensorOnSheaves.obj W) ≃+
        ((singleFunctor _ 0).obj W ⟶ ((directImage f).obj ((singleFunctor _ 0).obj N))⟦-(δ : ℤ)⟧),
      ∀ {W W' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (g : W' ⟶ W) x y,
        y.1 = gradedPre ((transferBimodule f).sheafTensorOnSheaves.map g) x.1 →
          c W' y = (singleFunctor _ 0).map g ≫ c W x := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  let adj : (transferBimodule f).sheafTensorOnSheaves ⊣ (transferBimodule f).sheafHom :=
    (transferBimodule f).sheafTensorAdjunction
  have hc : ⨆ a : {r : ℤ // relativeDimensionPart f r ≠ ⊥}, relativeDimensionPart f a.1 = ⊤ :=
    eq_top_iff.2 fun y hy => by
      obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge hy)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨r, fun e => Set.notMem_empty y
        ((TopologicalSpace.Opens.coe_bot (α := X.left)) ▸ e ▸ hr)⟩, hr⟩
  have hE := exists_kInjectiveDerived_parts_iso f (δ : ℤ)
    (κ := {r : ℤ // relativeDimensionPart f r ≠ ⊥}) (r := Subtype.val) Subtype.val_injective
    fun i hi => ⟨⟨i, hi⟩, rfl⟩
  have hb := isBilimitPartBicone (isClosed_relativeDimensionIndex f)
    (pairwise_disjoint_relativeDimensionIndex f) hc N
  have h := @exists_partsClasses_equiv _ _ _ _ _ _ _ _ (fun r => r.1 - (δ : ℤ)) _ _ _ _
    (transferBimodule f).sheafTensorOnSheaves _ _ _ _ adj.mapDerivedCategory _ hb
  exact h (hE.choose N)

/-- **The classes graded by codimension are the maps `W ⟶ (f_* N)[-δ]`** in the derived category,
naturally in `W`. -/
theorem exists_codimensionClasses_equiv [CompactSpace X.left] (δ : ℕ)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ∃ c : ∀ W, codimensionClasses f δ W N ≃+
        ((singleFunctor _ 0).obj W ⟶ ((directImage f).obj ((singleFunctor _ 0).obj N))⟦-(δ : ℤ)⟧),
      ∀ {W W' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (g : W' ⟶ W) x y,
        y.1 = gradedPre ((transferBimodule f).sheafTensorOnSheaves.map g) x.1 →
          c W' y = (singleFunctor _ 0).map g ≫ c W x := by
  let : Fintype {r : ℤ // relativeDimensionPart f r ≠ ⊥} :=
    (finite_relativeDimensionPart_ne_bot f).fintype
  have e (W : SheafOfModules.{u} (differentialOperatorSheaf Y)) (x) :=
    mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ) (M := W) (N := N) (x := x)
  have h := exists_partsClasses_directImage_equiv f δ N
  obtain ⟨c, hc⟩ := h
  refine ⟨fun W =>
    { toFun := fun x => c W ⟨x.1, (e W x.1).1 x.2⟩
      invFun := fun φ => ⟨((c W).symm φ).1, (e W _).2 ((c W).symm φ).2⟩
      left_inv := fun x => Subtype.ext (congrArg (fun z => z.1)
        ((c W).symm_apply_apply ⟨x.1, (e W x.1).1 x.2⟩))
      right_inv := fun φ => (c W).apply_symm_apply φ
      map_add' := fun x y => (c W).map_add ⟨x.1, (e W x.1).1 x.2⟩ ⟨y.1, (e W y.1).1 y.2⟩ },
    fun g x y h => hc g _ _ h⟩

end SatakeTheory

end
