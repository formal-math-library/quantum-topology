import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.CofreeSystems
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.DerivedTransition

/-!
# Complexes of families

The derived category of families of objects consists of the families of complexes.

## Main results

* `Supplements.Towers.exists_familyMember_iso`: a family of complexes comes from a complex of
  families.
* `Supplements.Towers.exists_familyMember_map_eq`: so does a family of maps.
* `Supplements.Towers.familyMember_map_injective`: a map of complexes of families is given by the
  maps of the members.
-/

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated

noncomputable section

namespace Supplements.Towers

variable {C : Type*} [Category* C] [Abelian C] (B : ℕ → ObjectProperty C)
  [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero]

/-- The `n`-th member of a family. -/
def familyMember (n : ℕ) : Family B ⥤ (B n).FullSubcategory :=
  (B n).lift (eval B n) fun W ↦ W.property ⟨n⟩

instance (n : ℕ) : (familyMember B n).Additive where

instance (n : ℕ) : PreservesFiniteLimits (familyMember B n) :=
  have : PreservesFiniteLimits (eval B n) := comp_preservesFiniteLimits _ _
  FurtherNotions.WebsterWilliamson.preservesFiniteLimits_lift _ _ _

instance (n : ℕ) : PreservesFiniteColimits (familyMember B n) :=
  have : PreservesFiniteColimits (eval B n) := comp_preservesFiniteColimits _ _
  FurtherNotions.WebsterWilliamson.preservesFiniteColimits_lift _ _ _

variable {B}

/-- The complex of families that a family of complexes gives. -/
def familyComplex (X : ∀ n, CochainComplex (B n).FullSubcategory ℤ) :
    CochainComplex (Family B) ℤ where
  X i := ⟨Discrete.functor fun n ↦ ((X n).X i).obj, fun n ↦ ((X n.as).X i).property⟩
  d i j := ObjectProperty.homMk (Discrete.natTrans fun n ↦ ((X n.as).d i j).hom)
  shape i j h := by ext n; exact congr(($((X n.as).shape i j h)).hom)
  d_comp_d' i j k _ _ := by ext n; exact congr(($((X n.as).d_comp_d i j k)).hom)

/-- A map from the complex of families. -/
def familyComplexMap {X : ∀ n, CochainComplex (B n).FullSubcategory ℤ}
    {Z : CochainComplex (Family B) ℤ}
    (f : ∀ n, X n ⟶ ((familyMember B n).mapHomologicalComplex _).obj Z) : familyComplex X ⟶ Z where
  f i := ObjectProperty.homMk (Discrete.natTrans fun n ↦ ((f n.as).f i).hom)
  comm' i j _ := by ext n; exact congr(($((f n.as).comm i j)).hom)

/-- The members of the complex of families that a family of complexes gives. -/
def familyComplexMember (X : ∀ n, CochainComplex (B n).FullSubcategory ℤ) (n : ℕ) :
    ((familyMember B n).mapHomologicalComplex _).obj (familyComplex X) ≅ X n :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun _ _ _ ↦
    (Category.id_comp _).trans (Category.comp_id _).symm

omit [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero] in
theorem map_familyComplexMap {X : ∀ n, CochainComplex (B n).FullSubcategory ℤ}
    {Z : CochainComplex (Family B) ℤ}
    (f : ∀ n, X n ⟶ ((familyMember B n).mapHomologicalComplex _).obj Z) (n : ℕ) :
    ((familyMember B n).mapHomologicalComplex _).map (familyComplexMap f) =
      (familyComplexMember X n).hom ≫ f n := by
  ext i
  exact (Category.id_comp _).symm

variable [HasDerivedCategory (Family B)] [∀ n, HasDerivedCategory (B n).FullSubcategory]

theorem isIso_of_familyMember {X Y : DerivedCategory (Family B)} (f : X ⟶ Y)
    (h : ∀ n, IsIso ((familyMember B n).mapDerivedCategory.map f)) : IsIso f := by
  refine (DerivedCategory.isIso_iff _ _).2 fun i ↦ isIso_of_eval _ fun n ↦ ?_
  have := (isIso_mapDerivedCategory_map_iff _ _).1 (h n) i
  exact inferInstanceAs (IsIso ((B n).ι.map ((familyMember B n).map _)))

theorem mapDerivedCategory_familyComplexMap {X : ∀ n, CochainComplex (B n).FullSubcategory ℤ}
    {Z : CochainComplex (Family B) ℤ}
    (f : ∀ n, X n ⟶ ((familyMember B n).mapHomologicalComplex _).obj Z) (n : ℕ) :
    (familyMember B n).mapDerivedCategory.map (Q.map (familyComplexMap f)) =
      ((familyMember B n).mapDerivedCategoryFactors.app _ ≪≫
        Q.mapIso (familyComplexMember X n)).hom ≫ Q.map (f n) ≫
          (familyMember B n).mapDerivedCategoryFactors.inv.app Z := by
  have h := (familyMember B n).mapDerivedCategoryFactors_hom_naturality (familyComplexMap f)
  rw [map_familyComplexMap, Q.map_comp] at h
  rw [← cancel_mono ((familyMember B n).mapDerivedCategoryFactors.hom.app Z)]
  refine h.trans ?_
  simp

/-- Maps between the members of two complexes of families come from a map of the derived
category. -/
theorem exists_familyMember_map_eq {X Y : DerivedCategory (Family B)}
    (f : ∀ n, (familyMember B n).mapDerivedCategory.obj X ⟶
      (familyMember B n).mapDerivedCategory.obj Y) :
    ∃ g : X ⟶ Y, ∀ n, (familyMember B n).mapDerivedCategory.map g = f n := by
  suffices h : ∀ (Z Z' : CochainComplex (Family B) ℤ)
      (f : ∀ n, (familyMember B n).mapDerivedCategory.obj (Q.obj Z) ⟶
        (familyMember B n).mapDerivedCategory.obj (Q.obj Z')),
      ∃ g : Q.obj Z ⟶ Q.obj Z', ∀ n, (familyMember B n).mapDerivedCategory.map g = f n by
    let e := Q.objObjPreimageIso X
    let e' := Q.objObjPreimageIso Y
    obtain ⟨g, hg⟩ := h _ _ fun n ↦ (familyMember B n).mapDerivedCategory.map e.hom ≫ f n ≫
      (familyMember B n).mapDerivedCategory.map e'.inv
    exact ⟨e.inv ≫ g ≫ e'.hom, fun n ↦ by simp [hg]⟩
  intro Z Z' f
  choose V s hs g hg using fun n ↦ right_fac ((familyMember B n).mapDerivedCategoryFactors.inv.app Z
    ≫ f n ≫ (familyMember B n).mapDerivedCategoryFactors.hom.app Z')
  have hs' : IsIso (Q.map (familyComplexMap s)) := isIso_of_familyMember _ fun n ↦ by
    have := hs n
    rw [mapDerivedCategory_familyComplexMap]
    infer_instance
  refine ⟨inv (Q.map (familyComplexMap s)) ≫ Q.map (familyComplexMap g), fun n ↦ ?_⟩
  have := hs n
  have hg' := (IsIso.inv_comp_eq _).1 (hg n).symm
  rw [Functor.map_comp, Functor.map_inv, IsIso.inv_comp_eq, mapDerivedCategory_familyComplexMap,
    mapDerivedCategory_familyComplexMap, hg']
  simp

/-- A map between two complexes of families is zero in the derived category, if it is so on all
members. -/
theorem eq_zero_of_familyMember {X Y : DerivedCategory (Family B)} {f : X ⟶ Y}
    (h : ∀ n, (familyMember B n).mapDerivedCategory.map f = 0) : f = 0 := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hg (n : ℕ) : IsSplitMono ((familyMember B n).mapDerivedCategory.map g) :=
    have : Mono ((familyMember B n).mapDerivedCategory.map g) :=
      Triangle.mono₂ _ ((familyMember B n).mapDerivedCategory.map_distinguished _ hT) (h n)
    isSplitMono_of_mono _
  obtain ⟨r, hr⟩ := exists_familyMember_map_eq fun n ↦
    retraction ((familyMember B n).mapDerivedCategory.map g)
  have : IsIso (g ≫ r) := isIso_of_familyMember _ fun n ↦ by
    rw [Functor.map_comp, hr, IsSplitMono.id]
    infer_instance
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  rw [← cancel_mono (g ≫ r), reassoc_of% hfg, zero_comp, zero_comp]

theorem familyMember_map_injective {X Y : DerivedCategory (Family B)} {f g : X ⟶ Y}
    (h : ∀ n, (familyMember B n).mapDerivedCategory.map f =
      (familyMember B n).mapDerivedCategory.map g) : f = g :=
  sub_eq_zero.1 (eq_zero_of_familyMember fun n ↦ by rw [Functor.map_sub, h, sub_self])

/-- Complexes in the classes are the members of a complex of families. -/
theorem exists_familyMember_iso (K : ∀ n, DerivedCategory (B n).FullSubcategory) :
    ∃ X : DerivedCategory (Family B), ∀ n,
      Nonempty ((familyMember B n).mapDerivedCategory.obj X ≅ K n) :=
  ⟨Q.obj (familyComplex fun n ↦ Q.objPreimage (K n)), fun n ↦
    ⟨(familyMember B n).mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso (familyComplexMember _ n) ≪≫
      Q.objObjPreimageIso (K n)⟩⟩

end Supplements.Towers
