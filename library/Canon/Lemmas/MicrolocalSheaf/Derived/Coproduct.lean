import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Sums of complexes in the derived category

For a family of complexes in an abelian category with exact coproducts, a sum of
quasi-isomorphisms is a quasi-isomorphism, and a morphism in the derived category out of the sum
is the same as a family of morphisms out of the summands.
-/

universe w t v u

open CategoryTheory Limits

noncomputable section

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type t}
  [HasColimitsOfShape (Discrete ι) C] (A : ι → CochainComplex C ℤ)

/-- A family of complexes, as a complex in the category of families. -/
def familyComplex : CochainComplex (Discrete ι ⥤ C) ℤ where
  X n := Discrete.functor fun j ↦ (A j).X n
  d n m := Discrete.natTrans fun j ↦ (A j.as).d n m
  shape n m h := by ext j; exact (A j.as).shape n m h
  d_comp_d' n m l _ _ := by ext j; exact (A j.as).d_comp_d n m l

/-- A family of morphisms of complexes, as a morphism of complexes of families. -/
def familyComplexMap {B : ι → CochainComplex C ℤ} (f : ∀ j, A j ⟶ B j) :
    familyComplex A ⟶ familyComplex B where
  f n := Discrete.natTrans fun j ↦ (f j.as).f n
  comm' n m _ := by ext j; exact (f j.as).comm n m

/-- The sum of a family of complexes. -/
def sumComplex : CochainComplex C ℤ :=
  ((colim : (Discrete ι ⥤ C) ⥤ C).mapHomologicalComplex _).obj (familyComplex A)

/-- The inclusion of a summand. -/
def sumInclusion (j : ι) : A j ⟶ sumComplex A where
  f n := colimit.ι ((familyComplex A).X n) ⟨j⟩
  comm' n m _ := ι_colimMap ((familyComplex A).d n m) ⟨j⟩

variable {A}

/-- The morphism out of one degree of a sum given by morphisms out of the summands. -/
def sumDescDegree {n : ℤ} {Z : C} (f : ∀ j, (A j).X n ⟶ Z) : (sumComplex A).X n ⟶ Z :=
  colimit.desc ((familyComplex A).X n) (Cofan.mk Z f)

@[reassoc (attr := simp)]
theorem sumInclusion_f_descDegree {n : ℤ} {Z : C} (f : ∀ j, (A j).X n ⟶ Z) (j : ι) :
    (sumInclusion A j).f n ≫ sumDescDegree f = f j :=
  colimit.ι_desc _ _

theorem sumComplex_degree_hom_ext {n : ℤ} {Z : C} {f g : (sumComplex A).X n ⟶ Z}
    (h : ∀ j, (sumInclusion A j).f n ≫ f = (sumInclusion A j).f n ≫ g) : f = g :=
  colimit.hom_ext fun ⟨j⟩ ↦ h j

/-- The morphism out of a sum given by morphisms out of the summands. -/
def sumDesc {Y : CochainComplex C ℤ} (f : ∀ j, A j ⟶ Y) : sumComplex A ⟶ Y where
  f n := colimit.desc ((familyComplex A).X n) (Cofan.mk (Y.X n) fun j ↦ (f j).f n)
  comm' n m _ := colimit.hom_ext fun ⟨j⟩ ↦ by
    change _ = colimit.ι ((familyComplex A).X n) ⟨j⟩ ≫ colimMap ((familyComplex A).d n m) ≫ _
    erw [colimit.ι_desc_assoc, ι_colimMap_assoc, colimit.ι_desc]
    exact (f j).comm n m

@[reassoc (attr := simp)]
theorem sumInclusion_desc {Y : CochainComplex C ℤ} (f : ∀ j, A j ⟶ Y) (j : ι) :
    sumInclusion A j ≫ sumDesc f = f j := by
  ext n
  exact colimit.ι_desc _ _

theorem sumComplex_hom_ext {Y : CochainComplex C ℤ} {f g : sumComplex A ⟶ Y}
    (h : ∀ j, sumInclusion A j ≫ f = sumInclusion A j ≫ g) : f = g := by
  ext n
  exact colimit.hom_ext fun ⟨j⟩ ↦ congrArg (fun φ ↦ φ.f n) (h j)

/-- The sum of a family of morphisms. -/
def sumMap {B : ι → CochainComplex C ℤ} (f : ∀ j, A j ⟶ B j) : sumComplex A ⟶ sumComplex B :=
  ((colim : (Discrete ι ⥤ C) ⥤ C).mapHomologicalComplex _).map (familyComplexMap A f)

@[reassoc (attr := simp)]
theorem sumInclusion_map {B : ι → CochainComplex C ℤ} (f : ∀ j, A j ⟶ B j) (j : ι) :
    sumInclusion A j ≫ sumMap f = f j ≫ sumInclusion B j := by
  ext n
  exact ι_colimMap ((familyComplexMap A f).f n) ⟨j⟩

variable [HasExactColimitsOfShape (Discrete ι) C]

/-- A sum of quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_sumMap {B : ι → CochainComplex C ℤ} (f : ∀ j, A j ⟶ B j)
    [∀ j, QuasiIso (f j)] : QuasiIso (sumMap f) := by
  have : QuasiIso (familyComplexMap A f) := ⟨fun n ↦ by
    rw [quasiIsoAt_iff_isIso_homologyMap, NatTrans.isIso_iff_isIso_app]
    rintro ⟨j⟩
    let E := (evaluation (Discrete ι) C).obj ⟨j⟩
    let φ := (HomologicalComplex.shortComplexFunctor _ _ n).map (familyComplexMap A f)
    have h : IsIso (ShortComplex.homologyMap (E.mapShortComplex.map φ)) :=
      (quasiIsoAt_iff_isIso_homologyMap (f j) n).1 inferInstance
    change IsIso (E.map (ShortComplex.homologyMap φ))
    have := (Iso.inv_comp_eq _).2 (ShortComplex.mapHomologyIso_hom_naturality φ E)
    rw [← this]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h inferInstance)⟩
  let L : (Discrete ι ⥤ C) ⥤ C := colim
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  have h₃ : PreservesFiniteLimits L ∧ PreservesFiniteColimits L := ⟨inferInstance, inferInstance⟩
  have : L.PreservesHomology := (L.exact_tfae.out 3 2).1 h₃
  exact inferInstanceAs (QuasiIso ((L.mapHomologicalComplex _).map (familyComplexMap A f)))

end CochainComplex

namespace DerivedCategory

open CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {ι : Type t}
  [HasColimitsOfShape (Discrete ι) C] [HasExactColimitsOfShape (Discrete ι) C]
  {A : ι → CochainComplex C ℤ} {Y : CochainComplex C ℤ}

/-- A morphism of complexes that vanishes in the derived category becomes null-homotopic after
precomposition with a quasi-isomorphism. -/
theorem exists_homotopy_of_Q_map_eq_zero {X : CochainComplex C ℤ} (g : X ⟶ Y)
    (h : Q.map g = 0) :
    ∃ (X' : CochainComplex C ℤ) (s : X' ⟶ X) (_ : QuasiIso s), Nonempty (Homotopy (s ≫ g) 0) := by
  have h' : Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g) =
      Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (0 : X ⟶ Y)) := by
    rw [Functor.map_zero, Functor.map_zero]
    exact h
  obtain ⟨X', s, hs, e⟩ := (MorphismProperty.map_eq_iff_precomp Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _).1 h'
  obtain ⟨X', rfl⟩ := HomotopyCategory.quotient_obj_surjective X'
  obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff] at hs
  rw [← Functor.map_comp, ← Functor.map_comp, comp_zero] at e
  exact ⟨X', s, hs, ⟨HomotopyCategory.homotopyOfEq _ _ e⟩⟩

/-- A morphism out of a sum vanishes in the derived category if it does so on each summand. -/
theorem eq_zero_of_sumInclusion (f : Q.obj (sumComplex A) ⟶ Q.obj Y)
    (h : ∀ j, Q.map (sumInclusion A j) ≫ f = 0) : f = 0 := by
  obtain ⟨Y', g, s, hs, rfl⟩ := left_fac f
  have hg : ∀ j, Q.map (sumInclusion A j ≫ g) = 0 := fun j ↦ by
    rw [Functor.map_comp, ← cancel_mono (inv (Q.map s)), zero_comp, Category.assoc]
    exact h j
  choose A' a ha hh using fun j ↦ exists_homotopy_of_Q_map_eq_zero _ (hg j)
  have := quasiIso_sumMap a
  have hz : Q.map (sumMap a ≫ g) = 0 := by
    have H : ∀ j, Homotopy (a j ≫ sumInclusion A j ≫ g) 0 := fun j ↦ (hh j).some
    let Ht : Homotopy (sumMap a ≫ g) 0 :=
      { hom := fun n m ↦ sumDescDegree fun j ↦ (H j).hom n m
        zero := fun n m hnm ↦ sumComplex_degree_hom_ext fun j ↦ by
          rw [sumInclusion_f_descDegree, (H j).zero n m hnm, comp_zero]
        comm := fun n ↦ sumComplex_degree_hom_ext fun j ↦ by
          rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
          rw [← HomologicalComplex.comp_f, sumInclusion_map_assoc]
          simp only [Preadditive.comp_add, HomologicalComplex.zero_f,
            sumInclusion_f_descDegree_assoc, add_zero]
          rw [(sumInclusion A' j).comm_assoc, sumInclusion_f_descDegree]
          rw [(H j).comm n, dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp),
            HomologicalComplex.zero_f, add_zero] }
    exact (congrArg Qh.map (HomotopyCategory.eq_of_homotopy _ _ Ht)).trans
      (by rw [Functor.map_zero, Functor.map_zero]; rfl)
  rw [Functor.map_comp] at hz
  have : Q.map g = 0 := (cancel_epi (Q.map (sumMap a))).1 (by rw [hz, comp_zero])
  rw [this, zero_comp]

/-- A family of morphisms out of the summands gives one out of the sum. -/
theorem exists_of_sumInclusion (f : ∀ j, Q.obj (A j) ⟶ Q.obj Y) :
    ∃ φ : Q.obj (sumComplex A) ⟶ Q.obj Y, ∀ j, Q.map (sumInclusion A j) ≫ φ = f j := by
  choose A' s hs g hg using fun j ↦ right_fac (f j)
  have hq : ∀ j, QuasiIso (s j) := fun j ↦ (isIso_Q_map_iff_quasiIso C (s j)).1 (hs j)
  have := quasiIso_sumMap s
  refine ⟨inv (Q.map (sumMap s)) ≫ Q.map (sumDesc g), fun j ↦ ?_⟩
  rw [hg j]
  rw [← cancel_epi (Q.map (s j)), IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    ← sumInclusion_map, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
    sumInclusion_desc]

end DerivedCategory
