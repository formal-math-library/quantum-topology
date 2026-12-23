import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.BoundedCoherent
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The derived direct image of a module with cohomology in one degree

If the direct image of the Čech complex of a quasi-coherent module has homology in one degree
only, the derived direct image of the module is that homology, placed in that degree.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_derivedPushforward_single_iso`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory SatakeTheory.RankOne.CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  {ι : Type} [LinearOrder ι] (U : ι → X.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  [Fintype ι]

/-- In degree zero on, the direct image of the Čech resolution of a module has the homology of the
direct image of its Čech complex. -/
theorem nonempty_homology_map_cechFunctor_single_iso (H : (qcProp X).FullSubcategory) (q : ℕ) :
    Nonempty ((((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj ((cechFunctor U).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj H))).homology (q : ℤ) ≅
      (FinsetComplex.complex ((qcDirectImageSystem f U).obj H)).homology q) :=
  AlternatingCech.nonempty_homology_iso_of_iso_totalOn_single (qcDirectImageSystem f U) H
    (mapCechFunctorIso f U _) q (Iso.refl _)

/-- Below degree zero the direct image of the Čech resolution of a module has no homology. -/
theorem isZero_homology_map_cechFunctor_single (H : (qcProp X).FullSubcategory) {n : ℤ}
    (hn : n < 0) :
    IsZero ((((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj ((cechFunctor U).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj H))).homology n) :=
  AlternatingCech.isZero_homology_of_iso_totalOn_single (qcDirectImageSystem f U) H
    (mapCechFunctorIso f U _) hn (Iso.refl _)

variable [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))

/-- **One cohomology sheaf.** The derived direct image of a module whose Čech complex has, after
direct image, homology in degree `g` only is that homology in degree `g`. -/
theorem nonempty_derivedPushforward_single_iso (H : (qcProp X).FullSubcategory) (g : ℕ)
    (h : ∀ q, q ≠ g →
      IsZero ((FinsetComplex.complex ((qcDirectImageSystem f U).obj H)).homology q))
    {G : (qcProp Y).FullSubcategory}
    (e : (FinsetComplex.complex ((qcDirectImageSystem f U).obj H)).homology g ≅ G) :
    Nonempty ((derivedPushforward f U hUf).obj ((DerivedCategory.singleFunctor _ 0).obj H) ≅
      (DerivedCategory.singleFunctor _ (g : ℤ)).obj G) := by
  let K : CochainComplex (qcProp Y).FullSubcategory ℤ :=
    ((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj ((cechFunctor U).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj H))
  have hK (n : ℤ) (hn : n ≠ g) : IsZero (K.homology n) := by
    by_cases h0 : n < 0
    · exact isZero_homology_map_cechFunctor_single f U H h0
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h0)
      obtain ⟨i⟩ := nonempty_homology_map_cechFunctor_single_iso f U H q
      exact (h q fun hq ↦ hn (congrArg _ hq)).of_iso i
  have : K.IsGE (g : ℤ) := (CochainComplex.isGE_iff _ _).2 fun n hn ↦ by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hK n hn.ne
  have : K.IsLE (g : ℤ) := (CochainComplex.isLE_iff _ _).2 fun n hn ↦ by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hK n hn.ne'
  obtain ⟨A, ⟨a⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Q.obj K) (g : ℤ)
  obtain ⟨i⟩ := nonempty_homology_map_cechFunctor_single_iso f U H g
  let b : A ≅ G :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ (g : ℤ)).app A).symm ≪≫
      ((DerivedCategory.homologyFunctor _ (g : ℤ)).mapIso a).symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ (g : ℤ)).app K ≪≫ i ≪≫ e
  exact ⟨(derivedPushforward f U hUf).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app H) ≪≫
    (Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
      (cechFunctor U ⋙ (qcPushforward f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (derivedPushforward f U hUf)).app _ ≪≫
    a ≪≫ (DerivedCategory.singleFunctor _ _).mapIso b⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
