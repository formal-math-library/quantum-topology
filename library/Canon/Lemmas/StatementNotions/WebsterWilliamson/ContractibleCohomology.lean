import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Descent
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HomotopyInvariance
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PointSheaf
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Topology.Homotopy.Contractible

/-!
# The cohomology of contractible spaces

Cohomology vanishes in negative degrees, and the cohomology ring of a contractible Hausdorff space
is the ring of coefficients.
-/

universe w u

open CategoryTheory Limits TopCat.Sheaf TopCat.Sheaf.Microlocal DirectSum

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear endGRing endGAlgebra

variable {k : Type u} [CommRing k]

instance : (pointSections k).Linear k where
  map_smul _ _ := rfl

instance : (pointSheaf k).Linear k := linear_of_adjunction (pointAdjunction k)

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

instance : (pointPlus k).IsGE 0 :=
  inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj
    ((pointSheaf k).obj (ModuleCat.of k k))).IsGE 0)

instance : (pointPlus k).IsLE 0 :=
  inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj
    ((pointSheaf k).obj (ModuleCat.of k k))).IsLE 0)

/-- On the point the constant sheaf has no cohomology in positive degrees. -/
theorem pointPlus_eq_zero_of_pos {n : ℕ}
    (a : ShiftedHom (pointPlus k) (pointPlus k) ((n + 1 : ℕ) : ℤ)) : a = 0 := by
  have := hasExt_of_hasDerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of PUnit.{u + 1}))
  let P := (pointSheaf k).obj (ModuleCat.of k k)
  let b : ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj P)
    ((DerivedCategory.singleFunctor _ 0).obj P) ((n + 1 : ℕ) : ℤ) := a.map DerivedCategory.Plus.ι
  have h : b = 0 := by
    obtain ⟨e, he⟩ := Abelian.Ext.homEquiv.surjective b
    rw [← he, e.eq_zero_of_projective]
    exact Abelian.Ext.zero_hom _ _ _
  apply DerivedCategory.Plus.ι.map_injective
  rw [← cancel_mono ((DerivedCategory.Plus.ι.commShiftIso ((n + 1 : ℕ) : ℤ)).hom.app
    (pointPlus k)), Functor.map_zero, zero_comp]
  exact h

/-- The endomorphisms of the constant sheaf on the point are the scalars. -/
theorem pointPlus_scalar : Function.Bijective fun r : k ↦ r • 𝟙 (pointPlus k) := by
  let S := pointSheaf k ⋙ DerivedCategory.singleFunctor _ 0
  have h₁ : (DerivedCategory.Plus.ι.map ∘ fun r : k ↦ r • 𝟙 (pointPlus k)) =
      S.map ∘ fun r ↦ r • 𝟙 (ModuleCat.of k k) := funext fun r ↦ by
    rw [Function.comp_apply, Function.comp_apply, Functor.map_smul, Functor.map_smul,
      DerivedCategory.Plus.ι.map_id, S.map_id]
    rfl
  have h₂ : Function.Bijective fun r : k ↦ r • 𝟙 (ModuleCat.of k k) := by
    refine ⟨fun r s h ↦ ?_, fun f ↦ ⟨f.hom 1, ?_⟩⟩
    · simpa using congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ f.hom 1) h
    · ext
      simp
  exact (Function.Bijective.of_comp_iff' ((Functor.FullyFaithful.ofFullyFaithful
    DerivedCategory.Plus.ι).map_bijective _ _) _).1
      (h₁ ▸ ((Functor.FullyFaithful.ofFullyFaithful S).map_bijective _ _).comp h₂)

variable {X : TopCat.{u}}

/-- On a contractible Hausdorff space the constant complexes are those of the point. -/
theorem isIso_unit_toPoint [T2Space X] [ContractibleSpace X] :
    IsIso (directImageAdjunction k (toPoint X)).unit := by
  obtain ⟨x, ⟨h⟩⟩ := id_nullhomotopic X
  refine isIso_unit_of_fibreHomotopy (s := pointMap x) rfl
    (TopCat.ofHom ⟨fun p ↦ h (p.2, p.1), by fun_prop⟩) ?_ ?_ rfl
  · ext y
    exact h.map_zero_left y
  · ext y
    exact h.map_one_left y

/-- Cohomology vanishes in negative degrees. -/
theorem cohomologyClass_eq_zero_of_neg {n : ℤ} (hn : n < 0) (a : CohomologyClass k X n) :
    a = 0 := by
  let t := DerivedCategory.Plus.TStructure.t (C := TopCat.Sheaf (ModuleCat.{u} k) X)
  have h₀ : (constantPlus k X).IsLE 0 := isLE_inverseImagePlus _ _ 0
  have h₁ : (constantPlus k X).IsGE 0 := isGE_inverseImagePlus _ _ 0
  have h₂ : ((constantPlus k X)⟦n⟧).IsGE (-n) := t.isGE_shift _ 0 n (-n)
  exact t.zero_of_isLE_of_isGE a 0 (-n) (by lia) h₀ h₂

variable (h : IsIso (directImageAdjunction k (toPoint X)).unit)

include h in
/-- A space whose constant complexes are those of the point has no cohomology in degrees other than
zero. -/
theorem cohomologyClass_eq_zero_of_ne {n : ℤ} (hn : n ≠ 0) (a : CohomologyClass k X n) : a = 0 := by
  obtain hn | hn := lt_or_gt_of_ne hn
  · exact cohomologyClass_eq_zero_of_neg hn a
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by lia⟩
  let F := inverseImagePlus k (toPoint X)
  have : F.Full := (directImageAdjunction k (toPoint X)).full_L_of_isSplitEpi_unit_app
  let e := (F.commShiftIso ((m + 1 : ℕ) : ℤ)).app (pointPlus k)
  obtain ⟨b, hb⟩ := F.map_surjective (a ≫ e.inv)
  refine ((Iso.eq_comp_inv e).1 hb).symm.trans ?_
  rw [pointPlus_eq_zero_of_pos b, F.map_zero]
  exact zero_comp

include h in
/-- The cohomology ring of a space whose constant complexes are those of the point. -/
theorem bijective_algebraMap_cohomologyRing :
    Function.Bijective (algebraMap k (CohomologyRing k X)) := by
  let F := inverseImagePlus k (toPoint X)
  have : F.Full := (directImageAdjunction k (toPoint X)).full_L_of_isSplitEpi_unit_app
  have : F.Faithful := (directImageAdjunction k (toPoint X)).faithful_L_of_mono_unit_app
  have h₁ : (fun r : k ↦ r • 𝟙 (constantPlus k X)) = F.map ∘ fun r ↦ r • 𝟙 (pointPlus k) :=
    funext fun r ↦ ((F.map_smul r _).trans (congrArg _ (F.map_id _))).symm
  have h₂ : Function.Bijective fun r : k ↦
      (ShiftedHom.mk₀ (0 : ℤ) rfl (r • 𝟙 (constantPlus k X)) : CohomologyClass k X 0) :=
    (ShiftedHom.homEquiv (0 : ℤ) rfl).bijective.comp
      (h₁ ▸ ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _).comp pointPlus_scalar)
  have h₃ (r : k) : algebraMap k (CohomologyRing k X) r = DirectSum.of (CohomologyClass k X) 0
      (ShiftedHom.mk₀ (0 : ℤ) rfl (r • 𝟙 (constantPlus k X))) :=
    DirectSum.algebraMap_apply ..
  constructor
  · intro r s hrs
    rw [h₃, h₃] at hrs
    exact h₂.1 (DirectSum.of_injective _ hrs)
  · intro x
    obtain ⟨r, hr⟩ := h₂.2 (x 0)
    refine ⟨r, ?_⟩
    rw [h₃]
    dsimp at hr
    rw [hr]
    refine DFinsupp.ext fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      exact DirectSum.of_eq_same _ _
    · rw [cohomologyClass_eq_zero_of_ne h hn (x n)]
      exact DirectSum.of_eq_of_ne _ _ _ hn

end StatementNotions.WebsterWilliamson
