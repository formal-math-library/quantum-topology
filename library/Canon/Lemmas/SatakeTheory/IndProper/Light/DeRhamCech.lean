/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.Algebra.Homology.KInjectiveQuasiIso
import Canon.Lemmas.Algebra.Homology.MapExtend
import Canon.Lemmas.Algebra.Homology.TotalColumns
import Canon.Lemmas.Algebra.Homology.Totalisation
import Canon.Lemmas.CategoryTheory.ExtResolutionHomology
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.DeRham.DeRhamFunctor
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechDirectImage
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# The Čech–de Rham complex, cheaply in the kernel

A resolution of `O_X` by modules whose sheaves of forms have no higher cohomology computes
`Ext^m(O_X, O_X)` by the total complex of its global forms; for a smooth separated scheme the Čech
resolution of a finite affine cover is one.  The comparisons of quasi-isomorphisms are made for
arbitrary preadditive categories and functors, so that the kernel does not unfold the sheaves.

## Main results

* `SatakeTheory.DeRham.nonempty_ext_linearEquiv_homology`
* `SatakeTheory.DeRham.nonempty_ext_linearEquiv_cech`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open CategoryTheory.Abelian

namespace SatakeTheory.DeRham

open ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Generic

-- `A` is only preadditive, so that the kernel meets one path to the additive structure of modules
variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]

/-- A composite with a functor of an acyclic class carries quasi-isomorphisms to such. -/
theorem quasiIso_map_comp_acyclic {B' D : Type*} [Category B'] [Abelian B'] [Category D]
    [Abelian D] (G : A ⥤ B) (H : B ⥤ B') [G.Additive] [H.Additive] [CategoryWithHomology A]
    [(G ⋙ H).PreservesHomology]
    (S : B' ⥤ D) [S.Additive] [PreservesFiniteLimits S] [(G ⋙ H ⋙ S).Additive]
    {P : ObjectProperty B'} (hS : S.IsAcyclicClass P)
    {C L : CochainComplex A ℤ} (φ : C ⟶ L) [QuasiIso φ] [C.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (hC : ∀ n, P (H.obj (G.obj (C.X n)))) (hL : ∀ n, P (H.obj (G.obj (L.X n)))) :
    QuasiIso (((G ⋙ H ⋙ S).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) :=
  hS.quasiIso_map (((G ⋙ H).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) 0 0 hC hL

/-- Totalisation carries a morphism of bounded below complexes to a quasi-isomorphism when every
degree of the complex-valued functor does. -/
theorem quasiIso_totalisation_map {R : Type u} [Ring R]
    (Φ : A ⥤ CochainComplex (ModuleCat.{u} R) ℤ) [Φ.Additive]
    (hΦ : ∀ M q, q < 0 → IsZero ((Φ.obj M).X q))
    {C L : CochainComplex A ℤ} (φ : C ⟶ L) [C.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (h : ∀ j : ℕ, ∃ (G : A ⥤ ModuleCat.{u} R) (_ : G.Additive)
      (_ : Φ ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) (j : ℤ) ≅ G),
      QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) :
    QuasiIso ((HomologicalComplex₂.totalisation Φ).map φ) := by
  let ψ := (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map φ
  have hzero : ∀ (M : CochainComplex A ℤ) [M.IsStrictlyGE 0] (p q : ℤ), q < 0 →
      IsZero (((HomologicalComplex₂.flip
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).X p).X q) :=
    fun M _ p q hq => (HomologicalComplex.eval _ (ComplexShape.up ℤ) p).map_isZero
      (Φ.map_isZero (M.isZero_of_isStrictlyGE 0 q hq))
  have hflip : QuasiIso (HomologicalComplex₂.total.map (HomologicalComplex₂.flipMap ψ)
      (ComplexShape.up ℤ)) := by
    refine HomologicalComplex₂.quasiIso_total_map_of_columns_bounded_below _ 0 (hzero C) (hzero L)
      fun q => ?_
    change QuasiIso (((Φ ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) q).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ)
    rcases lt_or_ge q 0 with hq | hq
    · refine ⟨fun n => ?_⟩
      rw [quasiIsoAt_iff_exactAt]
      all_goals exact ShortComplex.exact_of_isZero_X₂ _ (hΦ _ _ hq)
    · lift q to ℕ using hq
      obtain ⟨G, _, i, hi⟩ := h q
      let e := NatIso.mapHomologicalComplex i (ComplexShape.up ℤ)
      exact (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (e.app C) (e.app L) (e.hom.naturality φ).symm)).2 hi
  change QuasiIso (HomologicalComplex₂.total.map ψ (ComplexShape.up ℤ))
  rw [show HomologicalComplex₂.total.map ψ (ComplexShape.up ℤ) =
      (HomologicalComplex₂.totalFlipIso _ (ComplexShape.up ℤ)).inv ≫
      HomologicalComplex₂.total.map (HomologicalComplex₂.flipMap ψ) (ComplexShape.up ℤ) ≫
        (HomologicalComplex₂.totalFlipIso _ (ComplexShape.up ℤ)).hom by
    rw [HomologicalComplex₂.totalFlipIso_hom_naturality, Iso.inv_hom_id_assoc]]
  infer_instance

end Generic

variable [CharZero k] [Smooth X.hom]
  {C L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}

/-- Complexes of injective modules have acyclic forms. -/
theorem isAcyclicOn_forms_of_injective (hL : ∀ n, Injective (L.X n)) (j : ℕ) (n : ℤ) :
    ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj (L.X n))).IsAcyclicOn ⊤ :=
  (isFlasque_relativeForms
    (haveI := hL n; isFlasque_forgetAction_of_injective (L.X n))).isAcyclicOn ⊤

/-- The global forms of one degree carry quasi-isomorphisms of complexes with acyclic forms to
quasi-isomorphisms. -/
theorem quasiIso_globalForms_map (φ : C ⟶ L) [QuasiIso φ] [C.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (hC : ∀ (j : ℕ) (n : ℤ),
      ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj (C.X n))).IsAcyclicOn ⊤)
    (hL : ∀ (j : ℕ) (n : ℤ),
      ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj (L.X n))).IsAcyclicOn ⊤) (j : ℕ) :
    QuasiIso (((globalForms X j).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  have : (forgetAction X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have : (forgetAction X ⋙ relativeForms (𝟙 X) j).PreservesHomology :=
    haveI := preservesHomology_relativeForms_id (X := X) (i := j)
    Functor.preservesHomology_comp _ _
  have := Scheme.Modules.sectionsFunctor_additive (A := CommRingCat.of k) (structureMap X)
  have := Scheme.Modules.sectionsFunctor_preservesFiniteLimits (A := CommRingCat.of k)
    (structureMap X)
  exact quasiIso_map_comp_acyclic (forgetAction X) (relativeForms (𝟙 X) j)
    (Scheme.Modules.sectionsFunctor (A := CommRingCat.of k) (structureMap X))
    (Scheme.Modules.isAcyclicClass_isAcyclicOn_top (A := CommRingCat.of k) (structureMap X))
    φ (hC j) (hL j)

/-- The total complex of global forms carries quasi-isomorphisms of bounded below complexes with
acyclic forms to quasi-isomorphisms. -/
theorem quasiIso_globalDeRham_map (φ : C ⟶ L) [QuasiIso φ] [C.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (hC : ∀ (j : ℕ) (n : ℤ),
      ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj (C.X n))).IsAcyclicOn ⊤)
    (hL : ∀ (j : ℕ) (n : ℤ),
      ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj (L.X n))).IsAcyclicOn ⊤) :
    QuasiIso ((HomologicalComplex₂.totalisation (formsFunctorInt X)).map φ) :=
  quasiIso_totalisation_map (formsFunctorInt X) (fun M _ hq => isZero_formsFunctorInt_X X M hq) φ
    fun j => ⟨globalForms X j, inferInstance, formsFunctorIntEvalIso X j,
      quasiIso_globalForms_map φ hC hL j⟩

/-- On a bounded below complex of injective modules the augmentation by the maps out of `O_X`
totalises to a quasi-isomorphism. -/
theorem quasiIso_totalisationMap_homToFormsFunctor (hL : ∀ n, Injective (L.X n)) :
    QuasiIso ((HomologicalComplex₂.totalisationMap (homToFormsFunctor X)).app L) :=
  HomologicalComplex₂.quasiIso_total_map_of_columns_bounded_below _ 0
    (fun _ q hq => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ q hq.ne)
    (fun _ _ hq => isZero_formsFunctorInt_X X _ hq)
    fun p => haveI := hL p; quasiIso_homToFormsFunctor (L.X p)

attribute [local instance] hasExt_differentialOperatorSheaf

/-- **De Rham cohomology is computed by the global forms with values in a resolution with acyclic
forms.** -/
theorem nonempty_ext_linearEquiv_homology [C.IsStrictlyGE 0]
    (ι : (CochainComplex.singleFunctor _ 0).obj (structureModule X) ⟶ C) [QuasiIso ι]
    (hC : ∀ (j : ℕ) (n : ℤ),
      ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj (C.X n))).IsAcyclicOn ⊤) (m : ℕ) :
    Nonempty (Ext (structureModule X) (structureModule X) m ≃ₗ[k]
      ((HomologicalComplex₂.totalisation (formsFunctorInt X)).obj C).homology (m : ℤ)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  have := SheafOfModules.isGrothendieckAbelian.{u} (differentialOperatorSheaf X)
  let R : InjectiveResolution (structureModule X) := InjectiveResolution.of _
  have := CochainComplex.isKInjective_of_injective R.cochainComplex 0
  obtain ⟨φ, hφ⟩ := CochainComplex.exists_quasiIso_of_isKInjective ι R.ι'
  have h₁ := quasiIso_globalDeRham_map φ hC (isAcyclicOn_forms_of_injective fun _ => inferInstance)
  have h₂ := quasiIso_totalisationMap_homToFormsFunctor (L := R.cochainComplex)
    fun _ => inferInstance
  obtain ⟨e, he⟩ := R.exists_homologyExtEquiv k (X := structureModule X) m
  let F := (linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
    (op (structureModule X))
  let i₁ : (R.homComplex k (structureModule X)).homology m ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex).homology (m : ℤ) :=
    (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat rfl).symm ≪≫
      (HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendIso F R.cocomplex
        ComplexShape.embeddingUpNat) _).symm
  let i₂ : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex).homology (m : ℤ) ≅
      ((HomologicalComplex₂.totalisation (formsFunctorInt X)).obj C).homology (m : ℤ) :=
    (HomologicalComplex.homologyMapIso
      ((HomologicalComplex₂.totalisationSingleIso F).app R.cochainComplex) _).symm ≪≫
    isoOfQuasiIsoAt ((HomologicalComplex₂.totalisationMap (homToFormsFunctor X)).app
      R.cochainComplex) _ ≪≫
        (isoOfQuasiIsoAt ((HomologicalComplex₂.totalisation (formsFunctorInt X)).map φ) _).symm
  exact ⟨(LinearEquiv.ofBijective e he).symm ≪≫ₗ (i₁ ≪≫ i₂).toLinearEquiv⟩

section Cech

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsSeparated X.hom] {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → X.left.Opens}

/-- The forms with values in the Čech resolution of `O_X` have no higher cohomology. -/
theorem isAcyclicOn_forms_cech (haff : ∀ i, IsAffineOpen (U i)) :
    ∀ (j : ℕ) (n : ℤ), ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj
      ((cechPlus U (structureModule X)).obj.X n))).IsAcyclicOn ⊤ := by
  intro j n
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec (structureMap X)
  let G := forgetAction X ⋙ relativeForms (𝟙 X) j
  change (G.obj ((cechPlus U (structureModule X)).obj.X n)).IsAcyclicOn ⊤
  by_cases hn : ∃ l : ℕ, (l : ℤ) = n
  · obtain ⟨l, hl⟩ := hn
    refine Scheme.Modules.IsAcyclicOn.of_iso
      (G.mapIso ((cech U (structureModule X)).extendXIso ComplexShape.embeddingUpNat hl).symm) ?_
    refine Scheme.Modules.IsAcyclicOn.of_iso (PreservesProduct.iso G
      (fun s : FinsetComplex.Simplex κ l => (cechSys U (structureModule X)).obj s.1)).symm
      (Scheme.Modules.isAcyclicOn_pi fun s => ?_)
    have hs : IsAffineOpen (s.1.inf U) :=
      Scheme.Modules.isAffineOpen_finsetInf haff (Finset.card_pos.mp (by have := s.2; omega))
    refine Scheme.Modules.IsAcyclicOn.of_iso
      (relativeFormsExtendIso (s.1.inf U) (structureModule X) j).symm ?_
    have := (coherent_relativeForms (i := j)
      (coherent_forgetAction_structureModule (X := X))).isQuasicoherent
    exact Scheme.Modules.isAcyclicOn_extendOpen hs _ (by simpa using hs)
  · exact Scheme.Modules.isAcyclicOn_of_isZero (G.map_isZero
      ((cech U (structureModule X)).isZero_extend_X ComplexShape.embeddingUpNat n
        fun l hl => hn ⟨l, hl⟩)) ⊤

attribute [local instance] hasExt_differentialOperatorSheaf

/-- **De Rham cohomology is the cohomology of the total Čech–de Rham complex.** -/
theorem nonempty_ext_linearEquiv_cech (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (m : ℕ) :
    Nonempty (Ext (structureModule X) (structureModule X) m ≃ₗ[k]
      ((HomologicalComplex₂.totalisation (formsFunctorInt X)).obj
        (cechPlus U (structureModule X)).obj).homology (m : ℤ)) := by
  have := quasiIso_cechResolution (structureModule X) hU
  have : (cechPlus U (structureModule X)).obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE ((cech U (structureModule X)).extend
      ComplexShape.embeddingUpNat) 0)
  exact nonempty_ext_linearEquiv_homology (cechResolution U (structureModule X))
    (isAcyclicOn_forms_cech haff) m

end Cech

end SatakeTheory.DeRham

end
