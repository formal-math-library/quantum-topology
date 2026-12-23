/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.Homology.BaseChangeComplexes
import Canon.Lemmas.Algebra.Homology.ExtendScalarsTotal
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BicomplexIso
import Canon.Lemmas.ClassicalLanglands.DeRham.ExtendedGlobalForms
import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeRelativeForms
import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.SatakeTheory.IndProper.Light.DeRhamCech
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# De Rham cohomology under extension of the ground field

The Čech–de Rham bicomplex of the preimages of a cover along an extension `K / k` of the ground
field is the extension of scalars of that of the cover, so de Rham cohomology keeps its dimension
and a symmetry of the dimensions over `K` descends to `k`.  This rests on the kernel-cheap
comparison of `Canon/Lemmas/SatakeTheory/IndProper/Light/DeRhamCech`.

## Main results

* `SatakeTheory.DeRham.finrank_ext_structureModule_baseChange`
* `SatakeTheory.DeRham.finrank_ext_symm_of_extension`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open CategoryTheory.Abelian

namespace SatakeTheory.DeRham

open ClassicalLanglands

attribute [local instance] sectionsAlgebra

/-- Functors see the maps of the Čech system as the maps between extensions. -/
theorem map_cechSys_trans {S : Scheme.{u}}
    {R : Sheaf (Opens.grothendieckTopology S) RingCat.{u}}
    {A : Type u} [Ring A] (G : SheafOfModules.{u} R ⥤ ModuleCat.{u} A) {κ : Type}
    (U : κ → S.Opens) (M : SheafOfModules.{u} R) {s t : Finset κ} (hst : s ⊆ t)
    (hD : t.inf U ≤ s.inf U) (η : G.obj ((cechSys U M).obj s)) :
    G.map (FinsetComplex.trans (cechSys U M) hst) η = G.map ((extendFromOpenMap R hD).app M) η :=
  rfl

/-- The preimage of a finite intersection of opens. -/
theorem finsetInf_preimage {S T : Scheme.{u}} (f : S ⟶ T) {κ : Type*} (U : κ → T.Opens)
    (s : Finset κ) : s.inf (fun i => f ⁻¹ᵁ U i) = f ⁻¹ᵁ s.inf U :=
  (Finset.apply_inf_eq_inf_comp (fun V => f ⁻¹ᵁ V) (fun _ _ => rfl) rfl).symm

/-- The comparison of the bicomplexes of two Čech complexes, over any sheaves of rings. -/
theorem nonempty_cechPlus_bicomplexIso {S S' : Scheme.{u}}
    {R : Sheaf (Opens.grothendieckTopology S) RingCat.{u}}
    {R' : Sheaf (Opens.grothendieckTopology S') RingCat.{u}}
    {A A' : Type u} [Ring A] [Ring A'] {κ : Type} [LinearOrder κ] [Fintype κ]
    {U : κ → S.Opens} {U' : κ → S'.Opens} {M : SheafOfModules.{u} R} {M' : SheafOfModules.{u} R'}
    (E : ModuleCat.{u} A ⥤ ModuleCat.{u} A') [E.Additive]
    (F : SheafOfModules.{u} R ⥤ CochainComplex (ModuleCat.{u} A) ℕ) [F.Additive]
    (F' : SheafOfModules.{u} R' ⥤ CochainComplex (ModuleCat.{u} A') ℕ) [F'.Additive]
    (α : ∀ s : Finset κ, s.Nonempty →
      ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj (F.obj ((cechSys U M).obj s)) ≅
        F'.obj ((cechSys U' M').obj s)))
    (hα : ∀ ⦃s t : Finset κ⦄ (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t),
      (E.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (F.map (FinsetComplex.trans (cechSys U M) h)) ≫ (α t ht).hom =
        (α s hs).hom ≫ F'.map (FinsetComplex.trans (cechSys U' M') h)) :
    Nonempty (HomologicalComplex₂.mapEntries E
        (((F ⋙ ComplexShape.embeddingUpNat.extendFunctor _).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (cechPlus U M).obj) ≅
      ((F' ⋙ ComplexShape.embeddingUpNat.extendFunctor _).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cechPlus U' M').obj) :=
  ⟨FinsetComplex.bicomplexIso E F F' α hα⟩

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Over (Spec (CommRingCat.of k))} {Y : Over (Spec (CommRingCat.of K))}

/-- Extension of the ground field keeps the dimension of the cohomology of totalisations. -/
theorem finrank_homology_totalisation_of_iso {A A' : Type (u + 1)} [Category.{u} A]
    [Preadditive A] [Category.{u} A'] [Preadditive A']
    {F : A ⥤ CochainComplex (ModuleCat.{u} k) ℤ} [F.Additive]
    {F' : A' ⥤ CochainComplex (ModuleCat.{u} K) ℤ} [F'.Additive]
    {C : CochainComplex A ℤ} {C' : CochainComplex A' ℤ}
    (e : HomologicalComplex₂.mapEntries (ModuleCat.extendScalars.{u, u, u} (algebraMap k K))
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) ≅
        (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C') (m : ℤ) :
    Module.finrank K (((HomologicalComplex₂.totalisation F').obj C').homology m) =
      Module.finrank k (((HomologicalComplex₂.totalisation F).obj C).homology m) :=
  HomologicalComplex₂.finrank_homology_total_extendScalars e m

attribute [local instance] relativeFormModule relativeFormGroundModule

/-- Forms over `K` form a tower over the two fields. -/
theorem isScalarTower_relativeFormModule (j : ℕ) (B : Y.left.Opens) :
    IsScalarTower k K (RelativeForm (𝟙 Y) (structureValues Y) j B) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] isScalarTower_relativeFormModule

omit [Algebra k K] in
/-- The maps of the Čech system are restrictions on global forms. -/
theorem extendedGlobalEquiv_trans {κ : Type} {U : κ → X.left.Opens}
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {j : ℕ} {s t : Finset κ} (hst : s ⊆ t)
    (hD : t.inf U ≤ s.inf U)
    {B B' : X.left.Opens} (h : s.inf U ⊓ ⊤ = B) (h' : t.inf U ⊓ ⊤ = B') (hB : B' ≤ B)
    (η : (globalForms X j).obj ((cechSys U M).obj s)) :
    extendedGlobalEquiv M j h' ((globalForms X j).map (FinsetComplex.trans (cechSys U M) hst) η) =
      RelativeForm.restrict hB (extendedGlobalEquiv M j h η) :=
  (congrArg (extendedGlobalEquiv M j h') (map_cechSys_trans (globalForms X j) U M hst hD η)).trans
    (extendedGlobalEquiv_map h h' hD hB η)

section Comparison

variable (π : Y.left ⟶ X.left) {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → X.left.Opens}
  (φ : ∀ (s : Finset κ), s.Nonempty → ∀ j : ℕ,
    RelativeForm (𝟙 X) (structureValues X) j (s.inf U) →ₗ[k]
      RelativeForm (𝟙 Y) (structureValues Y) j (π ⁻¹ᵁ s.inf U))

/-- The global forms of the Čech system of `O_X` on a nonempty subset. -/
abbrev cechFormsEquiv (U : κ → X.left.Opens) (s : Finset κ) (j : ℕ) :
    (globalForms X j).obj ((cechSys U (structureModule X)).obj s) ≃+
      RelativeForm (𝟙 X) (structureValues X) j (s.inf U) :=
  extendedGlobalEquiv (structureModule X) j (inf_top_eq (s.inf U))

/-- The global forms of the Čech system of `O_Y` of the preimages. -/
abbrev cechFormsPreimageEquiv (U : κ → X.left.Opens) (s : Finset κ) (j : ℕ) :
    (globalForms Y j).obj ((cechSys (fun i => π ⁻¹ᵁ U i) (structureModule Y)).obj s) ≃+
      RelativeForm (𝟙 Y) (structureValues Y) j (π ⁻¹ᵁ s.inf U) :=
  extendedGlobalEquiv (structureModule Y) j
    ((inf_top_eq _).trans (finsetInf_preimage π U s))

/-- The comparison of the complexes of global forms on a nonempty subset. -/
def cechFormsMap (s : Finset κ) (hs : s.Nonempty)
    (hd : ∀ j η, φ s hs (j + 1) (dForm (structureModule X) j _ η) =
      dForm (structureModule Y) j _ (φ s hs j η)) :
    (formsFunctor X).obj ((cechSys U (structureModule X)).obj s) ⟶
      ((ModuleCat.restrictScalars (algebraMap k K)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((formsFunctor Y).obj ((cechSys (fun i => π ⁻¹ᵁ U i) (structureModule Y)).obj s)) where
  f j := ModuleCat.ofHom (R := CommRingCat.of k)
    (X := (globalForms X j).obj ((cechSys U (structureModule X)).obj s))
    (Y := (ModuleCat.restrictScalars (algebraMap k K)).obj
      ((globalForms Y j).obj ((cechSys (fun i => π ⁻¹ᵁ U i) (structureModule Y)).obj s)))
    { toFun := fun η => (cechFormsPreimageEquiv π U s j).symm (φ s hs j (cechFormsEquiv U s j η))
      map_add' := fun η η' => by simp only [map_add]; rfl
      map_smul' := fun c η => by
        apply (cechFormsPreimageEquiv π U s j).injective
        refine (AddEquiv.apply_symm_apply _ _).trans ?_
        refine ((congrArg (φ s hs j) (extendedGlobalEquiv_smul _ c η)).trans
          ((φ s hs j).map_smul c (cechFormsEquiv U s j η))).trans ?_
        refine Eq.trans ?_ (extendedGlobalEquiv_smul _ (algebraMap k K c) _).symm
        exact congrArg (fun x : RelativeForm (𝟙 Y) (structureValues Y) j (π ⁻¹ᵁ s.inf U) =>
          algebraMap K Γ(Y.left, π ⁻¹ᵁ s.inf U) (algebraMap k K c) • x)
          (AddEquiv.apply_symm_apply _ _).symm }
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun η => ?_)
    apply (cechFormsPreimageEquiv π U s (i + 1)).injective
    refine (extendedGlobalEquiv_d _ _).trans ?_
    refine Eq.trans ?_ (AddEquiv.apply_symm_apply _ _).symm
    exact (congrArg (dForm (structureModule Y) i _) (AddEquiv.apply_symm_apply _ _)).trans
      ((hd i _).symm.trans (congrArg (φ s hs (i + 1)) (extendedGlobalEquiv_d _ η).symm))

omit [LinearOrder κ] [Fintype κ] in
/-- In each degree the comparison is an extension of scalars. -/
theorem isIso_cechFormsMap (s : Finset κ) (hs : s.Nonempty) (hd) (j : ℕ)
    (hbc : IsBaseChange K (φ s hs j)) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj (algebraMap k K)).homEquiv _ _).symm
      ((cechFormsMap π φ s hs hd).f j)) := by
  let N := ((formsFunctor Y).obj ((cechSys (fun i => π ⁻¹ᵁ U i) (structureModule Y)).obj s)).X j
  let : Module k N := Module.compHom N (algebraMap k K)
  have : IsScalarTower k K N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g : ((formsFunctor X).obj ((cechSys U (structureModule X)).obj s)).X j →ₗ[k] N :=
    ((cechFormsMap π φ s hs hd).f j).hom
  refine ModuleCat.isIso_homEquiv_symm_of_isBaseChange _ g ?_ fun _ => rfl
  let eX : ((formsFunctor X).obj ((cechSys U (structureModule X)).obj s)).X j ≃ₗ[k]
      RelativeForm (𝟙 X) (structureValues X) j (s.inf U) :=
    { cechFormsEquiv U s j with map_smul' := fun c η => extendedGlobalEquiv_smul _ c η }
  let eY : N ≃ₗ[K] RelativeForm (𝟙 Y) (structureValues Y) j (π ⁻¹ᵁ s.inf U) :=
    { cechFormsPreimageEquiv π U s j with map_smul' := fun c η => extendedGlobalEquiv_smul _ c η }
  refine (IsBaseChange.iff_of_equiv_comm eX eY ?_).2 hbc
  exact LinearMap.ext fun η => ((cechFormsPreimageEquiv π U s j).apply_symm_apply _).symm

omit [LinearOrder κ] [Fintype κ] in
/-- The comparison is natural in the subset. -/
theorem cechFormsMap_naturality {s t : Finset κ} (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t)
    (hds) (hdt)
    (hres : ∀ j η, φ t ht j (RelativeForm.restrict (Finset.inf_mono hst) η) =
      RelativeForm.restrict (π.preimage_mono (Finset.inf_mono hst)) (φ s hs j η)) :
    (formsFunctor X).map (FinsetComplex.trans (cechSys U (structureModule X)) hst) ≫
        cechFormsMap π φ t ht hdt =
      cechFormsMap π φ s hs hds ≫
        ((ModuleCat.restrictScalars (algebraMap k K)).mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((formsFunctor Y).map
            (FinsetComplex.trans (cechSys (fun i => π ⁻¹ᵁ U i) (structureModule Y)) hst)) := by
  refine HomologicalComplex.hom_ext _ _ fun j => ModuleCat.hom_ext (LinearMap.ext fun η => ?_)
  apply (cechFormsPreimageEquiv π U t j).injective
  refine (AddEquiv.apply_symm_apply _ _).trans ?_
  refine (congrArg (φ t ht j) (extendedGlobalEquiv_trans (structureModule X) hst
    (Finset.inf_mono hst) (inf_top_eq _) (inf_top_eq _) (Finset.inf_mono hst) η)).trans ?_
  refine (hres j _).trans ?_
  refine Eq.trans ?_ (extendedGlobalEquiv_trans (structureModule Y) hst (Finset.inf_mono hst)
    ((inf_top_eq _).trans (finsetInf_preimage π U s))
    ((inf_top_eq _).trans (finsetInf_preimage π U t))
    (π.preimage_mono (Finset.inf_mono hst)) _).symm
  exact congrArg (RelativeForm.restrict _) (AddEquiv.apply_symm_apply _ _).symm

variable (hd : ∀ s hs j η, φ s hs (j + 1) (dForm (structureModule X) j _ η) =
    dForm (structureModule Y) j _ (φ s hs j η))
  (hres : ∀ s t hs ht (hst : s ⊆ t) j η,
    φ t ht j (RelativeForm.restrict (Finset.inf_mono hst) η) =
      RelativeForm.restrict (π.preimage_mono (Finset.inf_mono hst)) (φ s hs j η))
  (hbc : ∀ s hs j, IsBaseChange K (φ s hs j))

include hd hres hbc

/-- Extension of scalars carries the Čech–de Rham bicomplex of `X` to that of `Y`. -/
theorem nonempty_cechDeRhamIso :
    Nonempty (HomologicalComplex₂.mapEntries
        (ModuleCat.extendScalars.{u, u, u} (algebraMap k K))
        (((formsFunctorInt X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cechPlus U (structureModule X)).obj) ≅
      ((formsFunctorInt Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (cechPlus (fun i => π ⁻¹ᵁ U i) (structureModule Y)).obj) :=
  nonempty_cechPlus_bicomplexIso
    (ModuleCat.extendScalars.{u, u, u} (algebraMap k K)) (formsFunctor X) (formsFunctor Y)
    (fun s hs => ModuleCat.extendScalarsComplexIso (cechFormsMap π φ s hs (hd s hs))
      fun j => isIso_cechFormsMap π φ s hs (hd s hs) j (hbc s hs j))
    fun _ _ hs ht hst => ModuleCat.extendScalarsComplexIso_naturality _ _ _ _
      (cechFormsMap_naturality π φ hs ht hst _ _ fun j η => hres _ _ hs ht hst j η)

attribute [local instance] hasExt_differentialOperatorSheaf

/-- **De Rham cohomology keeps its dimension under extension of the ground field.** -/
theorem finrank_ext_structureModule_of_comparison [CharZero k] [CharZero K] [Smooth X.hom]
    [IsSeparated X.hom] [Smooth Y.hom] [IsSeparated Y.hom]
    (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (haff' : ∀ i, IsAffineOpen (π ⁻¹ᵁ U i)) (m : ℕ) :
    Module.finrank K (Ext (structureModule Y) (structureModule Y) m) =
      Module.finrank k (Ext (structureModule X) (structureModule X) m) := by
  obtain ⟨e⟩ := nonempty_cechDeRhamIso π φ hd hres hbc
  obtain ⟨eX⟩ := nonempty_ext_linearEquiv_cech hU haff m
  obtain ⟨eY⟩ := nonempty_ext_linearEquiv_cech (U := fun i => π ⁻¹ᵁ U i)
    (by rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]) haff' m
  exact eY.finrank_eq.trans ((finrank_homology_totalisation_of_iso e m).trans eX.finrank_eq.symm)

end Comparison

section BaseChange

/-- A smooth quasi-compact scheme over a field has a finite affine cover with coordinates. -/
theorem exists_finite_coordinate_cover [Smooth X.hom] [QuasiCompact X.hom] :
    ∃ (r : ℕ) (V : Fin r → X.left.Opens), ⨆ i, V i = ⊤ ∧ (∀ i, IsAffineOpen (V i)) ∧
      ∀ i, ∃ n, Nonempty (CoordinateSystem k Γ(X.left, V i) (Fin n)) := by
  have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).1 ‹_›
  choose m V _ hxV hV hc using fun x : X.left =>
    exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.left))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  refine ⟨T.card, fun i => V (T.equivFin.symm i), ?_, fun i => hV _, fun i => ⟨_, hc _⟩⟩
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨T.equivFin ⟨y, hy⟩, by simpa using hxy⟩

variable (π : Y.left ⟶ X.left)
  (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))

attribute [local instance] hasExt_differentialOperatorSheaf

include hπ in
/-- **De Rham cohomology keeps its dimension under extension of the ground field.** -/
theorem finrank_ext_structureModule_baseChange [CharZero k] [CharZero K] [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom] (m : ℕ) :
    Module.finrank K (Ext (structureModule Y) (structureModule Y) m) =
      Module.finrank k (Ext (structureModule X) (structureModule X) m) := by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec (structureMap X)
  obtain ⟨r, V, hV, haff, hc⟩ := exists_finite_coordinate_cover (X := X)
  have hA : ∀ s : Finset (Fin r), s.Nonempty → IsAffineOpen (s.inf V) := fun s hs =>
    Scheme.Modules.isAffineOpen_finsetInf haff hs
  have hC : ∀ s : Finset (Fin r), s.Nonempty →
      ∃ n, Nonempty (CoordinateSystem k Γ(X.left, s.inf V) (Fin n)) := fun s hs => by
    obtain ⟨i, hi⟩ := hs
    obtain ⟨n, ⟨c⟩⟩ := hc i
    exact ⟨n, nonempty_coordinateSystem_of_le (haff i) (hA s ⟨i, hi⟩) (Finset.inf_le hi) c⟩
  choose n c using hC
  exact finrank_ext_structureModule_of_comparison π
    (fun s hs j => relativeFormExtend π hπ (hA s hs) (c s hs).some (j := j))
    (fun s hs _ η => relativeFormExtend_dForm π hπ (hA s hs) _ η)
    (fun s t hs ht hst _ η => relativeFormExtend_restrict π hπ (hA s hs) _ (hA t ht) _
      (Finset.inf_mono hst) η)
    (fun s hs _ => isBaseChange_relativeFormExtend π hπ (hA s hs) _)
    hV haff (fun i => isAffineOpen_preimage π hπ (haff i)) m

end BaseChange

attribute [local instance] hasExt_differentialOperatorSheaf

/-- **Symmetry of de Rham cohomology from an extension of the ground field.** -/
theorem finrank_ext_symm_of_extension {k K : Type u} [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K]
    {X : Over (Spec (CommRingCat.of k))} (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsProper X.hom]
    (hclosed : ∀ (Y : Over (Spec (CommRingCat.of K)))
      [SmoothOfRelativeDimension d Y.hom] [IsProper Y.hom] (i j : ℕ), i + j = 2 * d →
      Module.finrank K (Ext (structureModule Y) (structureModule Y) i) =
        Module.finrank K (Ext (structureModule Y) (structureModule Y) j))
    {i j : ℕ} (h : i + j = 2 * d) :
    Module.finrank k (Ext (structureModule X) (structureModule X) i) =
      Module.finrank k (Ext (structureModule X) (structureModule X) j) := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Y : Over (Spec (CommRingCat.of K)) := Over.mk (pullback.snd X.hom φ)
  have hπ : IsPullback (pullback.fst X.hom φ) Y.hom X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback X.hom φ
  have := smoothOfRelativeDimension_isStableUnderBaseChange d
  have : SmoothOfRelativeDimension d Y.hom :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hπ ‹_›
  have : IsProper Y.hom := MorphismProperty.of_isPullback (P := @IsProper) hπ ‹_›
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth d _
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth d _
  rw [← finrank_ext_structureModule_baseChange
      (K := K) (Y := Y) _ hπ i,
    ← finrank_ext_structureModule_baseChange
      (K := K) (Y := Y) _ hπ j]
  exact hclosed Y i j h

end SatakeTheory.DeRham

end
