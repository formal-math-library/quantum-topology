/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.Homology.HomologyComparison
import Canon.Lemmas.ClassicalLanglands.Koszul.ScalarLocalisation

/-!
# The cohomology of a tensor product by a Koszul complex

Let `T` be a functor between abelian categories, `F` and `G` functors to modules over a ring, as
sections over an open set, and `μ : F ⟶ T ⋙ G` a map that kills central elements `aₗ`.  For a
resolution `Q` of `E` and a map `L ⟶ F E` the Koszul complex of `L` then maps to `G` of the
cohomology of `T Q`.  Let this map to similar data, as stalks, for which the `aₗ` are a regular
sequence on the terms of `Q` and cut out the kernel of `μ`.  If `L` gives the stalk of `E` up to a
set of scalars, then the Koszul complex gives the stalk of the cohomology up to these scalars.

## Main statements

* `SatakeTheory.SixOperations.koszulComparison`
* `SatakeTheory.SixOperations.koszulComparison_localisation`
-/

noncomputable section

universe v u

open CategoryTheory Limits HomologicalComplex CochainComplex

namespace SatakeTheory.SixOperations

variable {Z : Type u} [Ring Z] {n : ℕ} (a : Fin n → Subring.center Z)

/-- The element `b` is regular on `M` modulo the multiples of the `aᵢ`. -/
def IsSMulRegularModulo {A : Type*} (M : Type*) [Ring A] [AddCommGroup M] [Module A M] {ι : Type*}
    [Fintype ι] (a : ι → A) (b : A) : Prop :=
  ∀ m : M, (∃ y : ι → M, b • m = ∑ i, a i • y i) → ∃ y : ι → M, m = ∑ i, a i • y i

/-- The element `b` is regular modulo the right multiples of the `aᵢ`. -/
def IsRegularModulo {A : Type*} [Ring A] {ι : Type*} [Fintype ι] (a : ι → A) (b : A) : Prop :=
  IsSMulRegularModulo A a b

/-- The sums of the images of finitely many endomorphisms. -/
theorem mem_iSup_range_iff {M : Type*} [AddCommGroup M] [Module Z M] {ι : Type*} [Fintype ι]
    (f : ι → M →ₗ[Z] M) (m : M) :
    m ∈ ⨆ l, LinearMap.range (f l) ↔ ∃ y : ι → M, m = ∑ l, f l (y l) := by
  classical
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ => hy ▸ Submodule.sum_mem _ fun l _ =>
    Submodule.mem_iSup_of_mem l ⟨y l, rfl⟩⟩
  induction h using Submodule.iSup_induction' with
  | mem l m hm =>
    obtain ⟨z, rfl⟩ := hm
    exact ⟨Pi.single l z, by rw [Finset.sum_eq_single l (fun i _ hi => by
      rw [Pi.single_eq_of_ne hi, map_zero]) fun h => (h (Finset.mem_univ _)).elim,
        Pi.single_eq_same]⟩
  | zero => exact ⟨0, by simp⟩
  | add m m' _ _ h h' =>
    obtain ⟨y, rfl⟩ := h
    obtain ⟨y', rfl⟩ := h'
    exact ⟨y + y', by simp [Finset.sum_add_distrib]⟩

variable {A : Type*} [Category A] [Abelian A] {B : Type*} [Category B] [Abelian B]
  {F : A ⥤ ModuleCat.{v} Z} [F.Additive] [F.PreservesHomology] {T : A ⥤ B} [T.Additive]
  {G : B ⥤ ModuleCat.{v} Z} [G.Additive] [PreservesFiniteLimits G]
  (μ : F ⟶ T ⋙ G) (hμ : ∀ l (P : A) (z : F.obj P), μ.app P ((a l : Z) • z) = 0)
  {Q : CochainComplex A ℤ} {E : A} (ε : Q ⟶ (single A (ComplexShape.up ℤ) 0).obj E) [QuasiIso ε]
  {L : ModuleCat.{v} Z} (ν : L ⟶ F.obj E)

omit [F.PreservesHomology] [PreservesFiniteLimits G] in
include hμ in
/-- The map kills the scalars in every degree. -/
theorem scalarEnd_comp_mapHomologicalComplex (K : CochainComplex A ℤ) (l : Fin n) :
    scalarEnd (a l) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      (NatTrans.mapHomologicalComplex μ (ComplexShape.up ℤ)).app K = 0 :=
  HomologicalComplex.hom_ext _ _ fun p =>
    ModuleCat.hom_ext (LinearMap.ext fun z => hμ l (K.X p) z)

/-- The Koszul complex of `L` maps to `G` of the cohomology of `T Q`. -/
def koszulComparison (i : ℤ) :
    (scalarCone a ((single _ (ComplexShape.up ℤ) 0).obj L)).homology i ⟶
      G.obj (((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q).homology i) :=
  coneHomologyComparison a
      ((single _ (ComplexShape.up ℤ) 0).map ν ≫
        (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app E)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε)
      ((NatTrans.mapHomologicalComplex μ (ComplexShape.up ℤ)).app Q)
      (scalarEnd_comp_mapHomologicalComplex a μ hμ Q) i ≫
    (((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q).sc i).mapHomologyComparison G

/-- Bijectivity up to scalars does not change under isomorphisms. -/
theorem bijectiveUpTo_of_iso {S : Submonoid Z} {M M' N N' : ModuleCat.{v} Z} {f : M ⟶ N}
    {f' : M' ⟶ N'} (e : M' ≅ M) (e' : N ≅ N') (h : f' = e.hom ≫ f ≫ e'.hom)
    (hf : BijectiveUpTo S f) : BijectiveUpTo S f' := by
  subst h
  obtain ⟨-, he⟩ := (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance
  obtain ⟨hi', he'⟩ := (ConcreteCategory.isIso_iff_bijective e'.hom).1 inferInstance
  refine ⟨fun y => ?_, fun z hz => ?_⟩
  · obtain ⟨y, rfl⟩ := he' y
    obtain ⟨s, hs, w, hw⟩ := hf.1 y
    obtain ⟨w, rfl⟩ := he w
    exact ⟨s, hs, w, (congrArg e'.hom hw).trans (map_smul e'.hom.hom s y)⟩
  · obtain ⟨s, hs, h⟩ := hf.2 (e.hom z) (hi' (hz.trans (map_zero e'.hom.hom).symm))
    exact ⟨s, hs, (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance |>.1
      ((map_smul e.hom.hom s z).trans (h.trans (map_zero e.hom.hom).symm))⟩

omit [F.PreservesHomology] in
/-- A map of modules as one of complexes in degree zero. -/
theorem bijectiveUpTo_single {S : Submonoid Z} (hν : BijectiveUpTo S ν) (p : ℤ) :
    BijectiveUpTo S (((single _ (ComplexShape.up ℤ) 0).map ν ≫
      (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app E).f p) := by
  by_cases hp : p = 0
  · subst hp
    refine bijectiveUpTo_of_iso (singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) L)
      ((singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (F.obj E)).symm ≪≫
        Hom.isoApp ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).symm.app E) 0)
      ?_ hν
    rw [comp_f, single_map_f_self]
    simp only [Category.assoc]
    rfl
  · have h₁ := ModuleCat.subsingleton_of_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ) L p hp)
    have h₂ := ModuleCat.subsingleton_of_isZero (F.map_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ) E p hp))
    exact ⟨fun y => ⟨1, one_mem _, 0, h₂.elim _ _⟩, fun m _ => ⟨1, one_mem _, h₁.elim _ _⟩⟩

variable {F' : A ⥤ ModuleCat.{v} Z} [F'.Additive] [F'.PreservesHomology] {G' : B ⥤ ModuleCat.{v} Z}
  [G'.Additive] [G'.PreservesHomology] (g : F ⟶ F') (h : G ⟶ G') (μ' : F' ⟶ T ⋙ G')
  (hμ' : ∀ l (P : A) (z : F'.obj P), μ'.app P ((a l : Z) • z) = 0)
  (comm : ∀ P, μ.app P ≫ h.app (T.obj P) = g.app P ≫ μ'.app P)
  {S : Submonoid Z} (hS : ∀ s ∈ S, ∀ t ∈ S, Commute s t) (hν : BijectiveUpTo S (ν ≫ g.app E))
  (hreg : ∀ p (j : Fin n),
    IsSMulRegularModulo (F'.obj (Q.X p)) (fun l : {l // l < j} => (a l.1 : Z)) (a j : Z))
  (hsurj : ∀ p, Function.Surjective (μ'.app (Q.X p))) {η : Z}
  (hker : ∀ p (z : F'.obj (Q.X p)), μ'.app (Q.X p) z = 0 →
    ∃ y : Fin n → F'.obj (Q.X p), η • z - z = ∑ l, (a l : Z) • y l)
  (hη : ∀ P (y : G'.obj P), η • y = 0)

include hμ' comm hS hν hreg hsurj hker hη in
/-- **The localised comparison** is surjective up to the scalars, with kernel fixed by `η`. -/
theorem koszulComparison_localisation (i : ℤ) :
    (∀ y, ∃ s ∈ S, ∃ v, h.app _ (koszulComparison a μ hμ ε ν i v) = s • y) ∧
      ∀ v, h.app _ (koszulComparison a μ hμ ε ν i v) = 0 → ∃ s ∈ S, s • η • v = s • v := by
  let K := (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q
  let ν₀ := (single _ (ComplexShape.up ℤ) 0).map ν ≫
    (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app E
  have hν₀ : ν₀ ≫ (NatTrans.mapHomologicalComplex g (ComplexShape.up ℤ)).app _ =
      (single _ (ComplexShape.up ℤ) 0).map (ν ≫ g.app E) ≫
        (singleMapHomologicalComplex F' (ComplexShape.up ℤ) 0).inv.app E := by
    refine from_single_hom_ext ?_
    simp [ν₀, single_map_f_self, singleMapHomologicalComplex_inv_app_self]
    refine congrArg (ν ≫ ·) (((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((Iso.inv_hom_id_assoc _ _).trans (g.naturality _))).trans ?_)
    exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Iso.inv_hom_id_assoc _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (g.app E ≫ ·) (Iso.inv_hom_id_assoc _ _))))).symm
  obtain ⟨h₁, h₂⟩ := coneHomologyComparison_localisation (S := S) a ν₀
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε)
    ((NatTrans.mapHomologicalComplex μ (ComplexShape.up ℤ)).app Q)
    (scalarEnd_comp_mapHomologicalComplex a μ hμ Q)
    ((NatTrans.mapHomologicalComplex g (ComplexShape.up ℤ)).app _)
    ((F'.mapHomologicalComplex (ComplexShape.up ℤ)).map ε)
    ((NatTrans.mapHomologicalComplex μ' (ComplexShape.up ℤ)).app Q)
    (scalarEnd_comp_mapHomologicalComplex a μ' hμ' Q)
    ((NatTrans.mapHomologicalComplex g (ComplexShape.up ℤ)).app Q)
    ((NatTrans.mapHomologicalComplex h (ComplexShape.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex g (ComplexShape.up ℤ)).naturality ε).symm
    (HomologicalComplex.hom_ext _ _ fun p => comm (Q.X p)) hS η
    (fun p => hν₀ ▸ bijectiveUpTo_single (ν ≫ g.app E) hν p)
    (fun p j z hz => (mem_iSup_range_iff _ _).2 (hreg p j z ((mem_iSup_range_iff _ _).1 hz)))
    hsurj (fun p z hz => (mem_iSup_range_iff _ _).2 (hker p z hz))
    (fun p y => hη (T.obj (Q.X p)) y) i
  have := Functor.PreservesHomology.preservesKernel G' (K.sc i).g
  have := Functor.PreservesHomology.preservesCokernel G' (K.sc i).toCycles
  have := (K.sc i).isIso_mapHomologyComparison G'
  obtain ⟨hi, hs⟩ :=
    (ConcreteCategory.isIso_iff_bijective ((K.sc i).mapHomologyComparison G')).1 inferInstance
  let φ := ((K.sc i).mapHomologyComparison G').hom
  have hnat : ∀ v, h.app _ (koszulComparison a μ hμ ε ν i v) =
      φ (homologyMap ((NatTrans.mapHomologicalComplex h (ComplexShape.up ℤ)).app K) i
        (coneHomologyComparison a ν₀ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε)
          ((NatTrans.mapHomologicalComplex μ (ComplexShape.up ℤ)).app Q)
          (scalarEnd_comp_mapHomologicalComplex a μ hμ Q) i v)) := fun v =>
    (congrArg (fun f : ((K.sc i).map G).homology ⟶ G'.obj (K.sc i).homology => f
      (coneHomologyComparison a ν₀ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε)
          ((NatTrans.mapHomologicalComplex μ (ComplexShape.up ℤ)).app Q)
          (scalarEnd_comp_mapHomologicalComplex a μ hμ Q) i v))
      ((K.sc i).mapHomologyComparison_naturality G G' h)).symm
  refine ⟨fun y => ?_, fun v hv => h₂ v (hi ((hnat v).symm.trans (hv.trans φ.map_zero.symm)))⟩
  obtain ⟨y, rfl⟩ := hs y
  obtain ⟨s, hs, v, hv⟩ := h₁ y
  exact ⟨s, hs, v, (hnat v).trans ((congrArg φ hv).trans (φ.map_smul s y))⟩

end SatakeTheory.SixOperations
