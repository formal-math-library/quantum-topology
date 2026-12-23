import Canon.ClassicalLanglands.DModule.CharacteristicVariety
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpacePoints
import Canon.Lemmas.SatakeTheory.DModuleFoundations.TransferCharts
import Canon.Lemmas.SatakeCategory.StalkSkyscraper
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Infinitely many delta modules at a point

At a point `i` of a smooth scheme `X` in characteristic zero the sections of `D_{X←pt}` are a module
over the stalk of the differential operators, on which functions vanishing at the point are locally
nilpotent. The skyscraper of infinitely many copies is a quasi-coherent D-module that is zero away
from the point and finitely generated on no neighbourhood of it.

## Main results

* `DerivedGeometry.isQuasicoherentDModule_skyscraperAt`: quasi-coherent skyscrapers.
* `ClassicalLanglands.exists_isQuasicoherentDModule_finite_not_finite`: the example on affine space.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} (x : X.left)
  (L : Type u) [AddCommGroup L]
  [Module ↑(TopCat.Presheaf.stalk (C := RingCat.{u}) (differentialOperatorSheaf X).obj x) L]

/-- A skyscraper module is quasi-coherent when functions vanishing at the point are nilpotent on
every element. -/
theorem isQuasicoherentDModule_skyscraperAt
    (h : ∀ (U : X.left.Opens) (hx : x ∈ U) (f : Γ(X.left, U)), x ∉ X.left.basicOpen f → ∀ m : L,
      ∃ n : ℕ, TopCat.Presheaf.germ (C := RingCat.{u}) (differentialOperatorSheaf X).obj U x hx
        (mulOn X U (f ^ n)) • m = 0) :
    isQuasicoherentDModule X (SheafOfModules.skyscraperAt x L) := by
  refine (Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn _).2 fun U hU => ⟨?_, ?_⟩
  · intro f (s : PLift (x ∈ X.left.basicOpen f) → L)
    by_cases hf : x ∈ X.left.basicOpen f
    · refine ⟨0, (fun _ => s ⟨hf⟩ : PLift (x ∈ U) → L), ?_⟩
      rw [pow_zero]
      refine Eq.trans ?_ (one_smul _ _).symm
      rfl
    · refine ⟨0, (fun _ => 0 : PLift (x ∈ U) → L), funext fun hx => (hf hx.down).elim⟩
  · intro f (t : PLift (x ∈ U) → L) ht
    by_cases hU : x ∈ U
    · by_cases hf : x ∈ X.left.basicOpen f
      · refine ⟨0, ?_⟩
        rw [pow_zero]
        refine (one_smul _ _).trans (funext fun hx => ?_)
        exact congrFun (show (fun _ => t hx : PLift (x ∈ X.left.basicOpen f) → L) = 0 from ht) ⟨hf⟩
      · obtain ⟨n, hn⟩ := h U hU f hf (t ⟨hU⟩)
        exact ⟨n, funext fun _ => hn⟩
    · exact ⟨0, funext fun hx => (hU hx.down).elim⟩

end DerivedGeometry

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

section Stalk

variable {X Y : TopCat.{u}} {f : Y ⟶ X} {R : TopCat.Presheaf RingCat.{u} X}
  (T : RelativeAction f R) [Subsingleton Y] (y : Y)

theorem top_le_map_of_mem {V : Opens X} (h : f y ∈ V) : ⊤ ≤ (Opens.map f).obj V :=
  fun z _ => (Subsingleton.elim y z ▸ h : f z ∈ V)

/-- Over a one-point space the stalk at its image acts. -/
def RelativeAction.stalkHom :
    R.stalk (f y) ⟶ RingCat.of (AddMonoid.End (T.carrier.obj (op ⊤))) :=
  colimit.desc ((OpenNhds.inclusion (f y)).op ⋙ R)
    { pt := RingCat.of (AddMonoid.End (T.carrier.obj (op ⊤)))
      ι := {
        app := fun U => RingCat.ofHom (T.act (top_le_map_of_mem y U.unop.2))
        naturality := fun _ _ j => RingCat.hom_ext (RingHom.ext fun r => AddMonoidHom.ext fun t =>
          T.act_map ((OpenNhds.inclusion (f y)).map j.unop) _ r t) } }

theorem RelativeAction.stalkHom_germ {V : Opens X} (h : f y ∈ V) (r : R.obj (op V))
    (t : T.carrier.obj (op ⊤)) :
    T.stalkHom y (R.germ V (f y) h r) t = T.act (top_le_map_of_mem y h) r t := by
  have e : R.germ V (f y) h ≫ T.stalkHom y = RingCat.ofHom (T.act (top_le_map_of_mem y h)) :=
    colimit.ι_desc _ _
  exact DFunLike.congr_fun (ConcreteCategory.congr_hom e r) t

end Stalk

attribute [local instance] sectionsAlgebra operatorsRing

/-- An operator of order `n` kills the power `n + 1` of a function which acts by zero on its
values. -/
theorem IsOrderLE.apply_pow_eq_zero {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {qM : A →ₐ[k] Module.End k M}
    {qN : A →ₐ[k] Module.End k N} {n : ℕ} {φ : M →ₗ[k] N} (hφ : IsOrderLE qM qN n φ) {a : A}
    (ha : qN a = 0) (m : M) : φ (qM (a ^ (n + 1)) m) = 0 := by
  induction n generalizing φ with
  | zero => rw [zero_add, pow_one, isOrderLE_zero_iff.1 hφ, ha, LinearMap.zero_apply]
  | succ n ih =>
    have h := ih (isOrderLE_succ_iff.1 hφ a)
    rw [ha, LinearMap.zero_comp, sub_zero] at h
    rw [pow_succ', map_mul]
    exact h

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (i : Y ⟶ X) [Subsingleton Y.left]

/-- Functions vanishing at the point are nilpotent on the sections of `D_{X←pt}`. -/
theorem exists_act_mulOn_pow_eq_zero (y : Y.left) {V : X.left.Opens} (h : ⊤ ≤ i.left ⁻¹ᵁ V)
    (f : Γ(X.left, V)) (hf : pullbackSections i h f = 0)
    (φ : (formRelativeAction i).carrier.obj (op ⊤)) :
    ∃ n : ℕ, (formRelativeAction i).act h (mulOn X V (f ^ n)) φ = 0 := by
  obtain ⟨W, hW, n, hn⟩ := (show (formSetting i).operators ⊤ from φ).2.2 y trivial
  have hW' : W = ⊤ := eq_top_iff.2 fun z _ => Subsingleton.elim y z ▸ hW
  refine ⟨n + 1, OperatorSetting.operators_ext fun p η => ?_⟩
  let q := OperatorSetting.shrink h p
  have h₀ : (formSetting i).qN q.2.2 (restrictSections X inf_le_right f) = 0 := by
    change formMulHom Y _ (pullbackSections i _ (restrictSections X inf_le_right f)) = 0
    rw [← pullbackSections_restrict i _ inf_le_right, ← restrict_pullbackSections i h p.2.1, hf,
      map_zero, map_zero]
  have h₁ : (transpose X V (mulOn X V (f ^ (n + 1)))).unop.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ =
      formMulHom X _ (restrictSections X inf_le_right f ^ (n + 1)) := by
    rw [transpose_mulOn, ← map_pow]
    rfl
  refine (congrArg (φ.1 q) (LinearMap.congr_fun h₁ (TopForm.restrict inf_le_left η))).trans ?_
  exact (hn q (le_top.trans_eq hW'.symm)).apply_pow_eq_zero h₀ _

variable (y : Y.left)

/-- The sections of `D_{X←pt}` as a module over the stalk at the point. -/
@[implicit_reducible]
def deltaModule : Module ↑(TopCat.Presheaf.stalk (C := RingCat.{u})
    (differentialOperatorSheaf X).obj (i.left.base y))
    ((formRelativeAction i).carrier.obj (op ⊤)) :=
  Module.compHom _ ((formRelativeAction i).stalkHom y).hom

attribute [local instance] deltaModule

theorem germ_smul_deltaModule {V : X.left.Opens} (h : i.left.base y ∈ V)
    (P : differentialOperatorsOn X V) (φ : (formRelativeAction i).carrier.obj (op ⊤)) :
    TopCat.Presheaf.germ (C := RingCat.{u}) (differentialOperatorSheaf X).obj V _ h P • φ =
      (formRelativeAction i).act (top_le_map_of_mem y h) P φ :=
  (formRelativeAction i).stalkHom_germ y h P φ

/-- The skyscraper module of infinitely many copies of the delta module. -/
def infiniteDelta : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  SheafOfModules.skyscraperAt (i.left.base y) (ℕ →₀ (formRelativeAction i).carrier.obj (op ⊤))

theorem isQuasicoherentDModule_infiniteDelta [IsReduced Y.left] :
    isQuasicoherentDModule X (infiniteDelta i y) := by
  refine isQuasicoherentDModule_skyscraperAt _ _ fun U hU f hf m => ?_
  have h : ⊤ ≤ i.left ⁻¹ᵁ U := top_le_map_of_mem y hU
  have h₀ : pullbackSections i h f = 0 := by
    refine (basicOpen_eq_bot_iff (i.left.appLE U ⊤ h f)).1 (eq_bot_iff.2 fun z hz => hf ?_)
    rw [Scheme.basicOpen_appLE] at hz
    exact Subsingleton.elim y z ▸ hz.2
  let ψ := (TopCat.Presheaf.germ (C := RingCat.{u}) (differentialOperatorSheaf X).obj U _ hU).hom
  have hψ (a b : ℕ) : ψ (mulOn X U (f ^ (a + b))) =
      ψ (mulOn X U (f ^ b)) * ψ (mulOn X U (f ^ a)) := by
    rw [add_comm, pow_add, map_mul]
    exact map_mul ψ _ _
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨0, smul_zero _⟩
  | add m m' hm hm' =>
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hm'
    refine ⟨a + b, (smul_add _ _ _).trans ?_⟩
    have h₁ : ψ (mulOn X U (f ^ (a + b))) • m = 0 := by
      rw [hψ, mul_smul]
      exact (congrArg _ ha).trans (smul_zero _)
    have h₂ : ψ (mulOn X U (f ^ (a + b))) • m' = 0 := by
      rw [add_comm, hψ, mul_smul]
      exact (congrArg _ hb).trans (smul_zero _)
    exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero _)
  | single n φ =>
    obtain ⟨a, ha⟩ := exists_act_mulOn_pow_eq_zero i y h f h₀ φ
    refine ⟨a, ?_⟩
    rw [Finsupp.smul_single, germ_smul_deltaModule, ha, Finsupp.single_zero]

theorem finite_infiniteDelta {U : X.left.Opens} (hU : i.left.base y ∉ U) :
    Module.Finite (differentialOperatorsOn X U) (dSections (infiniteDelta i y) U) :=
  have : Subsingleton (dSections (infiniteDelta i y) U) :=
    ⟨fun _ _ => funext fun h => (hU h.down).elim⟩
  inferInstance

theorem not_finite_infiniteDelta [Nontrivial ((formRelativeAction i).carrier.obj (op ⊤))]
    {U : X.left.Opens} (hU : i.left.base y ∈ U) :
    ¬ Module.Finite (differentialOperatorsOn X U) (dSections (infiniteDelta i y) U) := by
  intro h
  let A := (formRelativeAction i).carrier.obj (op ⊤)
  let : Module (differentialOperatorsOn X U) A :=
    Module.compHom A ((formRelativeAction i).act (top_le_map_of_mem y hU))
  let e : dSections (infiniteDelta i y) U →ₗ[differentialOperatorsOn X U] ℕ →₀ A :=
    { toFun := fun s => s ⟨hU⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r s => Finsupp.ext fun n => germ_smul_deltaModule i y hU r _ }
  have := Module.Finite.of_surjective e fun m => ⟨fun _ => m, rfl⟩
  obtain h | h | h := Module.finite_finsupp_iff.1 this
  · exact h.false 0
  · exact not_subsingleton A h
  · exact not_finite_iff_infinite.2 inferInstance h.2

section AffineSpace

open DifferentialOperatorSheafTests

variable {k : Type u} [Field k]

local instance : IsIso (specOver k k).hom :=
  inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))

theorem bijective_algebraMap_point :
    Function.Bijective (algebraMap k Γ((specOver k k).left, ⊤)) := by
  have h : algebraMap k Γ((specOver k k).left, ⊤) = (functionsOnSpec k k : k →+* _) :=
    RingHom.ext fun c => ((functionsOnSpec k k).commutes c).symm
  exact h ▸ (functionsOnSpec k k).bijective

variable [CharZero k]

theorem nontrivial_delta {n : ℕ} (i : specOver k k ⟶ affineSpaceOver k n)
    [Smooth (affineSpaceOver k n).hom] :
    Nontrivial ((formRelativeAction i).carrier.obj (op ⊤)) := by
  obtain ⟨e, -⟩ := exists_deltaEquiv_of_bijective i (isAffineOpen_top (Spec _))
    (emptyCoordinates bijective_algebraMap_point.2)
    (LanglandsStatement.dimensionLocus_eq_top _ 0).ge (isAffineOpen_top (Spec _))
    (affineSpaceCoordinates k n) (LanglandsStatement.dimensionLocus_eq_top _ n).ge le_top
    bijective_algebraMap_point
  exact e.injective.nontrivial

variable (k) in
/-- On affine space of positive dimension there is a quasi-coherent D-module which is finitely
generated near one point and near no neighbourhood of another. -/
theorem exists_isQuasicoherentDModule_finite_not_finite (n : ℕ) [NeZero n] :
    ∃ M : SheafOfModules.{u} (differentialOperatorSheaf (affineSpaceOver k n)),
      isQuasicoherentDModule _ M ∧
      (∃ x U, x ∈ U ∧ IsAffineOpen U ∧
        Module.Finite (differentialOperatorsOn (affineSpaceOver k n) U) (dSections M U)) ∧
      ∃ x, ∀ U, x ∈ U →
        ¬ Module.Finite (differentialOperatorsOn (affineSpaceOver k n) U) (dSections M U) := by
  have : Smooth (affineSpaceOver k n).hom := SmoothOfRelativeDimension.smooth n _
  have : Smooth (specOver k k).hom := SmoothOfRelativeDimension.smooth 0 _
  have : Subsingleton (specOver k k).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsReduced (specOver k k).left := inferInstanceAs (IsReduced (Spec (.of k)))
  let i : specOver k k ⟶ affineSpaceOver k n := affineSpacePoint 0
  have := nontrivial_delta i
  let y : (specOver k k).left := (default : PrimeSpectrum k)
  let f := functionsOnSpec k (MvPolynomial (Fin n) k) (MvPolynomial.X 0)
  have e : (⊤ : (specOver k k).left.Opens) ≤ i.left ⁻¹ᵁ ⊤ := le_top
  have hf : i.left.appLE ⊤ ⊤ e f = 0 := (pullbackSections_affineSpacePoint 0 _).trans
    ((congrArg _ (MvPolynomial.eval_X 0)).trans (map_zero (functionsOnSpec k k)))
  have hy : i.left.base y ∉ (affineSpaceOver k n).left.basicOpen f := fun h => by
    have h' := (Scheme.basicOpen_appLE i.left ⊤ ⊤ e f).ge (show y ∈ ⊤ ⊓ i.left ⁻¹ᵁ _ from
      ⟨trivial, h⟩)
    rw [hf, Scheme.basicOpen_zero] at h'
    exact h'
  have : IsReduced (affineSpaceOver k n).left := inferInstanceAs (IsReduced (Spec _))
  have hne : (affineSpaceOver k n).left.basicOpen f ≠ ⊥ := fun h => MvPolynomial.X_ne_zero 0
    ((functionsOnSpec k (MvPolynomial (Fin n) k)).injective
      (((basicOpen_eq_bot_iff f).1 h).trans (map_zero (functionsOnSpec k _)).symm))
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hne
  exact ⟨infiniteDelta i y, isQuasicoherentDModule_infiniteDelta i y,
    ⟨x, _, hx, (isAffineOpen_top (Spec _)).basicOpen f, finite_infiniteDelta i y hy⟩,
    i.left.base y, fun U hU => not_finite_infiniteDelta i y hU⟩

end AffineSpace

end ClassicalLanglands
