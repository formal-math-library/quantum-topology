import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointModules
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.LanglandsStatement.NaturalDuality

/-!
# Compactly supported de Rham cohomology of the point

The structure module of the point has the field as its endomorphisms and no higher extensions, so
its de Rham cohomology and its compactly supported cohomology of the whole point are the field in
degree zero and vanish in the other degrees, and restriction between them is bijective.

## Main results

* `SatakeTheory.bijective_deRhamRestriction_point`: restriction to the whole point.
* `SatakeTheory.nonempty_linearEquiv_pointPushforward_point`: `H^0` is `k`.
* `SatakeTheory.nonempty_linearEquiv_compactDeRham_point`: `H_c^0` is `k`.
* `SatakeTheory.subsingleton_pointPushforward_point`, `subsingleton_compactDeRham_point`: nothing
  in the other degrees.
-/

universe u

open CategoryTheory Abelian Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

local instance : SmoothOfRelativeDimension 0 (Point.point k).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))

local instance : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))

local instance : IsProper (Point.point k).hom := inferInstanceAs (IsProper (𝟙 _))

/-- The structure module of the point is its part of dimension zero. -/
def structureModuleOfDimIso :
    structureModuleOfDim (Point.point k) 0 ≅ structureModule (Point.point k) :=
  have := isIso_sectionsSupportedInι (structureModule (Point.point k))
    (dimensionLocus_eq_top (Point.point k) 0)
  asIso (sectionsSupportedInι (structureModule (Point.point k)) (dimensionLocus (Point.point k) 0))

/-- There is no other part. -/
theorem isZero_structureModuleOfDim {n : ℕ} (hn : n ≠ 0) :
    IsZero (structureModuleOfDim (Point.point k) n) :=
  isZero_sectionsSupportedIn _ (dimensionLocus_eq_bot (Point.point k) 0 hn)

/-- Multiples of the identity are the endomorphisms of the structure module of the point. -/
theorem bijective_smul_id :
    Function.Bijective fun c : k => c • 𝟙 (structureModule (Point.point k)) := by
  refine ⟨fun c c' h => ?_, fun f => ?_⟩
  · by_contra hne
    refine one_ne_zero (α := k) (Point.algebraMap_top_bijective.1 ?_)
    rw [map_one, map_zero]
    have h1 : (c - c') • 𝟙 (structureModule (Point.point k)) = 0 :=
      (sub_smul c c' _).trans (sub_eq_zero.2 h)
    exact congrArg Point.sectionOfHom ((smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne))
  · obtain ⟨c, rfl⟩ := Point.exists_eq_smul_id f
    exact ⟨c, rfl⟩

/-- The endomorphisms of the part of dimension zero, as extensions in degree zero, are a line. -/
theorem bijective_smul_mk₀_id :
    Function.Bijective fun c : k => c • Ext.mk₀ (𝟙 (structureModuleOfDim (Point.point k) 0)) := by
  let ι := structureModuleOfDimIso (k := k)
  have h := ((Ext.mk₀_bijective _ _).comp (ι.conj.symm.toEquiv.bijective)).comp
    (bijective_smul_id (k := k))
  convert h using 1
  funext c
  rw [← Ext.mk₀_smul]
  congr 1
  change _ = ι.hom ≫ (c • 𝟙 _) ≫ ι.inv
  erw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]

/-- The structure module in dimension zero is projective. -/
theorem projective_structureModuleOfDim : Projective (structureModuleOfDim (Point.point k) 0) :=
  Projective.of_iso structureModuleOfDimIso.symm inferInstance

/-- There are no extensions of positive degree of that part by anything. -/
theorem subsingleton_ext {M : SheafOfModules.{u} (differentialOperatorSheaf (Point.point k))}
    {i : ℕ} (hi : 0 < i) : Subsingleton (Ext (structureModuleOfDim (Point.point k) 0) M i) := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have := projective_structureModuleOfDim (k := k)
  exact Ext.subsingleton_of_projective _ M i

/-- Extensions from a zero object vanish. -/
theorem subsingleton_intExt_of_isZero {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    {A B : C} (h : IsZero A) (i : ℤ) : Subsingleton (IntExt A B i) :=
  ⟨fun a b => funext fun m => by
    rw [← Ext.mk₀_id_comp (a m), ← Ext.mk₀_id_comp (b m), h.eq_of_src (𝟙 A) 0]
    simp⟩

section Line

variable {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt.{u} C]

/-- Where the endomorphisms of an object are a line, composition followed by the coordinate on
that line is a perfect pairing. -/
theorem exists_perfect_of_line (O : C)
    (h : Function.Bijective fun c : k => c • Ext.mk₀ (𝟙 O)) :
    ∃ τ : Ext O O (2 * 0) →ₗ[k] k, ∀ i j (hij : i + j = 2 * 0), Function.Bijective
      fun x : Ext O O i => τ.comp (yonedaMap k O (2 * 0) O i j hij x) := by
  let ℓ : k ≃ₗ[k] Ext O O 0 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (Ext.mk₀ (𝟙 O))) h
  refine ⟨ℓ.symm.toLinearMap, fun i j hij => ?_⟩
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
  refine ⟨fun x y hxy => ?_, fun φ => ⟨ℓ (φ (Ext.mk₀ (𝟙 O))), LinearMap.ext fun y => ?_⟩⟩
  · have h1 := ℓ.symm.injective (LinearMap.congr_fun hxy (Ext.mk₀ (𝟙 O)))
    rwa [yonedaMap_apply, yonedaMap_apply, Ext.comp_mk₀_id, Ext.comp_mk₀_id] at h1
  · obtain ⟨c, rfl⟩ := h.2 y
    refine ℓ.injective ((ℓ.apply_symm_apply _).trans ?_)
    simp only [yonedaMap_apply, map_smul]
    rw [Ext.comp_mk₀_id]

/-- Where the maps out of an object into another are a line, so are the extensions of integer
degree zero. -/
theorem nonempty_linearEquiv_intExt_of_line {O M : C} (ι : O ≅ M) {i : ℤ} (hi : i = 0)
    (h : Function.Bijective fun c : k => c • 𝟙 M) : Nonempty (IntExt O M i ≃ₗ[k] k) := by
  let f : k →ₗ[k] Ext O M 0 := LinearMap.toSpanSingleton k _ (Ext.mk₀ ι.hom)
  have hf : Function.Bijective f := by
    have h' := ((Ext.mk₀_bijective O M).comp ι.homFromEquiv.symm.bijective).comp h
    convert h' using 1
    funext c
    simp [f, Ext.mk₀_smul]
  exact ⟨(intExtEquiv O M (m := 0) (by simp [hi])).trans (LinearEquiv.ofBijective f hf).symm⟩

end Line

variable [CharZero k]

/-- Restriction to the whole point is bijective on its part of dimension zero. -/
theorem bijective_deRhamRestriction_structureModuleOfDim {Z : Set (Point.point k).left}
    (hZ : IsClosed Z) (hZu : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction (Point.point k) hZ e).app
      (structureModuleOfDim (Point.point k) 0)).hom := by
  suffices h : ∀ n, Function.Bijective ((SupportDual.equivariantOfExt (k := k)
      (R := differentialOperatorSheaf (Point.point k)) (structureModuleOfDim (Point.point k) n)
      hZ n e).app (structureModuleOfDim (Point.point k) 0)).hom from
    Function.Bijective.piMap h
  intro n
  obtain rfl | hn := eq_or_ne n 0
  · obtain ⟨τ, hτ⟩ := exists_perfect_of_line _ (bijective_smul_mk₀_id (k := k))
    exact bijective_equivariantOfExt_univ hZ hZu τ hτ (hτ 0 0 rfl).1
      (fun i hi => subsingleton_ext (by omega)) (fun i hi => subsingleton_ext (by omega)) e
  · have hO := isZero_structureModuleOfDim (k := k) hn
    have : Subsingleton (IntExt (structureModuleOfDim (Point.point k) n)
      (structureModuleOfDim (Point.point k) 0) ((n : ℤ) + e)) := subsingleton_intExt_of_isZero hO _
    refine ⟨fun a b _ => Subsingleton.elim (α := IntExt _ _ _) a b, fun φ => ⟨0, ?_⟩⟩
    refine Subtype.ext (LinearMap.ext fun b => ?_)
    obtain rfl : b = 0 := funext fun m => by
      rw [← Ext.comp_mk₀_id (b m), hO.eq_of_src (𝟙 _) 0]
      simp
    exact (map_zero _).trans (map_zero _).symm

/-- **Restriction to the whole point is bijective on the structure module.** -/
theorem bijective_deRhamRestriction_point {Z : Set (Point.point k).left} (hZ : IsClosed Z)
    (hZu : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction (Point.point k) hZ e).app
      (structureModule (Point.point k))).hom := by
  have : IsIso ((deRhamRestriction (Point.point k) hZ e).app
      (structureModuleOfDim (Point.point k) 0)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_deRhamRestriction_structureModuleOfDim hZ hZu e)
  have : IsIso ((deRhamRestriction (Point.point k) hZ e).app (structureModule (Point.point k))) :=
    IsIso.of_isIso_fac_left ((deRhamRestriction (Point.point k) hZ e).naturality
      (structureModuleOfDimIso (k := k)).hom)
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-- **The de Rham cohomology of the point in degree zero is the field.** -/
theorem nonempty_linearEquiv_pointPushforward_point :
    Nonempty ((pointPushforward (Point.point k) 0).obj (structureModule (Point.point k)) ≃ₗ[k] k) := by
  obtain ⟨d⟩ := nonempty_linearEquiv_intExt_of_line (k := k)
    (structureModuleOfDimIso (k := k)) (i := ((0 : ℕ) : ℤ) + 0) (by simp) bijective_smul_id
  let E := fun n : ℕ => IntExt (structureModuleOfDim (Point.point k) n)
    (structureModule (Point.point k)) ((n : ℤ) + 0)
  have hbij : Function.Bijective (LinearMap.proj (R := k) (φ := E) 0) := by
    refine ⟨fun a b h => funext fun n => ?_, Function.surjective_eval (β := E) 0⟩
    obtain rfl | hn := eq_or_ne n 0
    · exact h
    · have hO := isZero_structureModuleOfDim (k := k) hn
      have : Subsingleton (E n) := subsingleton_intExt_of_isZero hO _
      exact Subsingleton.elim _ _
  exact ⟨(LinearEquiv.ofBijective _ hbij).trans d⟩

/-- **The compactly supported cohomology of the point in degree zero is the field.** -/
theorem nonempty_linearEquiv_compactDeRham_point {Z : Set (Point.point k).left} (hZ : IsClosed Z)
    (hZu : Z = Set.univ) :
    Nonempty ((compactDeRham (Point.point k) hZ.isLocallyClosed 0).obj
      (structureModule (Point.point k)) ≃ₗ[k] k) := by
  obtain ⟨d⟩ := nonempty_linearEquiv_pointPushforward_point (k := k)
  exact ⟨(LinearEquiv.ofBijective _ (bijective_deRhamRestriction_point hZ hZu 0)).symm.trans d⟩

/-- The de Rham cohomology of the point vanishes outside degree zero. -/
theorem subsingleton_pointPushforward_point
    (M : SheafOfModules.{u} (differentialOperatorSheaf (Point.point k))) {e : ℤ} (he : e ≠ 0) :
    Subsingleton ((pointPushforward (Point.point k) e).obj M) := by
  have h : ∀ n : ℕ, Subsingleton
      (IntExt (structureModuleOfDim (Point.point k) n) M ((n : ℤ) + e)) := fun n => by
    obtain rfl | hn := eq_or_ne n 0
    · exact ⟨fun a b => funext fun m =>
        (subsingleton_ext (M := M) (i := m.1) (by have := m.2; omega)).elim _ _⟩
    · have hO := isZero_structureModuleOfDim (k := k) hn
      exact subsingleton_intExt_of_isZero hO _
  exact inferInstanceAs (Subsingleton
    (∀ n : ℕ, IntExt (structureModuleOfDim (Point.point k) n) M ((n : ℤ) + e)))

/-- The compactly supported cohomology of the point vanishes outside degree zero. -/
theorem subsingleton_compactDeRham_point {Z : Set (Point.point k).left} (hZ : IsClosed Z)
    (hZu : Z = Set.univ) {e : ℤ} (he : e ≠ 0) :
    Subsingleton ((compactDeRham (Point.point k) hZ.isLocallyClosed e).obj
      (structureModule (Point.point k))) :=
  have := subsingleton_pointPushforward_point (structureModule (Point.point k)) he
  (bijective_deRhamRestriction_point hZ hZu e).2.subsingleton

end SatakeTheory

end
