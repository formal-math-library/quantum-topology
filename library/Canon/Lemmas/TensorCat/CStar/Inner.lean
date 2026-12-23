import Canon.Lemmas.TensorCat.CStar.Defs
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.CategoryTheory.Retract

/-!
# C*-categories: the Hermitian form on the morphisms out of a simple object

In a locally finite `ℂ`-linear category with a dagger that satisfies the two positivity laws
(`TensorCat.IsCStarCat`), the endomorphisms of a simple object `S` are the scalars, so for two
morphisms `u`, `v` from `S` to an object `Y` the composite `u ≫ v†` is the multiple of the
identity by the scalar `TensorCat.daggerInner u v`. This form is Hermitian and positive definite,
so the morphisms from `S` to `Y` have orthonormal bases; in such a basis the trace of
composition with an endomorphism of `Y` is the sum of its diagonal coefficients.

A unitary fusion category and a unitary module category with a C*-positive dagger satisfy the two
positivity laws.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace FurtherNotions

open TensorCat

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [U : IsUnitaryFusion C]

/-- A unitary fusion category satisfies the two positivity laws. -/
instance isCStarCat : IsCStarCat C :=
  ⟨U.eq_zero_of_dagger_comp_self, fun _ _ => U.exists_comp_dagger_eq⟩

/-- A unitary fusion category is a C*-fusion category. -/
theorem isCStarFusion : IsCStarFusion C :=
  { U with cstarPositive := IsCStarCat.cstarPositive }

end FurtherNotions

namespace TensorCat

open DaggerCategory

/-- A unitary module category whose dagger is C*-positive satisfies the two positivity laws. -/
theorem IsCStarCat.of_isUnitaryModuleCategory (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
    [DaggerCategory M] [IsUnitaryModuleCategory C M] (hM : IsCStarPositive M) : IsCStarCat M :=
  ⟨fun f h => IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C) f h, hM⟩

/-- A unitary module category is locally finite and has finitely many classes of simple
objects. -/
theorem IsUnitaryModuleCategory.isLocallyFinite_and_finite (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryFusion C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction C M] [DaggerCategory M] [IsUnitaryModuleCategory C M] :
    IsLocallyFinite ℂ M ∧ Finite (SimpleClass M) := by
  have h1 : IsModuleCategory ℂ C M := IsUnitaryModuleCategory.toIsModuleCategory
  have h2 : IsFiniteAbelian ℂ M := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).1
  exact ⟨h1.toIsLocallyFinite, SimpleClass.finite_of_isFiniteAbelian ℂ M⟩

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [DaggerCategory D] [IsCStarCat D]

omit [IsLocallyFinite ℂ D] in
/-- The other positivity law: `f ≫ f† = 0` only for `f = 0`. -/
theorem IsCStarCat.eq_zero_of_comp_dagger_self {X Y : D} (f : X ⟶ Y) (h : f ≫ dagger f = 0) :
    f = 0 := by
  have h' : dagger (dagger f) ≫ dagger f = 0 := by rw [dagger_dagger, h]
  exact (dagger_eq_zero_iff f).1 (IsCStarCat.eq_zero_of_dagger_comp_self (dagger f) h')

omit [DaggerCategory D] [IsCStarCat D] in
/-- The endomorphisms of a simple object of a locally finite `ℂ`-linear category are the
scalars. -/
theorem bijective_algebraMap_end_of_simple' (S : D) [Simple S] :
    Function.Bijective (algebraMap ℂ (End S)) :=
  IsLocallyFinite.bijective_algebraMap_end ℂ S

omit [IsCStarCat D] in
/-- For morphisms out of a simple object, `u ≫ v†` is the multiple of the identity by
`daggerInner u v`. -/
theorem comp_dagger_eq_daggerInner_smul {S Y : D} [Simple S] (u v : S ⟶ Y) :
    u ≫ dagger v = daggerInner u v • 𝟙 S :=
  (endScalar_smul_id_eq (bijective_algebraMap_end_of_simple' S) (u ≫ dagger v)).symm

omit [IsCStarCat D] in
/-- The form is additive in its first variable. -/
theorem daggerInner_add_left {S Y : D} [Simple S] (u u' v : S ⟶ Y) :
    daggerInner (u + u') v = daggerInner u v + daggerInner u' v := by
  unfold daggerInner
  rw [Preadditive.add_comp, endScalar_add (bijective_algebraMap_end_of_simple' S)]

omit [IsCStarCat D] in
/-- The form is linear in its first variable. -/
theorem daggerInner_smul_left {S Y : D} [Simple S] (c : ℂ) (u v : S ⟶ Y) :
    daggerInner (c • u) v = c * daggerInner u v := by
  unfold daggerInner
  rw [Linear.smul_comp, endScalar_smul (bijective_algebraMap_end_of_simple' S)]

omit [IsCStarCat D] in
/-- The form is additive in its second variable. -/
theorem daggerInner_add_right {S Y : D} [Simple S] (u v v' : S ⟶ Y) :
    daggerInner u (v + v') = daggerInner u v + daggerInner u v' := by
  unfold daggerInner
  rw [map_add, Preadditive.comp_add, endScalar_add (bijective_algebraMap_end_of_simple' S)]

omit [IsCStarCat D] in
/-- The form is conjugate-linear in its second variable. -/
theorem daggerInner_smul_right {S Y : D} [Simple S] (c : ℂ) (u v : S ⟶ Y) :
    daggerInner u (c • v) = starRingEnd ℂ c * daggerInner u v := by
  unfold daggerInner
  rw [dagger_smul, Linear.comp_smul, endScalar_smul (bijective_algebraMap_end_of_simple' S)]

omit [IsLocallyFinite ℂ D] [IsCStarCat D] in
/-- The form vanishes when its first variable does. -/
theorem daggerInner_zero_left {S Y : D} [Simple S] (v : S ⟶ Y) :
    daggerInner (0 : S ⟶ Y) v = 0 := by
  unfold daggerInner
  rw [Limits.zero_comp, endScalar_zero]

omit [IsCStarCat D] in
/-- The form of a finite sum in the first variable. -/
theorem daggerInner_sum_left {S Y : D} [Simple S] {ι : Type*} (s : Finset ι) (u : ι → (S ⟶ Y))
    (v : S ⟶ Y) : daggerInner (∑ i ∈ s, u i) v = ∑ i ∈ s, daggerInner (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [daggerInner_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, daggerInner_add_left, ih]

omit [IsCStarCat D] in
/-- The form is Hermitian. -/
theorem conj_daggerInner {S Y : D} [Simple S] (u v : S ⟶ Y) :
    starRingEnd ℂ (daggerInner u v) = daggerInner v u := by
  have h : (starRingEnd ℂ (daggerInner u v)) • 𝟙 S = daggerInner v u • 𝟙 S := by
    rw [← comp_dagger_eq_daggerInner_smul v u, ← dagger_id S, ← dagger_smul,
      ← comp_dagger_eq_daggerInner_smul u v, dagger_comp, dagger_dagger]
  exact smul_id_injective ℂ (id_nonzero S) h

/-- The form is positive. -/
theorem daggerInner_self_nonneg {S Y : D} [Simple S] (u : S ⟶ Y) : 0 ≤ daggerInner u u := by
  obtain ⟨g, hg⟩ := IsCStarCat.cstarPositive (D := D) u
  obtain ⟨c, hc⟩ := exists_smul_id_eq (bijective_algebraMap_end_of_simple' S) g
  have h : daggerInner u u • 𝟙 S = (c * starRingEnd ℂ c) • 𝟙 S := by
    rw [← comp_dagger_eq_daggerInner_smul, hg, ← hc, dagger_smul, dagger_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, smul_smul]
  rw [smul_id_injective ℂ (id_nonzero S) h, Complex.mul_conj]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg c)

/-- The form is definite. -/
theorem daggerInner_self_eq_zero_iff {S Y : D} [Simple S] (u : S ⟶ Y) :
    daggerInner u u = 0 ↔ u = 0 := by
  unfold daggerInner
  rw [endScalar_eq_zero_iff (bijective_algebraMap_end_of_simple' S)]
  exact ⟨IsCStarCat.eq_zero_of_comp_dagger_self u, fun h => by rw [h, Limits.zero_comp]⟩

omit [IsLocallyFinite ℂ D] [IsCStarCat D] in
/-- Composition with `x` is adjoint to composition with `x†`. -/
theorem daggerInner_comp_left {S Y Z : D} (u : S ⟶ Y) (x : Y ⟶ Z) (v : S ⟶ Z) :
    daggerInner (u ≫ x) v = daggerInner u (v ≫ dagger x) := by
  unfold daggerInner
  rw [dagger_comp, dagger_dagger, Category.assoc]

/-- The inner product on the morphisms out of a simple object, in Mathlib's convention:
`inner u v = daggerInner v u`, conjugate-linear in the first variable. -/
@[reducible] noncomputable def homInnerCore (S Y : D) [Simple S] :
    InnerProductSpace.Core ℂ (S ⟶ Y) where
  inner u v := daggerInner v u
  conj_inner_symm u v := conj_daggerInner u v
  re_inner_nonneg u := (Complex.nonneg_iff.mp (daggerInner_self_nonneg u)).1
  add_left u v w := daggerInner_add_right w u v
  smul_left u v c := daggerInner_smul_right c v u
  definite u h := (daggerInner_self_eq_zero_iff u).mp h

/-- Orthonormal bases: the morphisms from a simple object `S` to `Y` have a basis `v`, indexed by
`Fin (dim Hom(S, Y))`, with `v a ≫ (v b)† = δ_{ab} 𝟙`; every `u : S ⟶ Y` is
`∑ a, (u ≫ (v a)†) ≫ v a`, and the trace of `u ↦ u ≫ x` is `∑ a, daggerInner (v a ≫ x) (v a)`. -/
theorem exists_orthonormal_hom (S Y : D) [Simple S] :
    ∃ v : Fin (Module.finrank ℂ (S ⟶ Y)) → (S ⟶ Y),
      (∀ a b, v a ≫ dagger (v b) = if a = b then 𝟙 S else 0) ∧
      (∀ u : S ⟶ Y, ∑ a, (u ≫ dagger (v a)) ≫ v a = u) ∧
      ∀ x : End Y, homTrace S Y x = ∑ a, daggerInner (v a ≫ x) (v a) := by
  let core : InnerProductSpace.Core ℂ (S ⟶ Y) := homInnerCore S Y
  let _ : NormedAddCommGroup (S ⟶ Y) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ Y) _ _ _ core
  let _ : InnerProductSpace ℂ (S ⟶ Y) := InnerProductSpace.ofCore _
  have : Module.Finite ℂ (S ⟶ Y) := IsLocallyFinite.finite_hom (k := ℂ) S Y
  let b : OrthonormalBasis (Fin (Module.finrank ℂ (S ⟶ Y))) ℂ (S ⟶ Y) :=
    stdOrthonormalBasis ℂ (S ⟶ Y)
  have hinner : ∀ u w : S ⟶ Y, inner ℂ u w = daggerInner w u := fun _ _ => rfl
  refine ⟨fun a => b a, fun a a' => ?_, fun u => ?_, fun x => ?_⟩
  · rw [comp_dagger_eq_daggerInner_smul, ← hinner, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : a = a'
    · rw [if_pos h.symm, if_pos h, one_smul]
    · rw [if_neg (Ne.symm h), if_neg h, zero_smul]
  · have h := b.sum_repr' u
    simp only [hinner] at h
    simp only [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]
    exact h
  · have h := LinearMap.trace_eq_sum_inner (Linear.rightComp ℂ S (show Y ⟶ Y from x)) b
    simp only [hinner] at h
    exact h

/-- A non-zero morphism out of a simple object is a multiple of an isometry. -/
theorem exists_smul_isometry_of_ne_zero {S Y : D} [Simple S] {f : S ⟶ Y} (hf : f ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • f) ≫ dagger (c • f) = 𝟙 S := by
  obtain ⟨h0, him⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg f)
  have hne : daggerInner f f ≠ 0 := fun h => hf ((daggerInner_self_eq_zero_iff f).mp h)
  have hpos : 0 < (daggerInner f f).re := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h.symm him.symm) hne
  have hr : daggerInner f f = ((daggerInner f f).re : ℂ) :=
    Complex.ext rfl (by simpa using him.symm)
  set r : ℝ := (daggerInner f f).re with hrdef
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hpos
  refine ⟨((Real.sqrt r)⁻¹ : ℝ), ?_, ?_⟩
  · exact_mod_cast (inv_pos.mpr hs).ne'
  · rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      comp_dagger_eq_daggerInner_smul, smul_smul, hr, Complex.conj_ofReal]
    have : ((Real.sqrt r)⁻¹ : ℝ) * ((Real.sqrt r)⁻¹ : ℝ) * r = 1 := by
      have h2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hpos.le
      field_simp
      nlinarith [h2]
    have h3 : (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
      exact_mod_cast this
    rw [h3, one_smul]

end TensorCat
