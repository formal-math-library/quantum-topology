import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunctionUnit
import Canon.Lemmas.CategoryTheory.Triangulated.AdjunctionDevissage
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Functors that are fully faithful on finitely many charts

Let a triangulated functor `P` with a right adjoint become fully faithful after restriction to the
members of a finite family of charts. Then every object maps to one on which `P` is fully faithful,
with a cone that vanishes on all charts.

## Main results

* `CategoryTheory.Adjunction.isIso_unit_app_of_square`: objects from one chart.
* `CategoryTheory.Triangulated.exists_trW_of_charts`: all objects.
-/

universe v v'

namespace CategoryTheory

open Limits Pretriangulated

/-- A left adjoint that becomes fully faithful on a chart is fully faithful on maps to objects that
come from the chart. -/
theorem Adjunction.isIso_unit_app_of_square {C C' D D' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] {P : C ⥤ C'} {S : C' ⥤ C} (adj : P ⊣ S) {L : C ⥤ D} {R : D ⥤ C}
    (adjL : L ⊣ R) {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adjL' : L' ⊣ R') {Q : D ⥤ D'} [Q.Full]
    [Q.Faithful] (e : L ⋙ Q ≅ P ⋙ L') (N : C) [IsIso (adjL.unit.app N)]
    [IsIso (adjL'.unit.app (P.obj N))] : IsIso (adj.unit.app N) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun X => ?_
  have h₁ : Function.Bijective fun φ : X ⟶ N => Q.map (L.map φ) :=
    (Functor.FullyFaithful.ofFullyFaithful Q).homEquiv.bijective.comp
      (adjL.bijective_map_of_isIso_unit_app X N)
  have h₂ : Function.Bijective fun φ : X ⟶ N => L'.map (P.map φ) := by
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      (((e.app X).homCongr (e.app N)).bijective.comp h₁)
    exact (Iso.inv_comp_eq _).2 (e.hom.naturality φ)
  have h₃ : Function.Bijective fun φ : X ⟶ N => P.map φ :=
    (Function.Bijective.of_comp_iff' (adjL'.bijective_map_of_isIso_unit_app _ _) _).1 h₂
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((adj.homEquiv X (P.obj N)).bijective.comp h₃)
  exact (adj.homEquiv_unit ..).trans (adj.unit_naturality φ)

namespace Triangulated

variable {C C' : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {ι : Type*} {D : ι → Type*} [∀ i, Category.{v} (D i)] [∀ i, HasZeroObject (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ i, Preadditive (D i)]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  {L : ∀ i, C ⥤ D i} {R : ∀ i, D i ⥤ C} (adj : ∀ i, L i ⊣ R i)
  [∀ i, (L i).CommShift ℤ] [∀ i, (L i).IsTriangulated]
  [∀ i, (R i).Full] [∀ i, (R i).Faithful]

include adj in
/-- **Removing finitely many charts**: every object receives a map from one that vanishes on all
charts, with a cone built from objects that come from the charts. -/
theorem exists_trW_of_charts [Finite ι]
    (hker : ∀ i j X, IsZero ((L j).obj X) → IsZero ((L j).obj ((R i).obj ((L i).obj X))))
    (𝒮 : ObjectProperty C) [𝒮.IsTriangulated]
    (h𝒮 : ∀ i Y, 𝒮 ((R i).obj Y)) (X : C) :
    ∃ (T : C) (f : T ⟶ X), 𝒮.trW f ∧ ∀ i, IsZero ((L i).obj T) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ (T : C) (f : T ⟶ X), 𝒮.trW f ∧ ∀ i ∈ s, IsZero ((L i).obj T) by
    obtain ⟨T, f, hf, h⟩ := this Finset.univ
    exact ⟨T, f, hf, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨X, 𝟙 X, 𝒮.trW.id_mem X, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    obtain ⟨T, f, hf, hT⟩ := ih
    obtain ⟨Z, g, h, hZ, hi, hother⟩ := exists_unit_triangle adj hker i T
    have h₀ := inv_rot_of_distTriang _ hZ
    refine ⟨Z⟦(-1 : ℤ)⟧, _, 𝒮.trW.comp_mem _ _ (ObjectProperty.trW.mk 𝒮 h₀ (h𝒮 i _)) hf,
      fun j hj => ?_⟩
    have : IsZero ((L j).obj Z) := by
      obtain rfl | hj := Finset.mem_insert.1 hj
      · exact hi
      · exact hother j (hT j hj)
    exact ((shiftFunctor (D j) (-1 : ℤ)).map_isZero this).of_iso
      (((L j).commShiftIso (-1 : ℤ)).app Z)

end Triangulated

end CategoryTheory
