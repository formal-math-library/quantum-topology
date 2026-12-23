import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.LinearSections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ShiftedCoefficients
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Proofs.RelativeNerveSectionsEquivalence

/-!
# Sections of split fibres are connected

Over points of the de Rham line with sheets, one a chart sheet, the fibres at a rational point of
a smooth algebra along `z.alg ⊗ (C ⊕ N[j] → C)` have connected spaces of sections for `j` at least
two: they are the coefficients in a simplicial module that vanishes below dimension two.

## Main results

* `LanglandsStatement.FormalLine.subsingleton_π₀_coefficientSections`
* `LanglandsStatement.FormalLine.subsingleton_π₀_splitFibresSections`
* `LanglandsStatement.FormalLine.exists_comp_eq_splitFibresSections`
* `LanglandsStatement.FormalLine.exists_comp_eq_splitFibresSections_of_smooth`
-/

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.LanglandsStatement.FormalLine

open _root_.LanglandsStatement.FormalLine
open _root_.DerivedGeometry DerivedGeometry.DeRhamLine CommDGAlgCat

universe u

section Coefficients

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} {t : SheetsOf J} {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)}
  (P : SimplicialObject (ModuleCat.{u + 1} k))

/-- The sections of coefficients with nothing below dimension two have at most one component. -/
theorem subsingleton_π₀_coefficientSections (ht : IsChartSheet t hQ) [Subsingleton (P.obj (op ⦋0⦌))]
    [Subsingleton (P.obj (op ⦋1⦌))] :
    Subsingleton (SSet.π₀
      (mapOver (𝟙 (nerve (SheetsOf J))) (Export.relativeNerve.proj (coefficientDiagram J P)))) := by
  refine ⟨fun a b => ?_⟩
  induction a with | mk x => ?_
  induction b with | mk y => ?_
  obtain ⟨e, rfl, rfl⟩ : ∃ e : (∂Δ[1] : SSet.{u + 1}) ⟶ _,
      e.app _ (boundaryVertex 0 0) = x ∧ e.app _ (boundaryVertex 0 1) = y :=
    exists_boundary_one x y
  obtain ⟨σ, hσ⟩ := exists_comp_eq_coefficientSections_of_subsingleton P ht e
  obtain ⟨E⟩ := (boundary_one_extension_iff e).1 ⟨σ, hσ⟩
  exact SSet.π₀.sound E

end Coefficients

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [Algebra k H]
  [Algebra.Smooth k H] {εH : H →ₐ[k] k} {r : ℕ} (f : Fin r → RingHom.ker εH)
  (b : Module.Basis (Fin r) k (RingHom.ker εH).Cotangent)

/-- **Sections of the split fibres of a shift are connected.** -/
theorem subsingleton_π₀_splitFibresSections (hb : ∀ i, b i = (RingHom.ker εH).toCotangent (f i))
    {Q : ObjectProperty (LinePoint k)}
    {J : Q.FullSubcategory ⥤ Type u} {t : SheetsOf J} {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)}
    (ht : IsChartSheet t hQ)
    (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
    [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ} (hj : 2 ≤ j) :
    Subsingleton (SSet.π₀ (mapOver (𝟙 (nerve (SheetsOf J))) (Export.relativeNerve.proj
      (sheetsIncl J ⋙ splitFibres εH (squareZeroShiftFst k C N j) ⋙
        SSet.uliftFunctor.{u + 1, u})))) := by
  obtain ⟨q, hq⟩ := exists_coordinateMap (k := k) fun i => (f i : H)
  let p := squareZeroShiftFst k C N j
  have : Subsingleton ((kernelTuples p r).obj (op ⦋0⦌)) :=
    subsingleton_kernelTuples_squareZeroShift r C N 0 (by omega)
  have : Subsingleton ((kernelTuples p r).obj (op ⦋1⦌)) :=
    subsingleton_kernelTuples_squareZeroShift r C N 1 (by omega)
  have := subsingleton_π₀_coefficientSections (kernelTuples p r) ht
  refine Monadicity.subsingleton_π₀_sections
    (α := Functor.whiskerLeft (sheetsIncl J) (splitFibresValue p f q hq))
    (fun z => kanComplex_splitFibres εH p (surjective_squareZeroShiftFst C N) _)
    (kanComplex_coefficientDiagram J _) (fun z => ?_) _
  exact isWeakEquivalence_splitFibresValue p f q hq (mul_eq_zero_of_squareZeroShiftFst k C N j)
    b hb _

/-- **Vertices of the sections of the split fibres of a shift are joined.** -/
theorem exists_comp_eq_splitFibresSections (hb : ∀ i, b i = (RingHom.ker εH).toCotangent (f i))
    {Q : ObjectProperty (LinePoint k)}
    {J : Q.FullSubcategory ⥤ Type u} {t : SheetsOf J} {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)}
    (ht : IsChartSheet t hQ)
    (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
    [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ} (hj : 2 ≤ j)
    (a : (∂Δ[1] : SSet.{u + 1}) ⟶ mapOver (𝟙 (nerve (SheetsOf J))) (Export.relativeNerve.proj
      (sheetsIncl J ⋙ splitFibres εH (squareZeroShiftFst k C N j) ⋙
        SSet.uliftFunctor.{u + 1, u}))) :
    ∃ σ, ∂Δ[1].ι ≫ σ = a := by
  have := subsingleton_π₀_splitFibresSections f b hb ht C N hj
  have := (Monadicity.leftFibrations_proj (sheetsIncl J ⋙
    splitFibres εH (squareZeroShiftFst k C N j) ⋙ SSet.uliftFunctor.{u + 1, u}) fun z =>
      kanComplex_splitFibres εH _ (surjective_squareZeroShiftFst C N) _).kanComplex_mapOver
        (𝟙 (nerve (SheetsOf J)))
  exact (boundary_one_extension_iff a).2
    (HigherCat.nonempty_edge_of_π₀_mk_eq _ (Subsingleton.elim _ _))

omit [Algebra ℚ k] in
variable (εH) in
/-- The cotangent space at a rational point of a smooth algebra has lifts of a finite basis. -/
theorem exists_cotangentLifts :
    ∃ (r : ℕ) (f : Fin r → RingHom.ker εH) (b : Module.Basis (Fin r) k
      (RingHom.ker εH).Cotangent), ∀ i, b i = (RingHom.ker εH).toCotangent (f i) := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : Module.Finite H (RingHom.ker εH).Cotangent :=
    Module.Finite.of_surjective (RingHom.ker εH).toCotangent (Ideal.toCotangent_surjective _)
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := H) (M := (RingHom.ker εH).Cotangent)
  have : Module.Finite k (RingHom.ker εH).Cotangent := by
    refine Module.Finite.of_surjective (Fintype.linearCombination k v) fun x => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun H).1
      (hv ▸ Submodule.mem_top (x := x))
    refine ⟨fun i => εH (c i), ?_⟩
    rw [Fintype.linearCombination_apply, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨y, hy⟩ := (RingHom.ker εH).toCotangent_surjective (v i)
    rw [← hy, ← IsScalarTower.algebraMap_smul H, ← map_smul, ← map_smul]
    refine (RingHom.ker εH).toCotangent_eq.2 ?_
    refine (congrArg (· ∈ RingHom.ker εH ^ 2) (sub_mul _ (c i) (y : H))).mp ?_
    exact pow_two (RingHom.ker εH) ▸ Ideal.mul_mem_mul
      (RingHom.mem_ker.2 (by simp [map_sub])) y.2
  choose f hf using fun i => (RingHom.ker εH).toCotangent_surjective
    (Module.finBasis k (RingHom.ker εH).Cotangent i)
  exact ⟨_, f, Module.finBasis k _, fun i => (hf i).symm⟩

variable (εH) in
/-- **Vertices of the sections of the split fibres of a shift are joined**, at any rational
point. -/
theorem exists_comp_eq_splitFibresSections_of_smooth {Q : ObjectProperty (LinePoint k)}
    {J : Q.FullSubcategory ⥤ Type u} {t : SheetsOf J} {hQ : ∀ z, Q z → ∀ m, Q (z.thickening m)}
    (ht : IsChartSheet t hQ) (C N : Type u) [CommRing C] [Algebra k C]
    [AddCommGroup N] [Module k N] [Module C N] [Module Cᵐᵒᵖ N] [IsCentralScalar C N]
    [IsScalarTower k C N] {j : ℤ} (hj : 2 ≤ j)
    (a : (∂Δ[1] : SSet.{u + 1}) ⟶ mapOver (𝟙 (nerve (SheetsOf J))) (Export.relativeNerve.proj
      (sheetsIncl J ⋙ splitFibres εH (squareZeroShiftFst k C N j) ⋙
        SSet.uliftFunctor.{u + 1, u}))) :
    ∃ σ, ∂Δ[1].ι ≫ σ = a := by
  obtain ⟨_, f, b, hb⟩ := exists_cotangentLifts εH
  exact exists_comp_eq_splitFibresSections f b hb ht C N hj a

end SatakeTheory.RankOne.LanglandsStatement.FormalLine

end
