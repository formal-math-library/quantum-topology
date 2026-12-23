import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Twist
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus

/-!
# Sections of the twisting sheaves

For `m > 0` the `m`-th power of a homogeneous coordinate is a section of `𝒪(m)` without zeros
exactly on the chart of the coordinate.

## Main results

* `StatementNotions.isInvertible_twist`: the twisting sheaves are line bundles.
* `StatementNotions.exists_nonvanishingLocus_eq_chart`: the power of a coordinate.
-/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Scheme.Modules

namespace StatementNotions

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t) (m : ℕ)

/-- Every point lies in a chart. -/
theorem exists_mem_chart (x : Y) : ∃ j, x ∈ D.chart j :=
  Opens.mem_iSup.1 (D.iSup_chart.ge (show x ∈ (⊤ : Y.Opens) from trivial))

/-- The twisting sheaves are line bundles. -/
theorem isInvertible_twist : (D.twist m).IsInvertible :=
  isInvertible_of_isGenerator fun x => by
    obtain ⟨j, hj⟩ := exists_mem_chart D x
    exact ⟨D.chart j, hj, D.twistGenerator m j, fun _ h => D.bijective_smul_twistGenerator m h⟩

/-- A section of `𝒪(m)` whose zeros are those of the `m`-th power of a coordinate. -/
theorem exists_nonvanishingLocus_eq_chart (hm : 0 < m) (j : D.index) :
    ∃ s : Γ(D.twist m, ⊤), nonvanishingLocus _ s = D.chart j := by
  obtain ⟨σ, hσ⟩ := TransitionCocycle.exists_coordinate_eq (C := D.twistCocycle m)
    (M := functionsModule Y) (W := ⊤)
    (fun k => (show Γ(functionsModule Y, D.chart k ⊓ ⊤) from
      Y.presheaf.map (homOfLE inf_le_left).op (D.ratio k j ^ m))) fun i k => by
    have h := D.ratio_mul_res (W := D.chart i ⊓ D.chart k ⊓ ⊤) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) j
    show toFunctions (_ • _) = toFunctions _
    rw [toFunctions_smul, toFunctions_res, toFunctions_res]
    simp only [ProjectiveChartData.twistCocycle, toFunctions, map_pow,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    rw [← mul_pow, h]
  refine ⟨σ, ?_⟩
  ext x
  obtain ⟨l, hl⟩ := exists_mem_chart D x
  have h1 : (D.twist m).res le_top σ = (D.ratio l j ^ m) • D.twistGenerator m l := by
    have h := congrArg ((D.twist m).res (le_inf le_rfl le_top : D.chart l ≤ D.chart l ⊓ ⊤))
      ((D.twistCocycle m).res_eq_coordinate_smul_generator σ l)
    rw [hσ, res_smul, res_res, res_res, res_self] at h
    refine h.trans (congrArg (· • _) ?_)
    exact (resRing_resRing _ _ _).trans (ConcreteCategory.congr_hom (Y.presheaf.map_id _) _)
  show x ∈ nonvanishingLocus _ _ ↔ x ∈ D.chart j
  rw [mem_nonvanishingLocus_iff (fun _ h => D.bijective_smul_twistGenerator m h) h1 hl,
    Y.basicOpen_pow _ hm, D.basicOpen_ratio]
  exact ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩

end StatementNotions
