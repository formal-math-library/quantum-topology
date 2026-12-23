/-
Uniqueness of the first coefficient of the R-matrix on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.RCoefficient

/-!
# The boundary of the small spaces and uniqueness of `R₁`

The smooth curves are dense and the spaces are compact and locally path connected.  So on any
Deligne–Mumford data every point of `M(0, 4)`, `M(1, 1)`,
`M(0, 5)` and `M(1, 2)` is joined to the boundary, and uniqueness of `R₁` follows from
`∫ ψ₂² = ∫ ψ₁`.

## Main results

* `coeff_one_eq_of_isDeligneMumford`.
-/

open Set ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

/-- **Uniqueness of `R₁` on Deligne–Mumford data**, given the equality of the two
integrals. -/
theorem coeff_one_eq_of_isDeligneMumford
    {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (hAB : M.integral 1 2 (M.psiClass (1 : Fin 2) ^ 2) = M.integral 1 1 (M.psiClass (0 : Fin 1)))
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V)
    (hF : F.IsSemisimple) (R R' : RMatrix F.pairing) (Θ Θ' : M.ClassFamily V)
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)))
    (hΘ' : M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
    (hΩ' : M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n))) :
    PowerSeries.coeff 1 R.series = PowerSeries.coeff 1 R'.series := by
  have := fun g n => t2Space g n
  have := compactSpace_moduli
  have := subsingleton_space_zero_three hM
  have h₁ : ∀ {g n}, 2 < 2 * g + n → (∀ V : Set (StableNodalCurve.Moduli g n), IsClopen V →
      V.Nonempty → ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0) →
      (∀ x : M.space g n, ∃ y ∈ M.toModularGluingData.boundary g n, Joined y x) ∧
        ∀ x : M.space g (n + 1), ∃ y ∈ M.toModularGluingData.boundary g (n + 1), Joined y x := by
    intro g n h hbd
    have := locallyPathConnectedSpace_moduli h
    have := locallyPathConnectedSpace_moduli (g := g) (n := n + 1) (by omega)
    refine ⟨fun x => ?_, exists_boundary_joined_succ hM h hbd⟩
    obtain ⟨e, hrel, hsep, hnonsep, -⟩ := id hM
    exact exists_boundary_joined M e (mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep) hbd x
  have h04 := h₁ (g := 0) (n := 4) (by norm_num) fun V =>
    exists_nodes_of_isClopen_zero_four (dense_smooth exists_modelFamily)
  have h11 := h₁ (g := 1) (n := 1) (by norm_num) fun V =>
    exists_nodes_of_isClopen_one_one (dense_smooth exists_modelFamily)
  exact coeff_one_eq_of_facts M (integralFacts_of_isDeligneMumford hM)
    (stable_of_nonempty_space hM) h04.1 h04.2 h11.1 h11.2 hAB V F hF R R' Θ Θ' hΘ hΩ hΘ' hΩ'

end StableMappingClass.Moduli
