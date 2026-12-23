import Canon.Lemmas.MainEquivalence.Constants.KoszulValues
import Canon.Lemmas.MainEquivalence.Vacuum.WeightedKoszul

/-!
# Koszul complexes of modules on which a noetherian algebra acts

A noetherian algebra acts on a module over the operators on a chart with weighted coordinates. The
operators of these coordinates, with coefficients in the algebra, may meet the characteristic
variety cleanly. Then the cohomology of their Koszul complex is finitely generated over the algebra.

## Main results

* `Koszul.finite_cohomology_comp_equiv`: the order of the operators does not matter.
* `SatakeTheory.MainEquivalence.finite_valueModule_of_isClean`
-/

noncomputable section

universe u v

open CategoryTheory TensorProduct Koszul DerivedGeometry

/-- **The order of the operators** does not matter for the finiteness of Koszul cohomology. -/
theorem Koszul.finite_cohomology_comp_equiv {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M]
    [Module A M] {n l : ℕ} {g : Fin n → Module.End A M} (hg : ∀ i j, Commute (g i) (g j))
    (σ : Fin l ≃ Fin n) (m : ℤ) [Module.Finite A (Cohomology g (m + n))] :
    Module.Finite A (Cohomology (fun i => g (σ i)) (m + l)) := by
  obtain rfl : l = n := by simpa using Fintype.card_congr σ
  obtain ⟨e⟩ := CochainComplex.nonempty_iteratedCone_comp_perm
    (CochainComplex.endInDegreeZero fun j => ModuleCat.ofHom (g j)) (fun j k => by
      simp only [CochainComplex.endInDegreeZero, ← Functor.map_comp,
        CochainComplex.ofHom_comm (hg j k)]) σ
  exact .equiv ((homologyEquiv _ (fun i j => CochainComplex.ofHom_comm (hg i j)) rfl).symm ≪≫ₗ
    ((HomologicalComplex.homologyFunctor _ _ m).mapIso e).toLinearEquiv ≪≫ₗ
    homologyEquiv _ (fun i j => CochainComplex.ofHom_comm (hg (σ i) (σ j))) rfl)

namespace SatakeTheory.MainEquivalence

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] [IsNoetherianRing A] [IsNoetherianRing (A ⊗[k] R)] {n : ℕ}
  {c : CoordinateSystem k R (Fin n)} {W : c.differentialFrame.WeightedCoordinates k}
  {M : ModuleCat.{u} (differentialOperators k R)} (β : A →ₐ[k] End M) {J : Finset (Fin n)}

open ModuleCat in
/-- **The Koszul cohomology of a module on which a noetherian algebra acts** is finitely generated
if the operators meet the characteristic variety cleanly. -/
theorem finite_valueModule_of_isClean
    (hM : letI := coefficientModule β; Module.Finite (A ⊗[k] differentialOperators k R) M)
    [Module ℚ M] (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (hJ : letI := coefficientModule β; (W.withCoefficients A).IsClean J M) {l : ℕ}
    (σ : Fin l ≃ Fin n) (m : ℤ) : Module.Finite A (valueModule
      (koszulHomology k (fun i j => W.commute_operator (σ i) (σ j)) m) β.toRingHom) := by
  let := coefficientModule β
  let : Module A M := Module.compHom M (algebraMap A (A ⊗[k] differentialOperators k R))
  have : IsScalarTower A (A ⊗[k] differentialOperators k R) M :=
    ⟨fun a b x ↦ (congrArg (· • x) (Algebra.smul_def a b)).trans (mul_smul _ b x)⟩
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  rw [← W.eulerEnd_withCoefficients β] at hE
  have h := hJ.finite_homology hE m
  have : Module.Finite A (Cohomology ((W.withCoefficients A).toEnd M) (m + n)) :=
    .equiv (homologyEquiv _ (W.withCoefficients A).ofHom_toEnd_comm rfl)
  have := finite_cohomology_comp_equiv ((W.withCoefficients A).commute_toEnd M) σ m
  refine finite_valueModule_koszulHomology (fun i j => W.commute_operator (σ i) (σ j)) β.toRingHom
    (g := fun i => (W.withCoefficients A).toEnd M (σ i)) (fun a x ↦ ?_) (fun i x ↦ ?_) m
  · refine Eq.symm ((tmul_smul_coefficientModule β a 1 x).trans ?_)
    rw [one_smul]
    rfl
  · refine (congrArg (· • x) (W.operator_withCoefficients A (σ i))).trans
      ((tmul_smul_coefficientModule β 1 _ x).trans ?_)
    rw [map_one]
    rfl

end SatakeTheory.MainEquivalence

end
