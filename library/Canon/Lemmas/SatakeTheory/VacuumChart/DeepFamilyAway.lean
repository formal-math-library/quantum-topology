import Canon.Lemmas.SatakeTheory.VacuumChart.DeepFamilyNear
import Canon.Lemmas.SatakeTheory.VacuumChart.LiftingSubmersive

/-!
# Deep families over open sets of their parameters

A deep family of torsors, restricted to the parameters where a function is not zero, is a deep
family.

## Main result

* `SatakeTheory.CoarseFunctor.DeepFamily.exists_away`
-/

noncomputable section

open HopfAlgebra (PointDerivation adjointCoact BorelTorus IsReductive)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.DeepFamily

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] (hG : IsReductive k H) {C : TwoChartCurve k}
  {P : BorelTorus k H Λ} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}

include hG in
/-- **The restriction of a deep family** to a basic open set of its parameters. -/
theorem exists_away (D : DeepFamily C P hd) {f : D.Base} (hf : f ≠ 0) :
    ∃ (D' : DeepFamily C P hd) (π : D.Base →ₐ[k] D'.Base) (e : Fin D.rank ≃ Fin D'.rank)
      (m : D.family ⟶ D'.family),
      (letI := π.toRingHom.toAlgebra; IsLocalization.Away f D'.Base) ∧
      Nonempty (TwoChartTorsor.Hom π D.torus D'.torus) ∧ (∀ i, D'.weight (e i) = D.weight i) ∧
      (∀ x, m.base.hom (.C x : MvPolynomial (Fin D.rank) D.Base) =
        (.C (π x) : MvPolynomial (Fin D'.rank) D'.Base)) ∧
      ∀ i, m.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) =
        (.X (e i) : MvPolynomial (Fin D'.rank) D'.Base) :=
  exists_deepFamily_away hG hd D.coordinates D.eq_of_nonempty_hom D.degree_pos D.hasNoMaps
    D.reduction D.neg_weight_mem D.weight_ne_zero D.row_mem hf
    (fun φ _ ↦ D.existsUnique_sub_sum_mem φ) D.inclusion D.field_map
    ((Ideal.eq_top_iff_one _).2 (isSubmersive_iff_one_mem.1
      (isSubmersive_of_hasInfinitesimalLifting D.hasInfinitesimalLifting)) ▸ Submodule.mem_top)

end SatakeTheory.CoarseFunctor.DeepFamily
