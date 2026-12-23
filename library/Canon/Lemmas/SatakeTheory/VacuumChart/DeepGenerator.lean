import Canon.Lemmas.SatakeTheory.VacuumChart.DeepFamilyAway
import Canon.Lemmas.SatakeTheory.VacuumChart.DeepScaling
import Canon.Lemmas.SatakeTheory.VacuumChart.NegativeVariables

/-!
# Generators of lines on deep families

A line on the stack of bundles has a generator on a deep family, after a restriction to a basic open
set of its parameters that contains a given point: the multiplicative group acts on the family with
negative weights of the other coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.DeepFamily.exists_generator`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry
open HopfAlgebra (PointDerivation adjointCoact BorelTorus IsReductive)
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)

universe u

namespace SatakeTheory.CoarseFunctor.DeepFamily

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]
  (hG : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {P : BorelTorus k H Λ} (D : DeepFamily C.toTwoChartCurve P hd)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

include hG in
/-- **A deep family has a generator of a line near each point**. -/
theorem exists_generator {z : D.Base →ₐ[k] k}
    {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k}
    (u : TwoChartTorsor.Hom z D.torus U₀) :
    ∃ (D' : DeepFamily C.toTwoChartCurve P hd) (z' : D'.Base →ₐ[k] k) (l : L.module D'.bundle),
      Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj D'.bundle) {l} = ⊤ ∧
        Nonempty (TwoChartTorsor.Hom z' D'.torus U₀) := by
  obtain ⟨s, hX, hC⟩ := D.exists_scaling_bundle hG
  obtain ⟨l, f, hzf, hf⟩ := s.exists_span_map_eq_top AlgEquiv.refl (fun i => by
    simpa using D.degree_pos _ (D.neg_weight_mem i)) hX hC L z
  obtain ⟨D', π, -, m, hπ, ⟨w⟩, -, hm, -⟩ := D.exists_away hG (f := f) (by
    rintro rfl
    exact zero_ne_one ((map_zero z).symm.trans hzf))
  let _ := π.toRingHom.toAlgebra
  have : IsScalarTower k D.Base D'.Base := .of_algebraMap_eq fun c => (π.commutes c).symm
  obtain ⟨q, rfl⟩ := (D.restriction.arrow_bijective D'.restriction).2 m
  have hz (r : Submonoid.powers f) : IsUnit (z r) := by
    obtain ⟨_, j, rfl⟩ := r
    rw [map_pow, hzf, one_pow]
    exact isUnit_one
  refine ⟨D', IsLocalization.liftAlgHom hz, L.map q l, hf q ((congrArg IsUnit (hm f)).mpr ?_),
    (w.exists_factor (AlgHom.ext fun x => (IsLocalization.lift_eq hz x).symm) u).nonempty⟩
  exact (IsLocalization.Away.algebraMap_isUnit (S := D'.Base) f).map MvPolynomial.C

end SatakeTheory.CoarseFunctor.DeepFamily
