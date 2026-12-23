import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedCohomology
import Canon.Lemmas.MainEquivalence.Parabolic.LeviReduction
import Canon.Lemmas.MainEquivalence.Reduced.FundamentalRep
import Canon.Lemmas.MainEquivalence.Reduced.Degrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# Points of the stack of bundles and reduced Borel forms

A point of the stack of bundles over an algebraically closed field comes from a torsor over two
charts of the curve, which has a reduced Borel form.

## Main result

* `HopfAlgebra.CellDatum.exists_reducedForm`
-/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicSet ClassicalLanglands ClassicalLanglands.BunG CurveField
open CategoryTheory TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

/-- Bijective maps of ground rings keep the bounds for the first cohomology. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.Hom.cohomologyLE_iff {k H : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R}
    {T' : TwoChartTorsor H C R'} (h : TwoChartTorsor.Hom f T T') (hf : Function.Bijective f)
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (m : ℤ) (q : ℕ) :
    T'.CohomologyLE c m q ↔ T.CohomologyLE c m q := by
  obtain ⟨I, hI⟩ := T.exists_ideal_cohomologyLE hc m q
  have h₁ : I.map f = ⊤ ↔ I = ⊤ :=
    ⟨fun h ↦ (Ideal.comap_map_of_bijective f.toRingHom hf).symm.trans
      ((congrArg (Ideal.comap f.toRingHom) h).trans Ideal.comap_top), fun h ↦ h ▸ Ideal.map_top _⟩
  rw [hI h, hI (.id _), h₁, show I.map (AlgHom.id k R) = I from Ideal.map_id I]

namespace HopfAlgebra.CellDatum

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {F : Type u} [Field F] [Algebra k F]

variable [IsAlgClosed k] [CharZero k] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [Module.Finite ℤ Λ] [D.P.IsReduced]
  (hH : IsReductive k H) {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
  [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ)

include hH V hψ

/-- **Points of the stack of bundles over the ground field** come from torsors with a reduced Borel
form. -/
theorem exists_reducedForm
    {e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (he : Function.Bijective (algebraMap k e.algebra)) :
    ∃ (T : TwoChartTorsor H C.toTwoChartCurve k) (s : T.RationalPoint ψ) (β : D.BorelForm F b),
      (∀ x, (s.act (β.point x)).IsRegularAt x) ∧
      (∀ i ∈ b.support, -(2 * genus k F : ℤ) ≤ β.degree (D.P.root i)) ∧
      ∀ {n : ℕ} {c : Fin n → Fin n → H}, FDComod.IsComatrix (k := k) c → ∀ (m : ℤ) (q : ℕ),
        T.CohomologyLE c m q ↔ (restriction C e).family.CohomologyLE c m q := by
  let f : e.algebra →ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k e.algebra) he).symm
  obtain ⟨T, ⟨h⟩⟩ := TwoChartTorsor.exists_hom (restriction C e).family f
  obtain ⟨s₀⟩ := TwoChartTorsor.nonempty_rationalPoint hH T hψ.injective
  have := hH.1
  obtain ⟨β₀, hβ₀⟩ := s₀.exists_borelForm (D := D) b
  obtain ⟨β, hj, hred⟩ := β₀.exists_joined_forall_le_degree fun i hi ↦ ⟨_, ⟨V ⟨i, hi⟩⟩⟩
  obtain ⟨s, hβ⟩ := TwoChartTorsor.RationalPoint.exists_forall_isRegularAt_of_joined hβ₀ hj.symm
  exact ⟨T, s, β, hβ, hred, h.cohomologyLE_iff (AlgEquiv.bijective _)⟩

end HopfAlgebra.CellDatum

end
