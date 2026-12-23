import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Representation
import Canon.Lemmas.SatakeTheory.VacuumChart.BundleChart
import Canon.Lemmas.SatakeTheory.VacuumChart.DeepBundle

/-!
# The action of the multiplicative group on deep families

The torus acts on a deep family through the degrees: the parameters of the exponentials have the
degrees of their rows, which are negative, and the torsors of the torus do not move. The action
lifts to the square root of a line, by the squares of numbers.

## Main results

* `DerivedGeometry.ClassicalPrestack.Scaling.exists_squareRoot`
* `SatakeTheory.CoarseFunctor.DeepFamily.exists_scaling_bundle`
* `SatakeTheory.CoarseFunctor.DeepFamily.exists_scaling`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HopfAlgebra (PointDerivation adjointCoact BorelTorus IsReductive)
open ClassicalLanglands LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)

universe u

namespace DerivedGeometry.ClassicalPrestack.Scaling

variable {k : Type u} [Field k] {Y : ClassicalPrestack k} {w : Y.obj} [IsDomain (Y.p.obj w)]
  (s : Scaling w)

/-- Actions of the multiplicative group lift to square roots of lines, by the squares of numbers. -/
theorem exists_squareRoot {L : StackLine Y} {l : L.module w}
    (hl : Submodule.span (Y.p.obj w) {l} = ⊤) :
    ∃ s' : Scaling (X := squareRootGerbe L) (SquareRootPoint.ofGenerator w l hl),
      ∀ n, ∀ r ∈ s.functionWeight n, r ∈ s'.functionWeight (2 * n) := by
  obtain ⟨m, l', hl', h⟩ := s.exists_mem_lineWeight_of_surjective (𝟙 w)
    (fun r ↦ ⟨r, by rw [Y.p.map_id]; rfl⟩) (fun y u h r hr ↦ by
      rw [Y.p.map_id] at hr
      rw [show r = 0 from hr, map_zero]) hl
  obtain rfl : l' = l := (L.map_id w l').symm.trans h
  obtain ⟨s', hs'⟩ := s.exists_ofGenerator hl' hl
  exact ⟨s', fun n r hr ↦ mem_functionWeight_two_mul hs' hr⟩

end DerivedGeometry.ClassicalPrestack.Scaling

namespace SatakeTheory.CoarseFunctor.DeepFamily

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]
  (hG : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {P : BorelTorus k H Λ} {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  (D : DeepFamily C.toTwoChartCurve P hd)

include hG in
/-- **The multiplicative group acts on the bundles of deep families**. -/
theorem exists_scaling_bundle :
    ∃ s : Scaling (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) D.bundle,
      (∀ i, (.X i : MvPolynomial (Fin D.rank) D.Base) ∈
        s.functionWeight (D.degree (D.weight i))) ∧
      ∀ x : D.Base, (.C x : MvPolynomial (Fin D.rank) D.Base) ∈ s.functionWeight 0 := by
  obtain ⟨⟨N, c, σ, hc, hσ, -, htop⟩, -, ⟨μ, hμ⟩, -⟩ := hG.exists_representation
  obtain ⟨s, hX, hC, -⟩ := exists_scaling_twist D.reduction hd hσ hc hμ htop D.weight_ne_zero
    D.row_mem D.inclusion D.field_map
  obtain ⟨τ, hτ, -⟩ := exists_bundleScaling D.restriction
  exact ⟨τ (s D.degree), fun i ↦ hτ _ _ _ (hX D.degree i), fun x ↦ hτ _ _ _ (hC D.degree x)⟩

include hG in
/-- **The multiplicative group acts on deep families** over the gerbe of square roots of a line. -/
theorem exists_scaling {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
    {l : L.module D.bundle} (hl : Submodule.span
      ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj D.bundle) {l} = ⊤) :
    ∃ s : Scaling (X := squareRootGerbe L) (SquareRootPoint.ofGenerator D.bundle l hl),
      (∀ i, (.X i : MvPolynomial (Fin D.rank) D.Base) ∈
        s.functionWeight (2 * D.degree (D.weight i))) ∧
      ∀ x : D.Base, (.C x : MvPolynomial (Fin D.rank) D.Base) ∈ s.functionWeight 0 := by
  obtain ⟨s, hX, hC⟩ := D.exists_scaling_bundle hG
  have : IsDomain ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj D.bundle) :=
    inferInstanceAs (IsDomain (MvPolynomial (Fin D.rank) D.Base))
  obtain ⟨s', hs'⟩ := s.exists_squareRoot hl
  exact ⟨s', fun i ↦ hs' _ _ (hX i), fun x ↦ hs' 0 _ (hC x)⟩

end SatakeTheory.CoarseFunctor.DeepFamily
