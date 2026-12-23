import Canon.Lemmas.SatakeTheory.VacuumChart.RootRows

/-!
# The number of coordinates of a root

A basis of the first cohomology of the negative part of the adjoint bundle, whose members have
weights, has as many members of the weight of a root as the line bundle of the root has classes.

## Main result

* `SatakeTheory.CoarseFunctor.card_weight_eq_finrank`
-/

open TensorProduct HopfAlgebra BunUnipotent
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : BorelTorus k H Λ} {C : TwoChartCurve k}
  {t : Multiplicative Λ →* C.A} {T₀ : TwoChartTorsor H C k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r₀ : FamilyAlong P.torus T₀ U₀)
  (F₀ : U₀.Frame (TwoChartTorsor.torusTransition t)) {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG F₀ hd in
/-- A basis of the first cohomology of the negative part of the adjoint bundle has as many members
of the weight of a root as the line of the root has classes. -/
theorem card_weight_eq_finrank {r : ℕ} {χ : Fin r → Λ}
    {v : Fin r → T₀.P.rows fun i j ↦ antipode k (d j i)}
    (hv : ∀ i, v i ∈ weightRows r₀.hom _ (χ i))
    (hbasis : ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r₀.hom _ ψ, ∃! a : Fin r → k,
      (∀ i, χ i ≠ ψ → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech _ 0))
    {α : Λ} (hα : α ∈ P.positiveRoots) :
    Nat.card {i // χ i = -α} = Module.finrank k (C.A ⧸ LinearMap.range
      (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁) (t (.ofAdd α)))) := by
  classical
  have hc := FDComod.isComatrix_of_coact (M := adjointComodule k H) hd
  obtain ⟨ε, l, h⟩ := exists_isWeightLine_of_mem_roots hG hd (P := P)
    (.inl (P.positiveRoots_subset hα))
  have hb := hbasis (-α) (by rwa [neg_neg])
  rw [Nat.card_eq_fintype_card]
  exact (Module.finrank_eq_card_basis (.mk (h.linearIndependent_mkQ r₀ F₀ hc hv hb fun _ ↦ .rfl)
    (h.span_mkQ r₀ F₀ hc hv hb fun _ ↦ .rfl).ge)).symm

end SatakeTheory.CoarseFunctor
