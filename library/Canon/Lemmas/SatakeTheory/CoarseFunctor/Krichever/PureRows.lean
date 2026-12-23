import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TaylorTorsor

/-!
# Taylor coefficients over a chart are pure

The bundle of a representation has finite frames over a chart of a curve.  So its sections there are
given by their Taylor coefficients at a point even after the tensor product with a module over the
ring of coefficients.

## Main results

* `SatakeTheory.CoarseFunctor.injective_tensorFamily_chartRows`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry HopfAlgebra LaurentSeries
open RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {d : ℕ} {c : Fin d → Fin d → H}
  (hc : FDComod.IsComatrix (k := k) c)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin d × Fin d => c p.1 p.2) = ⊤)

include hμ hc hgen

/-- The Taylor coefficients of the sections over a chart are pure. -/
theorem IsTorsorExpansion.injective_tensorFamily_map {A : Type u} [CommRing A] [Algebra k A]
    {e : A →ₐ[k] k⸨X⸩} {h : k⸨X⸩} {P : AffineTorsor k H (R ⊗[k] A)} {δ : Derivation k P.A P.A}
    {ε : P.A →ₐ[k] R⸨X⸩ ⊗[k] H} (hP : IsTorsorExpansion e h δ ε) {B S : Subalgebra k k⸨X⸩}
    (hBS : B ≤ S) {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)} (hT : IsTorsorOrder T)
    (hε : Set.range ε = chartFunctions S T) (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Injective
      (tensorFamily M ((regularSections S c T).map (taylorCoeff R d)).subtype) := by
  refine injective_tensorFamily_of_range_eq (Submodule.injective_subtype _)
    (injective_taylorCoeff (S := S) (c := c) (T := T)) ?_
    (hP.injective_tensorFamily hμ hc
      (fun v => mem_regularSections_iff hμ hc hgen hBS hT hε hc) (fun v hv => hv.1) M)
  rw [Submodule.range_subtype, LinearMap.range_comp, Submodule.range_subtype]

variable [CharZero k] [IsAlgClosed k] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [AlgebraicGeometry.IsIntegral X.left] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- **The Taylor coefficients of the sections** over two charts that contain a point are pure. -/
theorem injective_tensorFamily_chartRows {C : TwoChartCover X.hom}
    (hx₀ : ratPointImage x ∈ C.U₀) (hx₁ : ratPointImage x ∈ C.U₁)
    {F : C.toTwoChartCurve.CoordinateFields} {φ₀ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₀}
    {φ₁ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₁} (hφ₀ : φ₀.toRingHom.Etale)
    (hφ₁ : φ₁.toRingHom.Etale) (hF₀ : F.D₀ (φ₀ Polynomial.X) = 1)
    (hF₁ : F.D₁ (φ₁ Polynomial.X) = 1)
    {T : Subalgebra (functionsOver R (regularExpansions ht {ratPointImage x}ᶜ)) (R⸨X⸩ ⊗[k] H)}
    (hT : IsTorsorOrder T)
    (hTθ : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
      θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∀ z ∈ T,
        ((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
          R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T)
    [Algebra.FiniteType k C.toTwoChartCurve.A₀] [Algebra.FiniteType k C.toTwoChartCurve.A₁]
    (j : Fin 2) (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Injective (tensorFamily M (chartRows ht C c T j).subtype) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h₀, h₁, hε₀, hε₁, -⟩ :=
    exists_localSystem_expansion ht hμ hx₀ hx₁ hφ₀ hφ₁ hF₀ hF₁ hc hgen hT hTθ
  have hB (U : X.left.Opens) : regularExpansions ht {ratPointImage x}ᶜ ≤
      regularExpansions ht (U \ {ratPointImage x}) :=
    regularExpansions_anti ht fun _ h => h.2
  fin_cases j
  · exact h₀.injective_tensorFamily_map hμ hc hgen (hB _) hT hε₀ M
  · exact h₁.injective_tensorFamily_map hμ hc hgen (hB _) hT hε₁ M

end SatakeTheory.CoarseFunctor

end
