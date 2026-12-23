import Canon.Lemmas.MainEquivalence.DeepBundles.RationalReductions

/-!
# The Borel degrees of deep bundles

Let a bundle under a reductive group on a curve have bounds for the degrees of its highest weights
that are deep in the dominant cone. Then it has a reduction to a Borel subgroup whose degree
satisfies the same bounds and is nearly dominant.

## Main result

* `HopfAlgebra.CellDatum.exists_forall_hasBorelDegree`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands ClassicalLanglands.BunG CurveField
open HopfAlgebra.BorelTorus LanglandsSpectral MainEquivalence TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)
  (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hψ hδ hκ hκχ hH hD hb

/-- **Deep bundles have Borel degrees that are nearly dominant.** -/
theorem exists_forall_hasBorelDegree :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ E : BunPoint X P.ambientGroup, Function.Bijective (algebraMap k E.algebra) →
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C E).family →
          ∃ μ ∈ D.degreeSet V χ (genus k F) ∅ θ d, HasBorelDegree P E μ := by
  obtain ⟨N, hN⟩ := exists_forall_degree_mem V hψ hδ hH hκ hκχ
  refine ⟨N, fun θ d hθ E hE hle ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_algHom_bijective hE
  obtain ⟨T, ⟨hT⟩⟩ := (restriction C E).family.exists_hom f
  obtain ⟨s, β, hs, hβ⟩ := hN ∅ θ d hθ T (hle.of_hom hκ hT) fun _ h ↦ h.elim
  have hf₁ : f.comp (Algebra.ofId k E.algebra) = AlgHom.id k k := Subsingleton.elim _ _
  have hf₂ : (Algebra.ofId k E.algebra).comp f = AlgHom.id k E.algebra :=
    AlgHom.ext fun x ↦ hf.1 (DFunLike.congr_fun hf₁ (f x))
  exact ⟨β.degree, hβ, hasBorelDegree_of_degreePart hH hD hb hψ hH (φ := .id k H) (fun _ ↦ rfl)
    (Ideal.map_id _).ge ⟨T, _, rfl, ⟨s, β, β.point, rfl, fun x ↦ ⟨rfl, hs x⟩⟩,
      hT.nonempty_symm hf₂⟩⟩

end HopfAlgebra.CellDatum

end
