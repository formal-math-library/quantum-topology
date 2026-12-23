import Canon.Lemmas.MainEquivalence.Contraction.Proofs.DeepCarriers
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviBorelDegrees

/-!
# Translations of deep types

A bundle for a Levi subgroup of a deep type has a reduction to the Borel subgroup of some degree.
The bundles whose degree differs from it by a dominant coweight have the translated type.

## Main result

* `HopfAlgebra.CellDatum.exists_forall_ofBorelDegree_add_le`
-/

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField ClassicalLanglands ClassicalLanglands.BunG
open DerivedGeometry HopfAlgebra HopfAlgebra.BorelTorus LanglandsSpectral LanglandsStatement
open LanglandsTheory.BunPicard PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open MainEquivalence

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include hψ hδ hJ hJ' hκ hκχ in
/-- **Translations of deep types**: a Levi bundle of a deep type `θ` has a Borel degree `μ`, and the
bundles of degree `μ + ν` have the type that `ν` makes of `θ`, or a larger one. -/
theorem exists_forall_ofBorelDegree_add_le (hH : IsReductive k H) {P : BorelTorus k H Λ}
    (hD : D.torus = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction D.torus) l) Λ}
    (hP' : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hN' : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical)
    (hB : P'.borel ≤ P.borel.map (Ideal.Quotient.mk _)) :
    ∃ N : ℚ, ∀ θ θ' : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      (∀ i, N ≤ ∑ j, weightMatrix V i j * θ' j) → ∀ {ν : Module.Dual ℤ Λ},
      (∀ i ∈ b.support, 0 ≤ ν (D.P.root i)) → (∀ i, θ i + ν ((V i).weight 0) ≤ θ' i) →
      (∀ j ∈ J, θ j + ν ((V j).weight 0) = θ' j) → ∀ {d : Fin r → ℤ}
        {W : BunPoint X (leviGroup (innerAction D.torus) l)},
        Function.Bijective (algebraMap k W.algebra) →
        HasLeviType V J δ (genus k F) θ (restriction C W).family →
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
          ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)).family →
        ∃ μ : Module.Dual ℤ Λ, HasBorelDegree P' W μ.toAddMonoidHom ∧
          ofBorelDegree (X := X) P' {μ + ν} ≤ fun W ↦
            HasLeviType V J δ (genus k F) θ' (restriction C W).family ∧
              D.HasDegreesLE V κ δ (genus k F) θ' (fun a ↦ d a + ν (χ a)) (restriction C
                ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)).family := by
  obtain ⟨N₁, h₁⟩ := exists_forall_hasBorelDegree_levi V hψ hδ hκ hκχ hH hD hb hJ hJ' hP' hB
  obtain ⟨N₂, h₂⟩ := exists_forall_ofBorelDegree_le V hψ hδ hJ hJ' hκ hκχ hH hD hb hP' hN'
    (m := 2 * genus k F) (by positivity)
  refine ⟨max N₁ N₂, fun θ θ' hθ hθ' ν hν hνθ hνJ d W hW hWθ hWd ↦ ?_⟩
  obtain ⟨α⟩ := nonempty_bunStackMap_comp_iso X
    (leviToParabolic_parabolicInclusion (innerAction D.torus) l)
  obtain ⟨μ, ⟨hμ, hμθ, hμJ, hμd⟩, hμ'⟩ := h₁ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) W hW hWθ
    ((isOpenPart_hasDegreesLE (δ := δ) (C := C) V hκ (genus k F) θ d).of_hom
      (α.inv.toNatTrans.app W) hWd)
  refine ⟨μ.toIntLinearMap, hμ', ?_⟩
  have h := h₂ θ' (fun i ↦ (le_max_right _ _).trans (hθ' i)) (d := μ.toIntLinearMap + ν)
    (fun i hi ↦ (hμ i hi).trans (le_add_of_nonneg_right (hν i hi)))
    (fun i ↦ (add_le_add_left (hμθ i) _).trans (hνθ i))
    (fun j hj ↦ (congrArg (· + _) (hμJ j hj)).trans (hνJ j hj))
  have e : (fun a ↦ (μ.toIntLinearMap + ν) (χ a)) = fun a ↦ d a + ν (χ a) :=
    funext fun a ↦ congrArg (· + _) (hμd a)
  exact e ▸ h

end HopfAlgebra.CellDatum
