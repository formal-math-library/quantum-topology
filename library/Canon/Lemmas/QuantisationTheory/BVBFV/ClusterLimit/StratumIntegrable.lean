/-
Integrability of products of flat families for all frames and measures.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumFamily

/-!
# Flat products in any frame

For almost every point of a stratum the products of flat families are integrable in the relative
coordinates, for every Haar measure, on motions followed by any frame of relative positions, and
on any basis of the configurations.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.ae_integrable_flatFrame`
* `QuantisationTheory.BVBFV.ClusterLimit.ae_integrable_flatBasis`
-/

open MeasureTheory Module Filter Set Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {J K : Type*} [Fintype J] [Fintype K] {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  {R : Z →L[ℝ] Z} {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {S : Set Z} {ι : Type} {q : ι → ℕ} {flat : ∀ i, ℝ → Z → (Z × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}

/-- **Flat products on motions and any frame** of the image of `P` are integrable. -/
theorem ae_integrable_flatFrame {P : Z →L[ℝ] Z} (hRP : ∀ w, R (P w) = P w)
    (μ₁ : Measure (LinearMap.ker (R : Z →ₗ[ℝ] Z))) [μ₁.IsAddHaarMeasure] (hS : IsCompact S)
    (L : List ι) (hflat : ∀ i ∈ L, IsFlatFamily R H D S (flat i)) :
    ∀ᵐ x ∂μ₁, x.1 ∈ S → ∀ (ν : Measure (LinearMap.range (P : Z →ₗ[ℝ] Z))) [ν.IsAddHaarMeasure]
      (d : ℕ) (b : Basis (Fin d) ℝ (LinearMap.range (P : Z →ₗ[ℝ] Z))) (L' : List ι),
      (∀ i ∈ L', i ∈ L) → ∀ (m : ℕ) (c : Fin m → LinearMap.ker (R : Z →ₗ[ℝ] Z)),
        Integrable (fun y => factorValue L' q flat
          (Fin.append (fun l => (c l).1) fun j => (b j).1) 1 (x.1 + y.1)) ν := by
  filter_upwards [ae_integrable_flatProduct hRP μ₁
    (Measure.addHaar : Measure (LinearMap.range (P : Z →ₗ[ℝ] Z)))
    (Module.finBasis ℝ (LinearMap.range (P : Z →ₗ[ℝ] Z))) hS L hflat]
    with x hx hxS ν _ d b L' hL' m c
  obtain rfl : d = finrank ℝ (LinearMap.range (P : Z →ₗ[ℝ] Z)) := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  set b₀ := Module.finBasis ℝ (LinearMap.range (P : Z →ₗ[ℝ] Z))
  rw [Measure.isAddLeftInvariant_eq_smul ν Measure.addHaar]
  refine Integrable.smul_measure_nnreal ?_
  refine ((hx hxS L' hL' m c).const_mul (b₀.det b)).congr (Eventually.of_forall fun y => ?_)
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (L'.map fun i =>
    (⟨q i, flat i 1 (x.1 + y.1)⟩ : HomForm (Z × ℝ)))
    (m + finrank ℝ (LinearMap.range (P : Z →ₗ[ℝ] Z)))
  let T : LinearMap.ker (R : Z →ₗ[ℝ] Z) × LinearMap.range (P : Z →ₗ[ℝ] Z) →ₗ[ℝ] Z × ℝ :=
    (LinearMap.inl ℝ Z ℝ) ∘ₗ
      ((LinearMap.ker (R : Z →ₗ[ℝ] Z)).subtype.coprod (LinearMap.range (P : Z →ₗ[ℝ] Z)).subtype)
  have hval : ∀ f : Fin (finrank ℝ (LinearMap.range (P : Z →ₗ[ℝ] Z))) →
      LinearMap.range (P : Z →ₗ[ℝ] Z), factorValue L' q flat
        (Fin.append (fun l => (c l).1) fun j => (f j).1) 1 (x.1 + y.1) =
      positionPart (Ω.compLinearMap T) c f := fun f => by
    refine (hΩ _).symm.trans (congrArg Ω (funext fun k => ?_))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [T]
  simp only [hval]
  conv_rhs => rw [(positionPart (Ω.compLinearMap T) c).eq_smul_basis_det b₀]
  simp [mul_comm]

/-- **Flat products on a basis of the configurations** are integrable. -/
theorem ae_integrable_flatBasis (hR : ∀ w, R (R w) = R w)
    (μ₁ : Measure (LinearMap.ker (R : Z →ₗ[ℝ] Z))) [μ₁.IsAddHaarMeasure] (hS : IsCompact S)
    (L : List ι) (hflat : ∀ i ∈ L, IsFlatFamily R H D S (flat i)) :
    ∀ᵐ x ∂μ₁, x.1 ∈ S → ∀ (ν : Measure (LinearMap.range (R : Z →ₗ[ℝ] Z))) [ν.IsAddHaarMeasure]
      (N : ℕ) (b : Basis (Fin N) ℝ Z) (L' : List ι), (∀ i ∈ L', i ∈ L) →
        Integrable (fun y => factorValue L' q flat b 1 (x.1 + y.1)) ν := by
  filter_upwards [ae_integrable_flatFrame hR μ₁ hS L hflat] with x hx hxS ν _ N b L' hL'
  set c := Module.finBasis ℝ (LinearMap.ker (R : Z →ₗ[ℝ] Z))
  set f := Module.finBasis ℝ (LinearMap.range (R : Z →ₗ[ℝ] Z))
  let e₀ := ((c.prod f).reindex finSumFinEquiv).map (splitEquiv hR).toLinearEquiv
  have hN : finrank ℝ (LinearMap.ker (R : Z →ₗ[ℝ] Z)) +
      finrank ℝ (LinearMap.range (R : Z →ₗ[ℝ] Z)) = N :=
    (Fintype.card_fin _).symm.trans ((finrank_eq_card_basis e₀).symm.trans
      ((finrank_eq_card_basis b).trans (Fintype.card_fin _)))
  subst hN
  refine ((hx hxS ν _ f L' hL' _ c).const_mul (e₀.det b)).congr
    (Eventually.of_forall fun y => ?_)
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (L'.map fun i =>
    (⟨q i, flat i 1 (x.1 + y.1)⟩ : HomForm (Z × ℝ)))
    (finrank ℝ (LinearMap.ker (R : Z →ₗ[ℝ] Z)) + finrank ℝ (LinearMap.range (R : Z →ₗ[ℝ] Z)))
  have hval : ∀ v : Fin (finrank ℝ (LinearMap.ker (R : Z →ₗ[ℝ] Z)) +
      finrank ℝ (LinearMap.range (R : Z →ₗ[ℝ] Z))) → Z,
      factorValue L' q flat v 1 (x.1 + y.1) = Ω.compLinearMap (LinearMap.inl ℝ Z ℝ) v := fun v =>
    (hΩ _).symm
  have he₀ : ⇑e₀ = Fin.append (fun l => (c l).1) fun j => (f j).1 := funext fun k => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
      simp [e₀, splitEquiv_apply]
  simp only [hval, ← he₀]
  conv_rhs => rw [(Ω.compLinearMap (LinearMap.inl ℝ Z ℝ)).eq_smul_basis_det e₀]
  simp [mul_comm]

end QuantisationTheory.BVBFV.ClusterLimit

end
