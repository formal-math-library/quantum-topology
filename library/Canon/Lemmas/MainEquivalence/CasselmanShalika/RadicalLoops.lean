import Canon.Lemmas.MainEquivalence.CasselmanShalika.UniversalPushes

/-!
# Arcs of a Borel subgroup between translations

An arc of a Borel subgroup is the product of an arc of its unipotent radical and one of the torus.
Translations commute with the latter and normalise the loops of the radical.

## Main result

* `SatakeTheory.MainEquivalence.exists_radical_loop`: conjugates of arcs by translations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement TensorProduct
open SatakeTheory.OpenWindow PositiveGradedBialgebra
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- Translations over any algebra are points of the torus. -/
theorem exists_torusPoint_eq_constantLoop (A : CommAlgCat.{u} k) (ν : Λ →+ ℤ) :
    ∃ t : Multiplicative Λ →* LaurentSeries A, constantLoop k H A (P.loopPoint ν) =
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t := by
  let ψ : AddMonoidAlgebra k Λ →ₐ[k] LaurentSeries A :=
    (mapCoeffAlgHom (Algebra.ofId k A)).comp ((LaurentPolynomial.toLaurentSeriesAlgHom k).comp
      (AddMonoidAlgebra.mapDomainBialgHom k ν : AddMonoidAlgebra k Λ →ₐ[k] LaurentPolynomial k))
  refine ⟨(AddMonoidAlgebra.lift k _ Λ).symm ψ, Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))⟩
  have h : AddMonoidAlgebra.lift k _ Λ ((AddMonoidAlgebra.lift k _ Λ).symm ψ) = ψ :=
    (AddMonoidAlgebra.lift k _ Λ).apply_symm_apply ψ
  exact (DFunLike.congr_fun h ((P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) a)).symm

/-- **Arcs of the Borel subgroup between translations** are loops of its unipotent radical, up to
arcs. -/
theorem exists_radical_loop (hinj : Function.Injective P.productHom)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {A : CommAlgCat.{u} k} (b : ArcGroup k (H ⧸ P.borel) A) (ν : Λ →+ ℤ) :
    ∃ (v : LoopGroup k H A) (τ : ArcGroup k H A), (∀ a ∈ P.radical, v.val.ofConv a = 0) ∧
      (constantLoop k H A (P.loopPoint ν))⁻¹ * Points.comap (borelMap P)
        (ArcGroup.toLoopGroup k (H ⧸ P.borel) A b) * constantLoop k H A (P.loopPoint ν) =
          v * ArcGroup.toLoopGroup k H A τ := by
  obtain ⟨n, hn⟩ := P.exists_subgroupPoints_mul_eq hinj
    (r := (r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel)) hr b⁻¹
  obtain ⟨t, ht⟩ := exists_torusPoint_eq_constantLoop (P := P) A ν
  generalize ((pointHom b⁻¹).comp (r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel) :
    AddMonoidAlgebra k Λ →* PowerSeries A).comp (AddMonoidAlgebra.of k Λ) = t' at hn
  let c := constantLoop k H A (P.loopPoint ν)
  let N := subgroupPoints P.radical n
  let T := torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t'
  let i := ArcGroup.toLoopGroup k H A
  have hb : Points.comap (borelMap P) (ArcGroup.toLoopGroup k (H ⧸ P.borel) A b) =
      i N⁻¹ * i T⁻¹ := by
    have h₁ : subgroupPoints P.borel b = N⁻¹ * T⁻¹ := by
      rw [← mul_inv_rev, ← hn, map_inv, inv_inv]
    exact (congrArg i h₁).trans (map_mul i _ _)
  have hT : Commute (i T) c := by
    have h₁ : i T = torusPoint _ _ := pointsMap_torusPoint (LaurentSeries.ofPowerSeriesAlgHom k A)
      (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t'
    show i T * c = c * i T
    rw [h₁, show c = _ from ht, ← torusPoint_mul, ← torusPoint_mul, mul_comm]
  have hN (a) (ha : a ∈ P.radical) : (i N⁻¹).val.ofConv a = 0 := by
    have h₁ : N⁻¹ = subgroupPoints P.radical n⁻¹ := (map_inv _ _).symm
    rw [h₁]
    exact (congrArg (LaurentSeries.ofPowerSeriesAlgHom k A)
      (subgroupPoints_vanish P.radical n⁻¹ ha)).trans (map_zero _)
  refine ⟨c⁻¹ * i N⁻¹ * c, T⁻¹, ?_, ?_⟩
  · have h₁ := P.isUnipotentRadical.1.2.2.1 _ c⁻¹ (i N⁻¹) (fun a ha => ?_) hN
    · simpa using h₁
    · refine HopfPoint.inv_apply_eq_zero P.borel (u := c) (fun a ha => ?_) ha
      rw [show c = _ from ht]
      exact P.torusPoint_apply_eq_zero t ha
  · rw [hb]
    show c⁻¹ * (i N⁻¹ * i T⁻¹) * c = _
    have hc : i T⁻¹ * c = c * i T⁻¹ := by
      rw [map_inv]
      exact hT.inv_left
    rw [mul_assoc, mul_assoc, hc]
    simp only [mul_assoc]
    rfl

end SatakeTheory.MainEquivalence

end
