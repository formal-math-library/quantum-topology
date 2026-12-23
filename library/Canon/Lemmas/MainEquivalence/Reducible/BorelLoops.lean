import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelRetraction
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Chart.RootSubgroups
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPoint

/-!
# The universal point of an orbit in a Borel subgroup

The universal point of the orbit of `t ^ ν` under the unipotent radical is a loop of the Borel
subgroup.  A character `χ` of the torus has the value `t ^ ν χ` at it.

## Main result

* `SatakeTheory.MainEquivalence.exists_borel_orbitPoint`.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

/-- **The universal point of the orbit of `t ^ ν`** is a loop of the Borel subgroup, and its image
in the torus is `t ^ ν`. -/
theorem exists_borel_orbitPoint {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.Pinning k H Λ} {ι : Type u} [Finite ι] (D : CellDatum k H ι Λ (Λ →+ ℤ))
    (b : D.P.Base) [D.P.IsReduced] (R : RootDecomposition P.torus D.P) (hDt : D.torus = P.torus)
    (hDl : ∀ x l, D.P.toLinearMap x l = l x) (hDb : P.HasBasedRootDatum D.P b)
    {r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel}
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) (m : ι → ℤ) (ν : Λ →+ ℤ) (S : Type u)
    [CommRing S] [Algebra k S] :
    ∃ γ : LoopGroup k (H ⧸ P.borel) (MvPolynomial (D.OrbitIndex b m ν) S),
      (∀ h, γ.val.ofConv (Ideal.Quotient.mk _ h) = (D.orbitPoint b m ν S).val.ofConv h) ∧
        ∀ χ, γ.val.ofConv (r (AddMonoidAlgebra.single χ 1)) = HahnSeries.single (ν χ) 1 := by
  obtain ⟨b', hb'⟩ := R.exists_base_borel_eq (P := P.toBorelTorus)
  obtain rfl : b' = b := by
    have h := D.P.root.injective.image_injective
      ((R.hasBasedRootDatum hb').image_support.trans hDb.image_support.symm)
    cases b
    cases b'
    simp at h
    congr
  let K := LaurentSeries (MvPolynomial (D.OrbitIndex b' m ν) S)
  have hP (a : {i // b'.IsPos i} → K) :
      ∀ h ∈ P.radical, (D.rootProduct b' a).val.ofConv h = 0 := by
    refine List.prod_induction (fun p : Points k H K => ∀ h ∈ P.radical, p.val.ofConv h = 0)
      (fun p q hp hq h hh => HopfPoint.mul_apply_eq_zero _ hp hq hh)
      (fun h hh => ?_) fun p hp h hh => ?_
    · have := subgroupPoints_vanish P.radical (1 : Points k (H ⧸ P.radical) K) hh
      rwa [map_one] at this
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      split_ifs with hi
      · have := D.root_eq_zero_of_mem_radical hG hDt ((R.positiveRoots_eq hb').ge ⟨i, hi, rfl⟩) hh
        exact (congrArg (Polynomial.aeval _) this).trans (map_zero _)
      · have := subgroupPoints_vanish P.radical (1 : Points k (H ⧸ P.radical) K) hh
        rwa [map_one] at this
  let A := MvPolynomial (D.OrbitIndex b' m ν) S
  let τ : Multiplicative Λ →* K := (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k A) :
      LaurentSeries k →* LaurentSeries A).comp
    (cocharacterPoint (D.P.toLinearMap.flip ν) (LaurentSeries.unitT k))
  have hτ : constantLoop k H (.of k A) (D.tpow (ofAdd ν)) =
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) τ := hDt ▸ D.map_tor _ _
  have hτ' : torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) (τ.comp invMonoidHom) =
      (torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) τ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← torusPoint_mul, show τ.comp invMonoidHom * τ = 1 from MonoidHom.ext fun y => by
        rw [MonoidHom.mul_apply, MonoidHom.comp_apply, ← map_mul, invMonoidHom_apply,
          inv_mul_cancel, map_one, MonoidHom.one_apply], torusPoint_one])
  have hN : ∀ h ∈ P.radical, (D.orbitLoop b' m ν S).val.ofConv h = 0 := fun h hh =>
    HopfPoint.mul_apply_eq_zero _ (hP _) (hP _) hh
  obtain ⟨n, hn⟩ := exists_subgroupPoints_eq P.radical (P.isNormalised_radical _
    (τ.comp invMonoidHom) _ hN)
  rw [hτ', inv_inv] at hn
  have e : D.orbitPoint b' m ν S = torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) τ *
      subgroupPoints P.radical n := by
    rw [hn, CellDatum.orbitPoint, hτ]
    group
  obtain ⟨γ, hγ⟩ := exists_subgroupPoints_eq P.borel (g := D.orbitPoint b' m ν S) (e ▸ fun h hh =>
    HopfPoint.mul_apply_eq_zero _ (fun h hh => P.torusPoint_apply_eq_zero τ hh)
      (fun h hh => subgroupPoints_vanish _ n (P.isUnipotentRadical.1.1 hh)) hh)
  refine ⟨γ, fun h => congrArg (fun p : Points k H K => p.val.ofConv h) hγ, fun χ => ?_⟩
  refine (P.pointHom_eq_lift hr (hγ.trans e) (AddMonoidAlgebra.single χ 1)).trans ?_
  have h : ((LaurentSeries.unitT k ^ D.P.toLinearMap χ ν : (LaurentSeries k)ˣ) : LaurentSeries k) =
      HahnSeries.single (ν χ) 1 := by rw [hDl, LaurentSeries.coe_unitT_zpow]
  refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
  rw [Algebra.smul_def, map_one, one_mul]
  refine (congrArg (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k A)) h).trans ?_
  ext m
  simp [HahnSeries.coeff_single, LaurentSeries.coeff_mapCoeffAlgHom]

end SatakeTheory.MainEquivalence

end
