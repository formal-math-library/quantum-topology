import Canon.Other.Proofs.Lemmas.Algebra.Lie.SerreBaseChange
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Antipode
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.CasimirValue
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.RMatrixValue
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Uniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.EnvelopingHopf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Counit
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence

/-!
# The twist between Drinfeld's quasi-Hopf algebra and the quantum group

For Serre's algebra `g` of finite type over a `ℚ`-algebra with an invariant symmetric
non-degenerate form, the isomorphism of `U_ℏ` with `U(g)[[ℏ]]` carries the coproduct to a twist of
`Δ₀` by some `F` and the universal R-matrix to some `R`, so to a trivialised Hopf algebra. Its
values at pairs of highest weights are those of `exp (ℏt/2)`, so uniqueness gauges `F` until
`F⁻¹` twists `Φ(ℏt₁₂, ℏt₂₃)` to `1` and `exp (ℏt/2)` to `R`.

## Main statements

* `Canon.FiniteType.exists_trivialised_hopf`: the trivialised Hopf algebra of `U_ℏ`.
* `Canon.FiniteType.exists_gauged_trivialised_hopf`: its gauge to Drinfeld's quasi-Hopf algebra.
* `Canon.FiniteType.exists_drinfeld_twist`: the twist.
-/

open scoped TensorProduct
open CartanMatrix Canon.SerreAlgebra Canon.FormalQuantumGroup.Classical

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower PowerSeries
open FormalQuantumGroup (symbolMap IsQuasitriangularIso universalRMatrix freeE freeF freeH
  Classical)

universe u

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {k : Type u} [CommRing k]
  [Algebra ℚ k] (hD : D.IsFiniteType)

include hD in
/-- For symmetrisers `d` of the Cartan matrix, `U_ℏ` with its universal R-matrix is a trivialised
Hopf algebra on `U(g)[[ℏ]]`, by an isomorphism which preserves weights and fixes the `h i`. -/
theorem exists_trivialised_hopf {d : I → kˣ}
    (hd : ∀ i j, (d i : k) * D.a i j = d j * D.a j i) :
    ∃ (e : FormalQuantumGroup D.a d ≃ₐ[k]
        PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k)))
      (F R : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ),
      IsTrivialisedHopf F R ∧
      IsQuasitriangularIso e (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F)
        ((Algebra.ofId k (PowerSeries k)).comp (envelopingCounit k (D.lieAlgebra k))) R.val ∧
      (∀ n, coeff n F.val ∈ HighestPair.weightZero D k) ∧
      (∀ n, coeff n R.val ∈ HighestPair.weightZero D k) ∧
      (∀ i, symbolMap e (freeH i) =
        PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) ∧
      (∀ x, constantCoeff (symbolMap e x) = envelopingEquiv D k (Classical.mk D.a k x)) ∧
      ∀ (C : Matrix I I k), FormalQuantumGroup.gramMatrix D.a d * C = 1 → ∀ N a b,
        HighestPair.value D k a b (coeff N R.val) = algebraMap ℚ k ((N.factorial : ℚ)⁻¹) *
          (algebraMap ℚ k (1 / 2) * ∑ i, ∑ j, C i j * (a i * b j)) ^ N := by
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  obtain ⟨e, Δ, he, he₀, hH, hE, hF, hΔ, hε, hco, hcounit, h0, hΔH⟩ :=
    FormalQuantumGroup.exists_envelopingHopf hD hd
  have : Finite I := hD.1
  have : FiniteDimensional ℚ (D.lieAlgebra ℚ) := Canon.SerreAlgebra.finiteDimensional hD
  have : LieAlgebra.IsKilling ℚ (D.lieAlgebra ℚ) := Canon.SerreAlgebra.isKilling hD
  obtain ⟨j, hja, hjs, hjl, hjspan, -⟩ :=
    SerreBaseChange.exists_baseChange (Matrix.of D.a) ℚ k
  obtain ⟨F, hFt, hF₀, hFΔ⟩ := ComulTrivialisation.exists_twistComul_eq j hja hjs hjl hjspan Δ
    (fun x ↦ by
      rw [h0, FormalQuantumGroup.envelopingComul_ι_eq, coeff_zero_C,
        ComulTrivialisation.diag_apply, Fin.sum_univ_two]) (hcounit 0) (hcounit 1)
  have hU := FormalQuantumGroup.isUniversalRMatrix_transport he hΔ
    (FormalQuantumGroup.isUniversalRMatrixFor_iff.1
      (FormalQuantumGroup.isUniversalRMatrixFor_universalRMatrix hD hd hw)).2
  set R₀ := HAdic.extend (powerMap (symbolMap e) 2) (universalRMatrix D.a d w) with hR₀def
  have hR₀ : coeff 0 R₀ = 1 := FormalQuantumGroup.coeff_zero_transport_rMatrix _
    (FormalQuantumGroup.coeff_zero_universalRMatrix _ _ _)
  let R : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ := (isUnit_iff_constantCoeff.2
    (by rw [← coeff_zero_eq_constantCoeff_apply, hR₀]; exact isUnit_one) : IsUnit R₀).unit
  have hRv : R.val = R₀ := IsUnit.unit_spec _
  have hcR : ∀ l : Fin 2, mapAlgHom (HAdic.counitLeg (envelopingCounit k (D.lieAlgebra k)) l) R₀ =
      1 := fun l ↦ FormalQuantumGroup.counit_transport_rMatrix _ hε
    (FormalQuantumGroup.counit_universalRMatrix _ _ _ l)
  have hbot : ∀ {n} {x y : PowerSeries (EnvelopingPower k (D.lieAlgebra k) n)},
      x - y ∈ (⊥ : TwoSidedIdeal (PowerSeries (EnvelopingPower k (D.lieAlgebra k) n))) → x = y :=
    fun h ↦ sub_eq_zero.1 ((TwoSidedIdeal.mem_bot _).1 h)
  have ht : IsTrivialisedHopf F R := isTrivialisedHopf_of_twistComul hFt hF₀ (hRv ▸ hR₀)
    (by rw [hRv, ← hcR 0, ComulTrivialisation.counitLeg_eq.1]; rfl)
    (by rw [hRv, ← hcR 1, ComulTrivialisation.counitLeg_eq.2]; rfl)
    hFΔ hco (fun x ↦ by rw [hRv]; exact hbot (hU.flip_comul_mul x))
    (by rw [hRv]; exact hbot hU.comul_first) (by rw [hRv]; exact hbot hU.comul_second)
  refine ⟨e, F, R, ht, ⟨he, hFΔ.symm ▸ hΔ, hε, _,
    FormalQuantumGroup.isUniversalR_universalRMatrix hD hd hw, hRv.symm⟩, fun n ↦ ?_, fun n ↦ ?_,
    hH, he₀, fun C hC N a b ↦ ?_⟩
  · refine (HighestPair.mem_weightZero D k).2 fun l ↦ ?_
    have h := (ComulTrivialisation.commute_of_twistComul_eq hFΔ (hΔH l)).eq
    rw [envelopingComul_ι_sum] at h
    have e' := congrArg (coeff n) h
    rw [coeff_C_mul, coeff_mul_C] at e'
    exact e'.symm
  · refine (HighestPair.mem_weightZero D k).2 fun l ↦ ?_
    have h := FormalQuantumGroup.commute_transport_rMatrix hU (hΔH l) n
    rw [hRv, Fin.sum_univ_two]
    exact h.symm
  · rw [hRv]
    exact HighestPair.value_coeff_transport_rMatrix hD he hE hF hH
      (FormalQuantumGroup.isUniversalR_universalRMatrix hD hd hw) hC N a b

variable {B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k} (hsymm : ∀ x y, B x y = B y x)
  (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hnd : Function.Bijective B)

omit [Fintype I] in
include hD hsymm hinv hnd in
/-- For a non-degenerate invariant symmetric form the inverses `d i` of its values on the pairs
`(e i, f i)` symmetrise the Cartan matrix. -/
theorem exists_symmetrisers :
    ∃ d : I → kˣ, (∀ i, (d i : k) * B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = 1) ∧
      ∀ i j, (d i : k) * D.a i j = d j * D.a j i := by
  have hu := HighestPair.isUnit_form_genE_genF hD hinv hsymm hnd.2
  let d : I → kˣ := fun i ↦ (hu i).unit⁻¹
  have hd : ∀ i, (d i : k) * B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = 1 :=
    fun i ↦ (hu i).val_inv_mul
  refine ⟨d, hd, fun i j ↦ ?_⟩
  have h := hsymm (genH k (Matrix.of D.a) i) (genH k (Matrix.of D.a) j)
  rw [HighestPair.form_genH_eq hD hinv, HighestPair.form_genH_eq hD hinv,
    HighestPair.weightValue_genH, HighestPair.weightValue_genH] at h
  linear_combination -(d i : k) * d j * h - (D.a i j : k) * d i * hd j +
    (D.a j i : k) * d j * hd i

variable {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k} (ht : IsCasimirTensor B t)
  {Φ : FreeSeries k (Fin 2)} (hΦ : IsDrinfeldSeries Φ) {d : I → kˣ}
  (hdB : ∀ i, (d i : k) * B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = 1)
  (hd : ∀ i j, (d i : k) * D.a i j = d j * D.a j i)

include hD hsymm hinv hnd ht hΦ hdB hd in
/-- The trivialised Hopf algebra of `U_ℏ` can be chosen to gauge `Φ (ℏt₁₂, ℏt₂₃)` to `1` and
`exp (ℏt/2)` to its R-matrix. -/
theorem exists_gauged_trivialised_hopf :
    ∃ (e : FormalQuantumGroup D.a d ≃ₐ[k]
        PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k)))
      (F R E : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ),
      IsTrivialisedHopf F R ∧
      IsQuasitriangularIso e (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F)
        ((Algebra.ofId k (PowerSeries k)).comp (envelopingCounit k (D.lieAlgebra k))) R.val ∧
      (∀ n, coeff n F.val ∈ HighestPair.weightZero D k) ∧
      (∀ i, symbolMap e (freeH i) =
        PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))) ∧
      (∀ x, constantCoeff (symbolMap e x) = envelopingEquiv D k (Classical.mk D.a k x)) ∧
      E.val = halfExp t ∧ (gaugedAssociator F).val = associatorAt t Φ ∧
      gaugedRMatrix F R = E := by
  obtain ⟨e, F, R, h, hiso, hFw, hRw, hH, he₀, hRv⟩ := exists_trivialised_hopf hD hd
  have hq := ht.isQuasitriangularTensor hsymm hinv hnd.1
  obtain ⟨E, Φ₀, hE, hΦ₀, h₀, -⟩ := hΦ.exists_isHexagonPair hq
  have hC := Matrix.mul_nonsing_inv _ (FormalQuantumGroup.isUnit_det_gramMatrix hD d)
  obtain ⟨f, hf, hf₀, hfΦ, hfR⟩ := h.exists_gauge_eq h₀
    (by rw [hE, legMapSeries_swap_halfExp hq]) (HighestPair.character D k hD) hFw hRw
    (fun i ↦ funext fun a ↦ funext fun b ↦ by
      change HighestPair.value D k a b (coeff i R.val) = HighestPair.value D k a b (coeff i E.val)
      rw [hRv _ hC, hE, HighestPair.value_coeff_halfExp hD hinv hdB hC ht hsymm hnd.1])
    (fun s hs _ hs' ↦ by
      rw [HighestPair.eq_zero_of_value_eq_zero hD hinv hnd.1 ht hs fun a b ↦ by
        rw [← HighestPair.character_apply D k hD
          ((HighestPair.character D k hD).invariant_mem _ hs), hs']
        rfl, map_zero])
  have hfi : IsInvariantSeries f.val := fun i ↦ (hf i).invariant
  refine ⟨e, F * f, R, E, h.mul_invariant hfi hf₀
    (Units.ext (PowerSeries.ext fun i ↦ by
      rw [coe_legUnit, coeff_legMapSeries, (hf i).counit_left, Units.val_one, coeff_one]))
    (Units.ext (PowerSeries.ext fun i ↦ by
      rw [coe_legUnit, coeff_legMapSeries, (hf i).counit_right, Units.val_one, coeff_one])),
    by rwa [twistComul_mul_invariant hfi], fun n ↦ ?_, hH, he₀, hE, hfΦ ▸ hΦ₀, hfR⟩
  rw [Units.val_mul, coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ ↦ Subalgebra.mul_mem _ (hFw _)
    ((HighestPair.character D k hD).invariant_mem _ (hfi _))

include hD hsymm hinv hnd ht hΦ hdB hd in
/-- The twist from Drinfeld's quasi-Hopf algebra to `U_ℏ`. -/
theorem exists_drinfeld_twist :
    ∃ (Φt : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 3))ˣ)
      (F : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ)
      (e : FormalQuantumGroup D.a d ≃ₐ[k]
        PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))),
      Φt.val = associatorAt t Φ ∧
      HAdic.IsQuasitriangularQuasiHopf (envelopingComul k (D.lieAlgebra k))
        (envelopingCounit k (D.lieAlgebra k)) Φt (halfExp t) ∧
      HAdic.IsTwist (envelopingCounit k (D.lieAlgebra k)) F ∧ coeff 0 F.val = 1 ∧
      twistSeries F⁻¹ Φt.val = 1 ∧
      HAdic.IsQuasitriangularHopf (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F)
        (envelopingCounit k (D.lieAlgebra k)) (HAdic.twistRMatrix F (halfExp t)) ∧
      IsQuasitriangularIso e (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F)
        ((Algebra.ofId k (PowerSeries k)).comp (envelopingCounit k (D.lieAlgebra k)))
        (HAdic.twistRMatrix F (halfExp t)) := by
  obtain ⟨e, F, R, E, h, hiso, -, -, -, hE, hΦt, hR⟩ :=
    exists_gauged_trivialised_hopf hD hsymm hinv hnd ht hΦ hdB hd
  have hR' : HAdic.twistRMatrix F (halfExp t) = R.val := by
    rw [← hE, ← hR]
    exact IsTrivialisedHopf.twistRMatrix_eq
  refine ⟨gaugedAssociator F, F, e, hΦt, ?_, h.isTwist, h.coeff_zero,
    IsTrivialisedHopf.twistSeries_inv, ?_, ?_⟩
  · rw [← hE, ← hR]
    exact h.isQuasitriangularQuasiHopf
  · rw [hR']
    exact h.isQuasitriangularHopf
  · rw [hR']
    exact hiso

end Canon.FiniteType

end
