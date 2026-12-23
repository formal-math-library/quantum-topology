/-
Commuting pairs with a regular semisimple member have closed orbits.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.StatementNotions.GenusOne.NormalCharacterVariety
import Canon.Lemmas.StatementNotions.GenusOne.RegularCommutant
import Canon.Lemmas.StatementNotions.GenusOne.SemisimpleOrbit

/-!
# Commuting pairs with a regular member

In a reductive group what commutes with a regular point of a maximal torus is semisimple.  So a
commuting pair whose first member is regular and semisimple has a closed orbit under conjugation.
Such pairs detect the functions outside a prime that does not contain the discriminant.

## Main results

* `StatementNotions.GenusOne.isClosedOrbit_of_apply_ne_zero`
* `StatementNotions.GenusOne.exists_isClosedOrbit_apply_ne_zero`
-/

noncomputable section

open AffineGroup ChainFactorization ClassicalCharacterVariety ShortProofs.GoodLocus
open StatementNotions.CommutingPairs
open HopfAlgebra hiding Points pointMatrix pointMatrix_mul

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [IsDomain H] [Algebra.FiniteType ℂ H]
  {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {Δ : H}

/-- **Pairs with a regular member** have a closed orbit. -/
theorem isClosedOrbit_of_apply_ne_zero (F : RootDecomposition φ₀ R)
    (hr : ∀ τ, (torusPoints φ₀ τ).hom Δ ≠ 0 → ∀ i, characterValue (R.root i) τ ≠ 1)
    (hs : ∀ x : Points ℂ H ℂ, x.hom Δ ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    (hΔ : Δ ∈ SatakeCategory.classFunctions ℂ H)
    {ρ : ClassicalCharacterVariety.Representation H 1} (h : (ρ.1 (.inl 0)).hom Δ ≠ 0) :
    IsClosedOrbit isAlgebraCoaction_repComodule ρ.eval := by
  obtain ⟨N, c, hc, hgen⟩ := exists_comatrix_adjoin_eq_top ℂ H
  obtain ⟨g, τ, hg⟩ := hs _ h
  have hτ := hr τ (by rwa [hg, hom_conj_of_mem_classFunctions hΔ] at h)
  have key {x : Points ℂ H ℂ} (hx : Commute (ρ.1 (.inl 0)) x) :
      IsSemisimpleMatrix (pointMatrix c x) := by
    have h1 : Commute (torusPoints φ₀ τ) (g⁻¹ * x * g) := by
      have h2 := hx.conj g⁻¹
      rwa [hg, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
        at h2
    have h2 := isSemisimpleMatrix_conj hc (isSemisimpleMatrix_of_commute hc F hτ h1) g
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at h2
  refine isClosedOrbit_of_isSemisimpleMatrix hc hgen fun i => ?_
  obtain i | i := i <;> obtain rfl := Subsingleton.elim 0 i
  exacts [key (.refl _), key (commute_representation ρ)]

/-- **Regular pairs in the zeros of a prime** that does not contain the discriminant: functions
outside the prime are not zero at such a pair. -/
theorem exists_isClosedOrbit_apply_ne_zero (F : RootDecomposition φ₀ R)
    (hr : ∀ τ, (torusPoints φ₀ τ).hom Δ ≠ 0 → ∀ i, characterValue (R.root i) τ ≠ 1)
    (hs : ∀ x : Points ℂ H ℂ, x.hom Δ ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    (hΔ : Δ ∈ SatakeCategory.classFunctions ℂ H) {p : Ideal (RepRing H 1)} [hp : p.IsPrime]
    (hΔp : (repPoint H 1 (.inl 0)).hom Δ ∉ p) {a : RepRing H 1} (ha : a ∉ p) :
    ∃ ρ : ClassicalCharacterVariety.Representation H 1,
      IsClosedOrbit isAlgebraCoaction_repComodule ρ.eval ∧ (∀ f ∈ p, ρ.eval f = 0) ∧
        ρ.eval a ≠ 0 := by
  have : Algebra.FiniteType ℂ (RepRing H 1) := finiteType_repRing
  have hJ : IsJacobsonRing (RepRing H 1) := isJacobsonRing_of_finiteType (A := ℂ)
  have h1 : (repPoint H 1 (.inl 0)).hom Δ * a ∉ p := fun h => (hp.mem_or_mem h).elim hΔp ha
  rw [← IsJacobsonRing.out hJ hp.isRadical, Ideal.jacobson, Submodule.mem_sInf] at h1
  push Not at h1
  obtain ⟨m, ⟨hpm, hm⟩, h1⟩ := h1
  obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  obtain ⟨ρ, rfl⟩ := exists_eval_eq χ
  have h2 : ρ.eval ((repPoint H 1 (.inl 0)).hom Δ * a) ≠ 0 := fun h => h1 (hχ ▸ RingHom.mem_ker.2 h)
  rw [map_mul, mul_ne_zero_iff] at h2
  have h3 : Points.map ρ.eval (repPoint H 1 (.inl 0)) = ρ.1 (.inl 0) :=
    map_framedLift_universalPoint ρ.1 _
  exact ⟨ρ, isClosedOrbit_of_apply_ne_zero F hr hs hΔ (h3 ▸ h2.1),
    fun f hf => RingHom.mem_ker.1 (hχ.symm ▸ hpm hf), h2.2⟩

end StatementNotions.GenusOne

end
