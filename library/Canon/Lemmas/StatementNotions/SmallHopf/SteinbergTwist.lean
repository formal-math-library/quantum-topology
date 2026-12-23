/-
The irreducible representations with a nonzero average.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.CentralWeight
import Canon.Lemmas.StatementNotions.SmallHopf.Characters
import Canon.Lemmas.StatementNotions.SmallHopf.HighestVector
import Canon.Lemmas.StatementNotions.SmallHopf.HighestWeight

/-!
# The irreducible representations with a nonzero average

The highest weight of an irreducible representation of the finite-dimensional small quantum group
with a nonzero average agrees with that of the Steinberg object up to a character.  So the twist of
the idempotent of the Steinberg object by the character does not vanish on the representation.

* `StatementNotions.SmallHopf.exists_twist_apply_ne_zero`
-/

open QuantumGroup ChainFactorization TensorProduct

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

variable {L : FreeLusztigRep G ℂ q} {x : Λ} {v : L.obj.V} {e : SmallHopf G q} (hv0 : v ≠ 0)
  (hvx : v ∈ L.obj.weight x) (hx : ∀ i, (orderOf q : ℤ) ∣ G.coroot i x + 1)
  (hvE : ∀ i, rep L (E G q i) v = 0) (hv : rep L e v = v)
include hv0 hvx hx hvE hv

/-- **The irreducible representations with a nonzero average** are the Steinberg representation
times characters: a twist of its idempotent does not kill them. -/
theorem exists_twist_apply_ne_zero (hGq : SatisfiesRootOfUnityAssumption G q) {M : Type*}
    [AddCommGroup M] [Module ℂ M] {ρ : SmallHopf G q →ₐ[ℂ] Module.End ℂ M}
    (hρ : Hopf.IsIrreducibleRep ρ) {t : SmallHopf G q} (hr : Hopf.IsRightIntegral ℂ t)
    {f : Module.End ℂ M} (hf : conjMap ρ t f = 1) : ∃ χ : FreeLusztigRep G ℂ q,
      Module.finrank ℂ χ.obj.V = 1 ∧ ∀ τ : SmallHopf G q ≃ₐ[ℂ] SmallHopf G q,
        (∀ h, rep (ModuliGenerators.tensorObj L χ) h = (rep L (τ h)).rTensor χ.obj.V) →
          ρ (τ.symm e) ≠ 0 := by
  have := hρ.1
  obtain ⟨m, y, hm0, hmE, hmK⟩ := exists_highest ρ
  obtain ⟨z, y', hz, hy'⟩ := exists_central_weight hGq (y := y - x) fun i => by
    have := Int.dvd_sub (dvd_coroot_add_one hρ hr hf hm0 hmE hmK i) (hx i)
    rwa [add_sub_add_right_eq_sub, ← map_sub] at this
  obtain ⟨χ, w, hw, hw0, hχ⟩ := exists_character (G := G) q hz
  refine ⟨χ, hχ, fun τ hτ h0 => ?_⟩
  have hwE (i : I) : rep χ (E G q i) w = 0 := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' w hw0).1 hχ (rep χ (E G q i) w)
    have h1 : χ.obj.proj z (rep χ (E G q i) w) = 0 :=
      χ.obj.proj_of_mem_of_ne (χ.obj.E_mem i 1 z w hw) fun h => by
        have := congrArg (G.coroot i) h
        rw [one_smul, map_add, G.coroot_root, G.cartan.cartan_diag] at this
        omega
    rwa [← hc, χ.obj.proj_of_mem (Submodule.smul_mem _ c hw), hc] at h1
  have h1 := apply_eq_zero_of_highest hρ hr hf hm0 hmE hmK (rep (ModuliGenerators.tensorObj L χ))
    (n := v ⊗ₜ w) (fun j => rep_E_tmul_eq_zero (hvE j) (hwE j))
    (fun μ => (rep_K_apply _ μ (Submodule.tmul_mem_tensorGrading hvx hw)).trans (by
      rw [show x + z = y - orderOf q • y' by rw [eq_sub_iff_add_eq, add_assoc, ← hy']; abel,
        map_sub, zpow_sub, map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        one_zpow, inv_one, mul_one])) (h := τ.symm e) (by rw [h0]; rfl)
  rw [hτ, AlgEquiv.apply_symm_apply] at h1
  exact SatakeTheory.tmul_ne_zero hv0 hw0 ((congrArg (· ⊗ₜ[ℂ] w) hv.symm).trans h1)

end StatementNotions.SmallHopf

end
