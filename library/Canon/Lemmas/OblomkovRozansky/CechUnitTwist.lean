/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechMap

/-!
# Multiplication by an invertible semi-invariant function

A function fixed by `G` and the root subgroups with an inverse of the same kind, on which the torus
acts by a character, multiplies the fixed cochains of a factorisation bijectively and shifts their
weights by that character.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.EquivariantFactorization.nonempty_cechHomology_unitTwist`.
-/

noncomputable section

open LocalizedCech

namespace MatrixFactorization.EquivariantFactorization

open BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (P : MixedFactorization S F)

/-- **The weights shift by the character of an invertible semi-invariant function.** -/
theorem nonempty_cechHomology_unitTwist {ι : Type} [Fintype ι] [LinearOrder ι]
    (φ : S.CoverFamily ι) {f g : S.rootInvariants}
    (hfg : ∀ z, (f : S.Point → ℂ) z * (g : S.Point → ℂ) z = 1) (χ : ScaledTorus n ℓ →* ℂˣ)
    (hf : ∀ s z, (f : S.Point → ℂ) ((torusIncl G n ℓ s)⁻¹ • z) =
      (χ s : ℂ) * (f : S.Point → ℂ) z) (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      (P.cechModule φ).Homology Finset.univ (c * twistCharacter χ 0)) := by
  have hid : c * twistCharacter χ 0 =
      c.comp (signedTorusMap (MonoidHom.id (ScaledTorus n ℓ))) * twistCharacter χ 0 :=
    MonoidHom.ext fun x => rfl
  rw [hid]
  refine P.nonempty_cechHomology_equiv P φ φ (MonoidHom.id _) Function.surjective_id (fun _ => rfl)
    (fun _ _ => rfl)
    { toFun := fun m => ⟨S.potentialMul (f : S.Point → ℂ) m.1,
        potentialMul_mem_fixedCochains f.2.1 m.2⟩
      map_add' := fun m m' => Subtype.ext (funext fun T => funext fun z => smul_add _ _ _)
      map_smul' := fun a m => Subtype.ext (funext fun T => funext fun z => smul_comm _ a _) }
    (fun m m' h => ?_) (fun i m m' h => ?_) (fun m m' h => ?_) χ 0 (fun s m m' h => ?_)
    (fun m m' h => ?_) (fun w m' _ => ?_) c
  · refine Subtype.ext (funext fun T => funext fun z => ?_)
    have h' := congrArg ((g : S.Point → ℂ) z • ·)
      (congrFun (congrFun (congrArg Subtype.val h) T) z)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, potentialMul, smul_smul] at h'
    rwa [mul_comm, hfg, one_smul, one_smul] at h'
  · show S.potentialMul _ m'.1 = _
    rw [h]
    funext T z
    exact smul_comm _ _ _
  · show S.potentialMul _ m'.1 = P.total (S.potentialMul _ m.1)
    rw [h, P.total_potentialMul f.2 m.2.1]
  · funext T z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, h, formsAction_apply, potentialMul, Pi.smul_apply,
      mapRep_apply, MonoidHom.id_apply]
    rw [hf, map_smul, smul_comm, mul_smul]
  · show Forms.totalSign P.sign (S.potentialMul _ m.1) = _ • S.potentialMul _ m'.1
    rw [h, pow_zero, one_smul]
    funext T z
    simp only [Forms.totalSign, potentialMul, map_smul]
    exact smul_comm _ _ _
  · refine ⟨⟨S.potentialMul (g : S.Point → ℂ) m'.1, potentialMul_mem_fixedCochains g.2.1 m'.2⟩,
      Subtype.ext (funext fun T => funext fun z => ?_)⟩
    show (f : S.Point → ℂ) z • (g : S.Point → ℂ) z • m'.1 T z = _
    rw [smul_smul, hfg, one_smul]

end MatrixFactorization.EquivariantFactorization
