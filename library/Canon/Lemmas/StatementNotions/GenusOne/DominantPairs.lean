/-
Commuting semisimple pairs in the chamber of a dominant weight.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FixedChamber
import Canon.Lemmas.StatementNotions.GenusOne.FixedConjugate
import Canon.Lemmas.StatementNotions.GenusOne.SemisimplePairs

/-!
# Commuting pairs and dominant weights

Lemmas only.  Up to conjugation, the first point of a commuting semisimple pair lies in a maximal
torus, and the second one acts on the torus as an element `v` of the Weyl group.  A conjugation by a
point of the normaliser makes the chamber positive that `v` fixes, so `v` fixes a dominant weight in
general position.

## Main results

* `StatementNotions.GenusOne.exists_forall_adjoint_torusLie`: points for the elements of the Weyl
  group.
* `StatementNotions.GenusOne.exists_conj_dominant`: **the pair with its dominant weight**.
-/

open AffineGroup FurtherNotions.QuantumGroup.ReductiveDatum QuantumGroup StatementNotions.CommutingPairs
open HopfAlgebra hiding Points
open Multiplicative (ofAdd)

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] {Λ : Type}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- Each element of the Weyl group is the action of a point on the torus. -/
theorem exists_forall_adjoint_torusLie {ι Y : Type} [AddCommGroup Y] {R : RootDatum ι Λ Y}
    (F : RootDecomposition φ₀ R) {d : Λ ≃ₗ[ℤ] Λ}
    (hd : d ∈ Subgroup.closure (Set.range R.reflection)) :
    ∃ n : Points ℂ H ℂ, ∀ l : Λ →+ ℂ,
      PointDerivation.adjoint n.hom (torusLie φ₀ l) = torusLie φ₀ (l.comp (d : Λ →+ Λ)) := by
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  change ∃ n, ∀ l : Λ →+ ℂ, ρ n (torusLie φ₀ l) = torusLie φ₀ (l.comp (d : Λ →+ Λ))
  induction hd using Subgroup.closure_induction with
  | mem d hd =>
    obtain ⟨i, rfl⟩ := hd
    obtain ⟨σ, hσ, hσi⟩ := F.exists_rootReflection_mem i
    obtain ⟨n, -, hn⟩ := exists_adjointRepresentation_of_mem_torusWeylGroup hσ
    refine ⟨n, fun l => ?_⟩
    rw [← map_torusVector, ← map_torusVector]
    refine (hn _).symm.trans (congrArg _ ?_)
    rw [hσi, characterDifferential_torusVector, ← map_smul, ← map_sub]
    congr 1
    ext m
    simp [RootPairing.reflection_apply, corootMap_apply, mul_comm]
  | one => exact ⟨1, fun l => by rw [map_one]; rfl⟩
  | mul d e _ _ hd he =>
    obtain ⟨n, hn⟩ := hd
    obtain ⟨m, hm⟩ := he
    exact ⟨m * n, fun l => by rw [map_mul, Module.End.mul_apply, hn, hm]; rfl⟩
  | inv d _ hd =>
    obtain ⟨n, hn⟩ := hd
    refine ⟨n⁻¹, fun l => ?_⟩
    rw [← Representation.inv_self_apply ρ n (torusLie φ₀ (l.comp _)), hn]
    congr 3
    ext m
    exact congrArg l (d.symm_apply_apply m).symm

variable {I : Type} [Fintype I] [DecidableEq I] {G : ReductiveDatum I Λ}

/-- **Commuting semisimple pairs with a dominant weight** that the second point fixes. -/
theorem exists_conj_dominant [ConnectedSpace (PrimeSpectrum H)]
    (F : RootDecomposition φ₀ (rootDatum G)) (hH : IsReductive ℂ H)
    {s t : Points ℂ H ℂ} (hst : Commute s t)
    (hs : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom))
    (ht : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom)) :
    ∃ (g : Points ℂ H ℂ) (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) (v : Λ ≃ₗ[ℤ] Λ) (μ : Λ),
      g * s * g⁻¹ = torusPoints φ₀ τ ∧ FixesRegular G (torusCharacter τ) v ∧
      (∀ l : Λ →+ ℂ, PointDerivation.adjoint (g * t * g⁻¹).hom (torusLie φ₀ l) =
        torusLie φ₀ (l.comp (v : Λ →+ Λ))) ∧
      v μ = μ ∧ (∀ i, 0 ≤ G.coroot i μ) ∧
      (∀ β, torusCharacter τ (ofAdd ((rootDatum G).root β)) = 1 →
        (rootDatum G).coroot' β μ ≠ 0) ∧
      ∀ β, (rootDatum G).coroot' β μ = 0 → ∀ m, v m = m → (rootDatum G).coroot' β m = 0 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨g, τ, hτ, -, v, hv, hvt, hvτ, hvr⟩ := exists_conj_weylGroup F hH hst hs ht
  have hfix : FixesRegular G (torusCharacter τ) v :=
    ⟨hv, fun x => Units.ext (hvτ x), fun β hβ => hvr β (congrArg Units.val hβ)⟩
  obtain ⟨e, he, μ, hvμ, hμ0, hμs, hμ1⟩ := hfix.exists_dominant
  obtain ⟨n, hn⟩ := exists_forall_adjoint_torusLie F (inv_mem he)
  -- the point after the conjugation
  obtain ⟨l, hl⟩ := exists_exp_eq_characterValue τ
  obtain ⟨τ', hτ'⟩ := exists_characterValue_eq_exp (l.comp ((e⁻¹ : Λ ≃ₗ[ℤ] Λ) : Λ →+ Λ))
  have hn' : n * torusPoints φ₀ τ * n⁻¹ = torusPoints φ₀ τ' := conj_torusPoints_eq (hn l) hl hτ'
  have hττ (x : Λ) : torusCharacter τ' (ofAdd x) = torusCharacter τ (ofAdd (e⁻¹ x)) :=
    Units.ext ((hτ' x).trans (hl (e⁻¹ x)).symm)
  have he' (x : Λ) : e⁻¹ (e x) = x := e.symm_apply_apply x
  have he'' (x : Λ) : e (e⁻¹ x) = x := e.apply_symm_apply x
  -- the roots after the conjugation
  have hroot (β) : ∃ γ, (rootDatum G).root γ = e⁻¹ ((rootDatum G).root β) ∧
      ∀ x, (rootDatum G).coroot' γ x = (rootDatum G).coroot' β (e x) := by
    obtain ⟨γ, hγ, h⟩ := exists_root_eq_and_coroot'_eq (inv_mem he) β
    exact ⟨γ, hγ, fun x => by rw [← h, he']⟩
  have hμs' (β) (hβ : torusCharacter τ' (ofAdd ((rootDatum G).root β)) = 1) :
      (rootDatum G).coroot' β (e μ) ≠ 0 := by
    obtain ⟨γ, hγ, h⟩ := hroot β
    rw [← h]
    exact hμs γ (by rw [hγ, ← hττ, hβ])
  have hvμ' : (e * v * e⁻¹) (e μ) = e μ := by
    change e (v (e⁻¹ (e μ))) = e μ
    rw [he', hvμ]
  refine ⟨n * g, τ', e * v * e⁻¹, e μ, ?_, ⟨mul_mem (mul_mem he hv) (inv_mem he), fun x => ?_,
    fun β hβ => ⟨e μ, hvμ', hμs' β hβ⟩⟩, fun l => ?_, hvμ', hμ0, hμs', fun β hβ m hm => ?_⟩
  · rw [← hn', ← hτ]
    group
  · rw [hττ, hττ]
    change torusCharacter τ (ofAdd (e⁻¹ (e (v (e⁻¹ x))))) = _
    rw [he', hfix.apply_point]
  · let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
    have h1 : torusLie φ₀ l = ρ n (torusLie φ₀ (l.comp (e : Λ →+ Λ))) := by
      refine Eq.trans (congrArg _ ?_) (hn _).symm
      ext x
      exact congrArg l (he'' x).symm
    have h2 : n * g * t * (n * g)⁻¹ = n * (g * t * g⁻¹) * n⁻¹ := by group
    change ρ (n * g * t * (n * g)⁻¹) (torusLie φ₀ l) = _
    rw [h2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1,
      Representation.inv_self_apply]
    exact (congrArg (ρ n) (hvt _)).trans (hn _)
  · obtain ⟨γ, -, h⟩ := hroot β
    have h1 := hμ1 γ (by rw [h, hβ]) (e⁻¹ m)
      ((he' _).symm.trans (congrArg (fun x => e⁻¹ x) hm))
    rwa [h, he''] at h1

end StatementNotions.GenusOne
