/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Central
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.LoopDerivation
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Resolution

/-!
# The simple module over a representation with central stabiliser is projective

A module of the moduli algebra over a classical representation is a module of the small quantum
group.  The exact sequences of Weyl modules deform its action: for every functional on the first
order parts of the `l`-centre there is a derivation, because the infinitesimal stabiliser of the
representation is central.  So the identity is an average, and the module is projective.

## Main result

* `StatementNotions.AzumayaFibre.exists_innerAct_eq_one_of_hasCentralStabilizer`
-/

open QuantumGroup ChainFactorization ClassicalCharacterVariety
open ReductiveDatum envelopingAlgebra
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.AzumayaFibre

open SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- **Over points with central stabiliser the simple module is projective.** -/
theorem exists_innerAct_eq_one_of_hasCentralStabilizer (hFr : IsFrobeniusMap D g Fr)
    {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ}
    (hχ : HasCentralStabilizer fun i => χ.comp (universalPoint (ClassicalFunctions G) g i).hom)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W} {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W}
    (h : IsFibreRep Fr χ π φ) {t : SmallHopf G q} (ht0 : t ≠ 0) (ht : Hopf.IsLeftIntegral ℂ t) :
    ∃ y : Module.End ℂ W, innerAct φ t y = 1 := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  obtain ⟨z, hz, hres⟩ := exists_resolution (q := q) hw
  let S : Submodule ℂ ((Fin w.length ⊕ Fin w.length) ⊕ I → ℂ) :=
    { carrier := {c | ∃ δ : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] Module.End ℂ W,
        (∀ x y, δ (x * y) =
          δ x * φ (specToSmallHopf G q y) + φ (specToSmallHopf G q x) * δ y) ∧
          ∀ j, δ (centralParameter G q w j) = c j • 1}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro c c' ⟨δ, hδ, hc⟩ ⟨δ', hδ', hc'⟩
        refine ⟨δ + δ', fun x y => ?_, fun j => ?_⟩
        · simp only [LinearMap.add_apply, hδ, hδ', add_mul, mul_add]
          abel
        · rw [LinearMap.add_apply, hc, hc', Pi.add_apply, add_smul]
      smul_mem' := by
        rintro r c ⟨δ, hδ, hc⟩
        refine ⟨r • δ, fun x y => ?_, fun j => ?_⟩
        · simp only [LinearMap.smul_apply, hδ, smul_add, smul_mul_assoc, mul_smul_comm]
        · rw [LinearMap.smul_apply, hc, Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hS : S = ⊤ := by
    by_contra hS
    obtain ⟨f, hf0, hf⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hS)
    let c (j : (Fin w.length ⊕ Fin w.length) ⊕ I) : ℂ := f fun i => if j = i then 1 else 0
    have hfc (x) : f x = ∑ j, x j • c j := f.pi_apply_eq_sum_univ x
    have hc : c = 0 := hz c fun L _ y => lie_eq_zero_of_forall_commute hχ (fun L _ hL i a ha => by
      obtain ⟨V', V, β, α, γ, s, d, hβ, hβα, hαγ, hs, hd, hdα, hdf⟩ := hres L hL
      refine LinearMap.ext fun v => sub_eq_zero.1
        ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun η => ?_)
      have h0 := (hfc _).symm.trans (hf (exists_derivation_of_sequence hFr h.map_frobenius
        h.isMomentMap hw hβ hβα hαγ hs hd hdα hdf i ha v η))
      have hι (v : L.V) :
          L.ρ (ι G ℂ (∑ j, c j • z j)) v = ∑ j, c j • L.ρ (ι G ℂ (z j)) v := by
        simp only [← ιLinear_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [Module.End.mul_apply, Module.End.mul_apply, hι, hι, map_sum, ← Finset.sum_sub_distrib,
        map_sum]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans h0
      rw [map_smul, ← smul_sub, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]) L y
    refine hf0 (LinearMap.ext fun x => ?_)
    simp [hfc, hc]
  have hδ (j : (Fin w.length ⊕ Fin w.length) ⊕ I) := hS.ge (Submodule.mem_top (x := Pi.single j 1))
  choose δ hδ hδf using hδ
  exact exists_innerAct_eq_one_of_derivations hw φ δ hδ (fun i j => by
    rw [hδf, Pi.single_apply, ite_smul, one_smul, zero_smul]
    exact if_congr eq_comm rfl rfl) ht0 ht

end StatementNotions.AzumayaFibre
