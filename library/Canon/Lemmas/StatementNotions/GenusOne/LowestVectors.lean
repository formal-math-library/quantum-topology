/-
Lowest vectors in the objects of the category of representations of the quantum group.
-/
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.FloerLinks.Webster.WeightBasis
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiAction
import Canon.QuantumGroup.FrobeniusRoot
import Canon.QuantumGroup.LusztigRepDual

/-!
# Lowest vectors

* `StatementNotions.GenusOne.exists_lowest`: the duals of the Weyl modules have lowest vectors.
* `StatementNotions.GenusOne.apply_F_apply_E_ne_zero`: the action of `F_i E_i` on them.
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- Different degrees have different weights. -/
theorem linearCombination_root_injective (G : ReductiveDatum I Λ) :
    Function.Injective (Finsupp.linearCombination ℕ G.root) :=
  LinearIndependent.restrict_scalars (K := ℤ) (R := ℕ) (fun a b h => by simpa using h)
    G.linearCombination_root_injective

variable (G q) in
/-- **Lowest vectors**: for every dominant weight `x` some object has a vector of weight `-x` and
no weights below. -/
theorem exists_lowest {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (V : FreeLusztigRep G ℂ q) (v : V.obj.V) (c : Module.Dual ℂ V.obj.V),
      v ∈ V.obj.weight (-x) ∧ c v = 1 ∧ (∀ z, z ≠ -x → ∀ w ∈ V.obj.weight z, c w = 0) ∧
      ∀ ν : I →₀ ℕ, V.obj.weight (-x - Finsupp.linearCombination ℕ G.root ν) ≠ ⊥ → ν = 0 := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  let n : I → ℕ := fun i => (G.coroot i x).toNat
  have hn : ∀ i, G.coroot i x = n i := fun i => (Int.toNat_of_nonneg (hx i)).symm
  obtain ⟨N, e, deg, top, -, he, hspan, htop, -⟩ :=
    FloerLinks.Webster.exists_weightBasis G.cartan n G.isFiniteType hw
  let M := FloerLinks.Webster.weylModule G n x hn e deg he hspan ℂ q
  have : Module.Finite ℂ M.V := inferInstanceAs (Module.Finite ℂ (Fin N → ℂ))
  have hv : (Pi.single top 1 : Fin N → ℂ) ∈ M.weight x := by
    have h := FloerLinks.Webster.specVec_mem_coordDegree G n x e deg he ℂ q
      (IntegrableModule.vector_mem_weightSpace G.cartan n)
    rw [Finsupp.sum_zero_index, sub_zero] at h
    have h1 : FloerLinks.Webster.specVec G n e ℂ q (IntegrableModule.RootForm.vector _ n) =
        Pi.single top 1 :=
      (congrArg _ htop.symm).trans (FloerLinks.Webster.specVec_basis G n e ℂ q top)
    rwa [h1] at h
  let V : FreeLusztigRep G ℂ q := ⟨M.dual, inferInstanceAs (Module.Finite ℂ (Module.Dual ℂ M.V)),
    inferInstanceAs (Module.Free ℂ (Module.Dual ℂ M.V))⟩
  have h1 : (Pi.single top 1 : Fin N → ℂ) top = 1 := by simp
  have htopx : FloerLinks.Webster.basisWeight G x deg top = x := by
    by_contra h
    exact one_ne_zero (h1.symm.trans (hv top h))
  refine ⟨V, LinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) top,
    Module.Dual.eval ℂ M.V (Pi.single top 1 : Fin N → ℂ), ?_, ?_, ?_, ?_⟩
  · intro z hz u hu
    rw [neg_neg] at hz
    exact hu top fun h => hz (h.symm.trans htopx)
  · exact h1
  · intro z hz f hf
    exact hf x (fun h => hz (by rw [h, neg_neg])) _ hv
  · intro ν hν
    by_contra h0
    refine hν (eq_bot_iff.2 fun (f : Module.Dual ℂ M.V) hf => M.linearMap_ext fun y u hu => ?_)
    by_cases hy : y = x + Finsupp.linearCombination ℕ G.root ν
    · have h2 : u = 0 := funext fun j => hu j fun hj => h0 ?_
      · exact (congrArg f h2).trans (map_zero f)
      · have h2 : Finsupp.linearCombination ℕ G.root (deg j + ν) =
            Finsupp.linearCombination ℕ G.root 0 := by
          have h3 : x - Finsupp.linearCombination ℕ G.root (deg j) =
              x + Finsupp.linearCombination ℕ G.root ν := hj.trans hy
          rw [map_add, map_zero]
          rw [sub_eq_iff_eq_add, add_assoc, left_eq_add] at h3
          rw [add_comm]
          exact h3
        exact (add_eq_zero.1 (linearCombination_root_injective G h2)).2
    · refine (hf y (fun h => hy ?_) u hu).trans rfl
      rw [h]
      abel

/-- The lowest vector comes back from the next weight in the direction of a simple root on which its
weight is not zero. -/
theorem apply_F_apply_E_ne_zero (hq : G.IsFrobeniusOrder q) {V : FreeLusztigRep G ℂ q} {x : Λ}
    {v : V.obj.V} {c : Module.Dual ℂ V.obj.V} (hv : v ∈ V.obj.weight (-x)) (hcv : c v = 1)
    (hlow : ∀ ν : I →₀ ℕ,
      V.obj.weight (-x - Finsupp.linearCombination ℕ G.root ν) ≠ ⊥ → ν = 0) {i : I}
    (hi : G.coroot i x = 2) :
    c (V.obj.ρ (RestrictedUq.F _ ℂ q i 1) (V.obj.ρ (RestrictedUq.E _ ℂ q i 1) v)) ≠ 0 := by
  have hF : V.obj.ρ (RestrictedUq.F _ ℂ q i 1) v = 0 := by
    have h1 := V.obj.F_mem i 1 _ _ hv
    by_contra h0
    have h2 := hlow (Finsupp.single i 1) fun hbot => h0 (by
      rw [Finsupp.linearCombination_single] at hbot
      rwa [hbot, Submodule.mem_bot] at h1)
    simp at h2
  have h1 := LinearMap.congr_fun
    (congrArg V.obj.ρ (RestrictedUq.E_mul_F_sub G.latticeDatum ℂ q i)) v
  rw [V.obj.kBinomial_apply i 0 1 _ _ hv, map_sub, map_mul, map_mul, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, hF, map_zero, zero_sub] at h1
  have h2 : qBinomialInt (q ^ G.cartan.d i) (G.coroot i (-x) + 0) 1 =
      -(((q ^ G.cartan.d i : ℂˣ) : ℂ) + (((q ^ G.cartan.d i)⁻¹ : ℂˣ) : ℂ)) := by
    have h3 : G.coroot i (-x) + 0 = -(((1 : ℕ) : ℤ) + 1) := by
      rw [map_neg, hi]
      norm_num
    rw [h3, qBinomialInt_neg_succ, qBinomial_one_right]
    have h4 : (((1 + 1 : ℕ) : ℕ) : ℤ) = 2 := by norm_num
    rw [h4, qInt_two]
    ring
  rw [h2, neg_smul, neg_inj] at h1
  rw [h1, map_smul, hcv, smul_eq_mul, mul_one]
  generalize hu : q ^ G.cartan.d i = u
  intro h0
  have hu1 : (u : ℂ) ^ orderOf q = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, pow_right_comm, pow_orderOf_eq_one, one_pow,
      Units.val_one]
  have hu2 : (u : ℂ) ^ 2 = -1 := by
    have h3 : (u : ℂ) * ((u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ)) = 0 := by rw [h0, mul_zero]
    rw [mul_add, Units.mul_inv, ← sq] at h3
    exact eq_neg_of_add_eq_zero_left h3
  obtain ⟨s, hs⟩ := hq.2.1
  have h3 : ((u : ℂ) ^ orderOf q) ^ 2 = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, hu2, hs, pow_succ, pow_mul]
    simp
  rw [hu1] at h3
  norm_num at h3

end StatementNotions.GenusOne
