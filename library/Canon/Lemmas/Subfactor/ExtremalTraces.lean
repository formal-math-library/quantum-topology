/-
Extremal subfactors by the traces of the commutant and of the factor.
-/
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.ExtremalStandard
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Subfactor.Extremal

/-!
# Extremal subfactors by the two traces

Let `N ≤ M` be factors of type II₁ of finite index and let `M` act on its standard space, through a
cyclic vector whose functional is the trace of `M`.  The inclusion is extremal exactly when the
normalised traces of the commutant of `N` and of `M` coincide on the operators of `M` that commute
with `N`.

## Main results

* `Subfactor.isExtremal_iff_forall_isTrace`
-/

open VonNeumannAlgebra
open scoped InnerProductSpace

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {Ω : H}

/-- **Extremal subfactors.**  Let `N ≤ M` be factors of type II₁ of finite index, with `M` on its
standard space.  The commutant of `N` has a normalised trace, and `N ≤ M` is extremal exactly when
the normalised traces `σ` of the commutant of `N` and `τ` of `M` coincide on `N' ∩ M`. -/
theorem isExtremal_iff_forall_isTrace (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hidx : jonesIndex N M ≠ ⊤) (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v})
    (hΩ : M.IsTrace fun x => ⟪Ω, x Ω⟫_ℂ) :
    (∃ σ, N.commutant.IsTrace σ) ∧
      (IsExtremal N M ↔ ∀ σ τ, N.commutant.IsTrace σ → M.IsTrace τ →
        ∀ x ∈ M, x ∈ N.commutant → σ x = τ x) := by
  have := nontrivial_of_isTrace hΩ
  have hE := hΩ.isExpectation_traceExpectation hNM
  have hτE (x) (hx : x ∈ M) := hΩ.traceExpectation_trace hNM hx
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hNM hΩ hidx
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM.1 hE
  have hr0 : 0 < (r : ℝ) := zero_lt_one.trans_le (hb.one_le hE hr)
  have hσ := TracialVector.isTrace_commutant_of_isQuasiBasis hΩ.norm_eq_one_of_inner hcyc
    (fun _ hx _ hy => hΩ.mul_comm hx hy) hE hτE hb hr hr0
  have key := TracialVector.exists_isTrace_commutant_iff_sum_mul_mul_star hN.1 hM.1
    hΩ.norm_eq_one_of_inner hcyc (fun _ hx _ hy => hΩ.mul_comm hx hy) hE hτE hb hr hr0
  refine ⟨⟨_, hσ⟩, fun h σ τ hσ' hτ x hx hxN => ?_, fun h =>
    ⟨hN, hM, hNM, hidx, fun τ E n' b' hτ ⟨_, hE', hτE'⟩ hb' x hx hxN => ?_⟩⟩
  · obtain ⟨σ', hσ'', h'⟩ := key.2 fun x hx hxN =>
      h.2.2.2.2 _ _ n b hΩ (hE.isConditionalExpectation hΩ hτE) hb x hx hxN
    rw [hσ''.eq_of_isFactor (TracialVector.isFactor_commutant hN.1) hσ' hxN, h' x hx hxN,
      hΩ.eq_of_isFactor hM.1 hτ hx]
  · have hττ (y) (hy : y ∈ M) : τ y = ⟪Ω, y Ω⟫_ℂ := hΩ.eq_of_isFactor hM.1 hτ hy
    have hb'' := hb'.congr fun y hy => hΩ.eq_traceExpectation hE' (fun z hz => by
      rw [← hττ _ (hE'.map_mem' hz), hτE' z hz, hττ z hz]) hy
    rw [hb''.sum_mul_mul_star_eq hE hb hxN, hb''.sum_mul_star_eq hE hb, hττ x hx]
    exact key.1 ⟨_, hσ, fun y hy hyN => h _ _ hσ hΩ y hy hyN⟩ x hx hxN

end Subfactor
