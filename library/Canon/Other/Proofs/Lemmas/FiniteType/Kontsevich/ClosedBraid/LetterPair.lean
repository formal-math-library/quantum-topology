import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ChainMoves
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.PairTurn
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Exchange

/-!
# The exchange of a pair collapsed first

Two neighbours exchange by half a turn. If they are the first pair of a chain of collapses, the
transport carries the solution of the chain to that of the family with the two points renamed,
times the exponential of `± π i` times their chord.

## Main results

* `Canon.Kontsevich.exchange_apply_chain`: the exchange of the first pair of a chain.
-/

noncomputable section

open Set Function

namespace Canon.Kontsevich

open NilpotentODE
open IsInfinitesimalBraidFamily (merge_mem merge_isInfinitesimalBraidFamily)

variable {N k : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- Skipping the right point of a pair. -/
theorem val_succ_succAbove {M : ℕ} (j c : Fin M) :
    (j.succ.succAbove c : ℕ) = if (c : ℕ) ≤ j then (c : ℕ) else (c : ℕ) + 1 := by
  rcases le_or_gt (c : ℕ) j with h | h
  · rw [if_pos h,
      Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using Nat.lt_succ_of_le h)]
    simp
  · rw [if_neg (not_le.2 h), Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp

/-- The exchange of renamed points. -/
theorem exchangePath_comp (y : Fin N → ℝ) (r : Equiv.Perm (Fin N)) (a b : Fin N) (ccw : Bool)
    (c : Fin N) : exchangePath y (r a) (r b) ccw (r c) = exchangePath (y ∘ r) a b ccw c := by
  funext s
  simp [exchangePath, r.injective.eq_iff]

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸}

/-- Exchanging the two points of the first pair of a chain carries its solution to the one of the
renamed family times the exponential of the chord. -/
theorem exchange_apply_chain (hN : IsNilpotentSpace I k) {T : Fin N → Fin N → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I) {a b : Fin N}
    (hab : (b : ℕ) = (a : ℕ) + 1) {l : List ℕ} {Y Y₂ : (Fin N → ℝ) → 𝔸}
    (h : IsCollapseChain T Y ((a : ℕ) :: l))
    (h₂ : IsCollapseChain (fun c d => T (Equiv.swap a b c) (Equiv.swap a b d)) Y₂ ((a : ℕ) :: l))
    {x : Fin N → ℝ} (hx : x ∈ orderedConfigs N) (ccw : Bool) {W : 𝔸}
    (hW : IsPathTransport T Finset.univ (exchangePath x b a ccw) 0 1 W) :
    W * Y x = Y₂ x * NormedSpace.exp
      ((((if ccw then Real.pi else -Real.pi : ℝ) : ℂ) * Complex.I) • T b a) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.isLt; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin M, j.castSucc = a :=
    ⟨⟨a, by have := b.isLt; omega⟩, rfl⟩
  obtain rfl : b = j.succ := Fin.ext (by simpa using hab)
  rw [Fin.val_castSucc] at h h₂
  obtain ⟨G', hY, cY, hG'⟩ := h.uncons
  obtain ⟨G₂', hY₂, cY₂, hG₂'⟩ := h₂.uncons
  have hm := merge_comp_perm (f := j.predAbove) (σ := pairSwap j) (predAbove_pairSwap j) T
  have hmT := merge_isInfinitesimalBraidFamily hT j.predAbove
  have hmI := merge_mem hI j.predAbove
  rw [show (IsInfinitesimalBraidFamily.merge j.predAbove fun c d =>
      T (Equiv.swap j.castSucc j.succ c) (Equiv.swap j.castSucc j.succ d)) = _ from hm] at hG₂'
  have cY₂' := cY₂.congr (eqOn_refl _ _) (hG₂'.eqOn hN hmT hmI hG')
  set p : Fin M → ℝ := fun c =>
    if c = j then (x j.castSucc + x j.succ) / 2 else x (j.succ.succAbove c) with hp_def
  set w : ℝ := x j.succ - x j.castSucc with hw_def
  have hcs : j.castSucc < j.succ := Fin.castSucc_lt_succ
  have hw : 0 < w := sub_pos.2 (hx hcs)
  have hsx : splitPair j p w = x := by
    funext c
    simp only [splitPair, Pi.add_apply, comp_apply, Pi.smul_apply, smul_eq_mul, hp_def, hw_def]
    rcases eq_or_ne c j.castSucc with rfl | hc
    · rw [predAbove_castSucc_pair, splitDir_castSucc, if_pos rfl]; ring
    rcases eq_or_ne c j.succ with rfl | hc'
    · rw [predAbove_succ_pair, splitDir_succ, if_pos rfl]; ring
    have hne : j.predAbove c ≠ j := by
      rw [Ne, predAbove_eq_self_iff, not_or]; exact ⟨hc, hc'⟩
    rw [if_neg hne, splitDir_of_predAbove_ne j hne, mul_zero, add_zero]
    congr 1
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hc hc'
    ext
    simp only [val_succ_succAbove, predAbove_val]
    split_ifs <;> omega
  have hp : p ∈ orderedConfigs M := by
    intro c d hcd
    have hs : ∀ {u v : Fin (M + 1)}, u < v → x u < x v := fun h => hx h
    simp only [hp_def]
    have hcd' : (c : ℕ) < d := hcd
    split_ifs with h₁ h₂ h₂
    · omega
    · have h1 := hs (u := j.castSucc) (v := j.succ.succAbove d) (by
        simp only [Fin.lt_def, Fin.val_castSucc, val_succ_succAbove]; split_ifs <;> omega)
      have h2 := hs (u := j.succ) (v := j.succ.succAbove d) (by
        simp only [Fin.lt_def, Fin.val_succ, val_succ_succAbove]; split_ifs <;> omega)
      linarith
    · have h1 := hs (u := j.succ.succAbove c) (v := j.castSucc) (by
        simp only [Fin.lt_def, Fin.val_castSucc, val_succ_succAbove]; split_ifs <;> omega)
      have h2 := hs (u := j.succ.succAbove c) (v := j.succ) (by
        simp only [Fin.lt_def, Fin.val_succ, val_succ_succAbove]; split_ifs <;> omega)
      linarith
    · exact hs (Fin.strictMono_succAbove _ hcd)
  have hdom : splitPair j p w ∈ clusterDomain j.predAbove := by
    rw [hsx]
    intro c d hcd
    exact hx ((Fin.predAbove_right_monotone j).reflect_lt hcd)
  set θ : ℝ := if ccw then Real.pi else -Real.pi
  have hθ : Complex.exp (θ * Complex.I) = -1 := by
    cases ccw <;> simp [θ, Complex.exp_neg, Complex.exp_pi_mul_I]
  obtain ⟨F, hF, hF0, hF1⟩ := exists_pairTurn j hN hT hI hY hY₂ cY cY₂' hp
    (hG'.commute hN hmT hmI (commute_pairChord_merge j hT) hp) hw hdom hθ
  rw [hsx] at hF0 hF1
  have hz : ∀ c (s : ℝ), exchangePath x j.succ j.castSucc ccw c s =
      turnConfig j p (w * Complex.exp (θ * s * Complex.I)) c := fun c s => by
    simp only [exchangePath, turnConfig, hw_def, hp_def, θ]
    rcases eq_or_ne c j.succ with rfl | hc'
    · rw [if_pos rfl, predAbove_succ_pair, if_pos rfl, splitDir_succ]
      push_cast; ring
    rcases eq_or_ne c j.castSucc with rfl | hc
    · rw [if_neg hc', if_pos rfl, predAbove_castSucc_pair, if_pos rfl, splitDir_castSucc]
      push_cast; ring
    have hne : j.predAbove c ≠ j := by
      rw [Ne, predAbove_eq_self_iff, not_or]; exact ⟨hc, hc'⟩
    have := congrFun hsx c
    simp only [splitPair, Pi.add_apply, comp_apply, Pi.smul_apply, smul_eq_mul,
      splitDir_of_predAbove_ne j hne, mul_zero, add_zero, hp_def] at this
    rw [if_neg hc', if_neg hc, splitDir_of_predAbove_ne j hne, this]
    simp
  have hsol : IsSolutionOn (pathForm T Finset.univ (exchangePath x j.succ j.castSucc ccw)) F
      (Icc 0 1) := fun s hs => by
    refine (hF s ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr_deriv ?_
    congr 1
    rw [pathForm]
    beta_reduce
    congr 1
    · funext c; exact (hz c s).symm
    funext c
    have hd : HasDerivAt (fun r : ℝ => (θ : ℂ) * r * Complex.I) (θ * Complex.I) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (θ : ℂ)).mul_const Complex.I
    have hzd := ((hd.cexp.const_mul (w : ℂ)).mul_const (splitDir j c : ℂ)).const_add
      (p (j.predAbove c) : ℂ)
    rw [show exchangePath x j.succ j.castSucc ccw c = _ from funext (hz c)]
    simp only [turnConfig]
    rw [hzd.deriv]
    ring
  have := hW.apply hN.pow_eq_bot hI zero_le_one hsol
  rw [hF0, hF1, pairChord, hT.symm j.castSucc] at this
  exact this.symm

end Canon.Kontsevich
