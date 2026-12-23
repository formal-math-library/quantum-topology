/-
Hat tops whose points have one parity.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopParities

/-!
# Hat tops of one parity

The points of one parity of a hat top are a hat top, if it is the parity of the hat top.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsHatTop.exists_parity`: hat tops of one parity.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k} {i j : Fin N}
  {hij : i ≠ j} {θ : torsionGenerators D m i j →₀ ℤ} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {J : Fin N → Fin N → D.PathOn}

/-- **Hat tops of one parity** exist. -/
theorem SignRule.IsHatTop.exists_parity (hσ : σ.IsLawful m)
    (hP : Δ.IsRegularPath 3 i j hij (J i j)) (h : σ.IsHatTop m (J i j) θ) :
    ∃ θ' : torsionGenerators D m i j →₀ ℤ, σ.IsHatTop m (J i j) θ' ∧
      ∃ n : ZMod 2, ∀ x, θ' x ≠ 0 → σ.parity _ _ x.1 = n := by
  classical
  obtain ⟨n, hn⟩ := h.exists_hasParity hσ hP
  obtain ⟨hone, M, e, hM, ht⟩ := h
  let t := θ.filter fun x => σ.parity _ _ x.1 = n
  have h2 : (2 : ℤ) • t = θ + ((-1) ^ n : ℤ) • σ.involution _ θ := Finsupp.ext fun x => by
    have key : ∀ p : ZMod 2, (-1 : ℤ) ^ n * (-1) ^ p.val = if p = n then 1 else -1 := fun p => by
      rcases Nat.even_or_odd n with hn | hn
      · rw [(ZMod.natCast_eq_zero_iff_even).2 hn, hn.neg_one_pow]
        revert p
        decide
      · rw [(ZMod.natCast_eq_one_iff_odd).2 hn, hn.neg_one_pow]
        revert p
        decide
    have := key (σ.parity _ _ x.1)
    rw [Finsupp.smul_apply, Finsupp.filter_apply, Finsupp.add_apply, Finsupp.smul_apply,
      SignRule.involution_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, this]
    split_ifs <;> ring
  have ht0 := ht.isFreeTop.map_eq_zero
  have h0 : σ.differential m (J i j) _ t = 0 := (smul_eq_zero_iff_right (two_ne_zero' ℤ)).1 (by
    rw [← map_smul, h2, map_add, map_smul, hσ.differential_involution hP, ht0]
    simp)
  have hte : t ∈ chainsOfDegree ℤ (fun x : torsionGenerators D m i j => M x.1) e :=
    (Finsupp.mem_supported' _ _).2 fun x hx => by
      rw [Finsupp.filter_apply, (Finsupp.mem_supported' _ _).1 ht.isFreeTop.mem x hx, ite_self]
  obtain ⟨r, hr⟩ := ht.isFreeTop.exists_sub_smul_mem_range t hte h0
  obtain rfl : r = 1 := by
    have h3 := sub_mem (Submodule.smul_mem _ ((-1) ^ n : ℤ) hn) (Submodule.smul_mem _ (2 : ℤ) hr)
    have h4 := ht.isFreeTop.eq_zero_of_smul_mem_range (2 * (r - 1)) (by
      convert h3 using 1
      rw [smul_sub (2 : ℤ), h2, Units.smul_def, smul_sub, smul_smul]
      push_cast
      rw [← mul_pow]
      simp only [mul_neg, mul_one, neg_neg, one_pow]
      module)
    linarith [(mul_eq_zero.1 h4).resolve_left two_ne_zero]
  refine ⟨t, ⟨hone, M, e, hM, (ht.isFreeTop.of_sub_smul_mem_range hte h0 (q := 1) ?_).1,
    ht.mem_range⟩, n, fun x hx => ?_⟩
  · rw [one_smul] at hr ⊢
    rw [← neg_sub]
    exact neg_mem hr
  · by_contra hne
    exact hx (Finsupp.filter_apply_neg _ _ hne)

end RefinedNotions.SignedNaturality
