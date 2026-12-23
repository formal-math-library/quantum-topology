import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.LowClick
import Canon.Lemmas.Subfactor.Gap.Branch
import Canon.Lemmas.Subfactor.Gap.ChainBound
import Canon.Lemmas.Subfactor.Gap.DualIdeal
import Canon.Lemmas.Subfactor.Gap.WenzlRight

/-!
# A λ-lattice whose two principal graphs are chains up to depth three

The ends of the two chains and the relations that the Jones projections satisfy with projections
that kill the ideal at level four.

## Main results

* `SmallIndexSubfactors.GHJ.eq_sub_wenzl`: the top projection of the next level.
* `SmallIndexSubfactors.GHJ.IsThreeChain`: the ends of the chains of a lattice and of its dual.
* `SmallIndexSubfactors.GHJ.IsThreeChain.top_eq`: the third Jones–Wenzl projection.
-/

open LambdaLattice

namespace SmallIndexSubfactors.GHJ

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- An element that is `1` modulo the ideal of level `k + 1` and is killed by it on the left is
the rest of the end of the chain after its Wenzl corner. -/
theorem eq_sub_wenzl {k : ℕ} (hk : 1 ≤ k) {ν₀ ν P : 𝔄} (hν₀ : L.IsChainTop (k - 1) ν₀)
    (hν : L.IsChainTop k ν) (h0 : ν ≠ 0) (hP : 1 - P ∈ L.basicIdeal (k + 1))
    (hPJ : ∀ j ∈ L.basicIdeal (k + 1), j * P = 0) : P = ν - L.wenzl k ν₀ ν := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hνJ : ∀ j ∈ L.basicIdeal m, ν * j = 0 := fun j hj =>
    hν.mul_eq_zero j (L.basicIdeal_le_succ m hj)
  have hνc : ∀ x ∈ L.alg 0 (m + 1), ∃ c : ℂ, x * ν = c • ν := by
    intro x hx
    obtain ⟨c, hc⟩ := hν.dec x hx
    have h := hν.mul_eq_zero' _ hc
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h
    exact ⟨c, h⟩
  have hW := hν₀.isWenzlCorner (k := m + 1) hk hν.mem hν.proj h0 hνJ
  have hR := hν₀.sub_wenzl_mul (k := m + 1) hk hν.mem hν.proj h0 hνJ hνc
  have h1 : 1 - (ν - L.wenzl (m + 1) ν₀ ν) ∈ L.basicIdeal (m + 1 + 1) := by
    rw [show 1 - (ν - L.wenzl (m + 1) ν₀ ν) = (1 - ν) + L.wenzl (m + 1) ν₀ ν by abel]
    exact add_mem (L.basicIdeal_le_succ (m + 1) hν.one_sub_mem) hW.mem_ideal
  have h2 := hR _ hP
  have h3 := hPJ _ h1
  rw [mul_sub, mul_one, sub_eq_zero] at h2
  rw [sub_mul, one_mul, sub_eq_zero] at h3
  exact h3.trans h2.symm

/-- The ends of the chains of a λ-lattice and of its dual, both chains reaching depth three. -/
structure IsThreeChain (L : LambdaLattice 𝔄) (ν F : 𝔄) : Prop where
  /-- The chain at level one. -/
  top₁ : L.IsChainTop 1 1
  /-- The chain at level two. -/
  top₂ : L.IsChainTop 2 (1 - L.e 1)
  /-- The end of the chain. -/
  top : L.IsChainTop 3 ν
  /-- The end of the chain of the dual. -/
  dualTop : L.IsDualChainTop 3 F
  /-- The two ends have the same trace. -/
  tr_dualTop : L.tr F = L.tr ν
  /-- The end of the chain is not zero. -/
  ne_zero : ν ≠ 0

/-- A projection that kills the ideal of level four of the dual kills `e 2`, `e 3` and `e 4` on
both sides. -/
theorem mul_e_eq_zero {q : 𝔄} (hqp : IsStarProjection q)
    (hqJ : ∀ j ∈ L.dualIdeal 4, q * j = 0) {j : ℕ} (h2 : 2 ≤ j) (h4 : j ≤ 4) :
    q * L.e j = 0 ∧ L.e j * q = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := hqJ _ (e_mem_dualIdeal h2 h4)
  refine ⟨h, ?_⟩
  have h' := congrArg star h
  rwa [star_mul, star_zero, hqp.isSelfAdjoint.star_eq,
    (L.e_isStarProjection (i + 1) (by omega)).isSelfAdjoint.star_eq] at h'

namespace IsThreeChain

variable {ν F : 𝔄} (h : IsThreeChain L ν F)
include h

/-- The second end of the chain is not zero. -/
theorem top₂_ne_zero : 1 - L.e 1 ≠ 0 := fun h0 => h.ne_zero <| by
  have h1 := h.top.mul_eq_zero' _ (L.basicIdeal_le_succ 2 h.top₂.one_sub_mem)
  rwa [h0, sub_zero, one_mul] at h1

/-- The third Jones–Wenzl projection. -/
theorem top_eq : ν = (1 - L.e 1) -
    (L.tr (1 - L.e 1))⁻¹ • ((1 - L.e 1) * L.e 2 * (1 - L.e 1)) := by
  have h1 := eq_sub_wenzl (k := 2) (by omega) h.top₁ h.top₂ h.top₂_ne_zero h.top.one_sub_mem
    h.top.mul_eq_zero'
  rw [LambdaLattice.wenzl, L.tr_one, one_div] at h1
  exact h1

/-- An element of `A 0 2` is a combination of `1` and `e 1`. -/
theorem exists_eq_add_smul_e_one {x : 𝔄} (hx : x ∈ L.alg 0 2) :
    ∃ s t : ℂ, x = s • 1 + t • L.e 1 := by
  have hone : ∀ y ∈ L.alg 0 2, ∃ c : ℂ, y * L.e 1 = c • L.e 1 := by
    intro y hy
    obtain ⟨a, ha, hae⟩ := L.exists_mem_mul_e_eq (i := 0) (j := 1) (by omega) hy
    obtain ⟨c, hc⟩ := h.top₁.dec a ha
    have hI : L.basicIdeal 1 = ⊥ := L.basicIdeal_zero_add_one
    rw [hI, Submodule.mem_bot, sub_eq_zero] at hc
    exact ⟨c, by rw [← hae, hc, smul_mul_assoc, one_mul]⟩
  obtain ⟨s, hs⟩ := h.top₂.dec x hx
  suffices ∃ t : ℂ, x - s • 1 = t • L.e 1 by
    obtain ⟨t, ht⟩ := this
    exact ⟨s, t, sub_eq_iff_eq_add'.1 ht⟩
  refine Submodule.span_induction (p := fun y _ => ∃ t : ℂ, y = t • L.e 1) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    change ∃ t : ℂ, a * L.e 1 * b = t • L.e 1
    obtain ⟨c, hc⟩ := hone a ha
    obtain ⟨c', hc'⟩ := hone (star b) (star_mem hb)
    have hb' := congrArg star hc'
    rw [star_mul, star_star, star_smul,
      (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq] at hb'
    exact ⟨c * star c', by rw [hc, smul_mul_assoc, hb', smul_smul]⟩
  · exact ⟨0, (zero_smul ℂ _).symm⟩
  · rintro _ _ _ _ ⟨t, rfl⟩ ⟨t', rfl⟩
    exact ⟨t + t', (add_smul _ _ _).symm⟩
  · rintro c _ _ ⟨t, rfl⟩
    exact ⟨c * t, smul_smul _ _ _⟩

/-- The ideal of level three annihilates every element that `e 1` and `e 2` annihilate. -/
theorem mul_eq_zero_of_mem_basicIdeal {j y : 𝔄} (hj : j ∈ L.basicIdeal 3)
    (h1 : L.e 1 * y = 0) (h2 : L.e 2 * y = 0) : j * y = 0 := by
  refine Submodule.span_induction (p := fun z _ => z * y = 0) ?_ (zero_mul _) ?_ ?_ hj
  · rintro _ ⟨a, -, b, hb, rfl⟩
    change a * L.e 2 * b * y = 0
    obtain ⟨b', hb', he⟩ := L.exists_mem_mul_e_eq (i := 0) (j := 2) (by omega) (star_mem hb)
    obtain ⟨s, t, rfl⟩ := h.exists_eq_add_smul_e_one hb'
    have hbe := congrArg star he
    rw [star_mul, star_mul, star_star, star_add, star_smul, star_smul, star_one,
      (L.e_isStarProjection 1 le_rfl).isSelfAdjoint.star_eq,
      (L.e_isStarProjection 2 (by omega)).isSelfAdjoint.star_eq] at hbe
    rw [mul_assoc a, ← hbe, mul_assoc, mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc,
      one_mul, h1, smul_zero, add_zero, mul_smul_comm, h2, smul_zero, mul_zero]
  · intro a b _ _ ha hb
    rw [add_mul, ha, hb, add_zero]
  · intro c a _ ha
    rw [smul_mul_assoc, ha, smul_zero]

end IsThreeChain

end SmallIndexSubfactors.GHJ
