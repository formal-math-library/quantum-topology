import Canon.Lemmas.Subfactor.Gap.ForkOfChain
import Canon.Lemmas.Subfactor.Gap.Graded
import Canon.Lemmas.Subfactor.Gap.ChainTrace
import Canon.Lemmas.Subfactor.Gap.LevelCount
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.NoInfiniteTail
import Mathlib.Tactic

/-!
# A branch point excludes infinite tails

At a branch point at depth `n` of a standard λ-lattice of modulus `d = q + q⁻¹ > 2`, the part of
`A 0 n` outside the basic ideal splits into two nonzero projections. Each has weight at least
`1 > q⁻ⁿ`, so each has weight less than `q` times the weight of the end of the chain. Hence, if
the lattice is stable at a depth `k ≥ n`, the weights drop by the factor `q` at least along every
edge above depth `k`.

## Main results

* `SmallIndexSubfactors.cheb_succ_sub_lt_one`: `[n + 1] - q [n] < 1`.
* `SmallIndexSubfactors.IsStablePair.tr_le_mul_of_branch`: the bound along a line.
-/

namespace SmallIndexSubfactors

/-- With `r₁ < r₂` the roots of `x² - x + d⁻²`, the weights along a chain satisfy
`cheb d (n + 1) - d * r₂ * cheb d n = (d * r₁) ^ (n + 1)`, so this difference is less
than `1`. -/
theorem cheb_succ_sub_lt_one {d r₁ r₂ : ℝ} (hd : 0 < d) (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (hsum : r₁ + r₂ = 1) (hprod : r₁ * r₂ = d⁻¹ ^ 2) (n : ℕ) :
    GapArithmetic.cheb d (n + 1) - d * r₂ * GapArithmetic.cheb d n < 1 := by
  have hdd : d ^ 2 * (r₁ * r₂) = 1 := by
    rw [hprod, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hd.ne')]
  have key : ∀ n, GapArithmetic.cheb d (n + 1) - d * r₂ * GapArithmetic.cheb d n =
      (d * r₁) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [GapArithmetic.cheb_zero, GapArithmetic.cheb_one, zero_add, pow_one]
      linear_combination -d * hsum
    | succ n ih =>
      rw [show n + 1 + 1 = n + 2 from rfl, GapArithmetic.cheb_add_two, pow_succ]
      linear_combination d * r₁ * ih + GapArithmetic.cheb d n * hdd -
        d * GapArithmetic.cheb d (n + 1) * hsum
  rw [key n]
  refine pow_lt_one₀ (mul_pos hd h1).le ?_ (Nat.succ_ne_zero n)
  nlinarith [mul_pos hd h1, mul_lt_mul_of_pos_left h12 hd]

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The bound along a line above a branch point.** Let the principal graph of a standard
λ-lattice be a chain up to depth `n`, let `A 0 n` be more than the scalars and the basic ideal,
and let the lattice be stable at a depth `k ≥ n`. Then along every line above depth `k` the
quotient of consecutive traces is at most the smaller root of `x² - x + d⁻²`. -/
theorem IsStablePair.tr_le_mul_of_branch {k j n : ℕ} {h g : 𝔄} (P : IsStablePair L k j h g)
    (hst : L.IsStandard) (hs : IsStableAt L k) (hn : 2 ≤ n) (hnk : n ≤ k)
    {c : ℕ → L.PrincipalVertex} (hchain : L.wgraph.IsChainOf n c)
    (hbranch : ¬ ∀ x ∈ L.alg 0 n, ∃ a : ℂ, x - a • 1 ∈ L.basicIdeal n) {r₁ r₂ : ℝ}
    (h1 : 0 < r₁) (h12 : r₁ < r₂) (hroots : r₁ + r₂ = 1)
    (hprod : r₁ * r₂ = L.modulus⁻¹ ^ 2) : (L.tr g).re ≤ r₁ * (L.tr h).re := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := L.alg_finite 0 (m + 2)
  have hgr := L.isGraded_wgraph hst
  have hν : L.IsChainTop (m + 1) (c (m + 1)).2.out.1 := L.isChainTop_of_isChainOf hchain (by omega)
  have hν₀ : L.IsChainTop m (c m).2.out.1 := L.isChainTop_of_isChainOf hchain (by omega)
  have htν := L.tr_out_of_isChainOf hgr hchain (show m + 1 < m + 2 by omega)
  have htν₀ := L.tr_out_of_isChainOf hgr hchain (show m < m + 2 by omega)
  set ν := (c (m + 1)).2.out.1 with hνdef
  set ν₀ := (c m).2.out.1
  have hν0 : ν ≠ 0 := (L.isMinimalProjection_out (c (m + 1)) (hchain.1 _ (by omega)).1).1.2.2.1
  -- `z` complements the unit of the ideal, `q` is minimal below it
  obtain ⟨z, hzB, hz, -, hIz, h1z⟩ := L.exists_isStarProjection_mul_basicIdeal_eq_zero (m + 2)
    (one_mem (L.alg 0 (m + 2))) ⟨IsIdempotentElem.one, star_one 𝔄⟩
  have hz0 : z ≠ 0 := fun h0 => hbranch fun x hx => by
    refine ⟨0, ?_⟩
    rw [zero_smul, sub_zero]
    simpa [h0] using L.mul_mem_basicIdeal hx h1z
  obtain ⟨q, hq, hzq⟩ := L.exists_isMinimalProjection_mul_eq _ hzB hz hz0
  have hqz : q * z = q := by
    have h0 := congrArg star hzq
    rwa [star_mul, hz.isSelfAdjoint.star_eq, hq.2.1.isSelfAdjoint.star_eq] at h0
  have hrest : IsStarProjection (z - q) := hq.2.1.sub_of_mul_eq_left hz hqz
  have hzq0 : z - q ≠ 0 := fun h0 => hbranch fun x hx => by
    rw [sub_eq_zero] at h0
    obtain ⟨a, ha⟩ := hq.2.2.2 x hx
    rw [← h0] at ha
    refine ⟨a, ?_⟩
    have e : x - a • 1 = (1 - z) * x + z * x * (1 - z) - a • (1 - z) := by
      rw [smul_sub, ← ha]
      noncomm_ring
    rw [e]
    exact sub_mem (add_mem (L.mul_mem_basicIdeal' hx h1z)
      (L.mul_mem_basicIdeal (mul_mem hzB hx) h1z)) (Submodule.smul_mem _ _ h1z)
  have hzI : ∀ a ∈ L.basicIdeal (m + 2), z * a = 0 := fun a ha => by
    have h0 := congrArg star (hIz _ (L.star_mem_basicIdeal ha))
    rwa [star_mul, star_star, hz.isSelfAdjoint.star_eq, star_zero] at h0
  -- the trace of `z` is at most that of `ν` less the Wenzl corner
  have hνJ : ∀ a ∈ L.basicIdeal m, ν * a = 0 := fun a ha =>
    hν.mul_eq_zero a (L.basicIdeal_le_succ m ha)
  have hπ := hν₀.isWenzlCorner (k := m + 1) (by omega) hν.mem hν.proj hν0 hνJ
  set π := L.wenzl (m + 1) ν₀ ν
  have hzν : z * ν = z := by
    have h0 := hzI _ (L.basicIdeal_le_succ (m + 1) hν.one_sub_mem)
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  have hzπ : z * π = 0 := hzI π hπ.mem_ideal
  have hd : IsStarProjection (ν - π) :=
    hπ.minimal.2.1.sub_of_mul_eq_left hν.proj hπ.mul_right
  obtain ⟨r, hr, hr'⟩ := exists_tr_mul_eq_of_isStarProjection (L := L) hz.one_sub hd
  rw [sub_mul, one_mul, mul_sub, hzν, hzπ, sub_zero, map_sub, map_sub, hπ.tr_eq, htν, htν₀,
    L.inv_modulus_sq_eq_ofReal] at hr'
  have hzle : (L.tr z).re ≤ GapArithmetic.cheb L.modulus (m + 2) / L.modulus ^ (m + 2) := by
    have h0 := congrArg Complex.re hr'
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h0
    have e : GapArithmetic.cheb L.modulus (m + 2) / L.modulus ^ (m + 2) =
        GapArithmetic.cheb L.modulus (m + 1) / L.modulus ^ (m + 1) -
          L.modulus⁻¹ ^ 2 * (GapArithmetic.cheb L.modulus m / L.modulus ^ m) := by
      have := L.modulus_pos.ne'
      rw [GapArithmetic.cheb_add_two]
      field_simp
      ring
    rw [e]
    linarith
  have hlow : ∀ p ∈ L.alg 0 (m + 2), IsStarProjection p → p ≠ 0 →
      1 ≤ L.modulus ^ (m + 2) * (L.tr p).re := fun p hp hpp hp0 =>
    hst.one_le_modulus_pow_mul_tr hp hpp hp0
  have hq1 := hlow q hq.1 hq.2.1 hq.2.2.1
  have hq2 := hlow (z - q) (sub_mem hzB hq.1) hrest hzq0
  rw [map_sub, Complex.sub_re] at hq2
  have hd' := L.modulus_pos
  have hlt := cheb_succ_sub_lt_one hd' h1 h12 hroots hprod (m + 1)
  have hzle' : L.modulus ^ (m + 2) * (L.tr z).re ≤ GapArithmetic.cheb L.modulus (m + 2) := by
    rw [le_div_iff₀ (pow_pos hd' _), mul_comm] at hzle
    exact hzle
  have htνre : (L.tr ν).re = GapArithmetic.cheb L.modulus (m + 1) / L.modulus ^ (m + 1) := by
    rw [htν, Complex.ofReal_re]
  obtain ⟨tν, htν', htν''⟩ := L.exists_tr_eq_pos hν.proj hν0
  rw [htν'', Complex.ofReal_re] at htνre
  -- each of the two parts is small
  have hsmall : ∀ p : 𝔄, L.modulus ^ (m + 2) * (L.tr p).re ≤
      GapArithmetic.cheb L.modulus (m + 2) - 1 → (L.tr p).re / tν < r₂ := fun p hp => by
    rw [div_lt_iff₀ htν']
    refine lt_of_mul_lt_mul_left ?_ (pow_pos hd' (m + 2)).le
    have e : L.modulus ^ (m + 2) * (r₂ * tν) =
        L.modulus * r₂ * GapArithmetic.cheb L.modulus (m + 1) := by
      rw [htνre]
      field_simp
      ring
    rw [e]
    linarith
  have hqJ : ∀ p : 𝔄, p * z = p → ∀ a ∈ L.basicIdeal (m + 1), p * a = 0 := fun p hp a ha => by
    rw [← hp, mul_assoc, hzI a (L.basicIdeal_le_succ (m + 1) ha), mul_zero]
  have hrz : (z - q) * z = z - q := by rw [sub_mul, hz.isIdempotentElem.eq, hqz]
  refine P.tr_le_mul_of_isStableAt hst hs hn hnk (Finset.univ : Finset (Fin 2))
    ![q, z - q] ![(L.tr q).re / tν, (L.tr (z - q)).re / tν] hν.proj ?_ ?_ ?_ h1 h12 hroots hprod ?_
  · refine fun i _ => ?_
    obtain ⟨s₁, hs₁, hs₁'⟩ := L.exists_tr_eq_of_isStarProjection hq.2.1
    obtain ⟨s₂, hs₂, hs₂'⟩ := L.exists_tr_eq_of_isStarProjection hrest
    fin_cases i
    · refine ⟨hq.1, hq.2.1, ?_⟩
      change 0 ≤ (L.tr q).re / tν
      rw [hs₁', Complex.ofReal_re]
      positivity
    · refine ⟨sub_mem hzB hq.1, hrest, ?_⟩
      change 0 ≤ (L.tr (z - q)).re / tν
      rw [hs₂', Complex.ofReal_re]
      positivity
  · have key : ∀ p : 𝔄, IsStarProjection p → p * z = p →
        L.cond 0 (m + 1) p = (((L.tr p).re / tν : ℝ) : ℂ) • ν := fun p hp hpz => by
      have h0 := IsChainTop.cond_eq (k := m + 2) hν hp (hqJ p hpz)
      obtain ⟨s, -, hs'⟩ := L.exists_tr_eq_of_isStarProjection hp
      rw [htν'', hs', ← Complex.ofReal_div] at h0
      rw [hs', Complex.ofReal_re]
      exact h0
    intro i _
    fin_cases i
    · exact key q hq.2.1 hqz
    · exact key (z - q) hrest hrz
  · rw [Fin.sum_univ_two]
    change 1 - (q + (z - q)) ∈ L.basicIdeal (m + 2)
    rwa [add_sub_cancel]
  · intro i _
    fin_cases i
    · exact hsmall q (by linarith)
    · exact hsmall (z - q) (by rw [map_sub, Complex.sub_re]; linarith)

end SmallIndexSubfactors
