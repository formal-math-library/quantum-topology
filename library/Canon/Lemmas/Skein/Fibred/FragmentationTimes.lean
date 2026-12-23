/-
Fragmentation of a smooth family of band germs, with the times of the fragments.
-/
import Canon.Lemmas.Skein.Fibred.Fragmentation

/-!
# Fragmentation of a family of band germs, with its times

The fragments `K k u` of a jointly smooth family `G u` of band germs produced by
`Skein.Fibred.exists_chain_local_of_isBandGerm` are hybrids of the family: the germ `K k u`
follows the core `i` at the parameter `s` at a time `τ k u i s` of the family `G`.  This file
proves the fragmentation once more together with these times, which depend smoothly on `(u, s)`
and stay in `[0, 1]`.  The times are what a family with further structure (rectangles ending on
the boundary, say) needs in order to read its own structure off the fragments.

## Main results

* `Skein.Fibred.exists_chain_times_of_isBandGerm`: the fragmentation with its times.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **Fragmentation by hybrid germs with its times, before the choice of the charts.**  A
jointly smooth family `G u` of maps of the strip which are band germs for `u` in `[0, 1]` is cut
into finitely many such families `K 0, …, K (N - 1)`, the end of each being the beginning of the
next, `K 0` beginning at `G 0` and `K (N - 1)` ending at `G 1 = K N 0`, each of which moves only
in one fibre chart, and each of which is a hybrid of the family: `K k u` is `G (τ k u i s)` on
the core `i` at the parameter `s`, for times `τ k` in `[0, 1]` which are smooth in `(u, s)`. -/
theorem exists_chain_times_aux [T2Space M] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (G u)) :
    ∃ (N : ℕ) (K : ℕ → ℝ → Fin n → ℝ × ℝ → M) (τ : ℕ → ℝ → Fin n → ℝ → ℝ),
      K 0 0 = G 0 ∧ (∀ k < N, K k 1 = K (k + 1) 0) ∧ K N 0 = G 1 ∧
      (∀ k < N, ((∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => K k q.1 i q.2) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (K k u)) ∧
        ∃ e ψ C U, IsFibreChart o p e ψ ∧ IsCompact C ∧ IsOpen U ∧ C ⊆ U ∧
          (∀ x ∈ U, p x ∈ e.symm '' Metric.ball 0 1) ∧
          ∀ i s, (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, K k u i (s, t) = K k 0 i (s, t)) ∨
            ∀ u ∈ Icc (0 : ℝ) 1, K k u i (s, 0) ∈ C) ∧
      ∀ k < N, (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => τ k q.1 i q.2) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, τ k u i s ∈ Icc (0 : ℝ) 1) ∧
        ∀ u i q, K k u i q = G (τ k u i q.1) i q := by
  classical
  -- without cores there is nothing to move
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨0, fun _ u => G u, fun _ u _ _ => u, rfl, fun k hk => absurd hk (Nat.not_lt_zero k),
      funext fun i => i.elim0, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  have : NeZero n := ⟨hn.ne'⟩
  -- uniform charts, and the windows of parameters
  obtain ⟨δ, hδ, hchart⟩ := exists_pos_forall_exists_isFibreChart hp hG hgerm
  obtain ⟨W, hW⟩ : ∃ W : Fin n → ℝ → Set ℝ, ∀ i s₀ s, s ∈ W i s₀ ↔ ∃ m : ℤ, |s - m - s₀| < δ :=
    ⟨fun _ s₀ => {s | ∃ m : ℤ, |s - m - s₀| < δ}, fun _ _ _ => Iff.rfl⟩
  have hWo : ∀ i s₀, IsOpen (W i s₀) := by
    intro i s₀
    have h1 : W i s₀ = ⋃ m : ℤ, {s | |s - m - s₀| < δ} := by
      ext s
      rw [hW, mem_iUnion]
      rfl
    rw [h1]
    exact isOpen_iUnion fun m => isOpen_lt (by fun_prop) continuous_const
  have hWmem : ∀ i s₀, s₀ ∈ W i s₀ := fun i s₀ => (hW i s₀ s₀).2 ⟨0, by simpa using hδ⟩
  have hWper : ∀ i s₀ s, s + 1 ∈ W i s₀ ↔ s ∈ W i s₀ := by
    intro i s₀ s
    rw [hW, hW]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      have h1 : s - ((m - 1 : ℤ) : ℝ) - s₀ = s + 1 - m - s₀ := by
        push_cast
        ring
      rw [h1]
      exact hm
    · rintro ⟨m, hm⟩
      refine ⟨m + 1, ?_⟩
      have h1 : s + 1 - ((m + 1 : ℤ) : ℝ) - s₀ = s - m - s₀ := by
        push_cast
        ring
      rw [h1]
      exact hm
  -- the partition of unity and its partial sums
  obtain ⟨R, win, ρ, hρ, hρper, hρnn, hρW, hsum⟩ :=
    exists_periodic_partition_range W hWo hWmem hWper
  have hRpos : 0 < R := by
    by_contra hR
    have h0 : R = 0 := Nat.eq_zero_of_not_pos hR
    have h1 := hsum 0 0
    rw [h0, Finset.sum_range_zero] at h1
    exact zero_ne_one h1
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Fin n → ℝ → ℝ, ∀ r i s, μ r i s = ∑ r' ∈ Finset.range r, ρ r' i s :=
    ⟨fun r i s => ∑ r' ∈ Finset.range r, ρ r' i s, fun _ _ _ => rfl⟩
  have hμsm : ∀ r i, ContDiff ℝ ∞ (μ r i) := by
    intro r i
    have h1 : μ r i = fun s => ∑ r' ∈ Finset.range r, ρ r' i s := funext fun s => hμ r i s
    rw [h1]
    exact ContDiff.sum fun r' _ => hρ r' i
  have hμper : ∀ r i s, μ r i (s + 1) = μ r i s := fun r i s => by simp only [hμ, hρper]
  have hμ0 : ∀ i s, μ 0 i s = 0 := fun i s => by rw [hμ, Finset.sum_range_zero]
  have hμsucc : ∀ r i s, μ (r + 1) i s = μ r i s + ρ r i s := fun r i s => by
    rw [hμ, hμ, Finset.sum_range_succ]
  have hμR : ∀ i s, μ R i s = 1 := fun i s => by rw [hμ, hsum]
  have hμnn : ∀ r i s, 0 ≤ μ r i s := fun r i s => by
    rw [hμ]
    exact Finset.sum_nonneg fun r' _ => hρnn r' i s
  have hμle : ∀ r, r ≤ R → ∀ i s, μ r i s ≤ 1 := by
    intro r hr i s
    rw [← hμR i s, hμ, hμ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hr)
      fun r' _ _ => hρnn r' i s
  -- the profiles of the hybrid germs
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ → Fin n → ℝ → ℝ, ∀ r v i s, σ r v i s = μ r i s + v * ρ r i s :=
    ⟨fun r v i s => μ r i s + v * ρ r i s, fun _ _ _ _ => rfl⟩
  have hσsm : ∀ r i, ContDiff ℝ ∞ fun q : ℝ × ℝ => σ r q.1 i q.2 := by
    intro r i
    have h1 : (fun q : ℝ × ℝ => σ r q.1 i q.2) = fun q : ℝ × ℝ => μ r i q.2 + q.1 * ρ r i q.2 :=
      funext fun q => hσ r q.1 i q.2
    rw [h1]
    exact ((hμsm r i).comp contDiff_snd).add (contDiff_fst.mul ((hρ r i).comp contDiff_snd))
  have hσper : ∀ r v i s, σ r v i (s + 1) = σ r v i s := fun r v i s => by
    rw [hσ, hσ, hμper, hρper]
  have hσ01 : ∀ r, r < R → ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, σ r v i s ∈ Icc (0 : ℝ) 1 := by
    intro r hr v hv i s
    rw [hσ]
    refine ⟨add_nonneg (hμnn r i s) (mul_nonneg hv.1 (hρnn r i s)), ?_⟩
    have h1 : v * ρ r i s ≤ ρ r i s := mul_le_of_le_one_left (hρnn r i s) hv.2
    have h2 := hμle (r + 1) hr i s
    rw [hμsucc] at h2
    linarith
  -- the hybrid germs are band germs when the time step is small
  have hslice : ∀ r : Fin R, ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ a w v : ℝ, 0 ≤ a → 0 ≤ w → w ≤ w₀ →
      a + w ≤ 1 → v ∈ Icc (0 : ℝ) 1 →
      IsBandGerm I fun i (q : ℝ × ℝ) => G (a + w * σ r v i q.1) i q :=
    fun r => exists_pos_forall_isBandGerm_slice hG hgerm (hσsm r) (hσper r) (hσ01 r r.2)
  choose w₀ hw₀ hsl using hslice
  obtain ⟨w₁, hw₁, hw₁le⟩ := NormalBand.exists_pos_forall_le w₀ hw₀
  obtain ⟨J', hJ'⟩ := exists_nat_one_div_lt (lt_min hδ hw₁)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = J' + 1 := ⟨_, rfl⟩
  have hJpos : (0 : ℝ) < J := by
    rw [hJ]
    positivity
  have hJne : (J : ℝ) ≠ 0 := hJpos.ne'
  have hJlt : 1 / (J : ℝ) < min δ w₁ := by
    rw [hJ]
    push_cast
    exact hJ'
  have hJδ : 1 / (J : ℝ) ≤ δ := (hJlt.trans_le (min_le_left _ _)).le
  have hJw : 1 / (J : ℝ) ≤ w₁ := (hJlt.trans_le (min_le_right _ _)).le
  have hJ0 : (0 : ℝ) ≤ 1 / (J : ℝ) := (one_div_pos.2 hJpos).le
  -- the hybrid germ of the time step `j` and the window `r`
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℕ → ℝ → Fin n → ℝ × ℝ → M, ∀ j r v i q,
      L j r v i q = G (j / J + 1 / J * σ r v i q.1) i q :=
    ⟨fun j r v i q => G (j / J + 1 / J * σ r v i q.1) i q, fun _ _ _ _ _ => rfl⟩
  have hL1 : ∀ j r, L j r 1 = L j (r + 1) 0 := by
    intro j r
    funext i q
    rw [hL, hL, hσ, hσ, hμsucc, one_mul, zero_mul, add_zero]
  have hL2 : ∀ j, L j R 0 = L (j + 1) 0 0 := by
    intro j
    funext i q
    rw [hL, hL, hσ, hσ, hμR, hμ0, zero_mul, zero_mul, add_zero, add_zero, mul_one, mul_zero,
      add_zero, ← add_div, Nat.cast_add, Nat.cast_one]
  have hcont : ∀ i, Continuous fun q : ℝ × ℝ => G q.1 i (q.2, 0) := fun i =>
    (hG i).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  refine ⟨J * R, fun k => L (k / R) (k % R),
    fun k u i s => ((k / R : ℕ) : ℝ) / J + 1 / J * σ (k % R) u i s, ?_, fun k hk => ?_, ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · -- the beginning
    change L (0 / R) (0 % R) 0 = G 0
    funext i q
    rw [Nat.zero_div, Nat.zero_mod, hL, hσ, hμ0, zero_mul, add_zero, mul_zero, add_zero,
      Nat.cast_zero, zero_div]
  · -- the end of each family is the beginning of the next
    have hmod := Nat.mod_add_div k R
    have hlt := Nat.mod_lt k hRpos
    rcases Nat.lt_or_ge (k % R + 1) R with h | h
    · have h1 : (k + 1) / R = k / R ∧ (k + 1) % R = k % R + 1 :=
        (Nat.div_mod_unique hRpos).2 ⟨by omega, h⟩
      change L (k / R) (k % R) 1 = L ((k + 1) / R) ((k + 1) % R) 0
      rw [h1.1, h1.2]
      exact hL1 _ _
    · have h' : k % R + 1 = R := le_antisymm hlt h
      have h1 : (k + 1) / R = k / R + 1 ∧ (k + 1) % R = 0 := by
        refine (Nat.div_mod_unique hRpos).2 ⟨?_, hRpos⟩
        rw [Nat.mul_add, mul_one]
        omega
      change L (k / R) (k % R) 1 = L ((k + 1) / R) ((k + 1) % R) 0
      rw [h1.1, h1.2, hL1, h', hL2]
  · -- the end
    change L (J * R / R) (J * R % R) 0 = G 1
    rw [Nat.mul_div_cancel J hRpos, Nat.mul_mod_left]
    funext i q
    rw [hL, hσ, hμ0, zero_mul, add_zero, mul_zero, add_zero, div_self hJne]
  · -- the family of the time step `j = k / R` and the window `r = k % R`
    have hj : k / R < J := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)
    have hr : k % R < R := Nat.mod_lt k hRpos
    obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = k / R := ⟨_, rfl⟩
    obtain ⟨r, hrdef⟩ : ∃ r : ℕ, r = k % R := ⟨_, rfl⟩
    rw [← hjdef] at hj
    rw [← hrdef] at hr
    change ((∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
        fun q : ℝ × ℝ × ℝ => L (k / R) (k % R) q.1 i q.2) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (L (k / R) (k % R) u)) ∧
      ∃ e ψ C U, IsFibreChart o p e ψ ∧ IsCompact C ∧ IsOpen U ∧ C ⊆ U ∧
        (∀ x ∈ U, p x ∈ e.symm '' Metric.ball 0 1) ∧
        ∀ i s, (∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
          L (k / R) (k % R) u i (s, t) = L (k / R) (k % R) 0 i (s, t)) ∨
          ∀ u ∈ Icc (0 : ℝ) 1, L (k / R) (k % R) u i (s, 0) ∈ C
    rw [← hjdef, ← hrdef]
    have ha0 : (0 : ℝ) ≤ j / J := div_nonneg (Nat.cast_nonneg j) hJpos.le
    have ha1 : (j : ℝ) / J + 1 / J ≤ 1 := by
      rw [← add_div, div_le_one hJpos]
      exact_mod_cast hj
    have htime : ∀ x ∈ Icc (0 : ℝ) 1, (j : ℝ) / J + 1 / J * x ∈ Icc ((j : ℝ) / J) (j / J + 1 / J) :=
      fun x hx => ⟨le_add_of_nonneg_right (mul_nonneg hJ0 hx.1),
        by linarith [mul_le_of_le_one_right hJ0 hx.2]⟩
    refine ⟨⟨fun i => ?_, fun u hu => ?_⟩, ?_⟩
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((j : ℝ) / J + 1 / J * σ r q.1 i q.2.1, q.2) :=
        (contDiff_const.add (contDiff_const.mul ((hσsm r i).comp
          (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))).prodMk contDiff_snd
      have h2 : (fun q : ℝ × ℝ × ℝ => L j r q.1 i q.2) = (fun q : ℝ × ℝ × ℝ => G q.1 i q.2) ∘
          fun q : ℝ × ℝ × ℝ => ((j : ℝ) / J + 1 / J * σ r q.1 i q.2.1, q.2) :=
        funext fun q => hL j r q.1 i q.2
      rw [h2]
      exact (hG i).comp h1.contMDiff
    · have h1 : L j r u = fun i (q : ℝ × ℝ) => G (j / J + 1 / J * σ r u i q.1) i q :=
        funext fun i => funext fun q => hL j r u i q
      rw [h1]
      exact hsl ⟨r, hr⟩ (j / J) (1 / J) u ha0 hJ0 (hJw.trans (hw₁le _)) ha1 hu
    · obtain ⟨e, ψ, U, hch, hU, hUp, hin⟩ := hchart (j / J)
        ⟨ha0, (le_add_of_nonneg_right hJ0).trans ha1⟩ (win r).1 (win r).2
      refine ⟨e, ψ, (fun q : ℝ × ℝ => G q.1 (win r).1 (q.2, 0)) ''
        (Icc ((j : ℝ) / J) (j / J + 1 / J) ×ˢ Icc ((win r).2 - δ) ((win r).2 + δ)), U, hch,
        (isCompact_Icc.prod isCompact_Icc).image (hcont _), hU, ?_, hUp, fun i s => ?_⟩
      · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine hin q.1 ⟨ha0.trans hq1.1, hq1.2.trans ha1⟩ ?_ q.2 ?_
        · rw [abs_le]
          constructor <;> linarith [hq1.1, hq1.2]
        · rw [abs_le]
          constructor <;> linarith [hq2.1, hq2.2]
      · by_cases h0 : ρ r i s = 0
        · left
          intro u hu t
          rw [hL, hL, hσ, hσ, h0, mul_zero, mul_zero]
        · right
          intro u hu
          obtain ⟨hi, hs⟩ := hρW r i s h0
          obtain ⟨m, hm⟩ := (hW _ _ _).1 hs
          have hτ := htime _ (hσ01 r hr u hu i s)
          refine ⟨(j / J + 1 / J * σ r u i s, s - m), ⟨hτ, ?_⟩, ?_⟩
          · rw [abs_lt] at hm
            constructor <;> linarith [hm.1, hm.2]
          · have hτ01 : (j : ℝ) / J + 1 / J * σ r u i s ∈ Icc (0 : ℝ) 1 :=
              ⟨ha0.trans hτ.1, hτ.2.trans ha1⟩
            have hper := apply_add_int_of_periodic ((hgerm _ hτ01).2.1 i) m (s - m) 0
            rw [sub_add_cancel] at hper
            rw [hL]
            change G (j / J + 1 / J * σ r u i s) (win r).1 (s - m, 0) =
              G (j / J + 1 / J * σ r u i s) i (s, 0)
            rw [← hi, hper]
  · -- the times of the family of the time step `j = k / R` and the window `r = k % R`
    have hj : k / R < J := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)
    have hr : k % R < R := Nat.mod_lt k hRpos
    have ha0 : (0 : ℝ) ≤ ((k / R : ℕ) : ℝ) / J := div_nonneg (Nat.cast_nonneg _) hJpos.le
    have ha1 : ((k / R : ℕ) : ℝ) / J + 1 / J ≤ 1 := by
      rw [← add_div, div_le_one hJpos]
      exact_mod_cast hj
    refine ⟨fun i => contDiff_const.add (contDiff_const.mul (hσsm (k % R) i)),
      fun u hu i s => ?_, fun u i q => hL (k / R) (k % R) u i q⟩
    have hx := hσ01 (k % R) hr u hu i s
    exact ⟨add_nonneg ha0 (mul_nonneg hJ0 hx.1),
      by linarith [mul_le_of_le_one_right hJ0 hx.2]⟩

/-- **Fragmentation by hybrid germs, with its times.**  A jointly smooth family `G u` of maps of
the strip which are band germs for `u` in `[0, 1]` is cut into finitely many such families
`K 0, …, K (N - 1)`, the end of each being the beginning of the next, `K 0` beginning at `G 0`
and `K (N - 1)` ending at `G 1 = K N 0`, each of which moves only in one fibre chart: every
parameter of a core either is stationary in the family `K k`, or its core point stays in a
compact set `C k` contained in an open set `U k` which lies over the open unit disc of the base
chart `e k`.  Moreover each family is a hybrid of the given one: `K k u` is `G (τ k u i s)` on
the core `i` at the parameter `s`, for times `τ k` in `[0, 1]` which are smooth in `(u, s)`. -/
theorem exists_chain_times_of_isBandGerm [T2Space M] [Nonempty M]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hgerm : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandGerm I (G u)) :
    ∃ (N : ℕ) (K : ℕ → ℝ → Fin n → ℝ × ℝ → M)
      (e : ℕ → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : ℕ → EuclideanSpace ℝ (Fin 3) → M) (C U : ℕ → Set M) (τ : ℕ → ℝ → Fin n → ℝ → ℝ),
      K 0 0 = G 0 ∧ (∀ k < N, K k 1 = K (k + 1) 0) ∧ K N 0 = G 1 ∧
      (∀ k < N, ((∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => K k q.1 i q.2) ∧
          ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandGerm I (K k u)) ∧
        IsFibreChart o p (e k) (ψ k) ∧ IsCompact (C k) ∧
        IsOpen (U k) ∧ C k ⊆ U k ∧ (∀ x ∈ U k, p x ∈ (e k).symm '' Metric.ball 0 1) ∧
        ∀ i s, (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, K k u i (s, t) = K k 0 i (s, t)) ∨
          ∀ u ∈ Set.Icc (0 : ℝ) 1, K k u i (s, 0) ∈ C k) ∧
      ∀ k < N, (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => τ k q.1 i q.2) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i s, τ k u i s ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ u i q, K k u i q = G (τ k u i q.1) i q := by
  obtain ⟨N, K, τ, h0, hstep, hN, hloc, hτ⟩ := exists_chain_times_aux hp hG hgerm
  obtain ⟨x₀⟩ := ‹Nonempty M›
  -- a chart with empty domain, for the indices beyond the chain
  let e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun _ => 0
      invFun := fun _ => p x₀
      source := ∅
      target := ∅
      map_source' := fun _ h => h.elim
      map_target' := fun _ h => h.elim
      left_inv' := fun _ h => h.elim
      right_inv' := fun _ h => h.elim
      open_source := isOpen_empty
      open_target := isOpen_empty
      continuousOn_toFun := continuousOn_empty _
      continuousOn_invFun := continuousOn_empty _ }
  have hex : ∀ k, ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (C U : Set M), k < N →
      IsFibreChart o p e ψ ∧ IsCompact C ∧ IsOpen U ∧ C ⊆ U ∧
        (∀ x ∈ U, p x ∈ e.symm '' Metric.ball 0 1) ∧
        ∀ i s, (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, K k u i (s, t) = K k 0 i (s, t)) ∨
          ∀ u ∈ Set.Icc (0 : ℝ) 1, K k u i (s, 0) ∈ C := by
    intro k
    by_cases hk : k < N
    · obtain ⟨e, ψ, C, U, h⟩ := (hloc k hk).2
      exact ⟨e, ψ, C, U, fun _ => h⟩
    · exact ⟨e₀, fun _ => x₀, ∅, ∅, fun h => absurd h hk⟩
  choose e ψ C U hc using hex
  exact ⟨N, K, e, ψ, C, U, τ, h0, hstep, hN, fun k hk => ⟨(hloc k hk).1, hc k hk⟩, hτ⟩

end Skein.Fibred
