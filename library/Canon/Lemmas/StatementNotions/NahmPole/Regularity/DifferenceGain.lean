/-
Powers of the step gained by differences along the boundary of a constrained system.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.ConstrainedEstimate
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.ConstrainedSystem

/-!
# The gain of differences at a pole

For a solution of a constrained system and `θ = ε / (1 + ε)` a difference along the boundary of
order at least `2 ^ k` has mass `O(s ^ (2 k θ))`, for the weight `λ = ε / 2 - 1`.  In the step from
`k` to `k + 1` the equation of the differences is multiplied by a cut-off and the constrained
inequality applies: the remainders contain a lower difference times `y`, which gains `θ`, or a
difference of a coefficient, which gains a whole power.

## Main results

* `KapustinWitten.StatementNotions.IsConstrainedSystem.norm_proj_poleOperator_fwdDiff_le`: the
  equation of the differences.
* `KapustinWitten.StatementNotions.IsConstrainedSystem.isGain`: the gain.
-/

open Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace fwdDiff ENNReal

noncomputable section

namespace KapustinWitten.StatementNotions

section Generalities

variable {F : Type*} [NormedAddCommGroup F]

/-- Differences of functions that agree on the translates agree. -/
theorem fwdDiff_iter_congr {M : Type*} [AddCommMonoid M] (h : M) {f g : M → F} (m : ℕ) {x : M}
    (hfg : ∀ k ≤ m, f (x + k • h) = g (x + k • h)) : Δ_[h]^[m] f x = Δ_[h]^[m] g x := by
  simp only [fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_congr rfl fun k hk =>
    by rw [hfg k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

/-- Multiples of a small vector along the boundary stay near a compact set. -/
theorem exists_eventually_translates {Ω K : Set Coord} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ K' : Set Coord, IsCompact K' ∧ K' ⊆ Ω ∧ K ⊆ K' ∧ ∀ (w : Coord), w 3 = 0 → ∀ n : ℕ,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K ∩ upperPart, ∀ i ≤ n, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        z + (r * i * s) • w ∈ K' ∩ upperPart := by
  obtain ⟨K', hK', hK'Ω, hKK', r, hr, htr⟩ := exists_translates hK hΩ hKΩ
  refine ⟨K', hK', hK'Ω, hKK', fun w hw n => ?_⟩
  have hlim : Tendsto (fun s : ℝ => (n : ℝ) * ‖s • w‖) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => (n : ℝ) * ‖s • w‖) (𝓝 0) (𝓝 ((n : ℝ) * ‖(0 : ℝ) • w‖)) :=
      (by fun_prop : Continuous fun s : ℝ => (n : ℝ) * ‖s • w‖).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (ge_mem_nhds hr)] with s hs z hz i hi u hu
  refine ⟨htr z hz.1 _ (le_trans ?_ hs), show 0 < (z + (u * i * s) • w) 3 by
    simpa [hw] using (show 0 < z 3 from hz.2)⟩
  rw [norm_smul, norm_smul, norm_mul, norm_mul, Real.norm_natCast, ← mul_assoc,
    Real.norm_eq_abs u, abs_of_nonneg hu.1]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
  calc u * i ≤ 1 * (i : ℝ) := mul_le_mul_of_nonneg_right hu.2 (Nat.cast_nonneg i)
    _ ≤ n := by rw [one_mul]; exact Nat.cast_le.2 hi

variable [NormedSpace ℝ F]

/-- A difference along a segment is bounded by the derivative of the same order there. -/
theorem norm_fwdDiff_iter_line_le {g : Coord → F} {w z : Coord} {s B : ℝ} (hs : 0 ≤ s) (m : ℕ)
    (hg : ∀ r ∈ Set.Icc 0 (m * s), ContDiffAt ℝ ∞ g (z + r • w))
    (hb : ∀ r ∈ Set.Icc 0 (m * s), ‖dirIter w m g (z + r • w)‖ ≤ B) :
    ‖Δ_[s • w]^[m] g z‖ ≤ s ^ m * B := by
  have h := norm_fwdDiff_iter_le (s := s) hs m (fun p r => dirIter w p g (z + r • w)) 0
    (fun p _ r hr => hasDerivAt_dirIter (hg r (by simpa using hr)) p)
    (fun r hr => hb r (by simpa using hr))
  rw [fwdDiff_iter_line]
  simpa [dirIter, NahmPole.tangentialDeriv] using h

/-- Differences of a smooth function are of the order of the step. -/
theorem exists_fwdDiff_bound_of_contDiffOn {Ω K : Set Coord} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {g : Coord → F} (hg : ContDiffOn ℝ ∞ g Ω) {w : Coord} (hw : w 3 = 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K ∩ upperPart,
      ‖Δ_[s • w]^[m] g z‖ ≤ C * s ^ m := by
  obtain ⟨K', hK', hK'Ω, -, htr⟩ := exists_eventually_translates hK hΩ hKΩ
  have hd : ∀ x ∈ K', ContDiffAt ℝ ∞ g x := fun x hx => hg.contDiffAt (hΩ.mem_nhds (hK'Ω hx))
  obtain ⟨B, hB⟩ := hK'.exists_bound_of_continuousOn (f := dirIter w m g) fun x hx =>
    (NahmPole.contDiffAt_tangentialDeriv (hd x hx) _).continuousAt.continuousWithinAt
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  filter_upwards [htr w hw m, eventually_mem_nhdsWithin] with s hs hs0 z hz
  have hs1 : 0 < s := hs0
  have hpt : ∀ r ∈ Set.Icc 0 (m * s), z + r • w ∈ K' := fun r hr => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show r = 0 by simpa using hr]
      simpa using (hs z hz 0 le_rfl 0 (by simp)).1
    · have hm' : (0 : ℝ) < m * s := mul_pos (Nat.cast_pos.2 hm) hs1
      have := (hs z hz m le_rfl (r / (m * s))
        ⟨div_nonneg hr.1 hm'.le, (div_le_one hm').2 hr.2⟩).1
      rwa [mul_assoc, div_mul_cancel₀ _ hm'.ne'] at this
  rw [mul_comm]
  exact norm_fwdDiff_iter_line_le hs1.le m (fun r hr => hd _ (hpt r hr))
    fun r hr => (hB _ (hpt r hr)).trans (le_max_left _ _)

/-- Gains are kept by translations by multiples of a step along the boundary. -/
theorem IsGain.translate {lam p : ℝ} {K W : Set Coord} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {g : ℝ → Coord → ℝ}
    (h : ∀ K', IsCompact K' → K' ⊆ W → IsGain lam p K' g) {w : Coord} (hw : w 3 = 0) (i : ℕ) :
    IsGain lam p K fun s z => g s (z + i • (s • w)) := by
  have hb : Tendsto (fun s : ℝ => i • (s • w)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => i • (s • w)) (𝓝 0) (𝓝 (i • ((0 : ℝ) • w))) :=
      (by fun_prop : Continuous fun s : ℝ => i • (s • w)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  simpa using IsGain.comp hK hW hKW h hb (tendsto_const_nhds (x := (0 : Coord)))
    (Eventually.of_forall fun s => ⟨by simp [hw], by simp⟩)

end Generalities

namespace IsConstrainedSystem

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Ω : Set Coord} {ε : ℝ} {A P : F →L[ℝ] F} {a : Fin 3 → Coord → F →L[ℝ] F}
  {L : Coord → F →L[ℝ] F} {Q : F →L[ℝ] F →L[ℝ] F} {f U : Coord → F} {K : Set Coord}

/-- Differences of small step are smooth near a compact set. -/
theorem eventually_contDiffAt (h : IsConstrainedSystem Ω ε A P a L Q f U) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {w : Coord} (hw : w 3 = 0) (j : ℕ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K ∩ upperPart,
      (∀ i ≤ j, z + i • (s • w) ∈ Ω ∩ upperPart) ∧ ContDiffAt ℝ ∞ (Δ_[s • w]^[j] U) z := by
  obtain ⟨K', -, hK'Ω, -, htr⟩ := exists_eventually_translates hK h.isOpen hKΩ
  filter_upwards [htr w hw j] with s hs z hz
  have hmem : ∀ i ≤ j, z + i • (s • w) ∈ Ω ∩ upperPart := fun i hi => by
    have := hs z hz i hi 1 (by simp)
    rw [one_mul, ← smul_smul, Nat.cast_smul_eq_nsmul] at this
    exact ⟨hK'Ω this.1, this.2⟩
  exact ⟨hmem, contDiffAt_fwdDiff_iter _ j fun i hi => h.contDiffAt (hmem i hi)⟩

/-- The smallness of the derivatives passes to differences. -/
theorem exists_fwdDiff_dirIter_bound (h : IsConstrainedSystem Ω ε A P a L Q f U)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {w v : Coord} (hw : w 3 = 0) (hv : v 3 = 0) (j p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K ∩ upperPart,
      z 3 ^ p * ‖dirIter v p (Δ_[s • w]^[j] U) z‖ ≤ C * z 3 ^ (3 * ε / 4 - 1) := by
  obtain ⟨K', hK', hK'Ω, -, htr⟩ := exists_eventually_translates hK h.isOpen hKΩ
  obtain ⟨C, hC0, hC⟩ := h.exists_dirIter_bound hv p (b := 3 * ε / 4) (by linarith [h.exponent])
    K' hK' hK'Ω
  refine ⟨2 ^ j * C, by positivity, ?_⟩
  filter_upwards [htr w hw j, h.eventually_contDiffAt hK hKΩ hw j] with s hs hs' z hz
  have hy : 0 < z 3 := hz.2
  rw [dirIter_fwdDiff_iter (h.isOpen.inter isOpen_upperPart) h.scaled.1 v _ j p (hs' z hz).1,
    show z 3 ^ p * ‖Δ_[s • w]^[j] (dirIter v p U) z‖ =
      ‖(z 3 ^ p) • Δ_[s • w]^[j] (dirIter v p U) z‖ by
      rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hy], ← Pi.smul_apply,
    ← fwdDiff_iter_const_smul, mul_assoc]
  refine norm_fwdDiff_iter_le_of_bound _ j fun i hi => ?_
  have hmem := hs z hz i hi 1 (by simp)
  rw [one_mul, ← smul_smul, Nat.cast_smul_eq_nsmul] at hmem
  have h3 : (z + i • (s • w)) 3 = z 3 := by simp [hw]
  have := hC _ hmem
  rw [h3] at this
  rwa [Pi.smul_apply, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos hy]

/-- **The equation of the differences**, with the remainders. -/
theorem norm_proj_poleOperator_fwdDiff_le (h : IsConstrainedSystem Ω ε A P a L Q f U)
    {d z : Coord} (hd : d 3 = 0) (n : ℕ) (hz : ∀ i ≤ n + 1, z + i • d ∈ Ω ∩ upperPart) :
    ‖P (poleOperator A a (Δ_[d]^[n + 1] U) z)‖ ≤ ‖P‖ *
      ((∑ i ∈ range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
          ((∑ j, ‖Δ_[d]^[i + 1] (a j) z‖ *
              ‖dirIter (Pi.single j.castSucc 1) 1 (Δ_[d]^[n - i] U) (z + (i + 1) • d)‖) +
            ‖Δ_[d]^[i + 1] L z‖ * ‖Δ_[d]^[n - i] U (z + (i + 1) • d)‖)) +
        ‖Q‖ * (∑ i ∈ range n, ((n + 1).choose (i + 1) : ℝ) *
          (‖Δ_[d]^[i + 1] U z‖ * ‖Δ_[d]^[n - i] U (z + (i + 1) • d)‖)) +
        (‖L z‖ + ‖Q‖ * (‖U z‖ + ‖U (z + (n + 1) • d)‖)) * ‖Δ_[d]^[n + 1] U z‖ +
        (z 3)⁻¹ * ‖Δ_[d]^[n + 1] f z‖) := by
  set m := n + 1 with hm
  have hz0 : z ∈ Ω ∩ upperPart := by simpa using hz 0 (Nat.zero_le _)
  have hy : 0 < z 3 := hz0.2
  have hO := h.isOpen.inter isOpen_upperPart
  set D : Fin 3 → Coord → F := fun j => dirIter (Pi.single j.castSucc 1) 1 U
  have hD : ∀ (v : Coord) (k : ℕ) x, (∀ i ≤ k, x + i • d ∈ Ω ∩ upperPart) →
      fderiv ℝ (Δ_[d]^[k] U) x v = Δ_[d]^[k] (dirIter v 1 U) x := fun v k x hx =>
    dirIter_fwdDiff_iter hO h.scaled.1 v d k 1 hx
  set E : Coord → F := fun x =>
    dirIter (Pi.single 3 1) 1 U x + (x 3)⁻¹ • A (U x) +
      (∑ j, ContinuousLinearMap.id ℝ (F →L[ℝ] F) (a j x) (D j x)) +
      ContinuousLinearMap.id ℝ (F →L[ℝ] F) (L x) (U x) + Q (U x) (U x) + (x 3)⁻¹ • f x
  have hPE : P (Δ_[d]^[m] E z) = 0 := by
    rw [← fwdDiff_iter_clm, fwdDiff_iter_congr (g := fun _ => (0 : F)) d m
      fun i hi => by simpa [E, D, poleOperator, NahmPole.poleSystem, dirIter,
        NahmPole.tangentialDeriv] using h.equation _ (hz i hi)]
    simp [fwdDiff_iter_eq_sum_shift]
  have hinv : ∀ y : Coord, ((y + d) 3)⁻¹ = (y 3)⁻¹ := fun y => by simp [hd]
  set R : F := (∑ j, ∑ i ∈ range (n + 1), m.choose (i + 1) •
        Δ_[d]^[i + 1] (a j) z (Δ_[d]^[n - i] (D j) (z + (i + 1) • d))) +
      (∑ i ∈ range (n + 1), m.choose (i + 1) •
        Δ_[d]^[i + 1] L z (Δ_[d]^[n - i] U (z + (i + 1) • d))) + L z (Δ_[d]^[m] U z) +
      ((∑ i ∈ range n, m.choose (i + 1) •
        Q (Δ_[d]^[i + 1] U z) (Δ_[d]^[n - i] U (z + (i + 1) • d))) +
        Q (U z) (Δ_[d]^[m] U z) + Q (Δ_[d]^[m] U z) (U (z + m • d))) +
      (z 3)⁻¹ • Δ_[d]^[m] f z with hR
  have hEq : Δ_[d]^[m] E z = poleOperator A a (Δ_[d]^[m] U) z + R := by
    have hsum : Δ_[d]^[m] E z = Δ_[d]^[m] (dirIter (Pi.single 3 1) 1 U) z +
        Δ_[d]^[m] (fun x => (x 3)⁻¹ • A (U x)) z +
        (∑ j, Δ_[d]^[m] (fun x => ContinuousLinearMap.id ℝ (F →L[ℝ] F) (a j x) (D j x)) z) +
        Δ_[d]^[m] (fun x => ContinuousLinearMap.id ℝ (F →L[ℝ] F) (L x) (U x)) z +
        Δ_[d]^[m] (fun x => Q (U x) (U x)) z + Δ_[d]^[m] (fun x => (x 3)⁻¹ • f x) z := by
      simp only [fwdDiff_iter_eq_sum_shift, E, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      rw [Finset.sum_comm]
    have ea : ∀ j, Δ_[d]^[m] (fun x => ContinuousLinearMap.id ℝ (F →L[ℝ] F) (a j x) (D j x)) z =
        (∑ i ∈ range (n + 1), m.choose (i + 1) •
          Δ_[d]^[i + 1] (a j) z (Δ_[d]^[n - i] (D j) (z + (i + 1) • d))) +
          a j z (Δ_[d]^[m] (D j) z) := fun j => by
      rw [fwdDiff_iter_bilinear, Finset.sum_range_succ']
      simp [hm]
    have eL : Δ_[d]^[m] (fun x => ContinuousLinearMap.id ℝ (F →L[ℝ] F) (L x) (U x)) z =
        (∑ i ∈ range (n + 1), m.choose (i + 1) •
          Δ_[d]^[i + 1] L z (Δ_[d]^[n - i] U (z + (i + 1) • d))) + L z (Δ_[d]^[m] U z) := by
      rw [fwdDiff_iter_bilinear, Finset.sum_range_succ']
      simp [hm]
    have eQ : Δ_[d]^[m] (fun x => Q (U x) (U x)) z = (∑ i ∈ range n, m.choose (i + 1) •
          Q (Δ_[d]^[i + 1] U z) (Δ_[d]^[n - i] U (z + (i + 1) • d))) +
        Q (U z) (Δ_[d]^[m] U z) + Q (Δ_[d]^[m] U z) (U (z + m • d)) := by
      rw [fwdDiff_iter_bilinear, Finset.sum_range_succ', hm, Finset.sum_range_succ]
      simp only [show ∀ i, n + 1 - (i + 1) = n - i from fun i => by omega, Nat.choose_self,
        Nat.choose_zero_right, one_smul, zero_smul, add_zero, Nat.sub_zero, Nat.sub_self,
        Function.iterate_zero_apply]
      abel
    rw [hsum, fwdDiff_iter_smul_invariant d hinv, fwdDiff_iter_smul_invariant d hinv,
      fwdDiff_iter_clm, eL, eQ, Finset.sum_congr rfl fun j _ => ea j, Finset.sum_add_distrib, hR]
    simp only [poleOperator, NahmPole.poleSystem, hD _ m z hz, D, ContinuousLinearMap.proj_apply]
    abel
  have hP : P (poleOperator A a (Δ_[d]^[m] U) z) = -P R := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, ← hEq, hPE]
  rw [hP, norm_neg]
  refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have e1 : ∀ i ∈ range (n + 1), ∀ j, Δ_[d]^[n - i] (D j) (z + (i + 1) • d) =
      dirIter (Pi.single j.castSucc 1) 1 (Δ_[d]^[n - i] U) (z + (i + 1) • d) :=
    fun i hi j => ((dirIter_fwdDiff_iter hO h.scaled.1 _ d (n - i) 1 fun l hl => by
      rw [add_assoc, ← add_smul]
      exact hz _ (by have := Finset.mem_range.1 hi; omega)).symm)
  have hn : ∀ (c : ℕ) (x : F) (B : ℝ), ‖x‖ ≤ B → ‖c • x‖ ≤ (c : ℝ) * B := fun c x B hx =>
    norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg c))
  have b1 : ‖∑ j, ∑ i ∈ range (n + 1), m.choose (i + 1) •
      Δ_[d]^[i + 1] (a j) z (Δ_[d]^[n - i] (D j) (z + (i + 1) • d))‖ ≤
      ∑ i ∈ range (n + 1), (m.choose (i + 1) : ℝ) * ∑ j, ‖Δ_[d]^[i + 1] (a j) z‖ *
        ‖dirIter (Pi.single j.castSucc 1) 1 (Δ_[d]^[n - i] U) (z + (i + 1) • d)‖ := by
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← Finset.smul_sum]
    refine hn _ _ _ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [← e1 i hi j]
    exact ContinuousLinearMap.le_opNorm _ _
  have b2 : ‖∑ i ∈ range (n + 1), m.choose (i + 1) •
      Δ_[d]^[i + 1] L z (Δ_[d]^[n - i] U (z + (i + 1) • d))‖ ≤
      ∑ i ∈ range (n + 1), (m.choose (i + 1) : ℝ) *
        (‖Δ_[d]^[i + 1] L z‖ * ‖Δ_[d]^[n - i] U (z + (i + 1) • d)‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      hn _ _ _ (ContinuousLinearMap.le_opNorm _ _))
  have b3 : ‖∑ i ∈ range n, m.choose (i + 1) •
      Q (Δ_[d]^[i + 1] U z) (Δ_[d]^[n - i] U (z + (i + 1) • d))‖ ≤
      ‖Q‖ * ∑ i ∈ range n, (m.choose (i + 1) : ℝ) *
        (‖Δ_[d]^[i + 1] U z‖ * ‖Δ_[d]^[n - i] U (z + (i + 1) • d)‖) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (hn _ _ _ (Q.le_opNorm₂ _ _)).trans_eq (by ring))
  have b4 := (L z).le_opNorm (Δ_[d]^[m] U z)
  have b5 := Q.le_opNorm₂ (U z) (Δ_[d]^[m] U z)
  have b6 := Q.le_opNorm₂ (Δ_[d]^[m] U z) (U (z + m • d))
  have b7 : ‖(z 3)⁻¹ • Δ_[d]^[m] f z‖ = (z 3)⁻¹ * ‖Δ_[d]^[m] f z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy)]
  rw [hR]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (norm_add₃_le.trans (add_le_add (add_le_add b1 b2) b4))
    (norm_add₃_le.trans (add_le_add (add_le_add b3 b5) b6)))) b7.le)).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- A derivative of a high difference times `y` gains what the difference gains less `1 - θ`, and
the next difference times `y` gains `θ` more. -/
theorem isGain_height (h : IsConstrainedSystem Ω ε A P a L Q f U) {w v : Coord} (hw : w 3 = 0)
    (hv : v 3 = 0) (k j : ℕ)
    (hj : ∀ K', IsCompact K' → K' ⊆ Ω →
      IsGain (ε / 2 - 1) (k * (ε / (1 + ε))) K' fun s z => ‖Δ_[s • w]^[j] U z‖)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IsGain (ε / 2 - 1) (ε / (1 + ε) - 1 + k * (ε / (1 + ε))) K
        (fun s z => z 3 * ‖dirIter v 1 (Δ_[s • w]^[j] U) z‖) ∧
      IsGain (ε / 2 - 1) (ε / (1 + ε) + k * (ε / (1 + ε))) K
        (fun s z => z 3 * ‖Δ_[s • w]^[j + 1] U z‖) := by
  have hε := h.exponent
  have hε1 := h.exponent_le
  set θ := ε / (1 + ε) with hθ
  set M := k + 2
  obtain ⟨C₀, hC₀, hline⟩ := exists_height_line_bound (F := F) M (by omega)
  obtain ⟨K', hK', hK'Ω, hKK', r, hr, htr⟩ := exists_translates hK h.isOpen hKΩ
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
  have hθ2 : θ ≤ 1 / 2 := by
    rw [hθ, div_le_iff₀ (by linarith)]
    linarith
  have hσ : Tendsto (fun s : ℝ => s ^ (1 - θ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (Real.continuousAt_rpow_const 0 (1 - θ) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hpow : ∀ s : ℝ, 0 < s → s ≤ 1 → s ^ (θ - 1) * (s ^ (1 - θ)) ^ M ≤
      s ^ (θ - 1 + k * θ) := fun s hs hs1 => by
    rw [← Real.rpow_natCast (s ^ (1 - θ)) M, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    refine Real.rpow_le_rpow_of_exponent_ge hs hs1 ?_
    simp only [M]
    push_cast
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have key : ∀ v : Coord, v 3 = 0 → ∃ g : ℝ → Coord → ℝ,
      IsGain (ε / 2 - 1) (θ - 1 + k * θ) K g ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K ∩ upperPart,
        z 3 * ‖dirIter v 1 (Δ_[s • w]^[j] U) z‖ ≤ g s z ∧
        ∀ x ∈ Set.Icc 0 (s ^ (1 - θ) * z 3),
          z 3 * ‖Δ_[s • w]^[j] U (z + x • v) - Δ_[s • w]^[j] U z‖ ≤ x * g s z := by
    intro v hv
    obtain ⟨B, hB0, hB⟩ := h.exists_fwdDiff_dirIter_bound hK' hK'Ω hw hv j M
    set σ : ℝ → ℝ := fun s => s ^ (1 - θ)
    refine ⟨fun s z => (∑ l ∈ range M, C₀ * s ^ (θ - 1) *
        ‖Δ_[s • w]^[j] U (z + 0 + z 3 • ((l * σ s) • v))‖) +
      C₀ * B * s ^ (θ - 1 + k * θ) * z 3 ^ (3 * ε / 4 - 1), ?_, ?_⟩
    · refine (IsGain.sum hK.measurableSet _ fun l _ => ?_).add hK.measurableSet
        (IsGain.rpow hK (by linarith) _ _)
      exact (IsGain.comp hK h.isOpen hKΩ hj (b := fun _ => 0) (d := fun s => (l * σ s) • v)
        tendsto_const_nhds (by simpa using (hσ.const_mul (l : ℝ)).smul_const v)
        (Eventually.of_forall fun s => ⟨rfl, by simp [hv]⟩)).const_mul C₀ (θ - 1)
    · have hd0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |R| * ((M : ℝ) * σ s * ‖v‖) ≤ r := by
        refine Tendsto.eventually ?_ (ge_mem_nhds hr)
        simpa using ((hσ.const_mul (M : ℝ)).mul_const ‖v‖).const_mul |R|
      filter_upwards [hd0, hB, h.eventually_contDiffAt hK' hK'Ω hw j, eventually_mem_nhdsWithin,
        Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with s hsr hsB hsd hs0 hs1 z hz
      have hs : 0 < s := hs0
      have hy : 0 < z 3 := hz.2
      have hσ0 : 0 < σ s := Real.rpow_pos_of_pos hs _
      have hpt : ∀ u ∈ Set.Icc 0 (M * σ s * z 3), z + u • v ∈ K' ∩ upperPart := fun u hu => by
        refine ⟨htr z hz.1 _ (le_trans ?_ hsr), show 0 < (z + u • v) 3 by simp [hv, hy]⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
        calc u * ‖v‖ ≤ M * σ s * |R| * ‖v‖ := mul_le_mul_of_nonneg_right
              (hu.2.trans (mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans ((hR z hz.1).trans (le_abs_self _))) (by positivity)))
              (norm_nonneg _)
          _ = |R| * (M * σ s * ‖v‖) := by ring
      obtain ⟨h1, h2⟩ := hline (Δ_[s • w]^[j] U) z v (σ s) (B * z 3 ^ (3 * ε / 4 - 1)) hy hσ0
        (fun u hu => (hsd _ (hpt u hu)).2) fun u hu => by
          have h3 : (z + u • v) 3 = z 3 := by simp [hv]
          have := hsB _ (hpt u hu)
          rwa [h3] at this
      have e0 : (σ s)⁻¹ = s ^ (θ - 1) := by
        rw [← Real.rpow_neg hs.le, neg_sub]
      have e : C₀ / σ s * ((∑ l ∈ range M, ‖Δ_[s • w]^[j] U (z + (l * σ s * z 3) • v)‖) +
          σ s ^ M * (B * z 3 ^ (3 * ε / 4 - 1))) ≤
          (∑ l ∈ range M, C₀ * s ^ (θ - 1) *
            ‖Δ_[s • w]^[j] U (z + 0 + z 3 • ((l * σ s) • v))‖) +
          C₀ * B * s ^ (θ - 1 + k * θ) * z 3 ^ (3 * ε / 4 - 1) := by
        rw [div_eq_mul_inv, e0, mul_add, Finset.mul_sum]
        refine add_le_add (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) ?_
        · rw [add_zero, smul_smul, mul_comm (z 3)]
        · calc C₀ * s ^ (θ - 1) * (σ s ^ M * (B * z 3 ^ (3 * ε / 4 - 1)))
              = C₀ * B * (s ^ (θ - 1) * σ s ^ M) * z 3 ^ (3 * ε / 4 - 1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (hpow s hs hs1.2) (by positivity)) (Real.rpow_nonneg hy.le _)
      refine ⟨le_trans (le_of_eq_of_le (by simp [dirIter, NahmPole.tangentialDeriv]) h1) e,
        fun x hx => (h2 x hx).trans ?_⟩
      rw [mul_div_right_comm, mul_comm (C₀ / σ s) x, mul_assoc]
      exact mul_le_mul_of_nonneg_left e hx.1
  constructor
  · obtain ⟨g, hg, hle⟩ := key v hv
    refine hg.mono hK.measurableSet ?_
    filter_upwards [hle, h.eventually_contDiffAt hK hKΩ hw j] with s hs hsd
    refine ⟨(continuous_apply 3).continuousOn.mul (fun z hz =>
      (NahmPole.contDiffAt_tangentialDeriv (hsd z hz).2 _).continuousAt.norm.continuousWithinAt),
      fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    rw [abs_of_nonneg (by positivity)]
    exact (hs z hz).1.trans (le_abs_self _)
  · obtain ⟨g, hg, hle⟩ := key w hw
    have g1 : IsGain (ε / 2 - 1) (θ + k * θ) K fun s z => s * |g s z| := by
      have hs' := (hg.mono (g := fun s z => |g s z|) hK.measurableSet (by
        obtain ⟨C, -, hC⟩ := hg
        filter_upwards [hC] with s hs
        exact ⟨hs.1.abs, fun z _ => by simp⟩)).const_mul 1 1
      rw [show θ + k * θ = 1 + (θ - 1 + k * θ) by ring]
      simpa using hs'
    have g2 : IsGain (ε / 2 - 1) (θ + k * θ) K fun s z =>
        s ^ θ * (‖Δ_[s • w]^[j] U (z + 1 • (s • w))‖ + ‖Δ_[s • w]^[j] U z‖) := by
      simpa using ((IsGain.translate hK h.isOpen hKΩ hj hw 1).add hK.measurableSet
        (hj K hK hKΩ)).const_mul 1 θ
    refine (g1.add hK.measurableSet g2).mono hK.measurableSet ?_
    filter_upwards [hle, h.eventually_contDiffAt hK hKΩ hw (j + 1),
      eventually_mem_nhdsWithin] with s hs hsd hs0
    refine ⟨(continuous_apply 3).continuousOn.mul (fun z hz =>
      (hsd z hz).2.continuousAt.norm.continuousWithinAt), fun z hz => ?_⟩
    have hs1 : 0 < s := hs0
    have hy : 0 < z 3 := hz.2
    have hgz : 0 ≤ s ^ θ * (‖Δ_[s • w]^[j] U (z + 1 • (s • w))‖ + ‖Δ_[s • w]^[j] U z‖) := by
      positivity
    rw [abs_of_nonneg (mul_nonneg hy.le (norm_nonneg _)), abs_of_nonneg
      (add_nonneg (mul_nonneg hs1.le (abs_nonneg _)) hgz), Function.iterate_succ_apply',
      fwdDiff, one_smul]
    rcases le_or_gt s (s ^ (1 - θ) * z 3) with hle' | hgt
    · refine ((hs z hz).2 s ⟨hs1.le, hle'⟩).trans ?_
      rw [one_smul] at hgz
      linarith [mul_le_mul_of_nonneg_left (le_abs_self (g s z)) hs1.le]
    · have hys : z 3 ≤ s ^ θ := by
        have hp : 0 < s ^ (1 - θ) := Real.rpow_pos_of_pos hs1 _
        refine le_of_mul_le_mul_left (hgt.le.trans_eq ?_) hp
        rw [← Real.rpow_add hs1, sub_add_cancel, Real.rpow_one]
      refine le_add_of_nonneg_of_le (mul_nonneg hs1.le (abs_nonneg _)) ?_
      exact mul_le_mul hys (norm_sub_le _ _) (norm_nonneg _) (Real.rpow_nonneg hs1.le _)

/-- The products in the remainders gain one more `θ`. -/
theorem isGain_product (h : IsConstrainedSystem Ω ε A P a L Q f U) {w : Coord} (hw : w 3 = 0)
    (k : ℕ) (hgain : ∀ j, 2 ^ k ≤ j → ∀ K', IsCompact K' → K' ⊆ Ω →
      IsGain (ε / 2 - 1) (k * (ε / (1 + ε))) K' fun s z => ‖Δ_[s • w]^[j] U z‖)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 2 ^ (k + 1) ≤ p + q)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IsGain (ε / 2 - 1) (ε / (1 + ε) + k * (ε / (1 + ε))) K fun s z =>
      z 3 * (‖Δ_[s • w]^[p] U z‖ * ‖Δ_[s • w]^[q] U (z + p • (s • w))‖) := by
  set θ := ε / (1 + ε)
  obtain ⟨K', hK', hK'Ω, hKK', htr⟩ := exists_eventually_translates hK h.isOpen hKΩ
  have hcont : ∀ᶠ s in 𝓝[>] (0 : ℝ), ContinuousOn (fun z : Coord =>
      z 3 * (‖Δ_[s • w]^[p] U z‖ * ‖Δ_[s • w]^[q] U (z + p • (s • w))‖)) (K ∩ upperPart) := by
    filter_upwards [h.eventually_contDiffAt hK hKΩ hw p, h.eventually_contDiffAt hK' hK'Ω hw q,
      htr w hw p] with s h1 h2 h3
    refine (continuous_apply 3).continuousOn.mul fun z hz => ContinuousAt.continuousWithinAt ?_
    have hmem := h3 z hz p le_rfl 1 (by simp)
    rw [one_mul, ← smul_smul, Nat.cast_smul_eq_nsmul] at hmem
    exact (h1 z hz).2.continuousAt.norm.mul
      (((h2 _ hmem).2.continuousAt.comp (f := fun y => y + p • (s • w))
        (continuous_id.add continuous_const).continuousAt).norm)
  by_cases hp' : 2 ^ k ≤ p
  · obtain ⟨C, hC0, hC⟩ := h.exists_height_difference_bound hw q hq hK' hK'Ω
    refine IsGain.mono hK.measurableSet ((hgain p hp' K hK hKΩ).const_mul C θ) ?_
    filter_upwards [hcont, hC, htr w hw p, eventually_mem_nhdsWithin] with s hsc hsC hst hs0
    refine ⟨hsc, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    have hmem := hst z hz p le_rfl 1 (by simp)
    rw [one_mul, ← smul_smul, Nat.cast_smul_eq_nsmul] at hmem
    have h3 : (z + p • (s • w)) 3 = z 3 := by simp [hw]
    have := hsC _ hmem
    rw [h3] at this
    have hs' : 0 < s := hs0
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  · have hq' : 2 ^ k ≤ q := by
      rw [pow_succ] at hpq
      omega
    obtain ⟨C, hC0, hC⟩ := h.exists_height_difference_bound hw p hp hK hKΩ
    refine IsGain.mono hK.measurableSet
      ((IsGain.translate hK h.isOpen hKΩ (hgain q hq') hw p).const_mul C θ) ?_
    filter_upwards [hcont, hC, eventually_mem_nhdsWithin] with s hsc hsC hs0
    refine ⟨hsc, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    have hs' : 0 < s := hs0
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← mul_assoc (z 3)]
    exact mul_le_mul_of_nonneg_right (hsC z hz) (norm_nonneg _)

/-- The terms with a difference of a coefficient gain one more `θ`. -/
theorem isGain_coefficient (h : IsConstrainedSystem Ω ε A P a L Q f U) {w : Coord}
    (hw : w 3 = 0) (k : ℕ) (hgain : ∀ j, 2 ^ k ≤ j → ∀ K', IsCompact K' → K' ⊆ Ω →
      IsGain (ε / 2 - 1) (k * (ε / (1 + ε))) K' fun s z => ‖Δ_[s • w]^[j] U z‖)
    {i q : ℕ} (hiq : 2 ^ (k + 1) ≤ i + 1 + q) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    (∀ v : Coord, v 3 = 0 → IsGain (ε / 2 - 1) (ε / (1 + ε) + k * (ε / (1 + ε))) K fun s z =>
        s ^ ((i + 1 : ℕ) : ℝ) *
          (z 3 * ‖dirIter v 1 (Δ_[s • w]^[q] U) (z + (i + 1) • (s • w))‖)) ∧
      IsGain (ε / 2 - 1) (ε / (1 + ε) + k * (ε / (1 + ε))) K fun s z =>
        s ^ ((i + 1 : ℕ) : ℝ) * (z 3 * ‖Δ_[s • w]^[q] U (z + (i + 1) • (s • w))‖) := by
  set θ := ε / (1 + ε) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg h.exponent.le (by linarith [h.exponent])
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith [h.exponent])).2 (by linarith [h.exponent])
  have hsmall : ¬ 2 ^ k ≤ q → θ + k * θ ≤ ((i + 1 : ℕ) : ℝ) + 0 := fun hq => by
    have hk : k < 2 ^ k := Nat.lt_two_pow_self
    rw [pow_succ] at hiq
    have : (k : ℝ) + 1 ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ i + 1 by omega)
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hshift : ∀ {ρ : ℝ} {g : ℝ → Coord → ℝ}, (∀ K', IsCompact K' → K' ⊆ Ω →
      IsGain (ε / 2 - 1) ρ K' fun s z => z 3 * g s z) → θ + k * θ ≤ ((i + 1 : ℕ) : ℝ) + ρ →
      IsGain (ε / 2 - 1) (θ + k * θ) K fun s z =>
        s ^ ((i + 1 : ℕ) : ℝ) * (z 3 * g s (z + (i + 1) • (s • w))) := fun {ρ g} hg hρ => by
    have := ((IsGain.translate hK h.isOpen hKΩ hg hw (i + 1)).const_mul 1
      ((i + 1 : ℕ) : ℝ)).of_le hρ
    simpa [hw] using this
  have hbase : ∀ (v : Coord) (p : ℕ), v 3 = 0 → ∀ K', IsCompact K' → K' ⊆ Ω →
      IsGain (ε / 2 - 1) 0 K' fun s z => z 3 ^ p * ‖dirIter v p (Δ_[s • w]^[q] U) z‖ := by
    intro v p hv K' hK' hK'Ω
    obtain ⟨C, hC0, hC⟩ := h.exists_fwdDiff_dirIter_bound hK' hK'Ω hw hv q p
    refine (IsGain.rpow hK' (a := 3 * ε / 4 - 1) (by linarith [h.exponent]) C 0).mono
      hK'.measurableSet ?_
    filter_upwards [hC, h.eventually_contDiffAt hK' hK'Ω hw q] with s hs hsd
    refine ⟨((continuous_apply 3).pow p).continuousOn.mul fun z hz =>
      (NahmPole.contDiffAt_tangentialDeriv (hsd z hz).2 _).continuousAt.norm.continuousWithinAt,
      fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    rw [abs_of_nonneg (by positivity)]
    refine (hs z hz).trans (le_of_eq_of_le ?_ (le_abs_self _))
    rw [Real.rpow_zero, mul_one]
  by_cases hq : 2 ^ k ≤ q
  · refine ⟨fun v hv => hshift (fun K' hK' hK'Ω =>
      (h.isGain_height hw hv k q (hgain q hq) hK' hK'Ω).1) ?_, ?_⟩
    · rw [← hθ]
      have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by simp
      linarith
    · refine hshift (ρ := k * θ) (g := fun s z => ‖Δ_[s • w]^[q] U z‖) (fun K' hK' hK'Ω => ?_) ?_
      · obtain ⟨R, hR⟩ := hK'.exists_bound_of_continuousOn
          (continuous_apply (3 : Fin 4)).continuousOn
        refine ((hgain q hq K' hK' hK'Ω).smul |R|).mono hK'.measurableSet ?_
        filter_upwards [h.eventually_contDiffAt hK' hK'Ω hw q] with s hsd
        refine ⟨(continuous_apply 3).continuousOn.mul fun z hz =>
          (hsd z hz).2.continuousAt.norm.continuousWithinAt, fun z hz => ?_⟩
        rw [abs_mul, abs_mul, abs_abs]
        exact mul_le_mul_of_nonneg_right ((hR z hz.1).trans (le_abs_self _)) (abs_nonneg _)
      · have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by simp
        linarith
  · refine ⟨fun v hv => hshift (fun K' hK' hK'Ω => by simpa using hbase v 1 hv K' hK' hK'Ω)
      (hsmall hq), hshift (g := fun s z => ‖Δ_[s • w]^[q] U z‖) (fun K' hK' hK'Ω => ?_)
      (hsmall hq)⟩
    obtain ⟨R, hR⟩ := hK'.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
    refine ((hbase 0 0 rfl K' hK' hK'Ω).smul |R|).mono hK'.measurableSet ?_
    filter_upwards [h.eventually_contDiffAt hK' hK'Ω hw q] with s hsd
    refine ⟨(continuous_apply 3).continuousOn.mul fun z hz =>
      (hsd z hz).2.continuousAt.norm.continuousWithinAt, fun z hz => ?_⟩
    rw [abs_mul, abs_mul, abs_abs, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right ((hR z hz.1).trans (le_abs_self _)) (abs_nonneg _)

/-- The majorant in the equation of the cut-off differences gains one more `θ`. -/
theorem exists_isGain_remainder (h : IsConstrainedSystem Ω ε A P a L Q f U) {w : Coord}
    (hw : w 3 = 0) (k : ℕ) (hgain : ∀ j, 2 ^ k ≤ j → ∀ K', IsCompact K' → K' ⊆ Ω →
      IsGain (ε / 2 - 1) (k * (ε / (1 + ε))) K' fun s z => ‖Δ_[s • w]^[j] U z‖)
    (n : ℕ) (hn : 2 ^ (k + 1) ≤ n + 1) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ G : ℝ → Coord → ℝ, IsGain (ε / 2 - 1) (ε / (1 + ε) + k * (ε / (1 + ε))) K G ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K ∩ upperPart,
        z 3 * ‖Δ_[s • w]^[n + 1] U z‖ ≤ G s z ∧
        z 3 * ‖P (poleOperator A a (Δ_[s • w]^[n + 1] U) z)‖ ≤ G s z +
          ‖P‖ * (z 3 * (‖L z‖ + ‖Q‖ * (‖U z‖ + ‖U (z + (n + 1) • (s • w))‖))) *
            ‖Δ_[s • w]^[n + 1] U z‖ := by
  set θ := ε / (1 + ε) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg h.exponent.le (by linarith [h.exponent])
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith [h.exponent])).2 (by linarith [h.exponent])
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hk2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  choose Ca hCa0 hCa using fun (p : Fin 3 × ℕ) =>
    exists_fwdDiff_bound_of_contDiffOn h.isOpen hK hKΩ (h.symbol p.1) hw p.2
  choose Cl hCl0 hCl using fun i : ℕ =>
    exists_fwdDiff_bound_of_contDiffOn h.isOpen hK hKΩ h.linear hw i
  obtain ⟨Cf, hCf0, hCf⟩ := exists_fwdDiff_bound_of_contDiffOn h.isOpen hK hKΩ h.source hw (n + 1)
  have gd : IsGain (ε / 2 - 1) (θ + k * θ) K fun s z => z 3 * ‖Δ_[s • w]^[n + 1] U z‖ :=
    (h.isGain_height hw hw k n (hgain n (by omega)) hK hKΩ).2
  have gc : ∀ i ∈ range (n + 1), IsGain (ε / 2 - 1) (θ + k * θ) K fun s z =>
      (‖P‖ * (n + 1).choose (i + 1)) *
        ((∑ j : Fin 3, Ca (j, i + 1) * (s ^ ((i + 1 : ℕ) : ℝ) * (z 3 *
            ‖dirIter (Pi.single j.castSucc 1) 1 (Δ_[s • w]^[n - i] U)
              (z + (i + 1) • (s • w))‖))) +
          Cl (i + 1) * (s ^ ((i + 1 : ℕ) : ℝ) *
            (z 3 * ‖Δ_[s • w]^[n - i] U (z + (i + 1) • (s • w))‖))) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have hc := h.isGain_coefficient hw k hgain (i := i) (q := n - i) (by omega) hK hKΩ
    exact ((IsGain.sum hK.measurableSet _ fun j _ => (hc.1 _ (Pi.single_eq_of_ne
      (Fin.castSucc_lt_last j).ne' 1)).smul _).add hK.measurableSet (hc.2.smul _)).smul _
  have gq : ∀ i ∈ range n, IsGain (ε / 2 - 1) (θ + k * θ) K fun s z =>
      (‖P‖ * ‖Q‖ * (n + 1).choose (i + 1)) * (z 3 *
        (‖Δ_[s • w]^[i + 1] U z‖ * ‖Δ_[s • w]^[n - i] U (z + (i + 1) • (s • w))‖)) :=
    fun i hi => by
      have hi' := Finset.mem_range.1 hi
      exact (h.isGain_product hw k hgain (by omega) (by omega) (by omega) hK hKΩ).smul _
  have gf : IsGain (ε / 2 - 1) (θ + k * θ) K fun s z =>
      (‖P‖ * Cf) * s ^ ((n + 1 : ℕ) : ℝ) * z 3 ^ (0 : ℝ) := by
    refine (IsGain.rpow hK (by linarith [h.exponent_le]) _ _).of_le ?_
    have : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ n + 1 by omega)
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨_, (((gd.add hK.measurableSet (IsGain.sum hK.measurableSet _ gc)).add hK.measurableSet
    (IsGain.sum hK.measurableSet _ gq)).add hK.measurableSet gf), ?_⟩
  filter_upwards [(eventually_all.2 fun j : Fin 3 => (Finset.range (n + 1)).eventually_all.2
      fun i _ => hCa (j, i + 1)),
    (Finset.range (n + 1)).eventually_all.2 fun i _ => hCl (i + 1), hCf,
    h.eventually_contDiffAt hK hKΩ hw (n + 1), eventually_mem_nhdsWithin]
    with s hsa hsl hsf hsd hs0 z hz
  have hs : 0 < s := hs0
  have hy : 0 < z 3 := hz.2
  simp only [Real.rpow_natCast, Real.rpow_zero, mul_one]
  set G1 := ∑ i ∈ range (n + 1), (‖P‖ * (n + 1).choose (i + 1)) *
    ((∑ j : Fin 3, Ca (j, i + 1) * (s ^ (i + 1) * (z 3 *
        ‖dirIter (Pi.single j.castSucc 1) 1 (Δ_[s • w]^[n - i] U) (z + (i + 1) • (s • w))‖))) +
      Cl (i + 1) * (s ^ (i + 1) * (z 3 * ‖Δ_[s • w]^[n - i] U (z + (i + 1) • (s • w))‖))) with hG1
  have hG1p : 0 ≤ G1 := by
    rw [hG1]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (add_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (hCa0 _) (by positivity))
      (mul_nonneg (hCl0 _) (by positivity)))
  set G2 := ∑ i ∈ range n, (‖P‖ * ‖Q‖ * (n + 1).choose (i + 1)) * (z 3 *
    (‖Δ_[s • w]^[i + 1] U z‖ * ‖Δ_[s • w]^[n - i] U (z + (i + 1) • (s • w))‖)) with hG2
  have hG2p : 0 ≤ G2 := by positivity
  have hG3p : 0 ≤ ‖P‖ * Cf * s ^ (n + 1) := by positivity
  refine ⟨by linarith, ?_⟩
  refine (mul_le_mul_of_nonneg_left (h.norm_proj_poleOperator_fwdDiff_le (by simp [hw]) n
    (hsd z hz).1) hy.le).trans ?_
  have t1 : z 3 * (‖P‖ * ∑ i ∈ range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
      ((∑ j, ‖Δ_[s • w]^[i + 1] (a j) z‖ *
          ‖dirIter (Pi.single j.castSucc 1) 1 (Δ_[s • w]^[n - i] U) (z + (i + 1) • (s • w))‖) +
        ‖Δ_[s • w]^[i + 1] L z‖ * ‖Δ_[s • w]^[n - i] U (z + (i + 1) • (s • w))‖)) ≤ G1 := by
    rw [hG1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_left_comm (z 3), mul_left_comm (z 3) ((n + 1).choose (i + 1) : ℝ), ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
    · exact le_of_eq_of_le (mul_left_comm _ _ _) (le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (hsa j i hi z hz) (by positivity)) (mul_assoc _ _ _))
    · exact le_of_eq_of_le (mul_left_comm _ _ _) (le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (hsl i hi z hz) (by positivity)) (mul_assoc _ _ _))
  have t2 : z 3 * (‖P‖ * (‖Q‖ * ∑ i ∈ range n, ((n + 1).choose (i + 1) : ℝ) *
      (‖Δ_[s • w]^[i + 1] U z‖ * ‖Δ_[s • w]^[n - i] U (z + (i + 1) • (s • w))‖))) ≤ G2 := by
    rw [hG2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
  have t3 : z 3 * (‖P‖ * ((z 3)⁻¹ * ‖Δ_[s • w]^[n + 1] f z‖)) ≤ ‖P‖ * Cf * s ^ (n + 1) := by
    rw [mul_left_comm, ← mul_assoc (z 3), mul_inv_cancel₀ hy.ne', one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsf z hz) (norm_nonneg _)
  have hd := mul_nonneg hy.le (norm_nonneg (Δ_[s • w]^[n + 1] U z))
  linarith

/-- A cut-off made to vanish above a height. -/
theorem exists_collar_cutoff {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hI : ∀ z, χ z ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ζ : Coord → ℝ) (C : ℝ), ContDiff ℝ ∞ ζ ∧ 0 ≤ C ∧ (∀ z, ‖fderiv ℝ ζ z‖ ≤ C) ∧
      (∀ z, ζ z ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ z, ζ z ≠ 0 → z 3 ≤ δ) ∧
      tsupport ζ ⊆ tsupport χ ∧ ∀ z, z 3 ≤ δ / 2 → ζ z = χ z := by
  set ρ : Coord → ℝ := fun z => Real.smoothTransition (2 - 2 / δ * z 3) with hρ
  have hρs : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_apply ℝ ℝ (3 : Fin 4))))
  set ζ : Coord → ℝ := fun z => χ z * ρ z
  have hζ : ContDiff ℝ ∞ ζ := hχ.mul hρs
  obtain ⟨C, hC⟩ := (hc.mul_right (f' := ρ)).fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous
    (hζ.continuous_fderiv (by simp))
  refine ⟨ζ, C, hζ, (norm_nonneg _).trans (hC 0), hC,
    fun z => ⟨mul_nonneg (hI z).1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ (hI z).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩,
    fun z hz => ?_, tsupport_mul_subset_left, fun z hz => ?_⟩
  · by_contra hlt
    refine hz ?_
    simp only [ζ, hρ]
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    have : 2 ≤ 2 / δ * z 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith [not_le.1 hlt]
    linarith
  · simp only [ζ, hρ]
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    have : 2 / δ * z 3 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
      linarith
    linarith

/-- **The gain**: differences of order at least `2 ^ k` gain `k θ`. -/
theorem isGain (h : IsConstrainedSystem Ω ε A P a L Q f U) (k : ℕ) :
    ∀ {w : Coord}, w 3 = 0 → ∀ m, 2 ^ k ≤ m → ∀ K, IsCompact K → K ⊆ Ω →
      IsGain (ε / 2 - 1) (k * (ε / (1 + ε))) K fun s z => ‖Δ_[s • w]^[m] U z‖ := by
  have hε := h.exponent
  have hε1 := h.exponent_le
  induction k with
  | zero =>
    intro w hw m _ K hK hKΩ
    obtain ⟨C, hC0, hC⟩ := h.exists_fwdDiff_dirIter_bound hK hKΩ hw hw m 0
    refine (IsGain.rpow hK (a := 3 * ε / 4 - 1) (by linarith) C _).mono hK.measurableSet ?_
    filter_upwards [hC, h.eventually_contDiffAt hK hKΩ hw m] with s hs hsd
    refine ⟨fun z hz => (hsd z hz).2.continuousAt.norm.continuousWithinAt, fun z hz => ?_⟩
    have := hs z hz
    simp only [pow_zero, one_mul, dirIter, List.replicate_zero, NahmPole.tangentialDeriv] at this
    rw [abs_norm, Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one]
    exact this.trans (le_abs_self _)
  | succ k ih =>
    intro w hw m hm K hK hKΩ
    set θ := ε / (1 + ε) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg hε.le (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [show ((k + 1 : ℕ) : ℝ) * θ = θ + k * θ by push_cast; ring]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := Nat.one_le_two_pow (n := k + 1); omega⟩
    obtain ⟨χ₀, hχ₀, hχ₀c, hχ₀Ω, hχ₀I, W, -, hKW, hW1⟩ :=
      DiracSystem.exists_cutoff hK h.isOpen hKΩ
    set K₀ := tsupport χ₀
    have hK₀ : IsCompact K₀ := hχ₀c.isCompact
    obtain ⟨K₁, hK₁, hK₁Ω, hK₀K₁, htr⟩ := exists_eventually_translates hK₀ h.isOpen hχ₀Ω
    obtain ⟨χ, hχ, -, hχΩ, -, W', -, hK₁W', hW'1⟩ := DiracSystem.exists_cutoff hK₁ h.isOpen hK₁Ω
    set a' : Fin 3 → Coord → F →L[ℝ] F := fun j z => χ z • a j z
    obtain ⟨δ, hδ, η, hη, Ce, hCe, hest⟩ := exists_constrained_estimate (lam := ε / 2 - 1)
      (a := a') h.pole_symm h.pole_le h.proj_symm
      (fun j => (DiracSystem.contDiff_smul_of_contDiffOn h.isOpen hχ hχΩ (h.symbol j)).of_le
        (by simp))
      (fun j z p q => by
        by_cases hz : z ∈ Ω
        · simp [a', real_inner_smul_left, real_inner_smul_right, h.symbol_symm j z hz p q]
        · simp [a', image_eq_zero_of_notMem_tsupport fun hs => hz (hχΩ hs)])
      (abs_lt.2 ⟨by linarith, by linarith⟩) hK₀
    obtain ⟨CU, hCU⟩ := h.bound K₁ hK₁ hK₁Ω
    obtain ⟨CL, hCL⟩ := hK₀.exists_bound_of_continuousOn (h.linear.continuousOn.mono hχ₀Ω)
    obtain ⟨Ca, hCa⟩ := hK₀.exists_bound_of_continuousOn (f := fun z => ∑ j, ‖a j z‖)
      (continuousOn_finsetSum _ fun j _ => ((h.symbol j).continuousOn.mono hχ₀Ω).norm)
    set Λ := ‖P‖ * (|CL| + ‖Q‖ * (2 * |CU|)) with hΛ
    set δ' := min (min δ 1) ((η / (Λ + 1)) ^ ε⁻¹) with hδ'
    have hδ'0 : 0 < δ' := lt_min (lt_min hδ one_pos) (Real.rpow_pos_of_pos (by positivity) _)
    have habsorb : ∀ y : ℝ, 0 < y → y ≤ δ' → Λ * y ^ ε ≤ η := fun y hy hyδ => by
      have h1 : y ^ ε ≤ η / (Λ + 1) := by
        refine (Real.rpow_le_rpow hy.le (hyδ.trans (min_le_right _ _)) hε.le).trans_eq ?_
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε.ne', Real.rpow_one]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨ζ, Cζ, hζ, hCζ, hdζ, hζI, hζδ, hζs, hζ1⟩ :=
      exists_collar_cutoff hχ₀ hχ₀c hχ₀I hδ'0
    obtain ⟨G, hG, hrem⟩ :=
      h.exists_isGain_remainder hw k (fun j hj => ih hw j hj) n hm hK₀ hχ₀Ω
    set Cb := 1 + ‖P‖ * (Cζ * (1 + |Ca|))
    obtain ⟨CG, hCG0, hCG⟩ := hG.smul Cb
    obtain ⟨Cu, hCu0, hCu⟩ := h.exists_fwdDiff_dirIter_bound hK₀ hχ₀Ω hw hw (n + 1) 0
    have hu : IsGain (ε / 2 - 1) (θ + k * θ) K₀ fun s z =>
        ‖ζ z • Δ_[s • w]^[n + 1] U z‖ := by
      refine ⟨Ce * CG, by positivity, ?_⟩
      filter_upwards [hCG, hrem, hCu, h.eventually_contDiffAt hK₀ hχ₀Ω hw (n + 1),
        htr w hw (n + 1)] with s hsG hsr hsu hsd hst
      set V := Δ_[s • w]^[n + 1] U
      set u : Coord → F := fun z => ζ z • V z with hudef
      have hcu : ∀ z ∈ upperPart, ContDiffAt ℝ 1 u z := fun z hz => by
        by_cases hzK : z ∈ K₀
        · exact ((hζ.contDiffAt (x := z)).smul (hsd z ⟨hzK, hz⟩).2).of_le (by simp)
        · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun hs => hzK (hζs hs)] with y hy
          simp [u, hy]
      refine ⟨(fun z hz => (hcu z hz.2).continuousAt.norm.continuousWithinAt), ?_⟩
      refine (weightMass_mono hK₀.measurableSet (g := u) fun z _ => le_of_eq (norm_norm _)).trans ?_
      refine le_trans (hest u (fun z => Cb * G s z) hcu (fun z hz => ?_) (fun z hz => ?_) hsG.1
        (fun z hz => ?_) ?_) ?_
      · simp only [hudef, ne_eq, smul_eq_zero, not_or] at hz
        exact ⟨hζs (subset_tsupport _ hz.1),
          (hζδ z hz.1).trans ((min_le_left _ _).trans (min_le_left _ _))⟩
      · by_cases hzK : ζ z = 0
        · simp [u, hzK]
        · have hmem := (hsd z ⟨hζs (subset_tsupport _ hzK), hz⟩).1
          simp only [u, map_smul]
          rw [← fwdDiff_iter_clm, ← fwdDiff_iter_clm,
            fwdDiff_iter_congr (g := fun y => A (U y)) (s • w) (n + 1)
              fun i hi => h.constraint _ (hmem i hi)]
      · have hy : 0 < z 3 := hz.2
        have hzK₁ : z ∈ K₁ := hK₀K₁ hz.1
        have hVd : DifferentiableAt ℝ V z := (hsd z hz).2.differentiableAt (by simp)
        have hd : ∀ v, fderiv ℝ u z v = ζ z • fderiv ℝ V z v + fderiv ℝ ζ z v • V z := fun v => by
          rw [hudef, fderiv_fun_smul (hζ.differentiable (by simp) z) hVd]
          rfl
        have hsys : NahmPole.poleSystem (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 4 => ℝ) 3) (Pi.single 3 1)
            (fun j : Fin 3 => Pi.single j.castSucc 1) A a' u z =
            ζ z • poleOperator A a V z + (fderiv ℝ ζ z (Pi.single 3 1) • V z +
              ∑ j, fderiv ℝ ζ z (Pi.single j.castSucc 1) • a j z (V z)) := by
          simp only [poleOperator, NahmPole.poleSystem, hd, a', hW'1 z (hK₁W' hzK₁), one_smul]
          simp [u, Finset.smul_sum, Finset.sum_add_distrib, smul_comm (z 3)⁻¹]
          abel
        have hsingle : ∀ i : Fin 4, |fderiv ℝ ζ z (Pi.single i 1)| ≤ Cζ := fun i => by
          rw [← Real.norm_eq_abs]
          refine ((fderiv ℝ ζ z).le_opNorm _).trans ?_
          simpa [Pi.norm_single] using hdζ z
        have hrest : ‖fderiv ℝ ζ z (Pi.single 3 1) • V z +
            ∑ j, fderiv ℝ ζ z (Pi.single j.castSucc 1) • a j z (V z)‖ ≤
            Cζ * (1 + |Ca|) * ‖V z‖ := by
          refine (norm_add_le _ _).trans (le_of_le_of_eq (add_le_add
            ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (hsingle 3) (norm_nonneg _)))
            ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j => Cζ * (‖a j z‖ * ‖V z‖))
              fun j _ => (norm_smul _ _).trans_le (mul_le_mul (hsingle _) ((a j z).le_opNorm _)
                (norm_nonneg _) hCζ)).trans (le_of_eq_of_le (Finset.mul_sum _ _ _).symm
              (mul_le_mul_of_nonneg_left (le_of_eq_of_le (Finset.sum_mul _ _ _).symm
                (mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans
                  ((hCa z hz.1).trans (le_abs_self _))) (norm_nonneg _))) hCζ))))) ?_)
          ring
        obtain ⟨hr1, hr2⟩ := hsr z hz
        have hG0 : 0 ≤ G s z := (mul_nonneg hy.le (norm_nonneg _)).trans hr1
        have hmain : z 3 * (ζ z * ‖P (poleOperator A a V z)‖) ≤ G s z + η * ‖u z‖ := by
          by_cases hζz : ζ z = 0
          · rw [hζz]
            simp only [zero_mul, mul_zero]
            positivity
          have hyδ : z 3 ≤ δ' := hζδ z hζz
          have hy1 : z 3 ≤ 1 := hyδ.trans ((min_le_left _ _).trans (min_le_right _ _))
          have hye : z 3 ≤ z 3 ^ ε := by
            simpa using Real.rpow_le_rpow_of_exponent_ge hy hy1 hε1
          have hUb : ∀ i ≤ n + 1, z 3 * ‖U (z + i • (s • w))‖ ≤ |CU| * z 3 ^ ε := fun i hi => by
            have hmem := hst z hz i hi 1 (by simp)
            rw [one_mul, ← smul_smul, Nat.cast_smul_eq_nsmul] at hmem
            have h3 : (z + i • (s • w)) 3 = z 3 := by simp [hw]
            have := hCU _ hmem
            rw [h3] at this
            calc z 3 * ‖U (z + i • (s • w))‖ ≤ z 3 * (|CU| * z 3 ^ (ε - 1)) :=
                  mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right
                    (le_abs_self _) (Real.rpow_nonneg hy.le _))) hy.le
              _ = |CU| * z 3 ^ ε := by rw [Real.rpow_sub_one hy.ne']; field_simp
          have hcoef : ‖P‖ * (z 3 * (‖L z‖ + ‖Q‖ * (‖U z‖ + ‖U (z + (n + 1) • (s • w))‖))) ≤
              η := by
            refine le_trans ?_ (habsorb _ hy hyδ)
            rw [hΛ, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hL' : z 3 * ‖L z‖ ≤ |CL| * z 3 ^ ε :=
              (mul_le_mul hye ((hCL z hz.1).trans (le_abs_self _)) (norm_nonneg _)
                (by positivity)).trans_eq (mul_comm _ _)
            have h0 := hUb 0 (Nat.zero_le _)
            rw [zero_smul, add_zero] at h0
            have hQ := mul_le_mul_of_nonneg_left (add_le_add h0 (hUb (n + 1) le_rfl))
              (norm_nonneg Q)
            linarith
          have h1 := mul_le_mul_of_nonneg_left (hr2.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)))) (hζI z).1
          rw [show ‖u z‖ = ζ z * ‖V z‖ by
            rw [hudef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζI z).1]]
          nlinarith [mul_le_of_le_one_left hG0 (hζI z).2]
        rw [hsys, map_add, map_smul]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hy.le).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζI z).1, mul_add]
        have h2 := mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hrest (norm_nonneg _))) hy.le
        have h3 := mul_le_mul_of_nonneg_left hr1
          (show 0 ≤ ‖P‖ * (Cζ * (1 + |Ca|)) by positivity)
        simp only [Cb]
        linarith
      · refine ne_top_of_le_ne_top ?_ (weightMass_mono hK₀.measurableSet
          (g := fun z => Cu * z 3 ^ (3 * ε / 4 - 1)) fun z hz => ?_)
        · rw [weightMass_const_mul]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (weightMass_rpow_ne_top hK₀ (by linarith))
        · have := hsu z hz
          simp only [pow_zero, one_mul, dirIter, List.replicate_zero,
            NahmPole.tangentialDeriv] at this
          refine le_trans ?_ (this.trans (le_abs_self _))
          rw [hudef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hζI z).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hζI z).2
      · refine (mul_le_mul_right hsG.2 _).trans_eq ?_
        rw [← ENNReal.ofReal_mul hCe, mul_assoc]
    have hfar : IsCompact (K ∩ {z | δ' / 2 ≤ z 3}) :=
      hK.inter_right (isClosed_le continuous_const (continuous_apply 3))
    obtain ⟨Cf, hCf0, hCf⟩ := exists_fwdDiff_bound_of_contDiffOn
      (h.isOpen.inter isOpen_upperPart) hfar
      (fun z hz => ⟨hKΩ hz.1, (half_pos hδ'0).trans_le hz.2⟩) h.scaled.1 hw (n + 1)
    have hKK₀ : K ⊆ K₀ := fun z hz =>
      subset_tsupport _ (by simp [hW1 z (hKW hz)])
    refine ((hu.mono_set hKK₀).add hK.measurableSet ((IsGain.rpow hK (a := 0) (by linarith) Cf
      ((n + 1 : ℕ) : ℝ)).of_le ?_)).mono hK.measurableSet ?_
    · have hk : k < 2 ^ k := Nat.lt_two_pow_self
      have hk2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ n + 1 by omega)
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    filter_upwards [h.eventually_contDiffAt hK hKΩ hw (n + 1), hCf,
      eventually_mem_nhdsWithin] with s hsd hsf hs0
    refine ⟨fun z hz => (hsd z hz).2.continuousAt.norm.continuousWithinAt, fun z hz => ?_⟩
    have hs : 0 < s := hs0
    simp only [Real.rpow_natCast, Real.rpow_zero, mul_one]
    rw [abs_norm]
    rcases le_or_gt (z 3) (δ' / 2) with hle | hgt
    · refine le_trans ?_ (le_abs_self _)
      rw [hζ1 z hle, hW1 z (hKW hz.1), one_smul]
      have : 0 ≤ Cf * s ^ (n + 1) := by positivity
      linarith
    · refine le_trans ?_ (le_abs_self _)
      have := hsf z ⟨⟨hz.1, hgt.le⟩, hz.2⟩
      linarith [norm_nonneg (ζ z • Δ_[s • w]^[n + 1] U z)]

end IsConstrainedSystem

end KapustinWitten.StatementNotions

end
