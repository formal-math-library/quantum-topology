/-
Moving finitely many points of the line back to their initial positions.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Data.Fintype.Sort
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Interpolating the heights of finitely many moving points

Finitely many points of the line move smoothly in time and stay pairwise distinct for the times
in `[0, 1]`.  Then there is a smooth family of increasing diffeomorphisms of the line, the
identity at time `0`, which moves each point at each time of `[0, 1]` back to its position at
time `0`.  No differential equation is solved: the points are sorted, a smooth increasing *rank
function* of the line takes the `j`-th point to `j`, and the family is the rank function at a
given time followed by the inverse of the rank function at time `0`.

## Main definitions and results

* `Skein.KRel.rankFun`: the rank function of an increasing sequence of points.
* `Skein.KRel.rankFun_apply`, `Skein.KRel.deriv_rankFun_pos`, `Skein.KRel.surjective_rankFun`,
  `Skein.KRel.contDiff_rankFun`: its values at the points, its derivative, and its smoothness
  in the points.
* `Skein.KRel.exists_interpolation`: the family of diffeomorphisms of the line.
-/

open Set Filter MonotoneInterpolation
open scoped ContDiff Topology

noncomputable section

namespace Skein.KRel

/-- A smooth function of `d` which is at least `c` everywhere and is `d` for `2 * c ≤ d`. -/
def lowerClamp (c d : ℝ) : ℝ := c + (d - c) * switch c (2 * c) d

/-- The clamp does not change the numbers from `2 * c` on. -/
theorem lowerClamp_of_le {c d : ℝ} (hc : 0 < c) (h : 2 * c ≤ d) : lowerClamp c d = d := by
  rw [lowerClamp, switch_of_ge (by linarith) h]
  ring

/-- The clamp is positive. -/
theorem lowerClamp_pos {c : ℝ} (hc : 0 < c) (d : ℝ) : 0 < lowerClamp c d := by
  rcases le_or_gt d c with h | h
  · rw [lowerClamp, switch_of_le (by linarith) h]
    linarith
  · have := mul_nonneg (sub_pos.2 h).le (switch_nonneg c (2 * c) d)
    rw [lowerClamp]
    linarith

/-- The clamp is smooth. -/
theorem contDiff_lowerClamp (c : ℝ) : ContDiff ℝ ∞ (lowerClamp c) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (contDiff_switch c (2 * c)))

/-- The slope of the rank function away from the points: small enough for each step of the rank
function to have a nonnegative coefficient. -/
def rankSlope (N : ℕ) (p : ℕ → ℝ) : ℝ := (1 + ∑ k ∈ Finset.range N, (p (k + 1) - p k) ^ 2)⁻¹

/-- The slope of the rank function is positive. -/
theorem rankSlope_pos (N : ℕ) (p : ℕ → ℝ) : 0 < rankSlope N p :=
  inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The slope of the rank function times a gap is at most `1`. -/
theorem rankSlope_mul_le_one {N : ℕ} (p : ℕ → ℝ) {k : ℕ} (hk : k < N) :
    rankSlope N p * (p (k + 1) - p k) ≤ 1 := by
  have h1 : (p (k + 1) - p k) ^ 2 ≤ ∑ k ∈ Finset.range N, (p (k + 1) - p k) ^ 2 :=
    Finset.single_le_sum (f := fun k => (p (k + 1) - p k) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 hk)
  have h2 : 0 < 1 + ∑ k ∈ Finset.range N, (p (k + 1) - p k) ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [rankSlope, inv_mul_le_iff₀ h2]
  nlinarith [sq_nonneg (p (k + 1) - p k - 1)]

/-- The rank function of an increasing sequence of points `p 0 < p 1 < ⋯ < p N`: an increasing
smooth function of the line which takes `p j` to `j`.  It has a small constant slope, plus for
each gap between consecutive points a smooth step across the gap. -/
def rankFun (N : ℕ) (p : ℕ → ℝ) (z : ℝ) : ℝ :=
  rankSlope N p * (z - p 0) + ∑ k ∈ Finset.range N,
    (1 - rankSlope N p * (p (k + 1) - p k)) * switch (p k) (p (k + 1)) z

/-- The rank function takes the `j`-th point to `j`. -/
theorem rankFun_apply {N : ℕ} {p : ℕ → ℝ} (hp : ∀ k, p k < p (k + 1)) {j : ℕ} (hj : j ≤ N) :
    rankFun N p (p j) = j := by
  have hmono : Monotone p := monotone_nat_of_le_succ fun k => (hp k).le
  have h1 : ∀ k ∈ Finset.range N,
      (1 - rankSlope N p * (p (k + 1) - p k)) * switch (p k) (p (k + 1)) (p j) =
        if k < j then 1 - rankSlope N p * (p (k + 1) - p k) else 0 := by
    intro k _
    split_ifs with hkj
    · rw [switch_of_ge (hp k) (hmono hkj), mul_one]
    · rw [switch_of_le (hp k) (hmono (not_lt.1 hkj)), mul_zero]
  have h2 : (Finset.range N).filter (· < j) = Finset.range j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [rankFun, Finset.sum_congr rfl h1, ← Finset.sum_filter, h2, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_range_sub, Finset.sum_const, Finset.card_range]
  simp

/-- The rank function is smooth in the points and the argument. -/
theorem contDiff_rankFun (N : ℕ) {P : ℕ → ℝ → ℝ} (hP : ∀ k, ContDiff ℝ ∞ (P k))
    (hlt : ∀ k u, P k u < P (k + 1) u) :
    ContDiff ℝ ∞ (fun y : ℝ × ℝ => rankFun N (fun k => P k y.1) y.2) := by
  have hP' : ∀ k, ContDiff ℝ ∞ (fun y : ℝ × ℝ => P k y.1) := fun k => (hP k).comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun y : ℝ × ℝ => rankSlope N (fun k => P k y.1)) :=
    ContDiff.inv (contDiff_const.add
      (ContDiff.sum fun k _ => ((hP' (k + 1)).sub (hP' k)).pow 2)) fun y =>
      (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ne'
  refine (hs.mul (contDiff_snd.sub (hP' 0))).add (ContDiff.sum fun k _ => ?_)
  refine (contDiff_const.sub (hs.mul ((hP' (k + 1)).sub (hP' k)))).mul ?_
  exact Real.smoothTransition.contDiff.comp ((contDiff_snd.sub (hP' k)).div
    ((hP' (k + 1)).sub (hP' k)) fun y => (sub_pos.2 (hlt k y.1)).ne')

/-- The rank function has positive derivative. -/
theorem deriv_rankFun_pos {N : ℕ} {p : ℕ → ℝ} (hp : ∀ k, p k < p (k + 1)) (z : ℝ) :
    0 < deriv (rankFun N p) z := by
  have h1 : HasDerivAt (fun z => rankSlope N p * (z - p 0)) (rankSlope N p) z := by
    simpa using ((hasDerivAt_id z).sub_const (p 0)).const_mul (rankSlope N p)
  have h2 : ∀ k ∈ Finset.range N, HasDerivAt
      (fun z => (1 - rankSlope N p * (p (k + 1) - p k)) * switch (p k) (p (k + 1)) z)
      ((1 - rankSlope N p * (p (k + 1) - p k)) * deriv (switch (p k) (p (k + 1))) z) z :=
    fun k _ => (hasDerivAt_of_contDiff (contDiff_switch _ _) z).const_mul _
  have h3 : HasDerivAt (rankFun N p) _ z := h1.add (HasDerivAt.fun_sum h2)
  rw [h3.deriv]
  refine add_pos_of_pos_of_nonneg (rankSlope_pos N p) (Finset.sum_nonneg fun k hk => ?_)
  exact mul_nonneg (sub_nonneg.2 (rankSlope_mul_le_one p (Finset.mem_range.1 hk)))
    (deriv_switch_nonneg (hp k) z)

/-- The rank function is onto. -/
theorem surjective_rankFun {N : ℕ} {p : ℕ → ℝ} (hp : ∀ k, p k < p (k + 1)) :
    Function.Surjective (rankFun N p) := by
  have hs := rankSlope_pos N p
  have hc : Continuous (rankFun N p) :=
    ((contDiff_rankFun N (P := fun k _ => p k) (fun _ => contDiff_const) fun k _ => hp k).comp
      (contDiff_prodMk_right (0 : ℝ))).continuous
  have h0 : ∀ z, ∀ k ∈ Finset.range N,
      0 ≤ (1 - rankSlope N p * (p (k + 1) - p k)) * switch (p k) (p (k + 1)) z := fun z k hk =>
    mul_nonneg (sub_nonneg.2 (rankSlope_mul_le_one p (Finset.mem_range.1 hk))) (switch_nonneg _ _ _)
  have h1 : ∀ z, ∀ k ∈ Finset.range N,
      (1 - rankSlope N p * (p (k + 1) - p k)) * switch (p k) (p (k + 1)) z ≤ 1 := fun z k hk =>
    mul_le_one₀ (by nlinarith [mul_pos hs (sub_pos.2 (hp k))]) (switch_nonneg _ _ _)
      (switch_le_one _ _ _)
  have hlow : ∀ z, rankSlope N p * (z + -p 0) ≤ rankFun N p z := fun z => by
    have := Finset.sum_nonneg (h0 z)
    rw [rankFun]
    linarith
  have hup : ∀ z, rankFun N p z ≤ rankSlope N p * (z + -p 0) + N := fun z => by
    have := Finset.sum_le_sum (h1 z)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    rw [rankFun]
    linarith
  refine hc.surjective (tendsto_atTop_mono hlow ?_) (tendsto_atBot_mono hup ?_)
  · exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hs
  · exact tendsto_atBot_add_const_right _ _
      ((tendsto_atBot_add_const_right _ _ tendsto_id).const_mul_atBot hs)

/-- **Interpolation of sorted heights.**  Let `Q 0, …, Q N` be smooth functions of the time with
`Q 0 u < ⋯ < Q N u` for the times `u` of `[0, 1]`.  Then there is a smooth family `γ u` of
increasing diffeomorphisms of the line, with `γ 0` the identity, such that `γ u` takes `Q k u`
to `Q k 0` for every time `u` of `[0, 1]`. -/
theorem exists_interpolation_of_lt (N : ℕ) {Q : ℕ → ℝ → ℝ} (hQ : ∀ k, ContDiff ℝ ∞ (Q k))
    (hlt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k < N, Q k u < Q (k + 1) u) :
    ∃ γ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun y : ℝ × ℝ => γ y.1 y.2) ∧
      (∀ u z, 0 < deriv (γ u) z) ∧ (∀ u, Function.Surjective (γ u)) ∧ (∀ z, γ 0 z = z) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ k ≤ N, γ u (Q k u) = Q k 0 := by
  -- the gaps are bounded below on `[0, 1]`
  have hc : ∀ k, ∃ c : ℝ, 0 < c ∧
      (k < N → ∀ u ∈ Icc (0 : ℝ) 1, 2 * c ≤ Q (k + 1) u - Q k u) := by
    intro k
    by_cases hk : k < N
    · obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
        ((hQ (k + 1)).continuous.sub (hQ k).continuous).continuousOn
      have h0 : 0 < (Q (k + 1) u₀ - Q k u₀) / 2 := half_pos (sub_pos.2 (hlt u₀ hu₀ k hk))
      refine ⟨(Q (k + 1) u₀ - Q k u₀) / 2, h0, ?_⟩
      intro _ u hu
      have := isMinOn_iff.1 hmin u hu
      simp only [Pi.sub_apply] at this
      linarith
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose c hc0 hc using hc
  -- points with positive gaps at all times, which are the given points for the times of `[0, 1]`
  set P : ℕ → ℝ → ℝ := fun k u =>
    Q 0 u + ∑ i ∈ Finset.range k, lowerClamp (c i) (Q (i + 1) u - Q i u) with hP
  have hPs : ∀ k, ContDiff ℝ ∞ (P k) := fun k =>
    (hQ 0).add (ContDiff.sum fun i _ => (contDiff_lowerClamp (c i)).comp ((hQ (i + 1)).sub (hQ i)))
  have hPlt : ∀ k u, P k u < P (k + 1) u := fun k u => by
    have := lowerClamp_pos (hc0 k) (Q (k + 1) u - Q k u)
    simp only [hP, Finset.sum_range_succ]
    linarith
  have hPQ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k ≤ N, P k u = Q k u := fun u hu k hk => by
    have h1 : ∀ i ∈ Finset.range k,
        lowerClamp (c i) (Q (i + 1) u - Q i u) = Q (i + 1) u - Q i u := fun i hi =>
      lowerClamp_of_le (hc0 i) (hc i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk) u hu)
    simp only [hP]
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun i => Q i u)]
    ring
  -- the rank functions
  set φ : ℝ → ℝ → ℝ := fun u => rankFun N fun k => P k u with hφ
  have hφs : ContDiff ℝ ∞ (fun y : ℝ × ℝ => φ y.1 y.2) := contDiff_rankFun N hPs hPlt
  have hφu : ∀ u, ContDiff ℝ ∞ (φ u) := fun u => by
    change ContDiff ℝ ∞ ((fun y : ℝ × ℝ => φ y.1 y.2) ∘ fun z => (u, z))
    exact hφs.comp (contDiff_prodMk_right u)
  have hd : ∀ u z, 0 < deriv (φ u) z := fun u z => deriv_rankFun_pos (fun k => hPlt k u) z
  have hsurj : ∀ u, Function.Surjective (φ u) := fun u => surjective_rankFun fun k => hPlt k u
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k ≤ N, φ u (Q k u) = k := fun u hu k hk => by
    rw [← hPQ u hu k hk]
    exact rankFun_apply (fun k => hPlt k u) hk
  have hγs : ContDiff ℝ ∞ (fun y : ℝ × ℝ => Function.invFun (φ 0) (φ y.1 y.2)) := by
    rw [← homeomorph_symm_eq_invFun (hd 0) (hsurj 0)]
    exact (contDiff_homeomorph_symm (hφu 0) (hd 0) (hsurj 0)).comp hφs
  have hγd : ∀ u z, 0 < deriv (fun z => Function.invFun (φ 0) (φ u z)) z := fun u z => by
    obtain ⟨t, ht⟩ := hsurj 0 (φ u z)
    have h1 := hasDerivAt_invFun (hφu 0) (hd 0) t
    rw [ht] at h1
    have h2 : HasDerivAt (fun z => Function.invFun (φ 0) (φ u z)) _ z :=
      h1.comp z (hasDerivAt_of_contDiff (hφu u) z)
    rw [h2.deriv]
    exact mul_pos (inv_pos.2 (hd 0 t)) (hd u z)
  have hγsurj : ∀ u, Function.Surjective fun z => Function.invFun (φ 0) (φ u z) := fun u y => by
    obtain ⟨z, hz⟩ := hsurj u (φ 0 y)
    exact ⟨z, by simp only [hz]; exact invFun_apply (hd 0) y⟩
  have hγ0 : ∀ z, Function.invFun (φ 0) (φ 0 z) = z := fun z => invFun_apply (hd 0) z
  have hγQ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k ≤ N, Function.invFun (φ 0) (φ u (Q k u)) = Q k 0 :=
    fun u hu k hk => by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      rw [(hval u hu k hk).trans (hval 0 h0 k hk).symm]
      exact invFun_apply (hd 0) _
  exact ⟨fun u z => Function.invFun (φ 0) (φ u z), hγs, hγd, hγsurj, hγ0, hγQ⟩

/-- **Interpolation of the heights of moving points.**  Let finitely many points `q e u` of the
line depend smoothly on the time `u` and be pairwise distinct for the times of `[0, 1]`.  Then
there is a smooth family `γ u` of increasing diffeomorphisms of the line, with `γ 0` the
identity, such that `γ u` takes `q e u` to `q e 0` for every point and every time of `[0, 1]`. -/
theorem exists_interpolation {ι : Type*} [Finite ι] {q : ι → ℝ → ℝ}
    (hq : ∀ e, ContDiff ℝ ∞ (q e))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective fun e => q e u) :
    ∃ γ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun y : ℝ × ℝ => γ y.1 y.2) ∧
      (∀ u z, 0 < deriv (γ u) z) ∧ (∀ u, Function.Surjective (γ u)) ∧ (∀ z, γ 0 z = z) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ e, γ u (q e u) = q e 0 := by
  classical
  cases nonempty_fintype ι
  -- sort the points by their positions at time `0`
  let _ : LinearOrder ι := LinearOrder.lift' (fun e => q e 0) (hinj 0 ⟨le_rfl, zero_le_one⟩)
  let σ : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have hσ : ∀ k l : Fin (Fintype.card ι), k < l → q (σ k) 0 < q (σ l) 0 := fun k l h =>
    σ.strictMono h
  -- the order is the same at all times of `[0, 1]`
  have hord : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k l : Fin (Fintype.card ι), k < l →
      q (σ k) u < q (σ l) u := by
    intro u hu k l hkl
    by_contra hcon
    have hd : ContinuousOn (fun v => q (σ l) v - q (σ k) v) (Icc 0 u) :=
      ((hq _).continuous.sub (hq _).continuous).continuousOn
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hu.1 hd
      ⟨sub_nonpos.2 (not_lt.1 hcon), (sub_pos.2 (hσ k l hkl)).le⟩
    have h1 : σ l = σ k := hinj v ⟨hv.1, hv.2.trans hu.2⟩ (sub_eq_zero.1 hv0)
    exact hkl.ne' (σ.injective h1)
  set Q : ℕ → ℝ → ℝ := fun k u => if h : k < Fintype.card ι then q (σ ⟨k, h⟩) u else 0 with hQ
  have hQs : ∀ k, ContDiff ℝ ∞ (Q k) := by
    intro k
    by_cases h : k < Fintype.card ι
    · simp only [hQ, dif_pos h]
      exact hq _
    · simp only [hQ, dif_neg h]
      exact contDiff_const
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_interpolation_of_lt (Fintype.card ι - 1) hQs (by
    intro u hu k hk
    have hk1 : k + 1 < Fintype.card ι := by omega
    have hk0 : k < Fintype.card ι := by omega
    simp only [hQ, dif_pos hk1, dif_pos hk0]
    exact hord u hu _ _ (by simp [Fin.lt_def]))
  refine ⟨γ, h1, h2, h3, h4, fun u hu e => ?_⟩
  obtain ⟨k, rfl⟩ := σ.surjective e
  have := h5 u hu k (by have := k.2; omega)
  simpa only [hQ, dif_pos k.2, Fin.eta] using this

end Skein.KRel
