/-
The chain of monotone moves between two admissible arcs with the same ends.
-/
import Canon.Lemmas.Skein.Homotopy.ArcClose
import Canon.Lemmas.Skein.Homotopy.ArcGeneric
import Canon.Lemmas.Skein.Homotopy.ArcHomotopy
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Admissible arcs with the same ends are joined by monotone moves

Two admissible arcs of `ℝ³` for the same window which agree off a smaller window are joined by a
chain of monotone moves (`Skein.Homotopy.exists_chain_isMonotoneMove`).  The two arcs are joined
by a regular homotopy (`Skein.Homotopy.exists_regular_homotopy`), whose arcs may cross themselves
and the set to be missed.  By compactness the velocity of the homotopy is bounded from below and
above and uniformly continuous on the window; so for a fine subdivision `0, 1 / N, …, 1` of the
time the arcs at consecutive times are close, together with their velocities.  Near the arc at
each intermediate time there is a generic admissible arc
(`Skein.Homotopy.ArcChain.exists_generic_arc`) which misses the two given arcs and the generic arc
of the previous time, and two consecutive generic arcs are joined by monotone moves
(`Skein.Homotopy.exists_pos_forall_reflTransGen_isMonotoneMove`).

## Main results

* `Skein.Homotopy.exists_pos_forall_reflTransGen_of_near`: two near arcs along a homotopy are
  joined by monotone moves.
* `Skein.Homotopy.reflTransGen_of_regular_homotopy`: the ends of a regular homotopy are joined by
  monotone moves.
* `Skein.Homotopy.exists_chain_isMonotoneMove`: admissible arcs with the same ends are joined by
  monotone moves.
-/

open Set Filter Topology MeasureTheory

open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Skein.Homotopy

/-! ### Estimates -/

/-- A vector `x` close to a vector `d` close to a vector `u` has a large inner product with `u`:
if `‖u‖` lies between `μ₀` and `M` and both distances are at most `ν` with `4 M ν ≤ μ₀²`, then
`⟪u, x⟫ ≥ μ₀² / 2`. -/
theorem le_inner_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u d x : E} {μ₀ M ν : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ : μ₀ ≤ ‖u‖) (hM : ‖u‖ ≤ M) (h1 : ‖d - u‖ ≤ ν)
    (h2 : ‖x - d‖ ≤ ν) (hν : 4 * M * ν ≤ μ₀ ^ 2) : μ₀ ^ 2 / 2 ≤ ⟪u, x⟫ := by
  have e : x = u + (d - u) + (x - d) := by abel
  have e1 : -(‖u‖ * ν) ≤ ⟪u, d - u⟫ :=
    (neg_le_neg (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))).trans
      (neg_le_of_abs_le (abs_real_inner_le_norm u (d - u)))
  have e2 : -(‖u‖ * ν) ≤ ⟪u, x - d⟫ :=
    (neg_le_neg (mul_le_mul_of_nonneg_left h2 (norm_nonneg u))).trans
      (neg_le_of_abs_le (abs_real_inner_le_norm u (x - d)))
  have e3 : ⟪u, x⟫ = ‖u‖ ^ 2 + ⟪u, d - u⟫ + ⟪u, x - d⟫ := by
    conv_lhs => rw [e]
    rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans h1
  have e4 : ‖u‖ * ν ≤ M * ν := mul_le_mul_of_nonneg_right hM hν0
  have e5 : μ₀ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hμ₀ hμ 2
  rw [e3]
  linarith

/-- A continuous map of two real variables has a common modulus of continuity on a product of
compact sets: for every `ε > 0` there is `δ > 0` such that the values at two points of the
product whose coordinates differ by at most `δ` differ by at most `ε`. -/
theorem exists_pos_forall_norm_sub_le {E : Type*} [NormedAddCommGroup E] {F : ℝ × ℝ → E}
    (hF : Continuous F) {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ A, ∀ τ' ∈ A, ∀ s ∈ B, ∀ s' ∈ B, |τ - τ'| ≤ δ →
      |s - s'| ≤ δ → ‖F (τ, s) - F (τ', s')‖ ≤ ε := by
  have hu := (hA.prod hB).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ / 2, by positivity, fun τ hτ τ' hτ' s hs s' hs' h1 h2 => ?_⟩
  have h3 : dist (τ, s) (τ', s') < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le h1 h2).trans_lt (by linarith)
  have h4 := h (τ, s) ⟨hτ, hs⟩ (τ', s') ⟨hτ', hs'⟩ h3
  rw [dist_eq_norm] at h4
  exact h4.le

/-! ### One step along a homotopy -/

/-- **Two near arcs of a homotopy are joined by monotone moves.**  There is a constant `C` with
the following property.  Let `K` and `K'` be admissible arcs which are the reference arc off the
window of radius `ρ₃`, meet only at equal parameters and are `ε₀`-close on the window of radius
`ρ₄`; let their velocities be `ν`-close on that window to fields `D₁` and `D₂`, where `D₂` has
norm between `μ₀` and `M` and both fields change by at most `ν` from `D₂` over a distance `h`,
with `4 M ν ≤ μ₀²`.  If `h` is the step of a subdivision of the window of radius `ρ₃' > ρ₃` into
`p` intervals, small against the gaps between the radii, and `C / h * (M * ε₀) < μ₀² / 2`, then
`K` and `K'` are joined by a chain of monotone moves. -/
theorem exists_pos_forall_reflTransGen_of_near :
    ∃ C : ℝ, 0 < C ∧ ∀ {m r₁ r ρ₃ ρ₃' ρ₄ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 3)}
      {T : Set (EuclideanSpace ℝ (Fin 3))} {q : ℕ} (Y : Fin q → ℝ → EuclideanSpace ℝ (Fin 3))
      (O : Fin q → Set ℝ), (∀ j, IsOpen (O j)) → (∀ j, ContDiffOn ℝ 1 (Y j) (O j)) →
      T ⊆ ⋃ j, Y j '' O j → ∀ {K K' : ℝ → EuclideanSpace ℝ (Fin 3)},
      IsAdmissibleArc m r₁ r α T K → IsAdmissibleArc m r₁ r α T K' → ρ₃' < ρ₄ → ρ₄ < r₁ →
      r₁ < r → (∀ s, ρ₃ ≤ |s - m| → K s = α s) → (∀ s, ρ₃ ≤ |s - m| → K' s = α s) →
      (∀ s s', |s - m| < r → |s' - m| < r → K' s = K s' → s = s') →
      ∀ {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {μ₀ M ν h ε₀ : ℝ} (p : ℕ), 0 < μ₀ →
      (∀ s, |s - m| ≤ ρ₄ → μ₀ ≤ ‖D₂ s‖) → (∀ s, |s - m| ≤ ρ₄ → ‖D₂ s‖ ≤ M) →
      (∀ s s', |s - m| ≤ ρ₄ → |s' - m| ≤ ρ₄ → |s - s'| ≤ h → ‖D₁ s - D₂ s'‖ ≤ ν) →
      (∀ s s', |s - m| ≤ ρ₄ → |s' - m| ≤ ρ₄ → |s - s'| ≤ h → ‖D₂ s - D₂ s'‖ ≤ ν) →
      4 * M * ν ≤ μ₀ ^ 2 → (∀ s, |s - m| ≤ ρ₄ → ‖deriv K s - D₁ s‖ ≤ ν) →
      (∀ s, |s - m| ≤ ρ₄ → ‖deriv K' s - D₂ s‖ ≤ ν) → 0 < h → 0 < p → p * h = 2 * ρ₃' →
      h ≤ 4 * (ρ₃' - ρ₃) → h ≤ 2 * (ρ₄ - ρ₃') → (∀ s, |s - m| ≤ ρ₄ → ‖K' s - K s‖ ≤ ε₀) →
      C / h * (M * ε₀) < μ₀ ^ 2 / 2 →
      Relation.ReflTransGen (IsMonotoneMove m r₁ r α T) K K' := by
  obtain ⟨C, hC0, hC⟩ := exists_pos_forall_reflTransGen_isMonotoneMove
  refine ⟨C, hC0, ?_⟩
  intro m r₁ r ρ₃ ρ₃' ρ₄ α T q Y O hO hY hT K K' hK hK' hρ₃₄ hρ₄ hr hKα hK'α hcross D₁ D₂ μ₀ M ν
    h ε₀ p hμ₀ hμ hM hD₁ hD₂ hν hKD hK'D hh hp hph hh₃ hh₄ hclose hε₀
  refine hC Y O hO hY hT hK hK' hcross p (m - ρ₃') h hh hp (by linarith) (by linarith)
    (by linarith) (by linarith) ?_ ?_
  · intro s hs
    have h1 : ρ₃ ≤ |s - m| := by
      rw [le_abs']
      rcases hs with hs | hs
      · left
        linarith
      · right
        linarith
    rw [hKα s h1, hK'α s h1]
  · intro i hi
    have hi1 : ((i : ℝ) + 1) * h ≤ p * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le
    have hi0 : 0 ≤ (i : ℝ) * h := by positivity
    have hc : |m - ρ₃' + i * h + h / 2 - m| ≤ ρ₄ := by
      rw [abs_le]
      constructor <;> linarith
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hc)
    refine ⟨innerSL ℝ (D₂ (m - ρ₃' + i * h + h / 2)), μ₀ ^ 2 / 2, fun s hs => ?_⟩
    have hs4 : |s - m| ≤ ρ₄ := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have hsc : |s - (m - ρ₃' + i * h + h / 2)| ≤ h := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [innerSL_apply_apply]
      exact le_inner_of_norm_sub_le hμ₀.le (hμ _ hc) (hM _ hc) (hD₁ s _ hs4 hc hsc) (hKD s hs4) hν
    · rw [innerSL_apply_apply]
      exact le_inner_of_norm_sub_le hμ₀.le (hμ _ hc) (hM _ hc) (hD₂ s _ hs4 hc hsc) (hK'D s hs4) hν
    · rw [innerSL_apply_norm]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC0.le hh.le)) hε₀
      exact mul_le_mul (hM _ hc) (hclose s hs4) (norm_nonneg _) hM0

/-! ### The chain along a regular homotopy -/

/-- **The ends of a regular homotopy of arcs are joined by monotone moves.**  Let `α` and `β` be
admissible arcs and `Γ τ`, for `τ` in `[0, 1]`, a family of smooth arcs from `Γ 0 = α` to
`Γ 1 = β` which depends continuously on `τ` together with the velocity `D τ`, is `α` off the
window of radius `ρ₂`, and is immersed on the window of radius `ρ₄`; the arcs of the family may
cross themselves and the set to be missed.  Then `β` is reached from `α` by a chain of monotone
moves: the chain passes through generic admissible arcs near `Γ (j / N)` for a large `N`, and two
consecutive ones are joined by `exists_pos_forall_reflTransGen_of_near`. -/
theorem reflTransGen_of_regular_homotopy {m ρ₂ ρ₄ r₁ r : ℝ} (hρ₂ : 0 < ρ₂) (hρ₂₄ : ρ₂ < ρ₄)
    (hρ₄ : ρ₄ < r₁) (hr : r₁ < r) {α β : ℝ → EuclideanSpace ℝ (Fin 3)}
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hα : IsAdmissibleArc m r₁ r α T α)
    (hβ : IsAdmissibleArc m r₁ r α T β) (hαβ : ∀ s, ρ₂ ≤ |s - m| → β s = α s)
    {Γ D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hΓc : Continuous fun z : ℝ × ℝ => Γ z.1 z.2)
    (hDc : Continuous fun z : ℝ × ℝ => D z.1 z.2) (hΓs : ∀ τ, ContDiff ℝ ∞ (Γ τ))
    (hΓD : ∀ τ s, HasDerivAt (Γ τ) (D τ s) s) (hΓα : ∀ τ s, ρ₂ ≤ |s - m| → Γ τ s = α s)
    (hΓ0 : ∀ s, Γ 0 s = α s) (hΓ1 : ∀ s, Γ 1 s = β s)
    (hD : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, |s - m| ≤ ρ₄ → D τ s ≠ 0) {q : ℕ}
    (Y : Fin q → ℝ → EuclideanSpace ℝ (Fin 3)) (O : Fin q → Set ℝ) (hO : ∀ j, IsOpen (O j))
    (hY : ∀ j, ContDiffOn ℝ 1 (Y j) (O j)) (hT : T ⊆ ⋃ j, Y j '' O j) :
    Relation.ReflTransGen (IsMonotoneMove m r₁ r α T) α β := by
  obtain ⟨C, hC0, hstep⟩ := exists_pos_forall_reflTransGen_of_near
  have hWmem : ∀ {s : ℝ}, |s - m| ≤ ρ₄ → s ∈ Icc (m - ρ₄) (m + ρ₄) := fun {s} hs => by
    rw [abs_le] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmemW : ∀ {s : ℝ}, s ∈ Icc (m - ρ₄) (m + ρ₄) → |s - m| ≤ ρ₄ := fun {s} hs => by
    rw [abs_le]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hm4 : |m - m| ≤ ρ₄ := by
    rw [sub_self, abs_zero]
    linarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hQ : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (m - ρ₄) (m + ρ₄)) := isCompact_Icc.prod isCompact_Icc
  -- the bounds of the velocity of the homotopy
  obtain ⟨z₀, hz₀, hmin⟩ := hQ.exists_isMinOn ⟨(0, m), h01, hWmem hm4⟩ hDc.norm.continuousOn
  have hμ₀ : 0 < ‖D z₀.1 z₀.2‖ := norm_pos_iff.2 (hD z₀.1 hz₀.1 z₀.2 (hmemW hz₀.2))
  set μ₀ := ‖D z₀.1 z₀.2‖ with hμ₀def
  have hμ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, |s - m| ≤ ρ₄ → μ₀ ≤ ‖D τ s‖ := fun τ hτ s hs =>
    isMinOn_iff.1 hmin (τ, s) ⟨hτ, hWmem hs⟩
  obtain ⟨M, hMb⟩ := hQ.exists_bound_of_continuousOn hDc.continuousOn
  have hM : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, |s - m| ≤ ρ₄ → ‖D τ s‖ ≤ M := fun τ hτ s hs =>
    hMb (τ, s) ⟨hτ, hWmem hs⟩
  have hM0 : 0 < M := hμ₀.trans_le ((hμ 0 h01 m hm4).trans (hM 0 h01 m hm4))
  set ν := μ₀ ^ 2 / (4 * M) with hνdef
  have hν0 : 0 < ν := by positivity
  have hν : 4 * M * ν ≤ μ₀ ^ 2 := by
    rw [hνdef, mul_div_cancel₀ _ (by positivity)]
  -- the modulus of continuity of the velocity
  obtain ⟨lam, hlam0, hlam⟩ := exists_pos_forall_norm_sub_le hDc (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_Icc (a := m - ρ₄) (b := m + ρ₄)) hν0
  -- the radii and the grid
  set e := (ρ₄ - ρ₂) / 4 with hedef
  have he0 : 0 < e := by
    rw [hedef]
    linarith
  have hmin0 : 0 < min lam (2 * e) := lt_min hlam0 (by linarith)
  obtain ⟨p, hp⟩ := exists_nat_gt (2 * (ρ₂ + 2 * e) / min lam (2 * e))
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (by positivity) hp
  set h := 2 * (ρ₂ + 2 * e) / p with hhdef
  have hh0 : 0 < h := by positivity
  have hph : p * h = 2 * (ρ₂ + 2 * e) := by
    rw [hhdef, mul_div_cancel₀ _ hp0.ne']
  have hhmin : h ≤ min lam (2 * e) := by
    rw [hhdef, div_le_iff₀ hp0]
    rw [div_lt_iff₀ hmin0] at hp
    linarith
  have hhlam : h ≤ lam := hhmin.trans (min_le_left _ _)
  have hhe : h ≤ 2 * e := hhmin.trans (min_le_right _ _)
  -- the closeness of consecutive arcs
  set ε₁ := μ₀ ^ 2 * h / (12 * C * M) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₀ : C / h * (M * (3 * ε₁)) < μ₀ ^ 2 / 2 := by
    have e1 : C / h * (M * (3 * ε₁)) = μ₀ ^ 2 / 4 := by
      rw [hε₁def]
      field_simp
      ring
    rw [e1]
    linarith [pow_pos hμ₀ 2]
  obtain ⟨lamG, hlamG0, hlamG⟩ := exists_pos_forall_norm_sub_le hΓc (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_Icc (a := m - ρ₄) (b := m + ρ₄)) hε₁
  -- the number of arcs
  have hmin1 : 0 < min lam lamG := lt_min hlam0 hlamG0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / min lam lamG)
  set N : ℕ := N₀ + 2 with hNdef
  have hNcast : (N : ℝ) = N₀ + 2 := by
    rw [hNdef]
    push_cast
    ring
  have hN0 : (0 : ℝ) < N := by
    rw [hNcast]
    positivity
  have hNinv : 1 / (N : ℝ) ≤ min lam lamG := by
    rw [div_le_iff₀ hN0, hNcast]
    rw [div_lt_iff₀ hmin1] at hN₀
    nlinarith
  have hτmem : ∀ j : ℕ, j ≤ N → (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hj)⟩
  have hball : ∀ {s : ℝ}, |s - m| < r → s ∈ Metric.ball m r := fun {s} hs => by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hs
  -- one step of the chain
  have step : ∀ (K K' : ℝ → EuclideanSpace ℝ (Fin 3)) (τ τ' : ℝ), τ ∈ Icc (0 : ℝ) 1 →
      τ' ∈ Icc (0 : ℝ) 1 → |τ - τ'| ≤ 1 / N → IsAdmissibleArc m r₁ r α T K →
      IsAdmissibleArc m r₁ r α T K' → (∀ s, ρ₂ + e ≤ |s - m| → K s = α s) →
      (∀ s, ρ₂ + e ≤ |s - m| → K' s = α s) →
      (∀ s s', |s - m| < r → |s' - m| < r → K' s = K s' → s = s') →
      (∀ s, ‖K s - Γ τ s‖ ≤ ε₁) → (∀ s, ‖deriv K s - D τ s‖ ≤ ν) →
      (∀ s, ‖K' s - Γ τ' s‖ ≤ ε₁) → (∀ s, ‖deriv K' s - D τ' s‖ ≤ ν) →
      Relation.ReflTransGen (IsMonotoneMove m r₁ r α T) K K' := by
    intro K K' τ τ' hτ hτ' hττ' hK hK' hKα hK'α hcross hKΓ hKD hK'Γ hK'D
    have hττlam : |τ - τ'| ≤ lam := hττ'.trans (hNinv.trans (min_le_left _ _))
    have hττlamG : |τ - τ'| ≤ lamG := hττ'.trans (hNinv.trans (min_le_right _ _))
    refine hstep Y O hO hY hT (ρ₃ := ρ₂ + e) (ρ₃' := ρ₂ + 2 * e) (ρ₄ := ρ₄) (D₁ := D τ)
      (D₂ := D τ') (μ₀ := μ₀) (M := M) (ν := ν) (h := h) (ε₀ := 3 * ε₁) hK hK' ?_ hρ₄ hr hKα
      hK'α hcross p hμ₀ (hμ τ' hτ') (hM τ' hτ') ?_ ?_ hν (fun s _ => hKD s) (fun s _ => hK'D s)
      hh0 (by exact_mod_cast hp0) hph ?_ ?_ ?_ hε₀
    · rw [hedef]
      linarith
    · intro s s' hs hs' hss'
      exact hlam τ hτ τ' hτ' s (hWmem hs) s' (hWmem hs') hττlam (hss'.trans hhlam)
    · intro s s' hs hs' hss'
      exact hlam τ' hτ' τ' hτ' s (hWmem hs) s' (hWmem hs') (by simpa using hlam0.le)
        (hss'.trans hhlam)
    · linarith
    · rw [hedef] at hhe ⊢
      linarith
    · intro s hs
      have e1 : ‖Γ τ' s - Γ τ s‖ ≤ ε₁ :=
        hlamG τ' hτ' τ hτ s (hWmem hs) s (hWmem hs) (by rwa [abs_sub_comm])
          (by simpa using hlamG0.le)
      have e2 : K' s - K s = (K' s - Γ τ' s) + (Γ τ' s - Γ τ s) - (K s - Γ τ s) := by abel
      rw [e2]
      calc ‖(K' s - Γ τ' s) + (Γ τ' s - Γ τ s) - (K s - Γ τ s)‖
          ≤ ‖(K' s - Γ τ' s) + (Γ τ' s - Γ τ s)‖ + ‖K s - Γ τ s‖ := norm_sub_le _ _
        _ ≤ ‖K' s - Γ τ' s‖ + ‖Γ τ' s - Γ τ s‖ + ‖K s - Γ τ s‖ :=
            add_le_add_left (norm_add_le _ _) _
        _ ≤ 3 * ε₁ := by linarith [hK'Γ s, hKΓ s]
  have hβα : ∀ s, ρ₂ + e ≤ |s - m| → β s = α s := fun s hs => hαβ s (by linarith)
  have hderiv : ∀ τ s, deriv (Γ τ) s = D τ s := fun τ s => (hΓD τ s).deriv
  have hα1 : ContDiff ℝ 1 α := hα.contDiff.of_le (by simp)
  have hβ1 : ContDiff ℝ 1 β := hβ.contDiff.of_le (by simp)
  -- the arcs of the chain
  have key : ∀ j : ℕ, j + 1 ≤ N → ∃ K : ℝ → EuclideanSpace ℝ (Fin 3),
      IsAdmissibleArc m r₁ r α T K ∧ (∀ s, ρ₂ + e ≤ |s - m| → K s = α s) ∧
      (∀ s, ‖K s - Γ (j / N) s‖ ≤ ε₁) ∧ (∀ s, ‖deriv K s - D (j / N) s‖ ≤ ν) ∧
      (∀ s s', |s - m| < r → |s' - m| < r → K s = α s' → s = s') ∧
      (1 ≤ j → ∀ s s', |s - m| < r → |s' - m| < r → β s = K s' → s = s') ∧
      Relation.ReflTransGen (IsMonotoneMove m r₁ r α T) α K := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨α, hα, fun s _ => rfl, fun s => ?_, fun s => ?_,
        fun s s' hs hs' e' => hα.injOn (hball hs) (hball hs') e', fun h0 => absurd h0 (by norm_num),
        Relation.ReflTransGen.refl⟩
      · rw [Nat.cast_zero, zero_div, hΓ0, sub_self, norm_zero]
        exact hε₁.le
      · rw [Nat.cast_zero, zero_div, ← hderiv 0 s, show Γ 0 = α from funext hΓ0, sub_self,
          norm_zero]
        exact hν0.le
    | succ j ih =>
      intro hj
      obtain ⟨K, hK, hKα, hKΓ, hKD, hKI, -, hchain⟩ := ih (by omega)
      have hτ := hτmem j (by omega)
      have hτ' := hτmem (j + 1) (by omega)
      have hττ' : |(j : ℝ) / N - ((j + 1 : ℕ) : ℝ) / N| ≤ 1 / N := by
        have e1 : ((j + 1 : ℕ) : ℝ) / N = j / N + 1 / N := by
          push_cast
          ring
        rw [e1, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
      have hK1 : ContDiff ℝ 1 K := hK.contDiff.of_le (by simp)
      obtain ⟨K', hK', hK'α, hK'Γ, hK'D, hK'Z⟩ := ArcChain.exists_generic_arc hα hρ₂
        (show ρ₂ < ρ₂ + e by linarith) (show ρ₂ + e < r₁ by rw [hedef]; linarith)
        (hΓs (((j + 1 : ℕ) : ℝ) / N)) (hΓα (((j + 1 : ℕ) : ℝ) / N)) (fun s hs => by
          rw [hderiv]
          exact hD _ hτ' s (by rw [hedef] at hs; linarith)) Y O hO hY hT ![α, β, K] (by
          intro i
          fin_cases i
          · exact hα1
          · exact hβ1
          · exact hK1) (lt_min hε₁ hν0)
      have hZ0 : ∀ s, |s - m| < ρ₂ + e → ∀ x, K' s ≠ α x := fun s hs x => hK'Z s hs 0 x
      have hZ1 : ∀ s, |s - m| < ρ₂ + e → ∀ x, K' s ≠ β x := fun s hs x => hK'Z s hs 1 x
      have hZ2 : ∀ s, |s - m| < ρ₂ + e → ∀ x, K' s ≠ K x := fun s hs x => hK'Z s hs 2 x
      have hK'D' : ∀ s, ‖deriv K' s - D (((j + 1 : ℕ) : ℝ) / N) s‖ ≤ ν := fun s => by
        rw [← hderiv]
        exact (hK'D s).trans (min_le_right _ _)
      have hK'Γ' : ∀ s, ‖K' s - Γ (((j + 1 : ℕ) : ℝ) / N) s‖ ≤ ε₁ := fun s =>
        (hK'Γ s).trans (min_le_left _ _)
      refine ⟨K', hK', hK'α, hK'Γ', hK'D', ?_, fun _ => ?_, hchain.trans
        (step K K' _ _ hτ hτ' hττ' hK hK' hKα hK'α ?_ hKΓ hKD hK'Γ' hK'D')⟩
      · intro s s' hs hs' e'
        by_cases hz : ρ₂ + e ≤ |s - m|
        · rw [hK'α s hz] at e'
          exact hα.injOn (hball hs) (hball hs') e'
        · exact absurd e' (hZ0 s (not_le.1 hz) s')
      · intro s s' hs hs' e'
        by_cases hz : ρ₂ + e ≤ |s' - m|
        · rw [hK'α s' hz, ← hβα s' hz] at e'
          exact hβ.injOn (hball hs) (hball hs') e'
        · exact absurd e'.symm (hZ1 s' (not_le.1 hz) s)
      · intro s s' hs hs' e'
        by_cases hz : ρ₂ + e ≤ |s - m|
        · rw [hK'α s hz] at e'
          exact (hKI s' s hs' hs e'.symm).symm
        · exact absurd e' (hZ2 s (not_le.1 hz) s')
  -- the last step
  obtain ⟨K, hK, hKα, hKΓ, hKD, -, hKJ, hchain⟩ := key (N₀ + 1) (by omega)
  have hτ := hτmem (N₀ + 1) (by omega)
  have hττ' : |((N₀ + 1 : ℕ) : ℝ) / N - 1| ≤ 1 / N := by
    have e1 : ((N₀ + 1 : ℕ) : ℝ) / N - 1 = -(1 / N) := by
      rw [hNcast]
      push_cast
      field_simp
      ring
    rw [e1, abs_neg, abs_of_pos (by positivity)]
  refine hchain.trans (step K β _ 1 hτ ⟨zero_le_one, le_rfl⟩ hττ' hK hβ hKα hβα
    (hKJ (by omega)) hKΓ hKD (fun s => ?_) (fun s => ?_))
  · rw [hΓ1, sub_self, norm_zero]
    exact hε₁.le
  · rw [← hderiv 1 s, show Γ 1 = β from funext hΓ1, sub_self, norm_zero]
    exact hν0.le

/-! ### The chain between two admissible arcs -/

/-- **Admissible arcs with the same ends are joined by monotone moves.**  Let `α` and `β` be
admissible arcs for the window of radius `r` about `m`, the inner radius `r₁`, the reference arc
`α` and a set `T` covered by finitely many curves of class `C¹`, and let `β` be `α` off the
window of radius `ρ < r₁`.  Then `β` is reached from `α` by a chain of monotone moves through
admissible arcs. -/
theorem exists_chain_isMonotoneMove {m ρ r₁ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r₁) (hr : r₁ < r)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hα : IsAdmissibleArc m r₁ r α T α) (hβ : IsAdmissibleArc m r₁ r α T β)
    (hαβ : ∀ s, ρ ≤ |s - m| → β s = α s) {q : ℕ} (Y : Fin q → ℝ → EuclideanSpace ℝ (Fin 3))
    (O : Fin q → Set ℝ) (hO : ∀ j, IsOpen (O j)) (hY : ∀ j, ContDiffOn ℝ 1 (Y j) (O j))
    (hT : T ⊆ ⋃ j, Y j '' O j) : Relation.ReflTransGen (IsMonotoneMove m r₁ r α T) α β := by
  obtain ⟨Γ, D, hΓc, hDc, hΓs, hΓD, hΓα, hΓ0, hΓ1, hD⟩ :=
    exists_regular_homotopy (ρ₂ := ρ + (r₁ - ρ) / 3) (ρ₄ := ρ + 2 * (r₁ - ρ) / 3) hρ
      (by linarith) (by linarith) hα.contDiff hβ.contDiff hα.deriv_ne hβ.deriv_ne hαβ
  exact reflTransGen_of_regular_homotopy (ρ₂ := ρ + (r₁ - ρ) / 3) (ρ₄ := ρ + 2 * (r₁ - ρ) / 3)
    (by linarith) (by linarith) (by linarith) hr hα hβ (fun s hs => hαβ s (by linarith)) hΓc hDc
    hΓs hΓD hΓα hΓ0 hΓ1 hD Y O hO hY hT

end Skein.Homotopy
