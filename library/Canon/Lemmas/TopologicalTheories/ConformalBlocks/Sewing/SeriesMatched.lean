/-
Functions which agree across a smoothed node, with their coefficients on the annulus.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.AnnulusLaurent
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SeriesFunctions

/-!
# Functions which agree across a smoothed node

At a parameter `z` a function on the normalisation without two small discs at the branches is a
function on the smoothed curve if its values at `ξ = w` and at `η = z / w` agree.  On the annulus
it is then given by one sequence of coefficients for each branch: the regular part at one branch
is the principal part at the other.

## Main definitions

* `FarTopology.ConformalBlocks.IsMatched`: the functions which agree across the node.
* `FarTopology.ConformalBlocks.HasBranchCoefficients`: their coefficients on the annulus.

## Main results

* `FarTopology.ConformalBlocks.IsNodalSeries.isMatched_seriesFunction`.
* `FarTopology.ConformalBlocks.IsMatched.exists_hasBranchCoefficients`.
* `FarTopology.ConformalBlocks.IsNodalSeries.hasBranchCoefficients`.
-/

open Set Filter Metric CFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  (P : InsertionData X κ) (a b : κ)

/-- The function `f` agrees across the node `ξ η = z`, is holomorphic off the points and the
small discs at the branches, and has expansions at the other points. -/
structure IsMatched (r : ℝ) (z : ℂ) (f : X → ℂ) : Prop where
  /-- Holomorphy off the points and the small discs. -/
  mdifferentiableAt : ∀ y ∉ range P.point,
    y ∉ (P.coord a).symm '' closedBall 0 (‖z‖ / (2 * r)) →
      y ∉ (P.coord b).symm '' closedBall 0 (‖z‖ / (2 * r)) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y
  /-- Expansions at the other points. -/
  expansion : ∀ i, i ≠ a → i ≠ b →
    ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero (f ∘ (P.coord i).symm)
  /-- The two sides agree. -/
  agree : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 * r → ‖z / w‖ < 2 * r →
    f ((P.coord a).symm w) = f ((P.coord b).symm (z / w))

/-- The function `f` has the coefficients `q` on the annulus between the radii `‖z‖ / ρ` and `ρ`:
at the branch `s` the regular part `q s` and the principal part given by `q (!s)`. -/
structure HasBranchCoefficients (ρ : ℝ) (z : ℂ) (f : X → ℂ) (q : Bool → ℕ → ℂ) : Prop where
  /-- Cauchy's bounds. -/
  bound : ∃ C, ∀ s n, ‖q s n‖ * ρ ^ n ≤ C
  /-- The constant terms agree. -/
  zero_eq : q false 0 = q true 0
  /-- The two series on the annulus. -/
  sums : ∀ s (w : ℂ), ‖z‖ < ρ * ‖w‖ → ‖w‖ < ρ → ∃ A B,
    HasSum (fun n => q s n * w ^ n) A ∧ HasSum (fun m => q (!s) (m + 1) * (z / w) ^ (m + 1)) B ∧
      f ((P.coord (branchPoint a b s)).symm w) = A + B

variable {P a b} {r : ℝ}

/-- A difference has the differences of the coefficients. -/
theorem HasBranchCoefficients.sub {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} {f f' : X → ℂ}
    {q q' : Bool → ℕ → ℂ} (h : HasBranchCoefficients P a b ρ z f q)
    (h' : HasBranchCoefficients P a b ρ z f' q') :
    HasBranchCoefficients P a b ρ z (f - f') (q - q') where
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    obtain ⟨C', hC'⟩ := h'.bound
    refine ⟨C + C', fun s n => le_trans ?_ (add_le_add (hC s n) (hC' s n))⟩
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hρ n)
  zero_eq := by simp only [Pi.sub_apply, h.zero_eq, h'.zero_eq]
  sums s w hw hw' := by
    obtain ⟨A, B, hA, hB, hf⟩ := h.sums s w hw hw'
    obtain ⟨A', B', hA', hB', hf'⟩ := h'.sums s w hw hw'
    refine ⟨A - A', B - B', (hA.sub hA').congr_fun fun n => ?_, (hB.sub hB').congr_fun fun m => ?_,
      ?_⟩
    · simp only [Pi.sub_apply, sub_mul]
    · simp only [Pi.sub_apply, sub_mul]
    · rw [Pi.sub_apply, hf, hf']
      ring

/-- Coefficients at the first branch give those at the second. -/
theorem HasBranchCoefficients.of_left {ρ : ℝ} (hρr : ρ < 2 * r) {z : ℂ} (hz : z ≠ 0)
    {f : X → ℂ} {q : Bool → ℕ → ℂ}
    (hagree : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 * r → ‖z / w‖ < 2 * r →
      f ((P.coord a).symm w) = f ((P.coord b).symm (z / w)))
    (hbound : ∃ C, ∀ s n, ‖q s n‖ * ρ ^ n ≤ C) (h0 : q false 0 = q true 0)
    (h : ∀ w : ℂ, ‖z‖ < ρ * ‖w‖ → ‖w‖ < ρ → ∃ A B, HasSum (fun n => q false n * w ^ n) A ∧
      HasSum (fun m => q true (m + 1) * (z / w) ^ (m + 1)) B ∧
        f ((P.coord a).symm w) = A + B) : HasBranchCoefficients P a b ρ z f q := by
  refine ⟨hbound, h0, fun s w hw hw' => ?_⟩
  cases s with
  | false => exact h w hw hw'
  | true =>
    have hw0 : w ≠ 0 := fun e => by
      rw [e, norm_zero, mul_zero] at hw
      exact absurd hw (norm_nonneg z).not_gt
    have hzw : z / (z / w) = w := by field_simp
    have h1 : ‖z / w‖ < ρ := by rwa [norm_div, div_lt_iff₀ (norm_pos_iff.2 hw0)]
    have h2 : ‖z‖ < ρ * ‖z / w‖ := by
      rw [norm_div, mul_div_assoc', lt_div_iff₀ (norm_pos_iff.2 hw0), mul_comm]
      exact mul_lt_mul_of_pos_right hw' (norm_pos_iff.2 hz)
    obtain ⟨A, B, hA, hB, hf⟩ := h (z / w) h2 h1
    rw [hzw] at hB
    refine ⟨B + q true 0, A - q false 0, ?_, ?_, ?_⟩
    · simpa using (hasSum_nat_add_iff (f := fun n => q true n * w ^ n) 1).1 hB
    · simpa using (hasSum_nat_add_iff' 1).2 hA
    · have he := hagree _ (div_ne_zero hz hw0) (h1.trans hρr) (by rw [hzw]; exact hw'.trans hρr)
      rw [hzw] at he
      rw [branchPoint, cond_true, ← he, hf, h0]
      ring

/-- A matched function has coefficients on the annulus. -/
theorem IsMatched.exists_hasBranchCoefficients (hab : a ≠ b) (hr : IsDiscRadius P r) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < 2 * r) {z : ℂ} (hz : z ≠ 0) (hzρ : ‖z‖ < ρ * ρ) {f : X → ℂ}
    (hf : IsMatched P a b r z f) : ∃ q, HasBranchCoefficients P a b ρ z f q := by
  have h12 : ‖z‖ / ρ < ρ := (div_lt_iff₀ hρ).2 hzρ
  have hz' : ‖z‖ / (2 * r) < ‖z‖ / ρ :=
    div_lt_div_of_pos_left (norm_pos_iff.2 hz) hρ hρr
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨p, q, C, hq, hp, hsum⟩ := exists_hasSum_annulus (φ := f ∘ (P.coord a).symm)
    (div_pos hzn hρ) h12 fun w hw1 hw2 => by
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((div_pos hzn hρ).trans_le hw1)
      have hw : w ∈ closedBall (0 : ℂ) (2 * r) :=
        mem_closedBall_zero_iff.2 (hw2.trans hρr.le)
      have hsmall : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) (‖z‖ / (2 * r)) →
          v ∈ closedBall (0 : ℂ) (2 * r) := fun {v} hv =>
        closedBall_subset_closedBall (((hz'.le.trans hw1).trans hw2).trans hρr.le) hv
      refine mdifferentiableAt_iff_differentiableAt.1 ((hf.mdifferentiableAt _
        (coord_symm_notMem_range hr hw hw0) ?_ ?_).comp w
        (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 a).1).mdifferentiableOn (by simp) w
          (hr.subset_target a hw)).mdifferentiableAt
            ((P.coord a).open_target.mem_nhds (hr.subset_target a hw))))
      · rintro ⟨v, hv, hvw⟩
        have he := (P.coord a).symm.injOn (hr.subset_target a (hsmall hv))
          (hr.subset_target a hw) hvw
        rw [he, mem_closedBall_zero_iff] at hv
        linarith
      · rintro ⟨v, hv, hvw⟩
        exact (hr.disjoint b a hab.symm).le_bot ⟨⟨v, hsmall hv, hvw⟩, ⟨w, hw, rfl⟩⟩
  refine ⟨fun s n => cond s (if n = 0 then q 0 else p (n - 1) / z ^ n) (q n),
    .of_left hρr hz hf.agree ⟨C, fun s n => ?_⟩ (by simp) fun w hw hw' => ?_⟩
  · cases s with
    | false => exact hq n
    | true =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hq 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [cond_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, norm_div, norm_pow]
        refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hp m) (by positivity))
          (by positivity)).trans_eq ?_
        rw [div_pow]
        field_simp
  · obtain ⟨A, B, hA, hB, hf'⟩ := hsum w (by rwa [div_lt_iff₀ hρ, mul_comm]) hw'
    refine ⟨A, B, hA, hB.congr_fun fun m => ?_, hf'⟩
    simp only [cond_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, div_pow, inv_pow]
    field_simp

namespace IsNodalSeries

variable [Finite κ] {S : ℝ} {u : ℕ → markedFunctions P} (h : IsNodalSeries P a b r S u)
  (hr : IsDiscRadius P r) (hS : 0 ≤ S) {z : ℂ}
include h hr hS

omit [Finite κ] in
/-- The coefficients of the sum at a branch, and their bound. -/
theorem exists_norm_branchSum_le (hzS : ‖z‖ * S < 1) :
    ∃ C, ∀ s (n : ℕ), ‖∑' k, z ^ k * (expansionHom P (u k) (branchPoint a b s)).coeff n‖ *
      (2 * r) ^ n ≤ C := by
  obtain ⟨A, hA⟩ := h.exists_norm_coeff_le hr
  refine ⟨A * (1 - ‖z‖ * S)⁻¹, fun s n => ?_⟩
  rw [← le_div_iff₀ (pow_pos (by linarith [hr.pos]) n)]
  refine tsum_of_norm_bounded (g := fun k => A / (2 * r) ^ n * (‖z‖ * S) ^ k) ?_ fun k => ?_
  · rw [mul_div_right_comm]
    exact (hasSum_geometric_of_lt_one (by positivity) hzS).mul_left _
  · rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (hA k _ _) (by positivity)).trans_eq ?_
    rw [zpow_neg, zpow_natCast, mul_pow]
    ring

/-- The sum of a series across a node is matched. -/
theorem isMatched_seriesFunction (hzS : ‖z‖ * S < 1) (hz : z ≠ 0) :
    IsMatched P a b r z (seriesFunction P u z) where
  mdifferentiableAt _ hy hya hyb := h.mdifferentiableAt_seriesFunction hr hS hzS hy hya hyb
  expansion _ hia hib := ⟨_, h.isExpansionAtZero_expansionSum hr hS hzS hia hib⟩
  agree _ hw hw1 hw2 := h.seriesFunction_coord_symm hr hS hzS hz hw hw1 hw2

omit [Finite κ] in
/-- **The coefficients of the sum on the annulus** are the sums of the coefficients. -/
theorem hasBranchCoefficients (hzS : ‖z‖ * S < 1) (hz : z ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ρ < 2 * r) :
    HasBranchCoefficients P a b ρ z (seriesFunction P u z)
      fun s n => ∑' k, z ^ k * (expansionHom P (u k) (branchPoint a b s)).coeff n := by
  obtain ⟨C, hC⟩ := h.exists_norm_branchSum_le hr hS hzS
  refine .of_left hρr hz (fun w hw h1 h2 => h.seriesFunction_coord_symm hr hS hzS hz hw h1 h2)
    ⟨C, fun s n => le_trans ?_ (hC s n)⟩ ?_ fun w hw hw' => ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρr.le n) (norm_nonneg _)
  · refine tsum_congr fun k => ?_
    have := h.matching k k
    rw [sub_self] at this
    simp [branchPoint, this]
  have hw0 : w ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at hw
    exact absurd hw (norm_nonneg z).not_gt
  have h1 : ‖w‖ < 2 * r := hw'.trans hρr
  have h2 : ‖z / w‖ < 2 * r := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hw0)]
    exact hw.trans (mul_lt_mul_of_pos_right hρr (norm_pos_iff.2 hw0))
  obtain ⟨A, hA⟩ := h.exists_norm_coeff_le hr
  have h2r : (0 : ℝ) < 2 * r := by linarith [hr.pos]
  have hpow : ∀ {i k : ℕ}, k ≤ i → (2 * r) ^ (-((i : ℤ) - k)) = (2 * r)⁻¹ ^ (i - k) :=
    fun {_ _} hki => by rw [inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_sub hki]
  have htot := (differentiableOn_annulusSeries (a := annulusCoeff P u a) (B := A)
    (ρ := (2 * r)⁻¹) (S := S) (fun i k hki => (hA k a _).trans_eq (by rw [hpow hki]; ring))
    (fun i k hik => by
      refine (le_of_eq (congrArg norm (h.matching i k))).trans ((hA i b _).trans_eq ?_)
      rw [hpow hik]
      ring) (by positivity) hS (z := z) (by rwa [mul_comm])).2 w hw0
        (by rwa [inv_mul_lt_iff₀ h2r, mul_one]) (by rwa [inv_mul_lt_iff₀ h2r, mul_one])
  rw [((h.annulus hr hS hzS).2 w hw0 h1 h2).1]
  set f : ℕ × ℕ → ℂ := fun p => annulusCoeff P u a p.1 p.2 * w ^ p.1 * (z / w) ^ p.2
  -- the terms below and above the diagonal
  let e : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ :=
    { toFun := Sum.elim (fun p => (p.1 + p.2, p.2)) fun p => (p.2, p.2 + p.1 + 1)
      invFun := fun p => if p.2 ≤ p.1 then .inl (p.1 - p.2, p.2) else .inr (p.2 - p.1 - 1, p.1)
      left_inv := by
        rintro (⟨x, y⟩ | ⟨x, y⟩)
        · simp
        · exact (if_neg (show ¬y + x + 1 ≤ y by omega)).trans
            (congrArg Sum.inr (Prod.ext (show y + x + 1 - y - 1 = x by omega) rfl))
      right_inv := fun p => by
        by_cases hp : p.2 ≤ p.1
        · simp only [if_pos hp, Sum.elim_inl]
          exact Prod.ext (by simp only; omega) rfl
        · simp only [if_neg hp, Sum.elim_inr]
          exact Prod.ext rfl (by simp only; omega) }
  have hfs : Summable (f ∘ e) := (e.hasSum_iff.2 htot).summable
  have hl : Summable fun p => f (e (.inl p)) := hfs.comp_injective Sum.inl_injective
  have hu : Summable fun p => f (e (.inr p)) := hfs.comp_injective Sum.inr_injective
  refine ⟨∑' p, f (e (.inl p)), ∑' p, f (e (.inr p)), hl.hasSum.prod_fiberwise fun n => ?_,
    hu.hasSum.prod_fiberwise fun m => ?_,
    htot.unique (e.hasSum_iff.1 (HasSum.sum hl.hasSum hu.hasSum))⟩
  · have hterm : (fun k => f (e (.inl (n, k)))) =
        fun k => z ^ k * (expansionHom P (u k) a).coeff n * w ^ n := funext fun k => by
      simp only [e, f, Equiv.coe_fn_mk, Sum.elim_inl, annulusCoeff, Nat.cast_add,
        add_sub_cancel_right]
      rw [pow_add, div_pow]
      field_simp
    have := (hl.prod_factor n).hasSum
    rw [hterm, tsum_mul_right] at this
    rw [hterm]
    simpa [branchPoint] using this
  · have hterm : (fun i => f (e (.inr (m, i)))) =
        fun i => z ^ i * (expansionHom P (u i) b).coeff ((m + 1 : ℕ) : ℤ) * (z / w) ^ (m + 1) :=
      funext fun i => by
        simp only [e, f, Equiv.coe_fn_mk, Sum.elim_inr, annulusCoeff]
        rw [h.matching i (i + m + 1), show ((i + m + 1 : ℕ) : ℤ) - i = ((m + 1 : ℕ) : ℤ) by
          push_cast; ring, show i + m + 1 = i + (m + 1) by ring, pow_add, div_pow z w i]
        field_simp
    have := (hu.prod_factor m).hasSum
    rw [hterm, tsum_mul_right] at this
    rw [hterm]
    simpa [branchPoint] using this

end IsNodalSeries

end FarTopology.ConformalBlocks

end
