/-
Sums of branch functions with given principal parts at the two branches.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SeriesMatched

/-!
# Sums of branch functions

With the branch functions `g`, coefficients `q` on the annulus prescribe principal parts
`q (!s) k (z / w) ^ k` at each branch `s`.  The sum of the functions `z ^ k q (!s) k g s k` has
these principal parts, regular parts which are small with `z`, and is holomorphic elsewhere.

## Main definitions

* `FarTopology.ConformalBlocks.branchSum`, with its `branchRegular` parts.

## Main results

* `FarTopology.ConformalBlocks.hasSum_branchSum`.
* `FarTopology.ConformalBlocks.norm_branchRegular_le`.
* `FarTopology.ConformalBlocks.mdifferentiableAt_branchSum`.
-/

open Set Filter Metric CFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  {P : InsertionData X κ} (a b : κ) (g : Bool → ℕ → markedFunctions P) (q : Bool → ℕ → ℂ) (z : ℂ)

/-- The term of order `k` at the branch `s`. -/
def polarTerm (s : Bool) (k : ℕ) : markedFunctions P :=
  if k = 0 then 0 else q (!s) k • g s k

/-- The sum of the branch functions with the principal parts given by `q`. -/
def branchSum (y : X) : ℂ :=
  ∑ s, seriesFunction P (polarTerm g q s) z y

/-- The regular part at the branch `s` of the sum. -/
def branchRegular (s : Bool) (n : ℕ) : ℂ :=
  ∑ s', ∑' k, z ^ k * (expansionHom P (polarTerm g q s' k) (branchPoint a b s)).coeff n

variable {a b g q z} {r ρ M R C : ℝ} {n₀ : ℕ}
  (hg : ∀ s N, 1 ≤ N →
    (∀ s', ∀ j ≤ (0 : ℤ), (expansionHom P (g s N) (branchPoint a b s')).coeff j =
      if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
    (∀ i, i ≠ a → i ≠ b → ∀ j < -(n₀ : ℤ), (expansionHom P (g s N) i).coeff j = 0) ∧
    ∀ y ∈ discExterior P r, ‖(g s N).1 y‖ ≤ M * R ^ N)
  (hM : 0 ≤ M) (hR : 0 ≤ R) (hρ : 0 < ρ) (hC : ∀ s n, ‖q s n‖ * ρ ^ n ≤ C)
include hg hM hR hρ hC

/-- The terms grow at most geometrically. -/
theorem norm_polarTerm_le (s : Bool) (k : ℕ) {y : X} (hy : y ∈ discExterior P r) :
    ‖(polarTerm g q s k).1 y‖ ≤ C * M * (R / ρ) ^ k := by
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ ‖q s 0‖ * ρ ^ 0).trans (hC s 0)
  rw [polarTerm]
  split_ifs with hk
  · rw [Submodule.coe_zero, Pi.zero_apply, norm_zero]
    positivity
  · rw [Submodule.coe_smul, Pi.smul_apply, norm_smul]
    refine (mul_le_mul ((le_div_iff₀ (pow_pos hρ k)).2 (hC (!s) k))
      ((hg s k (Nat.one_le_iff_ne_zero.2 hk)).2.2 y hy) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [div_pow]
    field_simp

variable (hr : IsDiscRadius P r)
include hr

/-- So do their coefficients. -/
theorem norm_coeff_polarTerm_le (s : Bool) (k : ℕ) (i : κ) (j : ℤ) :
    ‖(expansionHom P (polarTerm g q s k) i).coeff j‖ ≤
      C * M * (R / ρ) ^ k * (2 * r) ^ (-j) :=
  norm_coeff_expansionHom_le hr (fun _ hy => norm_polarTerm_le hg hM hR hρ hC s k hy)
    (by linarith [hr.pos]) le_rfl i j

variable (hzR : ‖z‖ * (R / ρ) < 1)
include hzR

/-- The regular parts are small with the parameter. -/
theorem norm_branchRegular_le (s : Bool) (n : ℕ) :
    ‖branchRegular a b g q z s n‖ * (2 * r) ^ n ≤
      2 * (C * M * ((1 - ‖z‖ * (R / ρ))⁻¹ - 1)) := by
  have h2r : 0 < (2 * r) ^ n := pow_pos (by linarith [hr.pos]) n
  rw [← le_div_iff₀ h2r, branchRegular, Fintype.sum_bool, mul_div_assoc, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    refine tsum_of_norm_bounded (g := fun k : ℕ => C * M *
      ((‖z‖ * (R / ρ)) ^ k - if k = 0 then 1 else 0) / (2 * r) ^ n)
      ((((hasSum_geometric_of_lt_one (by positivity) hzR).sub
        (hasSum_ite_eq 0 1)).mul_left (C * M)).div_const _) fun k => ?_
  all_goals
    rcases eq_or_ne k 0 with rfl | hk
    · simp [polarTerm]
    · rw [if_neg hk, sub_zero, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (norm_coeff_polarTerm_le hg hM hR hρ hC hr _ _ _ _)
        (by positivity)).trans_eq ?_
      rw [zpow_neg, zpow_natCast, mul_pow]
      ring

/-- **The sum on the annulus at a branch**: the prescribed principal part and the regular part. -/
theorem hasSum_branchSum (s : Bool) {w : ℂ} (hw : ‖z‖ < ρ * ‖w‖) (hw' : ‖w‖ < 2 * r) :
    ∃ E B, HasSum (fun n => branchRegular a b g q z s n * w ^ n) E ∧
      HasSum (fun m => q (!s) (m + 1) * (z / w) ^ (m + 1)) B ∧
        branchSum g q z ((P.coord (branchPoint a b s)).symm w) = E + B := by
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ ‖q s 0‖ * ρ ^ 0).trans (hC s 0)
  have hw0 : w ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at hw
    exact absurd hw (norm_nonneg z).not_gt
  have h2r : (0 : ℝ) < 2 * r := by linarith [hr.pos]
  let pc : Bool → ℕ → ℂ := fun s' k => if s' = s ∧ k ≠ 0 then q (!s) k else 0
  have key : ∀ s', ∃ E B, HasSum (fun n : ℕ => (∑' k, z ^ k *
      (expansionHom P (polarTerm g q s' k) (branchPoint a b s)).coeff n) * w ^ n) E ∧
      HasSum (fun k => pc s' k * (z / w) ^ k) B ∧
        seriesFunction P (polarTerm g q s') z ((P.coord (branchPoint a b s)).symm w) = E + B := by
    intro s'
    let cs : ℕ → LaurentSeries ℂ := fun k =>
      expansionHom P (polarTerm g q s' k) (branchPoint a b s) -
        HahnSeries.single (-(k : ℤ)) (pc s' k)
    have hcs : ∀ k (j : ℤ), (cs k).coeff j = if j < 0 then 0 else
        (expansionHom P (polarTerm g q s' k) (branchPoint a b s)).coeff j := by
      intro k j
      rw [HahnSeries.coeff_sub]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [polarTerm, pc]
      rw [polarTerm, if_neg hk, map_smul, Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul,
        HahnSeries.coeff_single]
      by_cases hj : j < 0
      · rw [if_pos hj, (hg s' k (Nat.one_le_iff_ne_zero.2 hk)).1 s j hj.le]
        by_cases hjk : j = -(k : ℤ)
        · simp only [pc, hjk, if_true, hk, ne_eq, not_false_eq_true, and_true, eq_comm (a := s)]
          split_ifs with hs
          · subst hs; simp
          · simp
        · simp [hjk]
      · rw [if_neg hj, if_neg (by omega), sub_zero]
    obtain ⟨hsF, hsum⟩ := hasSum_tsum_expansion (cs := cs) (A := C * M) (S := R / ρ) (N := 0)
      (Fs := fun k v => (polarTerm g q s' k).1 ((P.coord (branchPoint a b s)).symm v) -
        pc s' k * v ^ (-(k : ℤ))) h2r (by positivity) (fun k j hj => by rw [hcs, if_pos hj])
      (fun k j => by
        rw [hcs]
        split_ifs with hj
        · rw [norm_zero]
          positivity
        · exact norm_coeff_polarTerm_le hg hM hR hρ hC hr s' k _ j)
      (fun k v hv hv0 => by
        refine ((hasSum_expansionHom hr (polarTerm g q s' k) _ hv hv0).sub
          (hasSum_ite_eq (-(k : ℤ)) (pc s' k * v ^ (-(k : ℤ))))).congr_fun fun j => ?_
        simp only [cs, HahnSeries.coeff_sub, HahnSeries.coeff_single, sub_mul]
        split_ifs with hj
        · rw [hj]
        · rw [zero_mul])
      hzR (mem_ball_zero_iff.2 hw') hw0
    have hpc : Summable fun k => pc s' k * (z / w) ^ k := by
      refine Summable.of_norm_bounded (g := fun k => C * (‖z‖ / (ρ * ‖w‖)) ^ k)
        ((summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 hw)
          ).mul_left C) fun k => ?_
      have hle : ‖pc s' k‖ ≤ C / ρ ^ k := by
        simp only [pc]
        split_ifs
        · exact (le_div_iff₀ (pow_pos hρ k)).2 (hC _ k)
        · rw [norm_zero]
          positivity
      rw [norm_mul, norm_pow, norm_div]
      refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
      rw [div_pow, div_pow, mul_pow]
      field_simp
    refine ⟨∑' k, z ^ k * ((polarTerm g q s' k).1 ((P.coord (branchPoint a b s)).symm w) -
      pc s' k * w ^ (-(k : ℤ))), ∑' k, pc s' k * (z / w) ^ k, ?_, hpc.hasSum, ?_⟩
    · refine (((Nat.cast_injective (R := ℤ)).hasSum_iff fun j hj => ?_).2 hsum).congr_fun
        fun n => ?_
      · have hj0 : j < 0 := lt_of_not_ge fun hle => hj ⟨j.toNat, Int.toNat_of_nonneg hle⟩
        simp [hcs, hj0]
      · simp only [Function.comp_apply, hcs, if_neg (not_lt.2 (Int.natCast_nonneg n)),
          zpow_natCast]
    · rw [seriesFunction, ← hsF.tsum_add hpc]
      refine tsum_congr fun k => ?_
      rw [zpow_neg, zpow_natCast, div_pow]
      field_simp
      ring
  choose E B hE hB heq using key
  refine ⟨∑ s', E s', ∑ s', B s', ?_, ?_, ?_⟩
  · simp only [branchRegular, Finset.sum_mul]
    exact hasSum_sum fun s' _ => hE s'
  · have h : ∑ s', B s' = B s := Fintype.sum_eq_single s fun s' hs' =>
      ((hB s').congr_fun (g := fun _ => (0 : ℂ)) fun k => by simp [pc, hs']).unique hasSum_zero
    rw [h]
    have h1 := (hasSum_nat_add_iff' 1).2 (hB s)
    simpa [pc] using h1
  · simp only [branchSum, heq, Finset.sum_add_distrib]

/-- At a point other than the branches the sum has an expansion. -/
theorem exists_expansion_branchSum {i : κ} (hia : i ≠ a) (hib : i ≠ b) :
    ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero (branchSum g q z ∘ (P.coord i).symm) := by
  have key : ∀ s, ∃ c : LaurentSeries ℂ,
      c.IsExpansionAtZero (seriesFunction P (polarTerm g q s) z ∘ (P.coord i).symm) := by
    intro s
    have hN : ∀ k, ∀ j < -(n₀ : ℤ), (expansionHom P (polarTerm g q s k) i).coeff j = 0 := by
      intro k j hj
      rcases eq_or_ne k 0 with rfl | hk
      · simp [polarTerm]
      · rw [polarTerm, if_neg hk, map_smul, Pi.smul_apply, HahnSeries.coeff_smul,
          (hg s k (Nat.one_le_iff_ne_zero.2 hk)).2.1 i hia hib j hj, smul_zero]
    refine ⟨HahnSeries.ofSuppBddBelow
      (fun j => ∑' k, z ^ k * (expansionHom P (polarTerm g q s k) i).coeff j)
      ⟨-(n₀ : ℤ), fun j hj => le_of_not_gt fun hlt => hj (by simp [hN _ j hlt])⟩, ?_⟩
    have h2r : (0 : ℝ) < 2 * r := by linarith [hr.pos]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) h2r), self_mem_nhdsWithin]
      with w hw hw0
    exact (hasSum_tsum_expansion (cs := fun k => expansionHom P (polarTerm g q s k) i)
      (Fs := fun k v => (polarTerm g q s k).1 ((P.coord i).symm v)) (A := C * M) (S := R / ρ)
      h2r (by positivity) hN (fun k j => norm_coeff_polarTerm_le hg hM hR hρ hC hr s k i j)
      (fun k v hv hv0 => hasSum_expansionHom hr _ i hv hv0) hzR hw hw0).2
  choose c hc using key
  refine ⟨c false + c true, ((hc false).add_series (hc true)).of_eventuallyEq
    (.of_forall fun w => ?_)⟩
  simp [branchSum, add_comm]

/-- **The sum is holomorphic off the points and the discs at the branches.** -/
theorem mdifferentiableAt_branchSum [Finite κ] {y : X} (hy : y ∉ range P.point)
    (hy' : ∀ s, y ∉ (P.coord (branchPoint a b s)).symm '' closedBall 0 r) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (branchSum g q z) y := by
  have key : ∀ s, ∃ V ∈ 𝓝 y, ∃ B, ∀ y' ∈ V, ∀ k,
      ‖(polarTerm g q s k).1 y'‖ ≤ B * (R / ρ) ^ k := by
    intro s
    by_cases hd : ∃ i, i ≠ a ∧ i ≠ b ∧ y ∈ (P.coord i).symm '' ball 0 (2 * r)
    · obtain ⟨i, hia, hib, w, hw, rfl⟩ := hd
      have h2r : (0 : ℝ) < 2 * r := by linarith [hr.pos]
      have hw0 : w ≠ 0 := fun e => hy ⟨i, by rw [e, coord_symm_zero]⟩
      obtain ⟨U, hU, B, hB⟩ := exists_norm_le_of_expansion (N := -(n₀ : ℤ)) (A := C * M)
        (S := R / ρ) (cs := fun k => expansionHom P (polarTerm g q s k) i)
        (Fs := fun k v => (polarTerm g q s k).1 ((P.coord i).symm v)) h2r
        (fun k j hj => by
          rcases eq_or_ne k 0 with rfl | hk
          · simp [polarTerm]
          · rw [polarTerm, if_neg hk, map_smul, Pi.smul_apply, HahnSeries.coeff_smul,
              (hg s k (Nat.one_le_iff_ne_zero.2 hk)).2.1 i hia hib j hj, smul_zero])
        (fun k j => norm_coeff_polarTerm_le hg hM hR hρ hC hr s k i j)
        (fun k v hv hv0 => hasSum_expansionHom hr _ i hv hv0) hw hw0
      refine ⟨(P.coord i).symm '' (U ∩ ball 0 (2 * r)), (P.coord i).symm.image_mem_nhds
        (hr.subset_target i (ball_subset_closedBall hw))
        (inter_mem hU (isOpen_ball.mem_nhds hw)), B, ?_⟩
      rintro _ ⟨v, hv, rfl⟩ k
      exact hB v hv.1 k
    · refine ⟨(⋃ i, (P.coord i).symm '' closedBall 0 r)ᶜ, ?_, C * M, fun y' hy'' k =>
        norm_polarTerm_le hg hM hR hρ hC s k fun hmem => hy'' ?_⟩
      · refine ((isClosed_iUnion_of_finite fun i =>
          ((isCompact_closedBall _ _).image_of_continuousOn
            ((P.coord i).continuousOn_symm.mono
              ((closedBall_subset_closedBall (by linarith [hr.pos])).trans
                (hr.subset_target i)))).isClosed).isOpen_compl).mem_nhds fun hmem => ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        rcases eq_or_ne i a with rfl | hia
        · exact hy' false hi
        rcases eq_or_ne i b with rfl | hib
        · exact hy' true hi
        exact hd ⟨i, hia, hib, image_mono (closedBall_subset_ball (by linarith [hr.pos])) hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        exact mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩
  have h : branchSum g q z =
      seriesFunction P (polarTerm g q false) z + seriesFunction P (polarTerm g q true) z :=
    funext fun y => by simp [branchSum, add_comm]
  rw [h]
  obtain ⟨V₁, hV₁, B₁, hB₁⟩ := key false
  obtain ⟨V₂, hV₂, B₂, hB₂⟩ := key true
  exact (mdifferentiableAt_of_bound (by positivity) hzR hy hV₁ hB₁).add
    (mdifferentiableAt_of_bound (by positivity) hzR hy hV₂ hB₂)

end FarTopology.ConformalBlocks

end
