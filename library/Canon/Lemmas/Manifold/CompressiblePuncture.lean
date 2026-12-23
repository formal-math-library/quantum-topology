/-
A compact manifold less a point can be moved into a compact part.
-/
import Canon.Lemmas.Manifold.ChartExtension
import Canon.Lemmas.Manifold.Compressible
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The complement of a point is compressible

A radial push in a chart moves the complement of a point in a compact manifold off a neighbourhood
of the point.

## Main results

* `Manifold.exists_push_compl_singleton`: the push.
* `Manifold.isCompressible_compl_singleton`: the complement of a point is compressible.
-/

open Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The push away from the centre of a bump function, by an amount that grows from `0` at the time
`0` to `a` times the bump function at the time `1`. -/
def bumpPush {c : E} (b : ContDiffBump c) (a : ℝ) (q : ℝ × E) : E :=
  c + (1 + Real.smoothTransition q.1 * b q.2 * a / ‖q.2 - c‖) • (q.2 - c)

/-- The push moves every point away from the centre. -/
theorem norm_bumpPush_sub {c : E} (b : ContDiffBump c) {a : ℝ} (ha : 0 ≤ a) {q : ℝ × E}
    (hq : q.2 ≠ c) :
    ‖bumpPush b a q - c‖ = ‖q.2 - c‖ + Real.smoothTransition q.1 * b q.2 * a := by
  have h0 : 0 < ‖q.2 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
  have h1 : 0 ≤ Real.smoothTransition q.1 * b q.2 * a :=
    mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) b.nonneg) ha
  rw [bumpPush, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), add_mul,
    one_mul, div_mul_cancel₀ _ h0.ne']

/-- The push is smooth off the centre. -/
theorem contDiffAt_bumpPush {c : E} (b : ContDiffBump c) (a : ℝ) {q : ℝ × E} (hq : q.2 ≠ c) :
    ContDiffAt ℝ ∞ (bumpPush b a) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E => q.2 - c) q := contDiffAt_snd.sub contDiffAt_const
  refine contDiffAt_const.add ((contDiffAt_const.add (ContDiffAt.div ?_
    (h1.norm ℝ (sub_ne_zero.2 hq)) (norm_ne_zero_iff.2 (sub_ne_zero.2 hq)))).smul h1)
  exact ((Real.smoothTransition.contDiff.contDiffAt.comp q contDiffAt_fst).mul
    (b.contDiff.contDiffAt.comp q contDiffAt_snd)).mul contDiffAt_const

/-- The push fixes the points where the bump function vanishes. -/
theorem bumpPush_of_notMem {c : E} (b : ContDiffBump c) (a t : ℝ) {y : E}
    (hy : y ∉ ball c b.rOut) : bumpPush b a (t, y) = y := by
  rw [bumpPush, b.zero_of_le_dist (not_lt.1 hy)]
  simp

/-- At the time `0` nothing has moved. -/
theorem bumpPush_zero {c : E} (b : ContDiffBump c) (a : ℝ) (y : E) : bumpPush b a (0, y) = y := by
  simp [bumpPush]

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A manifold less a point can be moved off a neighbourhood of the point. -/
theorem exists_push_compl_singleton (p : M) : ∃ R : ℝ × M → M, ∃ V ∈ 𝓝 p,
    (∀ q : ℝ × M, q.2 ≠ p → R q ≠ p ∧ ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ R q) ∧
      ∀ x ≠ p, R (0, x) = x ∧ R (1, x) ∉ V := by
  set φ := extChartAt I p
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := I) p).mem_nhds (mem_extChartAt_target p))
  let b : ContDiffBump (φ p) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set g := bumpPush b (ε / 2) with hg
  have hK : IsClosed (φ.symm '' closedBall (φ p) ε) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono hball)).isClosed
  have hφ : ∀ {x}, x ∈ φ.source → x ≠ p → φ x ≠ φ p := fun hx h h' =>
    h (φ.injOn hx (mem_extChartAt_source p) h')
  have hbt : ∀ q : ℝ × E, Real.smoothTransition q.1 * b q.2 * (ε / 2) ≤ ε / 2 := fun q => by
    have := mul_le_one₀ (Real.smoothTransition.le_one q.1) b.nonneg (b.le_one (x := q.2))
    nlinarith
  have hid : ∀ t y, y ∉ closedBall (φ p) ε → g (t, y) = y := fun t y hy =>
    bumpPush_of_notMem b _ t fun h => hy (ball_subset_closedBall (ball_subset_ball (by
      show ε / 2 ≤ ε
      linarith) h))
  have hmap : ∀ q : ℝ × E, q.2 ≠ φ p → q.2 ∈ closedBall (φ p) ε →
      g q ∈ closedBall (φ p) ε ∧ g q ≠ φ p := by
    intro q hq hq'
    have h0 : 0 < ‖q.2 - φ p‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
    have h1 := norm_bumpPush_sub b (half_pos hε).le hq
    have h2 : 0 ≤ Real.smoothTransition q.1 * b q.2 * (ε / 2) :=
      mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) b.nonneg) (half_pos hε).le
    refine ⟨?_, fun h => ?_⟩
    · by_cases h : q.2 ∈ ball (φ p) (ε / 2)
      · rw [mem_closedBall_iff_norm, hg, h1]
        linarith [mem_ball_iff_norm.1 h, hbt q]
      · rwa [show g q = q.2 from bumpPush_of_notMem b _ q.1 h]
    · rw [← hg, h, sub_self, norm_zero] at h1
      linarith
  refine ⟨fun q => chartExtend I p (closedBall (φ p) ε) (fun y => g (q.1, y)) q.2,
    φ.source ∩ φ ⁻¹' ball (φ p) (ε / 4), ?_, fun q hq => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · exact Filter.inter_mem (extChartAt_source_mem_nhds p) (continuousAt_extChartAt p
      (ball_mem_nhds _ (by positivity)))
  · show chartExtend I p _ _ _ ≠ p
    unfold chartExtend
    split_ifs with h
    · intro h'
      obtain ⟨h1, h2⟩ := hmap (q.1, φ q.2) (hφ h.1 hq) h.2
      exact h2 (by rw [← φ.right_inv (hball h1), h'])
    · exact hq
  · by_cases hx : q.2 ∈ φ.source
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (fun q : ℝ × M => (q.1, φ q.2)) q :=
        contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt' (by
          rwa [extChartAt_source] at hx)).comp q contMDiffAt_snd)
      have h2 := (contDiffAt_bumpPush b (ε / 2) (q := (q.1, φ q.2)) (hφ hx hq)).contMDiffAt.comp q
        h1
      have h3 : g (q.1, φ q.2) ∈ φ.target := by
        by_cases h : φ q.2 ∈ closedBall (φ p) ε
        · exact hball (hmap (q.1, φ q.2) (hφ hx hq) h).1
        · rw [hid _ _ h]
          exact φ.map_source hx
      refine (((contMDiffOn_extChartAt_symm p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds h3)).comp q h2).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_extChartAt_source (I := I) p).preimage continuous_snd).mem_nhds hx]
        with q' hq'
      exact chartExtend_of_mem_source (hid q'.1) hq'
    · have hx' : q.2 ∉ φ.symm '' closedBall (φ p) ε := by
        rintro ⟨y, hy, hyx⟩
        exact hx (hyx ▸ φ.map_target (hball hy))
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds hx'] with q' hq'
      exact chartExtend_of_notMem hq'
  · show chartExtend I p _ _ _ = x
    unfold chartExtend
    split_ifs with h
    · exact (congrArg φ.symm (bumpPush_zero b _ _)).trans (φ.left_inv h.1)
    · rfl
  · show chartExtend I p _ _ _ ∉ _
    unfold chartExtend
    split_ifs with h
    · rintro ⟨-, h'⟩
      rw [mem_preimage, φ.right_inv (hball (hmap (1, φ x) (hφ h.1 hx) h.2).1), mem_ball_iff_norm,
        hg, norm_bumpPush_sub b (half_pos hε).le (hφ h.1 hx), Real.smoothTransition.one,
        one_mul] at h'
      by_cases h1 : φ x ∈ closedBall (φ p) (ε / 4)
      · rw [b.one_of_mem_closedBall h1] at h'
        linarith [norm_nonneg (φ x - φ p)]
      · have := b.nonneg (x := φ x)
        exact h1 (mem_closedBall_iff_norm.2 (by nlinarith))
    · exact fun h' => h ⟨h'.1, closedBall_subset_closedBall (by linarith)
        (ball_subset_closedBall h'.2)⟩

/-- The complement of a point in a compact manifold is compressible. -/
instance isCompressible_compl_singleton [CompactSpace M] (p : M) :
    IsCompressible I (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens M) := by
  obtain ⟨R, V, hV, hR, h01⟩ := exists_push_compl_singleton (I := I) p
  set U : Opens M := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  let F : ℝ × U → U := fun q => ⟨R (q.1, q.2), (hR (q.1, q.2) q.2.2).1⟩
  have hF : Continuous F := (continuous_iff_continuousAt.2 fun q =>
    (hR (q.1, q.2) q.2.2).2.continuousAt.comp (f := fun q : ℝ × U => (q.1, (q.2 : M)))
      (by fun_prop)).subtype_mk _
  have hF0 : ∀ x, F (0, x) = x := fun x => Subtype.ext (h01 x x.2).1
  refine ⟨⟨fun x => F (1, x), hF.comp (by fun_prop)⟩, Subtype.val ⁻¹' (interior V)ᶜ, ?_,
    ⟨⟨⟨fun q => F (q.1, q.2), hF.comp (f := fun q : unitInterval × U => ((q.1 : ℝ), q.2))
      (by fun_prop)⟩, hF0, fun x => rfl⟩⟩, ?_, fun x h => (h01 x x.2).2 (interior_subset h)⟩
  · rw [← ContMDiff.subtypeVal_comp_iff]
    exact fun x => ContMDiffAt.comp (f := fun x : U => ((1 : ℝ), (x : M))) x (hR (1, x) x.2).2
      (contMDiffAt_const.prodMk contMDiff_subtype_val.contMDiffAt)
  · refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2
      isOpen_interior.isClosed_compl.isCompact
    rw [Subtype.range_coe]
    exact compl_subset_compl.2 (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hV))

end Manifold
