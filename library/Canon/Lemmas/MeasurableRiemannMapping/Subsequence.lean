/-
Subsequences of normalised quasiconformal diffeomorphisms.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Distortion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Normal families of normalised maps

A sequence of maps of the plane bounded and equicontinuous on every disc has a subsequence
converging uniformly on every disc, by a diagonal argument on a dense sequence of points.  For
normalised quasiconformal diffeomorphisms of one dilatation this holds of the maps and their
inverses, so the limit is a homeomorphism fixing `0` and `1`.

## Main results

* `MeasurableRiemann.exists_subseq_tendstoUniformlyOn`: the diagonal argument.
* `MeasurableRiemann.exists_subseq_tendsto_homeomorph`: the limit homeomorphism.
-/

open Complex Set Function Metric Filter Topology TopologicalSpace

noncomputable section

namespace MeasurableRiemann

/-- A sequence bounded and equicontinuous on discs has a subsequence converging uniformly on
discs to a continuous map. -/
theorem exists_subseq_tendstoUniformlyOn {G : ℕ → ℂ → ℂ}
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖G n z‖ ≤ M)
    (heq : ∀ R : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ n z w, ‖z‖ ≤ R → ‖z - w‖ ≤ δ → ‖G n z - G n w‖ ≤ ε) :
    ∃ (f : ℂ → ℂ) (φ : ℕ → ℕ), Continuous f ∧ StrictMono φ ∧
      ∀ R, TendstoUniformlyOn (fun n => G (φ n)) f atTop (closedBall 0 R) := by
  set q := denseSeq ℂ
  have hq : DenseRange q := denseRange_denseSeq ℂ
  choose M hM using fun j => hbd ‖q j‖
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (M j))
    |>.tendsto_subseq (x := fun n j => G n (q j))
      fun n j _ => mem_closedBall_zero_iff.2 (hM j n (q j) le_rfl)
  rw [tendsto_pi_nhds] at ha
  have hcs : ∀ z, ∃ l, Tendsto (fun n => G (φ n) z) atTop (𝓝 l) := fun z => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, hδe⟩ := heq ‖z‖ (ε / 4) (by positivity)
    obtain ⟨j, hj⟩ := hq.exists_dist_lt z hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (ha j).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hzj : ‖z - q j‖ ≤ δ := by rw [← dist_eq_norm]; exact hj.le
    have h1 : dist (G (φ m) z) (G (φ m) (q j)) ≤ ε / 4 :=
      dist_eq_norm (G (φ m) z) _ ▸ hδe (φ m) z _ le_rfl hzj
    have h2 : dist (G (φ n) z) (G (φ n) (q j)) ≤ ε / 4 :=
      dist_eq_norm (G (φ n) z) _ ▸ hδe (φ n) z _ le_rfl hzj
    have h3 : dist (G (φ m) (q j)) (G (φ n) (q j)) < ε / 4 := hN m hm n hn
    linarith [dist_triangle4_right (G (φ m) z) (G (φ n) z) (G (φ m) (q j)) (G (φ n) (q j))]
  choose f hf using hcs
  have hfe : ∀ {R ε δ : ℝ},
      (∀ n z w, ‖z‖ ≤ R → ‖z - w‖ ≤ δ → ‖G n z - G n w‖ ≤ ε) →
      ∀ z w, ‖z‖ ≤ R → ‖z - w‖ ≤ δ → ‖f z - f w‖ ≤ ε := fun h z w hz hzw =>
    le_of_tendsto ((hf z).sub (hf w)).norm (.of_forall fun n => h (φ n) z w hz hzw)
  refine ⟨f, φ, continuous_iff_continuousAt.2 fun z => Metric.continuousAt_iff.2 fun ε hε => ?_,
    hφ, fun R => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  · obtain ⟨δ, hδ, hδe⟩ := heq ‖z‖ (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [dist_eq_norm, norm_sub_rev] at hw ⊢
    linarith [hfe hδe z w le_rfl hw.le]
  · obtain ⟨δ, hδ, hδe⟩ := heq R (ε / 4) (by positivity)
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) R).elim_finite_subcover
      (fun j => ball (q j) δ) (fun _ => isOpen_ball) fun z _ => mem_iUnion.2 <| by
        obtain ⟨j, hj⟩ := hq.exists_dist_lt z hδ
        exact ⟨j, hj⟩
    have hev : ∀ᶠ n in atTop, ∀ j ∈ t, dist (G (φ n) (q j)) (f (q j)) < ε / 4 :=
      t.eventually_all.2 fun j _ => (hf (q j)).eventually (ball_mem_nhds _ (by positivity))
    filter_upwards [hev] with n hn z hz
    obtain ⟨j, hj, hzj⟩ := by simpa only [mem_iUnion, exists_prop] using ht hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
    have hzj' : ‖z - q j‖ ≤ δ := by rw [← dist_eq_norm]; exact (mem_ball.1 hzj).le
    have h1 : dist (f z) (f (q j)) ≤ ε / 4 := dist_eq_norm (f z) _ ▸ hfe hδe z _ hzR hzj'
    have h2 : dist (G (φ n) z) (G (φ n) (q j)) ≤ ε / 4 :=
      dist_eq_norm (G (φ n) z) _ ▸ hδe (φ n) z _ hzR hzj'
    have h3 := hn j hj
    rw [dist_comm] at h3
    linarith [dist_triangle4_right (f z) (G (φ n) z) (f (q j)) (G (φ n) (q j))]

/-- Uniform limits on discs commute with composition. -/
theorem leftInverse_of_tendstoUniformlyOn {E E' : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} (hf : Continuous f)
    (hE : ∀ R, TendstoUniformlyOn E f atTop (closedBall 0 R))
    (hE' : ∀ R, TendstoUniformlyOn E' g atTop (closedBall 0 R))
    (h : ∀ n z, E n (E' n z) = z) : LeftInverse f g := fun z => by
  have hg : Tendsto (fun n => E' n z) atTop (𝓝 (g z)) :=
    (hE' ‖z‖).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
  refine tendsto_nhds_unique ((hE (‖g z‖ + 1)).tendsto_comp hf.continuousWithinAt
    (tendsto_nhdsWithin_iff.2 ⟨hg, ?_⟩)) (tendsto_const_nhds.congr fun n => (h n z).symm)
  filter_upwards [hg.eventually (ball_mem_nhds _ one_pos)] with n hn
  rw [mem_closedBall_zero_iff]
  linarith [norm_le_norm_add_norm_sub' (E' n z) (g z), mem_ball_iff_norm.1 hn]

/-- **Normal families.** A sequence of normalised maps of one dilatation has a subsequence which
converges with its inverses, uniformly on discs, to a homeomorphism fixing `0` and `1`. -/
theorem exists_subseq_tendsto_homeomorph {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised k (e n)) :
    ∃ (F : ℂ ≃ₜ ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ F 0 = 0 ∧ F 1 = 1 ∧
      ∀ R, TendstoUniformlyOn (fun n => ⇑(e (φ n))) F atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n => ⇑(e (φ n)).symm) F.symm atTop (closedBall 0 R) := by
  have key : ∀ E : ℕ → ℂ ≃ₜ ℂ, (∀ n, IsNormalised k (E n)) → ∃ (f : ℂ → ℂ) (φ : ℕ → ℕ),
      Continuous f ∧ StrictMono φ ∧
      ∀ R, TendstoUniformlyOn (fun n => ⇑(E (φ n))) f atTop (closedBall 0 R) := by
    intro E hE
    refine exists_subseq_tendstoUniformlyOn (G := fun n => ⇑(E n)) (fun R => ?_) fun R ε hε => ?_
    · obtain ⟨M, -, hM⟩ := exists_forall_norm_le h₀ h₁ R
      exact ⟨M, fun n => hM _ (hE n)⟩
    · obtain ⟨δ, hδ, hδe⟩ := exists_forall_norm_sub_le h₀ h₁ R hε
      exact ⟨δ, hδ, fun n => hδe _ (hE n)⟩
  obtain ⟨f, φ, hfc, hφ, hf⟩ := key e he
  obtain ⟨g, ψ, hgc, hψ, hg⟩ := key (fun n => (e (φ n)).symm) fun n => (he _).symm h₁
  have hf' : ∀ R, TendstoUniformlyOn (fun n => ⇑(e (φ (ψ n)))) f atTop (closedBall 0 R) :=
    fun R u hu => hψ.tendsto_atTop.eventually (hf R u hu)
  let F : ℂ ≃ₜ ℂ :=
    { toFun := f
      invFun := g
      left_inv := leftInverse_of_tendstoUniformlyOn hgc hg hf'
        fun n z => (e _).symm_apply_apply z
      right_inv := leftInverse_of_tendstoUniformlyOn hfc hf' hg
        fun n z => (e _).apply_symm_apply z
      continuous_toFun := hfc
      continuous_invFun := hgc }
  refine ⟨F, φ ∘ ψ, hφ.comp hψ, ?_, ?_, fun R => ⟨hf' R, hg R⟩⟩
  · exact tendsto_nhds_unique ((hf' 1).tendsto_at (mem_closedBall_self zero_le_one))
      (tendsto_const_nhds.congr fun n => (he _).map_zero.symm)
  · exact tendsto_nhds_unique ((hf' 1).tendsto_at (mem_closedBall_zero_iff.2 norm_one.le))
      (tendsto_const_nhds.congr fun n => (he _).map_one.symm)

end MeasurableRiemann
