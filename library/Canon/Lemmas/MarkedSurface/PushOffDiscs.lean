/-
A homotopy that avoids the centres of disjoint discs can be pushed off the discs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UnitInterval

/-!
# Pushing a homotopy off discs

Let finitely many disjoint discs be embedded in a Hausdorff space.  A map that avoids their centres
is pushed outwards along the radii until it avoids the discs.  If it is a homotopy of paths that
avoid the discs from the start, except perhaps for their rims, this may be done without a change on
the boundary of the square.

## Main results

* `MarkedSurface.exists_pushOff`: the motion along the radii.
* `MarkedSurface.exists_homotopy_off_discs`: the homotopy off the discs.
-/

open Set Metric Topology
open scoped unitInterval

namespace MarkedSurface

variable {K P : Type*} [TopologicalSpace K] [T2Space K] [Finite P] {D : P → ℂ → K}

/-- The radius to which the motion along the radii carries the radius `r` by the time `u`. -/
private noncomputable def pushRadius (u r : ℝ) : ℝ :=
  max r 1 + u * max (2 - max r 1) 0 / 2

private theorem continuous_pushRadius : Continuous fun x : ℝ × ℝ => pushRadius x.1 x.2 := by
  unfold pushRadius
  fun_prop

private theorem pushRadius_eq {u r : ℝ} (h : 1 ≤ r) (h' : u = 0 ∨ 2 ≤ r) : pushRadius u r = r := by
  rcases h' with rfl | h'
  · simp [pushRadius, h]
  · rw [pushRadius, max_eq_left h, max_eq_right (by linarith : 2 - r ≤ 0)]
    simp

private theorem one_lt_pushRadius {u : ℝ} (r : ℝ) (h : 0 < u) : 1 < pushRadius u r := by
  unfold pushRadius
  have h1 := le_max_right r 1
  rcases lt_or_ge (max r 1) 2 with h2 | h2
  · rw [max_eq_left (by linarith : 0 ≤ 2 - max r 1)]
    have : 0 < u * (2 - max r 1) := mul_pos h (by linarith)
    linarith
  · have : 0 ≤ u * max (2 - max r 1) 0 := mul_nonneg h.le (le_max_right _ _)
    linarith

private theorem pushRadius_lt {u r : ℝ} (h : u ≤ 1) (hr : r < 3) : pushRadius u r < 3 := by
  have h1 : max r 1 < 3 := max_lt hr (by norm_num)
  have h2 : u * max (2 - max r 1) 0 ≤ max (2 - max r 1) 0 :=
    mul_le_of_le_one_left (le_max_right _ _) h
  have h3 := le_max_right r 1
  unfold pushRadius
  rcases le_total (2 - max r 1) 0 with h4 | h4
  · rw [max_eq_right h4] at h2 ⊢
    linarith
  · rw [max_eq_left h4] at h2 ⊢
    linarith

/-- Points move outwards along the radii of the discs, within discs of twice the radius. -/
theorem exists_pushOff (hD : ∀ q, IsOpenEmbedding (D q))
    (hdisj : Pairwise fun q q' => Disjoint (D q '' ball 0 3) (D q' '' ball 0 3)) :
    ∃ Ψ : ℝ × K → K, (∀ x, (∀ q, x.2 ≠ D q 0) → ContinuousAt Ψ x) ∧
      (∀ x, (∀ q, x ∉ D q '' ball 0 1) → Ψ (0, x) = x) ∧
      ∀ u x, 0 < u → u ≤ 1 → (∀ q, x ≠ D q 0) → ∀ q, Ψ (u, x) ∉ D q '' closedBall 0 1 := by
  classical
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨Prod.snd, fun x _ => continuousAt_snd, fun _ _ => rfl, fun _ _ _ _ _ q => hP.elim q⟩
  have hex : ∀ x, x ∈ ⋃ q, D q '' ball 0 3 → ∃ q z, z ∈ ball (0 : ℂ) 3 ∧ D q z = x := by
    intro x hx
    obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact ⟨q, z, hz, rfl⟩
  choose! qf zf hzf hqf using hex
  let c : ℝ → ℂ → ℂ := fun u z => (pushRadius u ‖z‖ / ‖z‖ : ℝ) * z
  let Ψ : ℝ × K → K := fun x =>
    if x.2 ∈ ⋃ q, D q '' ball 0 3 then D (qf x.2) (c x.1 (zf x.2)) else x.2
  have hmem : ∀ q z, z ∈ ball (0 : ℂ) 3 → D q z ∈ ⋃ q, D q '' ball 0 3 := fun q z hz =>
    mem_iUnion.2 ⟨q, z, hz, rfl⟩
  have huniq : ∀ q q' z z', z ∈ ball (0 : ℂ) 3 → z' ∈ ball (0 : ℂ) 3 → D q z = D q' z' →
      q = q' := fun q q' z z' hz hz' e => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) ⟨z, hz, rfl⟩ ⟨z', hz', e.symm⟩
  have key : ∀ u q z, z ∈ ball (0 : ℂ) 3 → Ψ (u, D q z) = D q (c u z) := by
    intro u q z hz
    have h1 := hmem q z hz
    have hq := huniq _ _ _ _ (hzf _ h1) hz (hqf _ h1)
    have hz' : zf (D q z) = z := by
      have h2 := hqf _ h1
      rw [hq] at h2
      exact (hD q).injective h2
    simp only [Ψ, if_pos h1, hq, hz']
  have hc1 : ∀ u z, 1 ≤ ‖z‖ → (u = 0 ∨ 2 ≤ ‖z‖) → c u z = z := fun u z h h' => by
    simp only [c, pushRadius_eq h h']
    rw [div_self (by linarith), Complex.ofReal_one, one_mul]
  have hcn : ∀ u z, z ≠ 0 → 0 < u → ‖c u z‖ = pushRadius u ‖z‖ := fun u z hz hu => by
    have hz' := norm_pos_iff.2 hz
    simp only [c]
    have hp := zero_le_one.trans (one_lt_pushRadius ‖z‖ hu).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hp hz'.le),
      div_mul_cancel₀ _ hz'.ne']
  refine ⟨Ψ, fun x hx => ?_, fun x hx => ?_, fun u x hu hu1 hx q => ?_⟩
  · obtain ⟨u, x⟩ := x
    by_cases h : x ∈ ⋃ q, D q '' ball 0 3
    · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 h
      have hz0 : z ≠ 0 := fun e => hx q (by rw [e])
      have he : IsOpenEmbedding (Prod.map id (D q) : ℝ × ℂ → ℝ × K) :=
        IsOpenEmbedding.id.prodMap (hD q)
      refine (he.continuousAt_iff (x := (u, z))).1 ?_
      have hcont : ContinuousAt (fun x : ℝ × ℂ => D q (c x.1 x.2)) (u, z) := by
        refine (hD q).continuous.continuousAt.comp ?_
        refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_) continuousAt_snd
        refine ContinuousAt.div ?_ continuous_snd.norm.continuousAt (norm_ne_zero_iff.2 hz0)
        exact (continuous_pushRadius.comp (continuous_fst.prodMk continuous_snd.norm)).continuousAt
      refine hcont.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hz)] with y hy
      exact (key y.1 q y.2 hy).symm
    · have hW : IsOpen (⋃ q, D q '' closedBall 0 2)ᶜ :=
        (isClosed_iUnion_of_finite fun q =>
          ((isCompact_closedBall 0 2).image (hD q).continuous).isClosed).isOpen_compl
      have hxW : x ∈ (⋃ q, D q '' closedBall 0 2)ᶜ := fun h' => by
        obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 h'
        exact h (hmem q z (closedBall_subset_ball (by norm_num) hz))
      refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hW.mem_nhds hxW)] with y hy
      obtain ⟨v, y⟩ := y
      by_cases hy' : y ∈ ⋃ q, D q '' ball 0 3
      · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hy'
        have h2 : 2 ≤ ‖z‖ := by
          by_contra h2
          exact hy (mem_iUnion.2 ⟨q, z, mem_closedBall_zero_iff.2 (not_le.1 h2).le, rfl⟩)
        rw [key v q z hz, hc1 v z (by linarith) (Or.inr h2)]
      · exact (if_neg hy').symm
  · by_cases h : x ∈ ⋃ q, D q '' ball 0 3
    · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 h
      rw [key 0 q z hz, hc1 0 z (not_lt.1 fun h1 => hx q ⟨z, mem_ball_zero_iff.2 h1, rfl⟩)
        (Or.inl rfl)]
    · exact if_neg h
  · by_cases h : x ∈ ⋃ q, D q '' ball 0 3
    · obtain ⟨q', z, hz, rfl⟩ := mem_iUnion.1 h
      have hz0 : z ≠ 0 := fun e => hx q' (by rw [e])
      rw [key u q' z hz]
      rintro ⟨w, hw, e⟩
      have h1 : c u z ∈ ball (0 : ℂ) 3 := by
        rw [mem_ball_zero_iff, hcn u z hz0 hu]
        exact pushRadius_lt hu1 (mem_ball_zero_iff.1 hz)
      obtain rfl := huniq _ _ _ _ (closedBall_subset_ball (by norm_num) hw) h1 e
      rw [(hD q).injective e, mem_closedBall_zero_iff, hcn u z hz0 hu] at hw
      exact absurd hw (not_le.2 (one_lt_pushRadius _ hu))
    · rw [show Ψ (u, x) = x from if_neg h]
      rintro ⟨w, hw, rfl⟩
      exact h (hmem q w (closedBall_subset_ball (by norm_num) hw))

/-- **A homotopy off the centres of disjoint discs can be pushed off the discs**, without a change
on the boundary of the square if this is off the open discs. -/
theorem exists_homotopy_off_discs (hD : ∀ q, IsOpenEmbedding (D q))
    (hdisj : Pairwise fun q q' => Disjoint (D q '' ball 0 3) (D q' '' ball 0 3)) {F : I × I → K}
    (hF : Continuous F) (hF0 : ∀ x q, F x ≠ D q 0)
    (hb : ∀ x : I × I, (x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) → ∀ q, F x ∉ D q '' ball 0 1) :
    ∃ F' : I × I → K, Continuous F' ∧
      (∀ x : I × I, (x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) → F' x = F x) ∧
      ∀ x : I × I, x.1 ≠ 0 → x.1 ≠ 1 → x.2 ≠ 0 → x.2 ≠ 1 → ∀ q, F' x ∉ D q '' closedBall 0 1 := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := exists_pushOff hD hdisj
  let τ : I × I → ℝ := fun x => x.1 * (1 - x.1) * (x.2 * (1 - x.2))
  have hτ : Continuous τ := by fun_prop
  refine ⟨fun x => Ψ (τ x, F x), continuous_iff_continuousAt.2 fun x =>
    (hΨ _ fun q => hF0 x q).comp (hτ.prodMk hF).continuousAt, fun x hx => ?_,
    fun x a b c d q => h1 _ _ ?_ ?_ (hF0 x) q⟩
  · have : τ x = 0 := by rcases hx with h | h | h | h <;> simp [τ, h]
    show Ψ (τ x, F x) = F x
    rw [this]
    exact h0 _ (hb x hx)
  · have e1 := unitInterval.pos_iff_ne_zero.2 a
    have e2 := unitInterval.lt_one_iff_ne_one.2 b
    have e3 := unitInterval.pos_iff_ne_zero.2 c
    have e4 := unitInterval.lt_one_iff_ne_one.2 d
    exact mul_pos (mul_pos e1 (by simpa using e2)) (mul_pos e3 (by simpa using e4))
  · have e1 := x.1.2
    have e2 := x.2.2
    have e3 : 0 ≤ 1 - (x.1 : ℝ) := by linarith [e1.2]
    have e4 : 0 ≤ 1 - (x.2 : ℝ) := by linarith [e2.2]
    exact mul_le_one₀ (mul_le_one₀ e1.2 e3 (by linarith [e1.1])) (mul_nonneg e2.1 e4)
      (mul_le_one₀ e2.2 e4 (by linarith [e2.1]))

end MarkedSurface
