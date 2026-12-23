/-
The broom, a cone over a convergent sequence.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Order.IntermediateValue

/-!
# The broom

The broom is the union of the segments that join the apex `(0, 1)` of the plane to the points
`(0, 0)` and `(1 / (n + 1), 0)` of the horizontal axis.  It is contractible, so the identity is
homotopic to the constant map at each of its points, but no homotopy from the identity to the
constant map at the foot `(0, 0)` of the limit segment keeps the foot fixed: the points
`(1 / (n + 1), 0)` near the foot would have to reach it inside a small neighbourhood, whose
pieces on different segments are disconnected from one another.
-/

namespace Topology

open Filter
open scoped unitInterval Topology

/-- The *broom*: the union of the straight segments that join the apex `(0, 1)` to the points
`(0, 0)` and `(1 / (n + 1), 0)`, for the natural numbers `n`, of the horizontal axis. -/
def broom : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ (q.1 = 0 ∨ ∃ n : ℕ, q.1 = (1 - q.2) / (n + 1))}

/-- The broom is star-shaped about its apex. -/
theorem starConvex_broom : StarConvex ℝ ((0 : ℝ), (1 : ℝ)) broom := by
  rintro q ⟨h0, h1, hx⟩ a b ha hb hab
  have ha' : a = 1 - b := by linarith
  subst ha'
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    positivity
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    nlinarith
  · rcases hx with hx | ⟨n, hn⟩
    · left
      simp [hx]
    · right
      refine ⟨n, ?_⟩
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        mul_zero, zero_add, mul_one]
      rw [hn]
      ring

/-- The broom is contractible. -/
instance contractibleSpace_broom : ContractibleSpace broom :=
  starConvex_broom.contractibleSpace ⟨(0, 1), le_of_lt one_pos, le_rfl, Or.inl rfl⟩

/-- On the broom the identity is homotopic to the constant map at any point. -/
theorem id_homotopic_const_broom (p : broom) :
    (ContinuousMap.id broom).Homotopic (ContinuousMap.const broom p) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic broom
  have : Nonempty broom := ⟨p⟩
  exact hy.trans (ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined y p))

/-- No homotopy from the identity of the broom to the constant map at the foot `(0, 0)` of its
limit segment keeps the foot fixed. -/
theorem not_homotopicRel_const_broom (p : broom) (hp : (p : ℝ × ℝ) = (0, 0)) :
    ¬ (ContinuousMap.id broom).HomotopicRel (ContinuousMap.const broom p) {p} := by
  rintro ⟨H⟩
  -- the points near the foot stay below the height `1 / 2` during the whole homotopy
  have hev : ∀ᶠ x in 𝓝 p, ∀ t ∈ (Set.univ : Set I), ((H (t, x) : broom) : ℝ × ℝ).2 < 1 / 2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun z : broom × I => ((H (z.2, z.1) : broom) : ℝ × ℝ).2 := by fun_prop
    have hval : ((H (t, p) : broom) : ℝ × ℝ).2 < 1 / 2 := by
      rw [H.eq_fst t (Set.mem_singleton p)]
      simp [hp]
    exact hc.continuousAt.eventually_lt continuousAt_const hval
  -- the feet of the other segments converge to the foot of the limit segment
  let q : ℕ → broom := fun n =>
    ⟨(1 / ((n : ℝ) + 1), 0), le_rfl, zero_le_one, Or.inr ⟨n, by simp⟩⟩
  have hq : Tendsto q atTop (𝓝 p) := by
    rw [tendsto_subtype_rng, hp]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  obtain ⟨n, hn⟩ := (hq.eventually hev).exists
  -- the slope of the segment on which the track of `q n` lies
  set g : I → ℝ := fun t =>
    ((H (t, q n) : broom) : ℝ × ℝ).1 / (1 - ((H (t, q n) : broom) : ℝ × ℝ).2) with hg_def
  have hg : Continuous g := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    have := hn t (Set.mem_univ t)
    linarith
  have hg0 : g 0 = 1 / ((n : ℝ) + 1) := by
    simp only [hg_def, H.apply_zero, ContinuousMap.id_apply, q]
    simp
  have hg1 : g 1 = 0 := by
    simp only [hg_def, H.apply_one, ContinuousMap.const_apply, hp]
    simp
  have hvals : ∀ t, g t = 0 ∨ ∃ m : ℕ, g t = 1 / ((m : ℝ) + 1) := by
    intro t
    obtain ⟨-, -, hx⟩ := (H (t, q n)).2
    have hlt := hn t (Set.mem_univ t)
    have hne : 1 - ((H (t, q n) : broom) : ℝ × ℝ).2 ≠ 0 := by linarith
    rcases hx with hx | ⟨m, hm⟩
    · left
      simp only [hg_def, hx, zero_div]
    · right
      refine ⟨m, ?_⟩
      simp only [hg_def]
      rw [hm]
      field_simp
  -- by the intermediate value theorem the slope takes a value strictly between two
  -- consecutive slopes
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt12 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hn1 (by linarith)
  set c : ℝ := (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2)) / 2 with hc_def
  have hc1 : c < 1 / ((n : ℝ) + 1) := by rw [hc_def]; linarith
  have hc2 : 1 / ((n : ℝ) + 2) < c := by rw [hc_def]; linarith
  have hc0 : 0 < c := lt_trans (by positivity) hc2
  have hmem : c ∈ Set.Icc (g 1) (g 0) := by
    rw [hg0, hg1]
    exact ⟨hc0.le, hc1.le⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hg hmem
  rcases hvals t with h | ⟨m, hm⟩
  · rw [ht] at h
    exact hc0.ne' h
  · rw [ht] at hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [hm] at hc1 hc2
    have h1 : (n : ℝ) + 1 < (m : ℝ) + 1 := (one_div_lt_one_div hm1 hn1).mp hc1
    have h2 : (m : ℝ) + 1 < (n : ℝ) + 2 := (one_div_lt_one_div hn2 hm1).mp hc2
    have h1' : n < m := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ))
    have h2' : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
    omega

end Topology
