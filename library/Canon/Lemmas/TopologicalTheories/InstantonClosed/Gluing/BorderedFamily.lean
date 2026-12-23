/-
Families of small zeros of bordered equations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RightInverse

/-!
# Small zeros of a family of bordered equations

A bordered equation has a linear part with a bounded inverse.  Up to a remainder with a small
Lipschitz constant it has one small zero, and this zero moves with the data no faster than they
do.  So a family of approximate solutions which move at a speed above that of their corrections
gives an injective family of solutions, and a point whose defect changes sign along the family
belongs to it.

* `FarTopology.InstantonClosed.existsUnique_zero_of_inverse`: the small zero.
* `FarTopology.InstantonClosed.norm_sub_sub_le_of_zero`: the change of the zero to first order.
* `FarTopology.InstantonClosed.norm_sub_le_of_zero`: the zero is Lipschitz in the data.
* `FarTopology.InstantonClosed.injOn_add_correction`: the corrected family is injective.
* `FarTopology.InstantonClosed.exists_eq_add_correction`: membership by a change of sign.
-/

open Set

noncomputable section

namespace FarTopology.InstantonClosed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A map which is linear with a bounded inverse, up to a remainder with a small Lipschitz
constant, has exactly one small zero, of the size of its value at `0`. -/
theorem existsUnique_zero_of_inverse [CompleteSpace F] (a : F) (D : E →L[ℝ] F) (S : F →L[ℝ] E)
    (N : E → F) {c L ρ : ℝ} (hc : 0 ≤ c) (hDS : ∀ w, D (S w) = w)
    (hSD : ∀ x, S (D x) = x) (hS : ∀ w, ‖S w‖ ≤ c * ‖w‖) (hN0 : N 0 = 0)
    (hN : ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N y - N z‖ ≤ L * ‖y - z‖) (hsmall : 2 * (c * L) ≤ 1)
    (ha : 2 * c * ‖a‖ ≤ ρ) :
    ∃ v, ‖v‖ ≤ 2 * c * ‖a‖ ∧ a + D v + N v = 0 ∧
      ∀ u, ‖u‖ ≤ ρ → a + D u + N u = 0 → u = v := by
  set T : E → E := fun v => -S (a + N v) with hT
  have hdiff : ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖T y - T z‖ ≤ 1 / 2 * ‖y - z‖ := fun y z hy hz => by
    have h1 : T y - T z = -S (N y - N z) := by simp only [hT, map_add, map_sub]; abel
    rw [h1, norm_neg]
    calc ‖S (N y - N z)‖ ≤ c * (L * ‖y - z‖) :=
          (hS _).trans (mul_le_mul_of_nonneg_left (hN y z hy hz) hc)
      _ ≤ 1 / 2 * ‖y - z‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hiff : ∀ v, a + D v + N v = 0 ↔ T v = v := fun v => by
    constructor <;> intro h
    · have h' : D v = -(a + N v) := eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
      simp only [hT]
      rw [← map_neg, ← h', hSD]
    · rw [← h]
      nth_rewrite 1 [hT]
      simp only [map_neg, hDS, h]
      abel
  have h0 : ‖T 0‖ ≤ c * ‖a‖ := by simpa [hT, hN0] using hS a
  have hρ : 0 ≤ ρ := le_trans (by positivity) ha
  have hmaps : MapsTo T (Metric.closedBall 0 (2 * c * ‖a‖))
      (Metric.closedBall 0 (2 * c * ‖a‖)) := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv ⊢
    have h1 := hdiff v 0 (hv.trans ha) (by simpa using hρ)
    rw [sub_zero] at h1
    linarith [norm_le_insert' (T v) (T 0)]
  have hE : CompleteSpace E :=
    (completeSpace_congr (e := (ContinuousLinearEquiv.equivOfInverse D S hSD hDS).toEquiv)
      (ContinuousLinearEquiv.equivOfInverse D S hSD hDS).isUniformEmbedding).2 ‹_›
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using hdiff y z ((mem_closedBall_zero_iff.1 y.2).trans ha)
      ((mem_closedBall_zero_iff.1 z.2).trans ha)
  obtain ⟨v, hv, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmaps (Metric.mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  refine ⟨v, mem_closedBall_zero_iff.1 hv, (hiff v).2 hfix, fun u hu hu0 => ?_⟩
  have h := hdiff u v hu ((mem_closedBall_zero_iff.1 hv).trans ha)
  rw [(hiff u).1 hu0, hfix.eq] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (u - v)]))

variable {a a' : F} {D D' : E →L[ℝ] F} {S : F →L[ℝ] E} {N N' : E → F} {v v' : E} {c L d n : ℝ}

/-- The zeros of two equations differ to first order by the inverse applied to the difference of
their values at `0`. -/
theorem norm_sub_sub_le_of_zero (hc : 0 ≤ c) (hSD : ∀ x, S (D x) = x)
    (hS : ∀ w, ‖S w‖ ≤ c * ‖w‖) (hv : a + D v + N v = 0) (hv' : a' + D' v' + N' v' = 0)
    (hN : ‖N v - N v'‖ ≤ L * ‖v - v'‖) (hD : ‖D v' - D' v'‖ ≤ d) (hN' : ‖N v' - N' v'‖ ≤ n) :
    ‖v - v' - S (a' - a)‖ ≤ c * (L * ‖v - v'‖ + d + n) := by
  have h : D (v - v') - (a' - a) =
      -((N v - N v') + (D v' - D' v') + (N v' - N' v')) := by
    have := hv.trans hv'.symm
    rw [map_sub, eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 this]
    abel
  calc ‖v - v' - S (a' - a)‖ = ‖S (D (v - v') - (a' - a))‖ := by
        rw [map_sub S (D (v - v')), hSD]
    _ ≤ c * ‖D (v - v') - (a' - a)‖ := hS _
    _ ≤ _ := by
        rw [h, norm_neg]
        exact mul_le_mul_of_nonneg_left
          ((norm_add₃_le).trans (add_le_add (add_le_add hN hD) hN')) hc

/-- The zeros of two equations differ at most by a multiple of the difference of the equations. -/
theorem norm_sub_le_of_zero (hc : 0 ≤ c) (hSD : ∀ x, S (D x) = x) (hS : ∀ w, ‖S w‖ ≤ c * ‖w‖)
    (hv : a + D v + N v = 0) (hv' : a' + D' v' + N' v' = 0)
    (hN : ‖N v - N v'‖ ≤ L * ‖v - v'‖) (hD : ‖D v' - D' v'‖ ≤ d) (hN' : ‖N v' - N' v'‖ ≤ n)
    (hsmall : 2 * (c * L) ≤ 1) :
    ‖v - v'‖ ≤ 2 * c * (‖a - a'‖ + d + n) := by
  have h1 := norm_sub_sub_le_of_zero hc hSD hS hv hv' hN hD hN'
  have h2 : ‖S (a' - a)‖ ≤ c * ‖a - a'‖ := by rw [norm_sub_rev a a']; exact hS _
  have h3 := norm_le_norm_sub_add (v - v') (S (a' - a))
  nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (v - v'))]

/-- Approximate solutions which move faster than their corrections give an injective family. -/
theorem injOn_add_correction {G : Type*} [NormedAddCommGroup G] {K : Set ℝ} {P w : ℝ → G}
    {k l : ℝ} (hkl : l < k) (hP : ∀ s ∈ K, ∀ t ∈ K, k * |s - t| ≤ ‖P s - P t‖)
    (hw : ∀ s ∈ K, ∀ t ∈ K, ‖w s - w t‖ ≤ l * |s - t|) : InjOn (fun s => P s + w s) K := by
  intro s hs t ht h
  have h' : P s - P t = w t - w s := sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm _ (P t)]; exact h)
  have h1 := (hP s hs t ht).trans_eq (congrArg norm h')
  rw [norm_sub_rev] at h1
  by_contra hne
  have := abs_pos.2 (sub_ne_zero.2 hne)
  nlinarith [hw s hs t ht]

omit [NormedSpace ℝ E] in
/-- A point whose bordering functional changes sign along a family of approximate solutions is
one of the corrected solutions, if the difference is the small zero where the functional
vanishes. -/
theorem exists_eq_add_correction {K : Type*} [TopologicalSpace K] [PreconnectedSpace K]
    {P w : K → E} {q : K → E → ℝ} {x : E} (hq : Continuous fun s => q s (x - P s))
    (hzero : ∀ s, q s (x - P s) = 0 → x - P s = w s) {s₀ s₁ : K}
    (h₀ : q s₀ (x - P s₀) ≤ 0) (h₁ : 0 ≤ q s₁ (x - P s₁)) : ∃ s, x = P s + w s := by
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hq ⟨s₀, h₀⟩ ⟨s₁, h₁⟩
  exact ⟨s, by rw [← hzero s hs, add_sub_cancel]⟩

end FarTopology.InstantonClosed

end
