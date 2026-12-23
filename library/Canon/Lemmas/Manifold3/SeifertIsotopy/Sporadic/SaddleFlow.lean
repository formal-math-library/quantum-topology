/-
The levels around a saddle flowed to the levels of its pushes.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleBranches
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.MorseBox

/-!
# Flows into the pushed levels of a saddle

The level `t` below a saddle flows to the level pushed up through its box, the level `v + r ^ 2`
above it, `v` the value of the saddle, to the level pushed down, keeping its points on the axis of
the box.  All this happens in the band between the two levels.

## Main definitions

* `Manifold3.SeifertIsotopy.pushUp`, `Manifold3.SeifertIsotopy.pushDown`
* `Manifold3.SeifertIsotopy.IsColumnFlow`
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {g : ℝ × ℝ → ℝ} {t₁ t₂ d r c : ℝ} {z₀ : ℝ × ℝ} {m : ℤ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {T T' : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)}

/-- The levels from `t` up to the critical value, pushed gradually through the box. -/
def pushUp (g : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d t ε : ℝ)
    (q : ℝ × (ℝ × ℝ)) : ℝ :=
  boxPush g z₀ e d (q.1 * ε) (t + q.1 * (g z₀ - t)) q.2

/-- The levels from `v + ε` down to the critical value `v`, pushed gradually through the box. -/
def pushDown (g : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d ε : ℝ)
    (q : ℝ × (ℝ × ℝ)) : ℝ :=
  boxPush g z₀ e d (-(q.1 * ε)) (g z₀ + (1 - q.1) * ε) q.2

theorem pushUp_zero (t ε : ℝ) (z : ℝ × ℝ) : pushUp g z₀ e d t ε (0, z) = g z - t := by
  simp [pushUp, boxPush]

theorem pushUp_one (t ε : ℝ) (z : ℝ × ℝ) :
    pushUp g z₀ e d t ε (1, z) = boxPush g z₀ e d ε (g z₀) z := by
  simp [pushUp]

theorem pushDown_zero (ε : ℝ) (z : ℝ × ℝ) : pushDown g z₀ e d ε (0, z) = g z - (g z₀ + ε) := by
  simp [pushDown, boxPush]

theorem pushDown_one (ε : ℝ) (z : ℝ × ℝ) :
    pushDown g z₀ e d ε (1, z) = boxPush g z₀ e d (-ε) (g z₀) z := by
  simp [pushDown]

/-- A bump is between zero and one. -/
theorem boxBump_mem_Icc (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d : ℝ)
    (z : ℝ × ℝ) : boxBump z₀ e d z ∈ Icc (0 : ℝ) 1 := by
  by_cases h : nearest z₀ z ∈ e.source
  · rw [boxBump, indicator_of_mem h]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [boxBump, indicator_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

/-- The flows of the level `t₁` and of the level `g z₀ + r ^ 2` into the pushed levels. -/
structure IsColumnFlow (g : ℝ × ℝ → ℝ) (t₁ t₂ : ℝ) (z₀ : ℝ × ℝ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d r : ℝ)
    (T T' : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)) : Prop where
  saddle : IsPushedSaddle g t₁ t₂ z₀ e d (r ^ 2)
  pos : 0 < r
  low : r ^ 2 ≤ g z₀ - t₁
  up : IsLevelFlow (pushUp g z₀ e d t₁ (r ^ 2)) T
  down : IsLevelFlow (pushDown g z₀ e d (r ^ 2)) T'
  smooth : ContDiff ℝ ∞ g
  regular_up : ∀ s ∈ Icc (0 : ℝ) 1,
    IsRegularLevel (fun z => pushUp g z₀ e d t₁ (r ^ 2) (s, z)) 0
  regular_down : ∀ s ∈ Icc (0 : ℝ) 1,
    IsRegularLevel (fun z => pushDown g z₀ e d (r ^ 2) (s, z)) 0

namespace IsColumnFlow

variable (hC : IsColumnFlow g t₁ t₂ z₀ e d r T T')
include hC

/-- The pushes are smooth. -/
theorem contDiff_pushUp : ContDiff ℝ ∞ (pushUp g z₀ e d t₁ (r ^ 2)) :=
  ((hC.smooth.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).mul
    (hC.saddle.box.contDiff_boxBump.comp contDiff_snd))).sub
      (contDiff_const.add (contDiff_fst.mul contDiff_const))

/-- The pushes are smooth. -/
theorem contDiff_pushDown : ContDiff ℝ ∞ (pushDown g z₀ e d (r ^ 2)) :=
  ((hC.smooth.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).neg.mul
    (hC.saddle.box.contDiff_boxBump.comp contDiff_snd))).sub
      (contDiff_const.add ((contDiff_const.sub contDiff_fst).mul contDiff_const))

/-- The levels pushed up lie between `t₁` and the saddle. -/
theorem up_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {z : ℝ × ℝ} (hz : |z.1| ≤ 1)
    (h0 : pushUp g z₀ e d t₁ (r ^ 2) (u, z) = 0) : z ∈ bandDomain g t₁ (g z₀ + r ^ 2) := by
  obtain ⟨hb0, hb1⟩ := boxBump_mem_Icc z₀ e d z
  simp only [pushUp, boxPush] at h0
  have h1 : u * r ^ 2 * boxBump z₀ e d z ≤ u * r ^ 2 :=
    mul_le_of_le_one_right (mul_nonneg hu.1 (sq_nonneg r)) hb1
  have h2 : 0 ≤ u * r ^ 2 * boxBump z₀ e d z := mul_nonneg (mul_nonneg hu.1 (sq_nonneg r)) hb0
  have h3 : u * r ^ 2 ≤ u * (g z₀ - t₁) := mul_le_mul_of_nonneg_left hC.low hu.1
  have h4 : u * (g z₀ - t₁) ≤ g z₀ - t₁ :=
    mul_le_of_le_one_left (le_trans (sq_nonneg r) hC.low) hu.2
  exact ⟨hz, by linarith, by linarith [sq_nonneg r]⟩

/-- The levels pushed down lie between the saddle and the level above it. -/
theorem down_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {z : ℝ × ℝ} (hz : |z.1| ≤ 1)
    (h0 : pushDown g z₀ e d (r ^ 2) (u, z) = 0) : z ∈ bandDomain g t₁ (g z₀ + r ^ 2) := by
  obtain ⟨hb0, hb1⟩ := boxBump_mem_Icc z₀ e d z
  simp only [pushDown, boxPush] at h0
  have h1 : u * r ^ 2 * boxBump z₀ e d z ≤ u * r ^ 2 :=
    mul_le_of_le_one_right (mul_nonneg hu.1 (sq_nonneg r)) hb1
  have h2 : 0 ≤ u * r ^ 2 * boxBump z₀ e d z := mul_nonneg (mul_nonneg hu.1 (sq_nonneg r)) hb0
  have h3 : u * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left (sq_nonneg r) hu.2
  have h4 := le_trans (sq_nonneg r) hC.low
  exact ⟨hz, by linarith, by linarith⟩

/-- A point of the chart near its centre in the height. -/
theorem height_symm {q : ℝ × ℝ} (hq : sqRadius q ≤ 2 * d ^ 2) (m : ℤ) :
    e.symm q ∈ e.source ∧ g (e.symm q + (0, (m : ℝ))) = g z₀ + q.1 ^ 2 - q.2 ^ 2 := by
  have ht : q ∈ e.target := hC.saddle.box.disc q (hq.trans (by nlinarith [sq_nonneg d]))
  have hs := e.map_target ht
  refine ⟨hs, ?_⟩
  have h := hC.saddle.box.height _ hs
  rw [e.right_inv ht] at h
  have hper : Periodic g ((0, 1) : ℝ × ℝ) := hC.saddle.period
  rw [show g (e.symm q + (0, (m : ℝ))) = g (e.symm q) by simpa using hper.zsmul m (e.symm q), h]
  ring

/-- **The points on the axis stay** as the level above comes down. -/
theorem down_fixed {i : ℝ} (hi : |i| = 1) (m : ℤ) :
    pushDown g z₀ e d (r ^ 2) (1, e.symm (i * r, 0) + (0, (m : ℝ))) = 0 ∧
      |(e.symm (i * r, 0) + (0, (m : ℝ))).1| ≤ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, T' (1, u, e.symm (i * r, 0) + (0, (m : ℝ))) =
        e.symm (i * r, 0) + (0, (m : ℝ)) := by
  set z := e.symm (i * r, 0) + ((0 : ℝ), (m : ℝ))
  have hr : sqRadius (i * r, 0) = r ^ 2 := by
    simp [sqRadius, mul_pow, sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)]
  have hr2 : r ^ 2 ≤ d ^ 2 / 2 := hC.saddle.push_le
  obtain ⟨hs, hg⟩ := hC.height_symm (q := (i * r, 0)) (by rw [hr]; nlinarith [sq_nonneg d]) m
  have hb : boxBump z₀ e d z = 1 := by
    rw [boxBump, hC.saddle.box.nearest_eq hs m, indicator_of_mem hs,
      e.right_inv (hC.saddle.box.disc _ (by rw [hr]; nlinarith [sq_nonneg d])), hr,
      profile_of_le hC.saddle.box.pos hr2]
  have hgz : g z = g z₀ + r ^ 2 := by
    rw [hg]
    simp [mul_pow, sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)]
  have hF : ∀ u, pushDown g z₀ e d (r ^ 2) (u, z) = 0 := fun u => by
    simp only [pushDown, boxPush, hgz, hb]
    ring
  have hin : |z.1| ≤ 1 := by simpa [z] using (hC.saddle.box.inside _ hs).le
  refine ⟨hF 1, hin, fun u hu => hC.down.fixed 1 (right_mem_Icc.2 zero_le_one) u hu z hin
    fun s _ => ?_⟩
  have h1 := (hC.contDiff_pushDown.differentiable (by simp) (s, z)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))
  have h2 : HasDerivAt (fun u => pushDown g z₀ e d (r ^ 2) (u, z)) 0 s := by
    simp only [hF]
    exact hasDerivAt_const s 0
  exact h1.unique h2

end IsColumnFlow

end Manifold3.SeifertIsotopy

end
