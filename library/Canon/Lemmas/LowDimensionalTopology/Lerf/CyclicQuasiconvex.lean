/-
Cyclic subgroups of cocompact groups of isometries of hyperbolic 3-space are quasiconvex.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Axis
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.HalfSpace
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.SvarcMilnor

/-!
# Cyclic subgroups are quasiconvex

The square of an element translates along a line, so the orbit of the cyclic group stays near that
line and segments between its points stay near the orbit.

## Main results

* `LowDimensionalTopology.isQuasiconvex_zpowers`
-/

open Metric.FourPoint Hyperbolic Hyperbolic.UpperHalfSpace Set

namespace LowDimensionalTopology

variable {G : Type*} [Group G] (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace}
  {D : ℝ}

/-- The square of an element is trivial or translates along a line. -/
theorem exists_translation_line (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) {g : G} (hg : g ^ 2 ≠ 1) :
    ∃ (l : ℝ → UpperHalfSpace) (τ : ℝ), 0 < τ ∧ (∀ s t, dist (l s) (l t) = |s - t|) ∧
      ∀ (n : ℤ) (s : ℝ), φ ((g ^ 2) ^ n) (l s) = l (s + n * τ) := by
  obtain ⟨A, hA⟩ := exists_moebius_sq φ g
  obtain ⟨u, P, hu, hP⟩ := exists_conj_dilation_of_ne_one φ hD hfin hfree hg hA
  refine ⟨fun s => moebius P (mk 0 (Real.exp s) (Real.exp_pos s)), u.re, hu, fun s t => ?_, ?_⟩
  · rw [(moebius P).dist_eq, dist_mk_mk_of_z_eq, ← Real.exp_sub, Real.log_exp, abs_sub_comm]
  have hstep : ∀ s : ℝ, φ (g ^ 2) (moebius P (mk 0 (Real.exp s) (Real.exp_pos s))) =
      moebius P (mk 0 (Real.exp (s + u.re)) (Real.exp_pos _)) := fun s => by
    rw [hP, ← IsometryEquiv.mul_apply, inv_mul_cancel_right, IsometryEquiv.mul_apply]
    refine congrArg _ (UpperHalfSpace.ext ?_ ?_) <;>
      simp [moebius_apply, affineMatrix_smul_z, affineMatrix_smul_t, Real.exp_add, mul_comm]
  intro n
  beta_reduce
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    intro s
    rw [zpow_add_one, map_mul, IsometryEquiv.mul_apply, hstep, ih]
    push_cast
    ring_nf
  | pred n ih =>
    intro s
    have h := hstep (s - u.re)
    simp only [sub_add_cancel] at h
    rw [zpow_sub_one, map_mul, IsometryEquiv.mul_apply, map_inv, ← h,
      IsometryEquiv.inv_apply_self, ih]
    push_cast
    ring_nf

/-- **Cyclic subgroups are quasiconvex.** -/
theorem isQuasiconvex_zpowers (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) {S : Set G} (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (g : G) : (Subgroup.zpowers g).IsQuasiconvex S := by
  have hseg : ∀ a b : UpperHalfSpace, ∃ f : ℝ → UpperHalfSpace, f 0 = a ∧ f (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (f s) (f t) = |s - t| := fun a b =>
    (exists_segment a b).imp fun f hf => ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩
  by_cases hg : g ^ 2 = 1
  · -- two orbit points
    refine Subgroup.isQuasiconvex_of_orbit φ dist_add_dist_le_max (by norm_num) hseg hD hfin hS
      hgen (K := dist o (φ g o)) fun a ha b hb f hf0 hf1 hf t ht => ⟨a, ha, ?_⟩
    rw [← hf0, hf t ht 0 ⟨le_rfl, dist_nonneg⟩, sub_zero, abs_of_nonneg ht.1]
    have h2 : ∀ c ∈ Subgroup.zpowers g, c = 1 ∨ c = g := by
      rintro _ ⟨i, rfl⟩
      have hsq : g ^ (2 : ℤ) = 1 := by exact_mod_cast hg
      show g ^ i = 1 ∨ g ^ i = g
      rw [← Int.mul_ediv_add_emod i 2, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
      rcases Int.emod_two_eq_zero_or_one i with h | h <;> simp [h]
    refine ht.2.trans ?_
    rcases h2 a ha with rfl | rfl <;> rcases h2 b hb with rfl | rfl <;>
      simp [dist_comm o, dist_nonneg]
  obtain ⟨l, τ, hτ, hl, hshift⟩ := exists_translation_line φ hD hfin hfree hg
  set C := dist o (l 0) + dist (φ g o) (l 0) with hC
  have hnear : ∀ a ∈ Subgroup.zpowers g, ∃ n : ℤ, dist (φ a o) (l (n * τ)) ≤ C := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i / 2, ?_⟩
    have he : g ^ i = (g ^ 2) ^ (i / 2) * g ^ (i % 2) := by
      rw [← zpow_natCast g 2, ← zpow_mul, ← zpow_add]
      exact congrArg _ (Int.mul_ediv_add_emod i 2).symm
    have hl0 : l ((i / 2 : ℤ) * τ) = φ ((g ^ 2) ^ (i / 2)) (l 0) := by rw [hshift, zero_add]
    show dist (φ (g ^ i) o) _ ≤ C
    rw [he, map_mul, IsometryEquiv.mul_apply, hl0, IsometryEquiv.dist_eq]
    rcases Int.emod_two_eq_zero_or_one i with h | h <;> rw [h] <;> simp [hC]
  refine Subgroup.isQuasiconvex_of_orbit φ dist_add_dist_le_max (by norm_num) hseg hD hfin hS
    hgen (K := 2 * C + 6 + τ + C) fun a ha b hb f hf0 hf1 hf t ht => ?_
  obtain ⟨p, hp⟩ := hnear a ha
  obtain ⟨q, hq⟩ := hnear b hb
  set x := f t
  -- `x` is near the line
  have e1 : dist x (φ a o) = t := by
    rw [← hf0, hf t ht 0 ⟨le_rfl, dist_nonneg⟩, sub_zero, abs_of_nonneg ht.1]
  have e2 : dist x (φ b o) = dist (φ a o) (φ b o) - t := by
    conv_lhs => rw [← hf1]
    rw [hf t ht _ ⟨dist_nonneg, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
  set P := (p : ℝ) * τ
  set Q := (q : ℝ) * τ
  have hprod : product x (l P) (l Q) ≤ 2 * C := by
    simp only [product]
    linarith [dist_triangle x (φ a o) (l P), dist_triangle x (φ b o) (l Q),
      dist_triangle4 (φ a o) (l P) (l Q) (φ b o), dist_comm (l Q) (φ b o)]
  obtain ⟨ε, hε, hεQ⟩ : ∃ ε : ℝ, |ε| = 1 ∧ P + ε * |P - Q| = Q := by
    rcases le_total P Q with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonpos (by linarith)]; ring⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonneg (by linarith)]; ring⟩
  obtain ⟨s, hs, hsd⟩ := exists_dist_le_product (f := fun s => l (P + ε * s))
    dist_add_dist_le_max x (l P) (l Q) (by simp) (by simp [hl, hεQ]) fun s _ t _ => by
      rw [hl, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hε, one_mul]
  set w := P + ε * s
  refine ⟨(g ^ 2) ^ ⌊w / τ⌋, zpow_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) 2) _, ?_⟩
  have h1 : dist (l w) (l (⌊w / τ⌋ * τ)) ≤ τ := by
    rw [hl]
    have h3 := Int.floor_le (w / τ)
    have h4 := Int.lt_floor_add_one (w / τ)
    rw [le_div_iff₀ hτ] at h3
    rw [div_lt_iff₀ hτ] at h4
    rw [abs_le]
    constructor <;> linarith
  have h2 : dist (l (⌊w / τ⌋ * τ)) (φ ((g ^ 2) ^ ⌊w / τ⌋) o) ≤ C := by
    rw [← zero_add ((⌊w / τ⌋ : ℝ) * τ), ← hshift, IsometryEquiv.dist_eq, hC, dist_comm (l 0) o]
    exact le_add_of_nonneg_right dist_nonneg
  linarith [dist_triangle4 x (l w) (l (⌊w / τ⌋ * τ)) (φ ((g ^ 2) ^ ⌊w / τ⌋) o)]

end LowDimensionalTopology
