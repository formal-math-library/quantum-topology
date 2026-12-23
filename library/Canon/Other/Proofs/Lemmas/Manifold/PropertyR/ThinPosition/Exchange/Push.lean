import Canon.Other.Proofs.Lemmas.Manifold.DisplacementIsotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushing a level plane to a graph

In an open copy of the plane times the line, the level plane is pushed along the lines to the
graph of a small function of compact support by an isotopy that fixes both faces of a slab; each
vertical segment of the slab stays on its line.

## Main definitions

* `Canon.ThinPosition.levelPush`

## Main results

* `Canon.ThinPosition.exists_levelPush`, `Canon.ThinPosition.image_levelPush_uIcc`
-/

noncomputable section

open Set Function Topology

namespace Canon.ThinPosition

/-- The line moved so that `y₀` goes to `y₀ + d`, fixed at distance `δ` or more from `y₀` and
piecewise linear between. -/
def levelPush (y₀ δ d y : ℝ) : ℝ := y + d * max 0 (1 - |y - y₀| / δ)

variable {y₀ δ d : ℝ}

lemma levelPush_self : levelPush y₀ δ d y₀ = y₀ + d := by simp [levelPush]

lemma levelPush_of_le (hδ : 0 < δ) {y : ℝ} (hy : δ ≤ |y - y₀|) : levelPush y₀ δ d y = y := by
  simp [levelPush, max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 hy))]

lemma levelPush_zero {y : ℝ} : levelPush y₀ δ 0 y = y := by simp [levelPush]

lemma strictMono_levelPush (hd : |d| < δ) : StrictMono (levelPush y₀ δ d) := by
  intro y y' hy
  have hδ : 0 < δ := (abs_nonneg d).trans_lt hd
  set T := fun x => max 0 (1 - |x - y₀| / δ)
  have hT : |T y' - T y| ≤ (y' - y) / δ := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa using div_nonneg (sub_pos.2 hy).le hδ.le
    · rw [sub_sub_sub_cancel_left, div_sub_div_same, abs_div, abs_of_pos hδ]
      refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_) hδ.le
      rw [sub_sub_sub_cancel_right, abs_sub_comm, abs_of_pos (sub_pos.2 hy)]
  have h : |d * (T y' - T y)| < y' - y := by
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hT (abs_nonneg d)) ?_
    rw [mul_div_assoc', div_lt_iff₀ hδ]
    nlinarith [sub_pos.2 hy]
  have := (abs_lt.1 h).1
  show y + d * T y < y' + d * T y'
  linarith [mul_sub d (T y') (T y)]

/-- A half of the slab goes onto the segment from its face to the pushed level. -/
theorem image_levelPush_uIcc (hd : |d| < δ) {y₁ : ℝ} (hy₁ : |y₁ - y₀| = δ) :
    levelPush y₀ δ d '' uIcc y₁ y₀ = uIcc y₁ (y₀ + d) := by
  have hδ : 0 < δ := (abs_nonneg d).trans_lt hd
  have hc : Continuous (levelPush y₀ δ d) := by unfold levelPush; fun_prop
  rw [hc.continuousOn.image_uIcc_of_monotoneOn ((strictMono_levelPush hd).monotone.monotoneOn _),
    levelPush_self, levelPush_of_le hδ hy₁.ge]

/-- In an open copy of the plane times the line an isotopy pushes the level plane to a graph. -/
theorem exists_levelPush {X : Type*} [TopologicalSpace X] [T2Space X] {e : ℂ × ℝ → X}
    (he : IsOpenEmbedding e) {f : ℂ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hfb : ∀ z, |f z| < δ) :
    ∃ h : X ≃ₜ X, AreIsotopic (Homeomorph.refl X) h ∧
      ∀ q : ℂ × ℝ, h (e q) = e (q.1, levelPush y₀ δ (f q.1) q.2) := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt (hfb 0)
  let v : ℂ × ℝ → ℂ × ℝ := fun q => (0, f q.1 * max 0 (1 - |q.2 - y₀| / δ))
  have hv : Continuous v := by fun_prop
  have hsupp : HasCompactSupport v := by
    refine HasCompactSupport.intro (hfs.prod (isCompact_Icc (a := y₀ - δ) (b := y₀ + δ)))
      fun q hq => ?_
    rcases not_and_or.1 hq with h | h
    · simp [v, image_eq_zero_of_notMem_tsupport h]
    · have : δ ≤ |q.2 - y₀| := by
        by_contra! hlt
        exact h ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
      simp [v, max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 this))]
  obtain ⟨h, hiso, hh, -⟩ := exists_isotopic_of_displacement he hv hsupp fun τ hτ q q' hqq => by
    obtain ⟨z, y⟩ := q
    obtain ⟨z', y'⟩ := q'
    simp only [v, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Prod.mk.injEq,
      smul_eq_mul, ← mul_assoc] at hqq
    obtain ⟨rfl, hqq⟩ := hqq
    refine Prod.ext rfl ((strictMono_levelPush (y₀ := y₀) (δ := δ) (d := τ * f z) ?_).injective hqq)
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans_lt (hfb z)
  exact ⟨h, hiso, fun q => by rw [hh]; exact congrArg e (Prod.ext (add_zero _) rfl)⟩

end Canon.ThinPosition

end
