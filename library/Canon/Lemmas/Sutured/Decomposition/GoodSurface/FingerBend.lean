/-
The bends of the finger moves.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.FingerProfile

/-!
# Finger bends

A thin window with the single level `2` or `-2` is bent by a dip, one with levels in `[1/4, 3/4]`
by a swing.  Both bends keep the skewed fibres alike at the walls.

## Main definitions

* `Sutured.GoodSurface.Window.dipBend`: the dip of the level `2 σ`.
* `Sutured.GoodSurface.Window.swingBend`: the swing of levels in `[1/4, 3/4]`.
* `Sutured.GoodSurface.Window.Bend.IsStable`: skewed fibres stay alike at the walls.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

/-- Numbers that lie alike are on the same closed sides of the walls. -/
theorem AlikeAtWalls.iffs {a b : ℝ} (h : AlikeAtWalls a b) :
    (1 ≤ a ↔ 1 ≤ b) ∧ (a ≤ -1 ↔ b ≤ -1) ∧ (|a| ≤ 1 ↔ |b| ≤ 1) := by
  rcases h with rfl | h
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  have h1 := h 1 (by simp)
  have h2 := h (-1) (by simp)
  simp only [abs_le]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro hh <;> try constructor
  all_goals rcases h1 with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h2 with ⟨r, t⟩ | ⟨r, t⟩
  all_goals linarith

theorem AlikeAtWalls.units_mul {a b : ℝ} (h : AlikeAtWalls a b) (σ : ℤˣ) :
    AlikeAtWalls ((σ : ℤ) * a) ((σ : ℤ) * b) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using h
  · simpa using h.neg

theorem abs_units_cast (σ : ℤˣ) : |((σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

namespace Window

variable (W : Window S)

variable {W} in
/-- Along the skewed fibres of a bend the new height keeps its place at the walls. -/
def Bend.IsStable (B : W.Bend) : Prop :=
  ∀ c ∈ W.levels, ∀ u s, |s| ≤ W.width →
    AlikeAtWalls (c + s + B.height (u - B.skew u * s)) (c + B.height u)

/-- The dip of the level `2 σ` to `-2 σ` and back. -/
def dipBend (σ : ℤˣ) (hl : W.levels = {2 * ((σ : ℤ) : ℝ)}) (hw : W.width ≤ fingerWidth) :
    W.Bend where
  height u := (σ : ℤ) * dipHeight u
  skew u := (σ : ℤ) * dipSkew u
  contDiff_height := contDiff_const.mul contDiff_dipHeight
  contDiff_skew := contDiff_const.mul contDiff_dipSkew
  height_eq_zero u hu := by rw [dipHeight_eq_zero hu, mul_zero]
  skew_eq_zero u hu := by rw [dipSkew_eq_zero hu, mul_zero]
  abs_height_le u := by
    obtain ⟨a, b⟩ := dipHeight_mem u
    rw [abs_mul, abs_units_cast, one_mul, abs_le]
    constructor <;> linarith
  skew_small u := by
    rw [deriv_const_mul_field, abs_mul, abs_units_cast, one_mul]
    exact dipSkew_small W.width_pos hw u
  deriv_ne_zero c hc u s hs h := by
    rw [deriv_const_mul_field]
    refine mul_ne_zero (by exact_mod_cast σ.ne_zero) ?_
    have hs' : |((σ : ℤ) : ℝ) * s| ≤ 1 / 64 := by
      rw [abs_mul, abs_units_cast, one_mul]
      exact hs.trans (hw.trans fingerWidth_le)
    refine dip_deriv_ne_zero hs' ?_
    rw [hl, Finset.mem_singleton] at hc
    subst hc
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using h
    · simp only [mem_insert_iff, mem_singleton_iff, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul, mul_neg, mul_one] at h ⊢
      rcases h with h | h | h
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
  side_stable c hc u s hs := by
    have hs' : |((σ : ℤ) : ℝ) * s| ≤ 1 / 64 := by
      rw [abs_mul, abs_units_cast, one_mul]
      exact hs.trans (hw.trans fingerWidth_le)
    have h := ((dip_stable u hs').units_mul σ).iffs
    rw [hl, Finset.mem_singleton] at hc
    subst hc
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        mul_neg, mul_one, neg_neg, neg_add_rev] at h ⊢ <;>
      ring_nf at h ⊢ <;> exact ⟨h.1, h.2.1⟩

theorem isStable_dipBend (σ : ℤˣ) (hl : W.levels = {2 * ((σ : ℤ) : ℝ)})
    (hw : W.width ≤ fingerWidth) : (W.dipBend σ hl hw).IsStable := by
  intro c hc u s hs
  have hs' : |((σ : ℤ) : ℝ) * s| ≤ 1 / 64 := by
    rw [abs_mul, abs_units_cast, one_mul]
    exact hs.trans (hw.trans fingerWidth_le)
  rw [hl, Finset.mem_singleton] at hc
  subst hc
  convert (dip_stable u hs').units_mul σ using 1 <;>
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [dipBend] <;> ring_nf

/-- The swing of levels in `[1/4, 3/4]` above `1`, below `-1` and back. -/
def swingBend (hl : ∀ c ∈ W.levels, c ∈ Icc (1 / 4 : ℝ) (3 / 4)) (hw : W.width ≤ fingerWidth) :
    W.Bend where
  height := swingHeight
  skew := swingSkew
  contDiff_height := contDiff_swingHeight
  contDiff_skew := contDiff_swingSkew
  height_eq_zero _ hu := swingHeight_eq_zero hu
  skew_eq_zero _ hu := swingSkew_eq_zero hu
  abs_height_le u := by
    obtain ⟨a, b⟩ := swingHeight_mem u
    rw [abs_le]
    constructor <;> linarith
  skew_small := swingSkew_small W.width_pos hw
  deriv_ne_zero c hc _ _ hs := swing_deriv_ne_zero (hl c hc) (hs.trans (hw.trans fingerWidth_le))
  side_stable c hc u _ hs :=
    have h := (swing_stable (hl c hc) u (hs.trans (hw.trans fingerWidth_le))).iffs
    ⟨h.1, h.2.1⟩

theorem isStable_swingBend (hl : ∀ c ∈ W.levels, c ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hw : W.width ≤ fingerWidth) : (W.swingBend hl hw).IsStable :=
  fun c hc u _ hs => swing_stable (hl c hc) u (hs.trans (hw.trans fingerWidth_le))

end Window

end Sutured.GoodSurface
