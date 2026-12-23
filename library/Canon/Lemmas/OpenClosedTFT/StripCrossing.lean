/-
Pressing the plane to one side of a line, and the crossing lemma.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.DecoratedSurface
import Canon.Lemmas.ContinuousLog.Square

/-!
# Two lemmas on the strip

The line can be pressed to one side of a point, fixing what is further on that side; this is
used to place two surfaces side by side in the strip `ℝ × [0, 1]`.  Two paths from the bottom to
the top whose ends are in opposite order meet.

## Main statements

* `OpenClosedBorderedSurface.pressLeft_injective`, `OpenClosedBorderedSurface.pressLeft_lt`.
* `OpenClosedBorderedSurface.exists_crossing`: two such paths meet.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace OpenClosedBorderedSurface

/-! ### Pressing to one side of a line -/

/-- The increasing bounded function `y ↦ y / (4 (1 + y))` on the non-negative numbers. -/
def press (y : ℝ) : ℝ := y / (4 * (1 + y))

theorem press_mem {y : ℝ} (hy : 0 ≤ y) : 0 ≤ press y ∧ press y < 1 / 4 := by
  refine ⟨div_nonneg hy (by linarith), ?_⟩
  rw [press, div_lt_iff₀ (by linarith)]
  linarith

theorem eq_of_press_eq {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : press y = press z) : y = z := by
  rw [press, press, div_eq_div_iff (by linarith) (by linarith)] at h
  nlinarith

/-- The identity to the left of `c`; to the right everything is pressed into `[c, c + 1 / 4)`. -/
def pressLeft (c x : ℝ) : ℝ := min x c + press (max (x - c) 0)

theorem pressLeft_lt (c x : ℝ) : pressLeft c x < c + 1 / 4 := by
  have h := (press_mem (le_max_right (x - c) 0)).2
  unfold pressLeft
  linarith [min_le_right x c]

theorem pressLeft_of_le {c x : ℝ} (h : x ≤ c) : pressLeft c x = x := by
  simp [pressLeft, min_eq_left h, max_eq_right (sub_nonpos.2 h), press]

theorem pressLeft_injective (c : ℝ) : Function.Injective (pressLeft c) := by
  intro x y h
  unfold pressLeft at h
  have hx := (press_mem (le_max_right (x - c) 0)).1
  have hy := (press_mem (le_max_right (y - c) 0)).1
  rcases le_total x c with h1 | h1 <;> rcases le_total y c with h2 | h2
  · simpa [min_eq_left h1, min_eq_left h2, max_eq_right (sub_nonpos.2 h1),
      max_eq_right (sub_nonpos.2 h2), press] using h
  · rw [min_eq_left h1, min_eq_right h2, max_eq_right (sub_nonpos.2 h1),
      max_eq_left (sub_nonneg.2 h2), show press 0 = 0 from zero_div _] at h
    have hp := (press_mem (sub_nonneg.2 h2)).1
    have := eq_of_press_eq (sub_nonneg.2 h2) le_rfl
      (show press (y - c) = press 0 by rw [show press 0 = 0 from zero_div _]; linarith)
    linarith
  · rw [min_eq_right h1, min_eq_left h2, max_eq_left (sub_nonneg.2 h1),
      max_eq_right (sub_nonpos.2 h2), show press 0 = 0 from zero_div _] at h
    have hp := (press_mem (sub_nonneg.2 h1)).1
    have := eq_of_press_eq (sub_nonneg.2 h1) le_rfl
      (show press (x - c) = press 0 by rw [show press 0 = 0 from zero_div _]; linarith)
    linarith
  · rw [min_eq_right h1, min_eq_right h2, max_eq_left (sub_nonneg.2 h1),
      max_eq_left (sub_nonneg.2 h2)] at h
    have := eq_of_press_eq (sub_nonneg.2 h1) (sub_nonneg.2 h2) (by linarith)
    linarith

theorem continuous_pressLeft : Continuous fun p : ℝ × ℝ => pressLeft p.1 p.2 := by
  refine (continuous_snd.min continuous_fst).add ?_
  have hm : Continuous fun p : ℝ × ℝ => max (p.2 - p.1) 0 := by fun_prop
  refine Continuous.div hm (by fun_prop) fun p => ?_
  have := le_max_right (p.2 - p.1) 0
  positivity

/-- A map into the strip whose heights are those of `e` and which is injective on each height
is an embedding of the compact source. -/
theorem isEmbedding_of_shift {W : Type u} [TopologicalSpace W] [CompactSpace W] {e : W → ℝ × ℝ}
    (he : Topology.IsEmbedding e) {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    (hinj : ∀ t, Function.Injective (g t)) :
    Topology.IsEmbedding fun x => ((g (e x).2 (e x).1, (e x).2) : ℝ × ℝ) := by
  refine (Continuous.isClosedEmbedding ?_ fun x y h => he.injective ?_).isEmbedding
  · exact (hg.comp (he.continuous.snd.prodMk he.continuous.fst)).prodMk he.continuous.snd
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [h₂] at h₁
    exact Prod.ext (hinj _ h₁) h₂

/-! ### Crossing -/

/-- **The crossing lemma.**  A path in the plane from `(a, 0)` to `(d, 1)` and one from `(b, 0)`
to `(c, 1)` meet, provided that the first path meets the line at height `0` only left of `b` and
the line at height `1` only right of `c`, and the second the former only right of `a` and the
latter only left of `d`. -/
theorem exists_crossing {γ δ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (hδ : Continuous δ) {a b c d : ℝ}
    (hγ0 : γ 0 = (a, 0)) (hγ1 : γ 1 = (d, 1)) (hδ0 : δ 0 = (b, 0)) (hδ1 : δ 1 = (c, 1))
    (hγb : ∀ t, (γ t).2 = 0 → (γ t).1 < b) (hγt : ∀ t, (γ t).2 = 1 → c < (γ t).1)
    (hδb : ∀ t, (δ t).2 = 0 → a < (δ t).1) (hδt : ∀ t, (δ t).2 = 1 → (δ t).1 < d) :
    ∃ s t, γ s = δ t := by
  -- the parameters of the upper and of the lower edge of the square
  let s₁ : ℝ → ℝ := fun t => max 0 (2 * t - 1)
  let t₁ : ℝ → ℝ := fun t => max 0 (1 - 2 * t)
  let s₀ : ℝ → ℝ := fun t => min 1 (2 * t)
  let t₀ : ℝ → ℝ := fun t => min 1 (2 - 2 * t)
  let toC : ℝ × ℝ → ℂ := fun p => Complex.equivRealProdCLM.symm p
  let f : ℝ × ℝ → ℂ := fun p => toC (γ ((1 - p.2) * s₀ p.1 + p.2 * s₁ p.1) -
    δ ((1 - p.2) * t₀ p.1 + p.2 * t₁ p.1))
  have hf : Continuous f := by fun_prop
  have hre : ∀ p, (toC p).re = p.1 := fun p => rfl
  have him : ∀ p, (toC p).im = p.2 := fun p => rfl
  have e0 : ∀ u, f (0, u) = toC (γ 0 - δ 1) := fun u => by
    simp only [f, s₀, s₁, t₀, t₁]
    norm_num
  have e1 : ∀ u, f (1, u) = toC (γ 1 - δ 0) := fun u => by
    simp only [f, s₀, s₁, t₀, t₁]
    norm_num
  suffices h : (∀ t, -f (t, 1) ∈ Complex.slitPlane) ∧ (∀ t, f (t, 0) ∈ Complex.slitPlane) ∧
      (f (0, 1)).im * (f (1, 1)).im < 0 by
    obtain ⟨p, -, hp⟩ := ContinuousLog.exists_eq_zero_of_square hf.continuousOn
      (fun u _ => (e0 u).trans (e0 1).symm) (fun u _ => (e1 u).trans (e1 1).symm)
      (fun t _ => h.1 t) (fun t _ => h.2.1 t) h.2.2
    exact ⟨(1 - p.2) * s₀ p.1 + p.2 * s₁ p.1, (1 - p.2) * t₀ p.1 + p.2 * t₁ p.1,
      sub_eq_zero.1 (Complex.equivRealProdCLM.symm.map_eq_zero_iff.1 hp)⟩
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · -- the upper edge, through the two points below
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
    simp only [f, hre, him, sub_self, zero_mul, one_mul, zero_add, Prod.fst_sub, Prod.snd_sub]
    rcases le_total t (1 / 2) with h | h
    · have hs : s₁ t = 0 := max_eq_left (by linarith)
      rw [hs, hγ0]
      simp only [zero_sub, neg_neg, neg_sub]
      rcases eq_or_ne (δ (t₁ t)).2 0 with e | e
      · exact Or.inl (by linarith [hδb _ e])
      · exact Or.inr e
    · have hs : t₁ t = 0 := max_eq_left (by linarith)
      rw [hs, hδ0]
      simp only [sub_zero, neg_sub]
      rcases eq_or_ne (γ (s₁ t)).2 0 with e | e
      · exact Or.inl (by linarith [hγb _ e])
      · exact Or.inr (neg_ne_zero.2 e)
  · -- the lower edge, through the two points above
    rw [Complex.mem_slitPlane_iff]
    simp only [f, hre, him, sub_zero, one_mul, zero_mul, add_zero, Prod.fst_sub, Prod.snd_sub]
    rcases le_total t (1 / 2) with h | h
    · have hs : t₀ t = 1 := min_eq_left (by linarith)
      rw [hs, hδ1]
      rcases eq_or_ne (γ (s₀ t)).2 1 with e | e
      · exact Or.inl (by linarith [hγt _ e])
      · exact Or.inr (sub_ne_zero.2 e)
    · have hs : s₀ t = 1 := min_eq_left (by linarith)
      rw [hs, hγ1]
      rcases eq_or_ne (δ (t₀ t)).2 1 with e | e
      · exact Or.inl (by linarith [hδt _ e])
      · exact Or.inr (sub_ne_zero.2 e.symm)
  · rw [e0, e1, him, him, hγ0, hγ1, hδ0, hδ1]
    norm_num [Prod.snd_sub]

end OpenClosedBorderedSurface

end
