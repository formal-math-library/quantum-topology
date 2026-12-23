/-
Hybrids of two disjoint knots following the same chain of charts.
-/
import Canon.Lemmas.Skein.Homotopy.Bridge
import Canon.Lemmas.Skein.Homotopy.Splice
import Canon.Lemmas.Skein.Homotopy.CoreRelation

/-!
# Hybrids

Let `c` be a core system, `i` one of its indices, and `k'` a closed curve which does not meet the
curve `c i` and which may replace it: the curves `c` with `c i` replaced by `k'` form a core
system as well.  Given a bridge `B₀` from `c i` to `k'` at the parameter `0` and a bridge `B` from
`k'` back to `c i` at a parameter `σ` between `0` and `1`, the *hybrid* is the system `c` in which
the arc of `c i` over the parameters from `0` to `σ` is replaced by the first bridge, the arc of
`k'` and the second bridge.  It is a core system.

If all arcs concerned lie in the image of one whole-space chart, passing from the hybrid at one
parameter `σ'` to the hybrid at the next parameter `σ`, from `c` to the first hybrid, and from the
last hybrid to the system with `c i` replaced by `k'`, replaces one arc inside the chart by
another one: these are arc moves, and the systems are related by every relation which allows
arc moves.

## Main definitions and results

* `Skein.Homotopy.ArcMove r`: the arc move, the statement that two core systems which differ by
  an arc inside a whole-space chart are related by the core relation `r`.
* `Skein.Homotopy.hybrid`: the hybrid.
* `Skein.Homotopy.isCoreSystem_hybrid`: the hybrid is a core system.
* `Skein.Homotopy.rel_hybrid_first`, `rel_hybrid_next`, `rel_hybrid_last`: the three
  kinds of steps.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The standing hypotheses for hybrids: `c` is a core system, replacing its `i`-th curve by the
closed curve `k'` gives a core system again, the curves `c i` and `k'` do not meet, and `B₀` is a
bridge from `c i` to `k'` at the parameter `0`, of width `τ`, through the set `U₀`, and off a set
`T₀` containing all points of the curves `c j` and `k'`. -/
structure IsHybridBase (I : ModelWithCorners ℝ E H) {n : ℕ} (c : Fin n → ℝ → M) (i : Fin n)
    (k' : ℝ → M) (τ : ℝ) (U₀ T₀ : Set M) (B₀ : ℝ → M) : Prop where
  /-- The curves `c` form a core system. -/
  core : IsCoreSystem I c
  /-- The curves `c` with `c i` replaced by `k'` form a core system. -/
  core' : IsCoreSystem I (update c i k')
  /-- The curves `c i` and `k'` do not meet. -/
  ne : ∀ s t, c i s ≠ k' t
  /-- The width of the bridges is positive. -/
  pos : 0 < τ
  /-- The bridge at the parameter `0`. -/
  bridge : IsBridge I (c i) k' 0 τ U₀ T₀ B₀
  /-- The bridge at `0` avoids the curves `c j`. -/
  mem : ∀ j t, c j t ∈ T₀
  /-- The bridge at `0` avoids the curve `k'`. -/
  mem' : ∀ t, k' t ∈ T₀

/-- A junction of a hybrid: a parameter `σ` with `4τ < σ < 1 - 4τ` and a bridge `B` from `k'` to
`c i` at `σ`, of width `τ`, through the set `U`, and off a set `T` containing all points of the
curves `c j`, of `k'` and of the bridge `B₀` at the parameter `0`. -/
structure IsJunction (I : ModelWithCorners ℝ E H) {n : ℕ} (c : Fin n → ℝ → M) (i : Fin n)
    (k' : ℝ → M) (τ : ℝ) (B₀ : ℝ → M) (σ : ℝ) (U T : Set M) (B : ℝ → M) : Prop where
  /-- The junction is well after the parameter `0`. -/
  lt : 4 * τ < σ
  /-- The junction is well before the parameter `1`. -/
  lt_one : σ + 4 * τ < 1
  /-- The bridge at the junction. -/
  bridge : IsBridge I k' (c i) σ τ U T B
  /-- The bridge at the junction avoids the curves `c j`. -/
  mem : ∀ j t, c j t ∈ T
  /-- The bridge at the junction avoids the curve `k'`. -/
  mem' : ∀ t, k' t ∈ T
  /-- The bridge at the junction avoids the bridge at `0`. -/
  mem₀ : ∀ t, B₀ t ∈ T

/-- The arc of a hybrid: the bridge `B₀` up to the parameter `σ / 2`, the bridge `B` after it.
Between the two bridges both are the curve `k'`. -/
def hybridArc (σ : ℝ) (B₀ B : ℝ → M) (s : ℝ) : M :=
  if s ≤ σ / 2 then B₀ s else B s

/-- The **hybrid** of the core system `c` and the curve `k'` replacing `c i`: the arc of `c i`
over the parameters from `-2τ` to `σ + 2τ` is replaced by the bridge `B₀` from `c i` to `k'` at
`0`, the curve `k'`, and the bridge `B` from `k'` back to `c i` at `σ`. -/
def hybrid {n : ℕ} (c : Fin n → ℝ → M) (i : Fin n) (σ τ : ℝ) (B₀ B : ℝ → M) : Fin n → ℝ → M :=
  splice c i (σ / 2) (σ / 2 + 2 * τ) (hybridArc σ B₀ B)

section Hybrid

variable {n : ℕ} {c : Fin n → ℝ → M} {i : Fin n} {k' : ℝ → M} {τ σ : ℝ} {U₀ T₀ U T : Set M}
  {B₀ B : ℝ → M}

/-- The points of the arc of a hybrid: a point of `c i` before the first bridge or after the
second, a point of `k'` between the bridges, or a point of the middle interval of one of the
bridges. -/
theorem hybridArc_cases (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) (s : ℝ) :
    (hybridArc σ B₀ B s = c i s ∧ (s ≤ -(τ / 2) ∨ σ + τ / 2 ≤ s)) ∨
      (hybridArc σ B₀ B s = k' s ∧ τ / 2 ≤ s ∧ s ≤ σ - τ / 2) ∨
      (hybridArc σ B₀ B s = B₀ s ∧ |s| < τ / 2) ∨
      (hybridArc σ B₀ B s = B s ∧ |s - σ| < τ / 2) := by
  have hτ := hD.pos
  have hσ := hJ.lt
  unfold hybridArc
  by_cases h : s ≤ σ / 2
  · rw [if_pos h]
    rcases le_or_gt s (-(τ / 2)) with h1 | h1
    · exact Or.inl ⟨hD.bridge.eq_left s (by linarith), Or.inl h1⟩
    · rcases lt_or_ge s (τ / 2) with h2 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, abs_lt.2 ⟨h1, h2⟩⟩))
      · exact Or.inr (Or.inl ⟨hD.bridge.eq_right s (by linarith), h2, by linarith⟩)
  · rw [if_neg h]
    have h' := not_le.1 h
    rcases le_or_gt s (σ - τ / 2) with h1 | h1
    · exact Or.inr (Or.inl ⟨hJ.bridge.eq_left s h1, by linarith, h1⟩)
    · rcases lt_or_ge s (σ + τ / 2) with h2 | h2
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, abs_lt.2 ⟨by linarith, by linarith⟩⟩))
      · exact Or.inl ⟨hJ.bridge.eq_right s h2, Or.inr h2⟩

/-- Between the two bridges the arc of a hybrid is the curve `k'`. -/
theorem hybridArc_eq_of_le_of_le (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) {s : ℝ} (h1 : τ / 2 ≤ s) (h2 : s ≤ σ - τ / 2) :
    hybridArc σ B₀ B s = k' s := by
  unfold hybridArc
  by_cases h : s ≤ σ / 2
  · rw [if_pos h]
    exact hD.bridge.eq_right s (by linarith)
  · rw [if_neg h]
    exact hJ.bridge.eq_left s h2

/-- The arc of a hybrid is smooth. -/
theorem contMDiff_hybridArc (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (hybridArc σ B₀ B) := by
  have hτ := hD.pos
  have hσ := hJ.lt
  have hk' : ContMDiff 𝓘(ℝ, ℝ) I ∞ k' := by
    have h1 := hD.core'.1 i
    rwa [update_self] at h1
  intro s
  rcases lt_trichotomy s (σ / 2) with hs | hs | hs
  · refine hD.bridge.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    exact if_pos (le_of_lt ht)
  · refine hk'.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (τ / 2) (σ - τ / 2) from
      ⟨by linarith, by linarith⟩)] with t ht
    exact hybridArc_eq_of_le_of_le hD hJ ht.1.le ht.2.le
  · refine hJ.bridge.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact if_neg (not_le.2 ht)

/-- The arc of a hybrid is immersed. -/
theorem injective_mfderiv_hybridArc (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) (s : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (hybridArc σ B₀ B) s) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (hybridArc σ B₀ B) s :=
    (contMDiff_hybridArc hD hJ).mdifferentiableAt (by simp)
  by_cases hs : s ≤ σ / 2
  · rw [mfderiv_eq_of_forall_le hd (hD.bridge.contMDiff.mdifferentiableAt (by simp))
      fun t ht => if_pos (ht.trans hs)]
    exact hD.bridge.injective_mfderiv s
  · have hs' := not_le.1 hs
    rw [mfderiv_eq_of_forall_ge hd (hJ.bridge.contMDiff.mdifferentiableAt (by simp))
      fun t ht => if_neg (not_le.2 (hs'.trans_le ht))]
    exact hJ.bridge.injective_mfderiv s

/-- Two parameters at distance less than `1` which differ by an integer are equal. -/
theorem eq_of_exists_int_of_abs_lt {s s' : ℝ} (h : ∃ z : ℤ, s' = s + z) (hlt : |s - s'| < 1) :
    s = s' := by
  obtain ⟨z, rfl⟩ := h
  have h1 : |(z : ℝ)| < 1 := by
    have h2 : s - (s + (z : ℝ)) = -(z : ℝ) := by ring
    rwa [h2, abs_neg] at hlt
  have h3 : |z| < 1 := by exact_mod_cast h1
  have h4 : z = 0 := Int.abs_lt_one_iff.1 h3
  rw [h4]
  simp

/-- The arc of a hybrid is injective on its window. -/
theorem injOn_hybridArc (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) :
    InjOn (hybridArc σ B₀ B) (Metric.ball (σ / 2) (σ / 2 + 2 * τ)) := by
  intro s hs s' hs' heq
  have hτ := hD.pos
  rw [Metric.mem_ball, Real.dist_eq] at hs hs'
  have hs1 := abs_lt.1 hs
  have hs1' := abs_lt.1 hs'
  have hlt : |s - s'| < 1 := abs_lt.2 ⟨by linarith [hJ.lt_one], by linarith [hJ.lt_one]⟩
  have hkk : ∀ t t', k' t = k' t' → ∃ z : ℤ, t' = t + z := fun t t' h =>
    (hD.core'.2.2.2.1 i i t t' (by rw [update_self]; exact h)).2
  have hIoo₀ : ∀ {t : ℝ}, |t| < τ / 2 → t ∈ Ioo (0 - τ / 2) (0 + τ / 2) := fun {t} ht =>
    ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  have hIoo : ∀ {t : ℝ}, |t - σ| < τ / 2 → t ∈ Ioo (σ - τ / 2) (σ + τ / 2) := fun {t} ht =>
    ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  have hn₀ : ∀ {t : ℝ}, |t| < τ / 2 → B₀ t ∉ T₀ := fun {t} ht =>
    hD.bridge.notMem t (by rwa [sub_zero])
  rcases hybridArc_cases hD hJ s with ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases hybridArc_cases hD hJ s' with ⟨h2, -⟩ | ⟨h2, -, -⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] at heq
  · exact eq_of_exists_int_of_abs_lt (hD.core.2.2.2.1 i i s s' heq).2 hlt
  · exact absurd heq (hD.ne s s')
  · exact absurd (by rw [← heq]; exact hD.mem i s) (hn₀ h2')
  · exact absurd (by rw [← heq]; exact hJ.mem i s) (hJ.bridge.notMem s' h2')
  · exact absurd heq.symm (hD.ne s' s)
  · exact eq_of_exists_int_of_abs_lt (hkk s s' heq) hlt
  · exact absurd (by rw [← heq]; exact hD.mem' s) (hn₀ h2')
  · exact absurd (by rw [← heq]; exact hJ.mem' s) (hJ.bridge.notMem s' h2')
  · exact absurd (by rw [heq]; exact hD.mem i s') (hn₀ h1')
  · exact absurd (by rw [heq]; exact hD.mem' s') (hn₀ h1')
  · exact hD.bridge.injOn (hIoo₀ h1') (hIoo₀ h2') heq
  · exact absurd (by rw [← heq]; exact hJ.mem₀ s) (hJ.bridge.notMem s' h2')
  · exact absurd (by rw [heq]; exact hJ.mem i s') (hJ.bridge.notMem s h1')
  · exact absurd (by rw [heq]; exact hJ.mem' s') (hJ.bridge.notMem s h1')
  · exact absurd (by rw [heq]; exact hJ.mem₀ s') (hJ.bridge.notMem s h1')
  · exact hJ.bridge.injOn (hIoo h1') (hIoo h2') heq

/-- The arc of a hybrid meets the curves `c j` only at parameters of its window. -/
theorem hybridArc_eq_apply (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) {s : ℝ} (hs : |s - σ / 2| < σ / 2 + 2 * τ)
    {j : Fin n} {s' : ℝ} (h : hybridArc σ B₀ B s = c j s') :
    j = i ∧ ∃ z : ℤ, |s' + z - σ / 2| < σ / 2 + 2 * τ := by
  rcases hybridArc_cases hD hJ s with ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rw [h1] at h
  · obtain ⟨hij, z, hz⟩ := hD.core.2.2.2.1 i j s s' h
    refine ⟨hij.symm, -z, ?_⟩
    have h2 : s' + ((-z : ℤ) : ℝ) - σ / 2 = s - σ / 2 := by
      rw [hz]
      push_cast
      ring
    rwa [h2]
  · exfalso
    by_cases hj : j = i
    · subst hj
      exact hD.ne s' s h.symm
    · have h2 : update c i k' i s = update c i k' j s' := by
        rw [update_self, update_of_ne hj]
        exact h
      exact hj (hD.core'.2.2.2.1 i j s s' h2).1.symm
  · exact absurd (by rw [h]; exact hD.mem j s') (hD.bridge.notMem s (by rwa [sub_zero]))
  · exact absurd (by rw [h]; exact hJ.mem j s') (hJ.bridge.notMem s h1')

/-- **The hybrid is a core system.** -/
theorem isCoreSystem_hybrid (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) : IsCoreSystem I (hybrid c i σ τ B₀ B) := by
  have hτ := hD.pos
  refine isCoreSystem_splice hD.core i (ρ' := σ / 2 + τ) (by linarith) (by linarith [hJ.lt_one])
    (contMDiff_hybridArc hD hJ).contMDiffOn ?_
    (fun s _ => injective_mfderiv_hybridArc hD hJ s) (injOn_hybridArc hD hJ) ?_
    (fun s hs j s' h => hybridArc_eq_apply hD hJ hs h)
  · intro s hs1 _
    unfold hybridArc
    rcases le_abs.1 hs1 with h | h
    · rw [if_neg (by linarith [hJ.lt])]
      exact hJ.bridge.eq_right s (by linarith)
    · rw [if_pos (by linarith [hJ.lt])]
      exact hD.bridge.eq_left s (by linarith)
  · intro s _
    unfold hybridArc
    split_ifs
    · exact hD.bridge.isInteriorPoint s
    · exact hJ.bridge.isInteriorPoint s

/-- On its window the hybrid is its arc. -/
theorem hybrid_apply_of_lt (hJ : IsJunction I c i k' τ B₀ σ U T B) {s : ℝ}
    (h1 : -(2 * τ) < s) (h2 : s < σ + 2 * τ) :
    hybrid c i σ τ B₀ B i s = hybridArc σ B₀ B s :=
  splice_of_abs_lt (by linarith [hJ.lt_one]) (abs_lt.2 ⟨by linarith, by linarith⟩)

omit [TopologicalSpace M] in
/-- After its window, up to the next translate of the window, the hybrid is the old curve. -/
theorem hybrid_apply_of_le {s : ℝ} (h1 : σ + 2 * τ ≤ s) (h2 : s ≤ 1 - 2 * τ) :
    hybrid c i σ τ B₀ B i s = c i s := by
  refine splice_of_not ?_
  rintro ⟨-, z, hz⟩
  have h3 := abs_lt.1 hz
  rcases lt_trichotomy z 0 with hz0 | hz0 | hz0
  · have h4 : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz0
    linarith [h3.1]
  · subst hz0
    simp only [Int.cast_zero, add_zero] at h3
    linarith [h3.2]
  · have h4 : (1 : ℝ) ≤ z := by exact_mod_cast hz0
    linarith [h3.2]

omit [TopologicalSpace M] in
/-- The other curves of a hybrid are the old ones. -/
theorem hybrid_apply_of_ne {j : Fin n} (hj : j ≠ i) (s : ℝ) :
    hybrid c i σ τ B₀ B j s = c j s :=
  splice_of_not fun h => hj h.1

/-- The points of the curve of a hybrid over one period: a point of `c i` before the first bridge
or after the second, a point of `k'` between the bridges, or a point of the middle interval of
one of the bridges. -/
theorem hybrid_cases (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) {s : ℝ} (h1 : -(2 * τ) < s) (h2 : s ≤ 1 - 2 * τ) :
    (hybrid c i σ τ B₀ B i s = c i s ∧ (s ≤ -(τ / 2) ∨ σ + τ / 2 ≤ s)) ∨
      (hybrid c i σ τ B₀ B i s = k' s ∧ τ / 2 ≤ s ∧ s ≤ σ - τ / 2) ∨
      (hybrid c i σ τ B₀ B i s = B₀ s ∧ |s| < τ / 2) ∨
      (hybrid c i σ τ B₀ B i s = B s ∧ |s - σ| < τ / 2) := by
  rcases lt_or_ge s (σ + 2 * τ) with h3 | h3
  · rw [hybrid_apply_of_lt hJ h1 h3]
    exact hybridArc_cases hD hJ s
  · exact Or.inl ⟨hybrid_apply_of_le h3 h2, Or.inr (by linarith [hD.pos])⟩

/-- The points of the curve of a hybrid over an interval of parameters lie in a set which
contains the points of `c i`, of `k'` and of the middle intervals of the two bridges over that
interval. -/
theorem hybrid_mem (hD : IsHybridBase I c i k' τ U₀ T₀ B₀)
    (hJ : IsJunction I c i k' τ B₀ σ U T B) {Q : Set M} {a b : ℝ} (ha : -(2 * τ) < a)
    (hb : b ≤ 1 - 2 * τ) (hc : ∀ s, a ≤ s → s ≤ b → c i s ∈ Q)
    (hk : ∀ s, a ≤ s → s ≤ b → k' s ∈ Q) (h₀ : ∀ s, a ≤ s → s ≤ b → |s| < τ / 2 → B₀ s ∈ Q)
    (hB : ∀ s, a ≤ s → s ≤ b → |s - σ| < τ / 2 → B s ∈ Q) {s : ℝ} (hs1 : a ≤ s) (hs2 : s ≤ b) :
    hybrid c i σ τ B₀ B i s ∈ Q := by
  rcases hybrid_cases hD hJ (lt_of_lt_of_le ha hs1) (hs2.trans hb) with
    ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · exact hc s hs1 hs2
  · exact hk s hs1 hs2
  · exact h₀ s hs1 hs2 h'
  · exact hB s hs1 hs2 h'

end Hybrid

/-! ### The steps between hybrids are arc moves -/

section Steps

variable [IsManifold I ∞ M]

/-- The **arc move**: two core systems are related if they agree except on a window of length less
than `1` of one of their curves, and in both systems the arc over the closed window lies in the
image of one smooth injective orientation-preserving map of `ℝ³` into `M`. -/
def ArcMove {o : Manifold.Orientation I M} (r : CoreRelation o) : Prop :=
  ∀ {n : ℕ} {c c' : Fin n → ℝ → M}, IsCoreSystem I c → IsCoreSystem I c' →
    ∀ {ψ : EuclideanSpace ℝ (Fin 3) → M}, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ →
      Injective ψ → (Manifold.Orientation.euclidean 3).Preserves o ψ → ∀ (i₀ : Fin n) {m ρ : ℝ},
        0 < ρ → ρ < 1 / 2 → (∀ s, |s - m| ≤ ρ → c i₀ s ∈ range ψ) →
          (∀ s, |s - m| ≤ ρ → c' i₀ s ∈ range ψ) →
            (∀ j s, ¬ (j = i₀ ∧ ∃ k : ℤ, |s + k - m| < ρ) → c' j s = c j s) → r.Rel c c'

variable {n : ℕ} {c : Fin n → ℝ → M} {i : Fin n} {k' : ℝ → M} {τ σ : ℝ} {U₀ T₀ U T : Set M}
  {B₀ B : ℝ → M} {o : Manifold.Orientation I M} {r : CoreRelation o}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {g : M → EuclideanSpace ℝ (Fin 3)}

/-- **The first step.**  If the arcs of `c i` and of `k'` over the parameters from `-2τ` to
`σ + 2τ` and the middle arcs of the two bridges lie in the image of a whole-space chart, the core
system `c` is related to the hybrid at the junction `σ`. -/
theorem rel_hybrid_first (hArc : ArcMove r) (h : IsWholeChart o ψ g)
    (hD : IsHybridBase I c i k' τ U₀ T₀ B₀) (hJ : IsJunction I c i k' τ B₀ σ U T B)
    (hQ : ∀ s, -(2 * τ) ≤ s → s ≤ σ + 2 * τ → c i s ∈ range ψ ∧ k' s ∈ range ψ)
    (hU₀ : U₀ ⊆ range ψ) (hU : U ⊆ range ψ) : r.Rel c (hybrid c i σ τ B₀ B) := by
  have hτ := hD.pos
  have hσ := hJ.lt
  have hσ1 := hJ.lt_one
  refine hArc hD.core (isCoreSystem_hybrid hD hJ) h.contMDiff h.injective h.preserves i
    (m := σ / 2) (ρ := σ / 2 + 2 * τ) (by linarith) (by linarith) ?_ ?_ ?_
  · intro s hs
    have h1 := abs_le.1 hs
    exact (hQ s (by linarith [h1.1]) (by linarith [h1.2])).1
  · intro s hs
    have h1 := abs_le.1 hs
    rcases eq_or_lt_of_le (show -(2 * τ) ≤ s by linarith [h1.1]) with h2 | h2
    · have h3 : hybrid c i σ τ B₀ B i s = c i s := by
        refine splice_of_not ?_
        rintro ⟨-, z, hz⟩
        have h4 := abs_lt.1 hz
        rcases lt_trichotomy z 0 with hz0 | hz0 | hz0
        · have h5 : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz0
          linarith [h4.1]
        · subst hz0
          simp only [Int.cast_zero, add_zero] at h4
          linarith [h4.1]
        · have h5 : (1 : ℝ) ≤ z := by exact_mod_cast hz0
          linarith [h4.2]
      rw [h3]
      exact (hQ s (by linarith) (by linarith [h1.2])).1
    · exact hybrid_mem hD hJ (a := s) (b := s) h2 (by linarith [h1.2])
        (fun t ht1 ht2 => (hQ t (by linarith) (by linarith [h1.2])).1)
        (fun t ht1 ht2 => (hQ t (by linarith) (by linarith [h1.2])).2)
        (fun t _ _ ht => hU₀ (hD.bridge.mem t (by rwa [sub_zero])))
        (fun t _ _ ht => hU (hJ.bridge.mem t ht)) le_rfl le_rfl
  · intro j s hjs
    exact splice_of_not hjs

/-- **The step from one junction to the next.**  If the arcs of `c i` and of `k'` over the
parameters from `σ' - 2τ` to `σ + 2τ` and the middle arcs of the bridges at `σ'` and at `σ` lie
in the image of a whole-space chart, the hybrids at the junctions `σ' < σ` are related. -/
theorem rel_hybrid_next (hArc : ArcMove r) (h : IsWholeChart o ψ g)
    (hD : IsHybridBase I c i k' τ U₀ T₀ B₀) {σ' : ℝ} {U' T' : Set M} {B' : ℝ → M}
    (hJ' : IsJunction I c i k' τ B₀ σ' U' T' B') (hJ : IsJunction I c i k' τ B₀ σ U T B)
    (hσσ' : σ' < σ)
    (hQ : ∀ s, σ' - 2 * τ ≤ s → s ≤ σ + 2 * τ → c i s ∈ range ψ ∧ k' s ∈ range ψ)
    (hU' : U' ⊆ range ψ) (hU : U ⊆ range ψ) :
    r.Rel (hybrid c i σ' τ B₀ B') (hybrid c i σ τ B₀ B) := by
  have hτ := hD.pos
  have hσ' := hJ'.lt
  have hσ1 := hJ.lt_one
  have hfar : ∀ t : ℝ, σ' - 2 * τ ≤ t → ¬ |t| < τ / 2 := fun t ht1 ht =>
    absurd (abs_lt.1 ht).2 (by linarith)
  refine hArc (isCoreSystem_hybrid hD hJ') (isCoreSystem_hybrid hD hJ) h.contMDiff h.injective
    h.preserves i (m := (σ' + σ) / 2) (ρ := (σ - σ') / 2 + 2 * τ) (by linarith) (by linarith)
    ?_ ?_ ?_
  · intro s hs
    have h1 := abs_le.1 hs
    have hs1 : σ' - 2 * τ ≤ s := by linarith [h1.1]
    have hs2 : s ≤ σ + 2 * τ := by linarith [h1.2]
    exact hybrid_mem hD hJ' (a := s) (b := s) (by linarith) (by linarith)
      (fun t ht1 ht2 => (hQ t (by linarith) (by linarith)).1)
      (fun t ht1 ht2 => (hQ t (by linarith) (by linarith)).2)
      (fun t ht1 _ ht => absurd ht (hfar t (by linarith)))
      (fun t _ _ ht => hU' (hJ'.bridge.mem t ht)) le_rfl le_rfl
  · intro s hs
    have h1 := abs_le.1 hs
    have hs1 : σ' - 2 * τ ≤ s := by linarith [h1.1]
    have hs2 : s ≤ σ + 2 * τ := by linarith [h1.2]
    exact hybrid_mem hD hJ (a := s) (b := s) (by linarith) (by linarith)
      (fun t ht1 ht2 => (hQ t (by linarith) (by linarith)).1)
      (fun t ht1 ht2 => (hQ t (by linarith) (by linarith)).2)
      (fun t ht1 _ ht => absurd ht (hfar t (by linarith)))
      (fun t _ _ ht => hU (hJ.bridge.mem t ht)) le_rfl le_rfl
  · intro j s hjs
    by_cases hj : j = i
    · subst hj
      obtain ⟨z, hz, -⟩ := existsUnique_add_zsmul_mem_Ioc (zero_lt_one' ℝ) s (-(2 * τ))
      rw [zsmul_one] at hz
      have hnt : ¬ |s + z - (σ' + σ) / 2| < (σ - σ') / 2 + 2 * τ := fun hz' => hjs ⟨rfl, z, hz'⟩
      rw [← (isCoreSystem_hybrid hD hJ).apply_add_intCast j s z,
        ← (isCoreSystem_hybrid hD hJ').apply_add_intCast j s z]
      rw [abs_lt, not_and_or, not_lt, not_lt] at hnt
      rcases hnt with hnt | hnt
      · have ht1 : s + z ≤ σ' - 2 * τ := by linarith
        rw [hybrid_apply_of_lt hJ hz.1 (by linarith), hybrid_apply_of_lt hJ' hz.1 (by linarith)]
        by_cases ht2 : s + z ≤ σ' / 2
        · unfold hybridArc
          rw [if_pos (by linarith), if_pos ht2]
        · rw [hybridArc_eq_of_le_of_le hD hJ (by linarith) (by linarith),
            hybridArc_eq_of_le_of_le hD hJ' (by linarith) (by linarith)]
      · have ht1 : σ + 2 * τ ≤ s + z := by linarith
        rw [hybrid_apply_of_le ht1 (by linarith [hz.2]),
          hybrid_apply_of_le (by linarith) (by linarith [hz.2])]
    · rw [hybrid_apply_of_ne hj, hybrid_apply_of_ne hj]

/-- **The last step.**  If the arcs of `c i` and of `k'` over the parameters from `σ - 2τ` to
`1 + 2τ` and the middle arcs of the bridges at `σ` and at `0` lie in the image of a whole-space
chart, the hybrid at the junction `σ` is related to the core system `c` with `c i`
replaced by `k'`. -/
theorem rel_hybrid_last (hArc : ArcMove r) (h : IsWholeChart o ψ g)
    (hD : IsHybridBase I c i k' τ U₀ T₀ B₀) (hJ : IsJunction I c i k' τ B₀ σ U T B)
    (hQ : ∀ s, σ - 2 * τ ≤ s → s ≤ 1 + 2 * τ → c i s ∈ range ψ ∧ k' s ∈ range ψ)
    (hU : U ⊆ range ψ) (hU₀ : U₀ ⊆ range ψ) :
    r.Rel (hybrid c i σ τ B₀ B) (update c i k') := by
  have hτ := hD.pos
  have hσ := hJ.lt
  have hσ1 := hJ.lt_one
  have hk'per : ∀ (t : ℝ) (z : ℤ), k' (t + z) = k' t := fun t z => by
    have h1 := hD.core'.apply_add_intCast i t z
    rwa [update_self] at h1
  refine hArc (isCoreSystem_hybrid hD hJ) hD.core' h.contMDiff h.injective h.preserves i
    (m := (σ + 1) / 2) (ρ := (1 - σ) / 2 + 2 * τ) (by linarith) (by linarith) ?_ ?_ ?_
  · intro s hs
    have h1 := abs_le.1 hs
    have hs1 : σ - 2 * τ ≤ s := by linarith [h1.1]
    have hs2 : s ≤ 1 + 2 * τ := by linarith [h1.2]
    rcases le_or_gt s (1 - 2 * τ) with h2 | h2
    · exact hybrid_mem hD hJ (a := s) (b := s) (by linarith) h2
        (fun t ht1 ht2 => (hQ t (by linarith) (by linarith)).1)
        (fun t ht1 ht2 => (hQ t (by linarith) (by linarith)).2)
        (fun t ht1 _ ht => absurd (abs_lt.1 ht).2 (by linarith))
        (fun t _ _ ht => hU (hJ.bridge.mem t ht)) le_rfl le_rfl
    · have hper := (isCoreSystem_hybrid hD hJ).apply_add_intCast i (s - 1) 1
      have h3 : hybrid c i σ τ B₀ B i s = hybrid c i σ τ B₀ B i (s - 1) := by
        rw [← hper]
        congr 1
        push_cast
        ring
      rw [h3]
      refine hybrid_mem hD hJ (a := s - 1) (b := s - 1) (by linarith) (by linarith)
        (fun t ht1 ht2 => ?_) (fun t ht1 ht2 => ?_)
        (fun t _ _ ht => hU₀ (hD.bridge.mem t (by rwa [sub_zero])))
        (fun t ht1 ht2 ht => absurd (abs_lt.1 ht).1 (by linarith)) le_rfl le_rfl
      · have h4 := (hQ (t + 1) (by linarith) (by linarith)).1
        rwa [hD.core.2.1 i t] at h4
      · have h4 := (hQ (t + 1) (by linarith) (by linarith)).2
        have h5 := hk'per t 1
        rw [Int.cast_one] at h5
        rwa [h5] at h4
  · intro s hs
    rw [update_self]
    have h1 := abs_le.1 hs
    exact (hQ s (by linarith [h1.1]) (by linarith [h1.2])).2
  · intro j s hjs
    by_cases hj : j = i
    · subst hj
      rw [update_self]
      obtain ⟨z, hz, -⟩ := existsUnique_add_zsmul_mem_Ioc (zero_lt_one' ℝ) s (-(2 * τ))
      rw [zsmul_one] at hz
      have hnt : ¬ |s + z - (σ + 1) / 2| < (1 - σ) / 2 + 2 * τ := fun hz' => hjs ⟨rfl, z, hz'⟩
      have hnt' : ¬ |s + ((z + 1 : ℤ) : ℝ) - (σ + 1) / 2| < (1 - σ) / 2 + 2 * τ := fun hz' =>
        hjs ⟨rfl, z + 1, hz'⟩
      rw [abs_lt, not_and_or, not_lt, not_lt] at hnt hnt'
      push_cast at hnt'
      have ht1 : s + z ≤ σ - 2 * τ := by
        rcases hnt with hnt | hnt
        · linarith
        · linarith [hz.2]
      have ht2 : 2 * τ ≤ s + z := by
        rcases hnt' with hnt' | hnt'
        · linarith [hz.1]
        · linarith
      rw [← hk'per s z, ← (isCoreSystem_hybrid hD hJ).apply_add_intCast j s z,
        hybrid_apply_of_lt hJ hz.1 (by linarith),
        hybridArc_eq_of_le_of_le hD hJ (by linarith) (by linarith)]
    · rw [update_of_ne hj, hybrid_apply_of_ne hj]

end Steps

end Skein.Homotopy
