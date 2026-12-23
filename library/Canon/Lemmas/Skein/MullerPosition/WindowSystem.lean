/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.TurnChart
import Canon.Lemmas.Skein.Wall.ExactVertical
import Canon.Lemmas.Skein.Wall.TwistWindow

/-!
# Modifications in a system of windows

In finitely many windows with disjoint chart domains a germ of a tangle is modified window by
window: each step changes one inner window only, so that it disturbs neither the bands in the
other windows nor their isolation over the rectangles.

## Main definitions and results

* `Skein.KRel.IsTurnWindows`: a system of windows.
* `Skein.KRel.IsWindowForm`: a band is given in the chart by a map along a window.
* `Skein.KRel.IsAloneOver`: only the window lies over the rectangle.
* `Skein.KRel.EqOffWindows`: germs which agree off all inner windows.
* `Skein.KRel.exists_mem_window_or_eventually_off`: a parameter is in a window or well off.
* `Skein.KRel.IsTurnWindows.exists_modify`: the modification of all windows.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ} {ι : Type*}

/-- Along the window about `s₀` of the core `k` the band is `ψ ∘ M` near the core. -/
def IsWindowForm (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m)
    (s₀ ℓ : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (M : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ τ →
    Sum.elim c a k (s₀ + ℓ * x, t) = ψ (M (x, t))

/-- Over the rectangle of the chart only the window about `s₀` of the core `k` lies. -/
def IsAloneOver (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (k : Fin n ⊕ Fin m)
    (s₀ ℓ : ℝ) : Prop :=
  ∀ k', ∀ t ∈ coreDom (n := n) (m := m) k', coreShadow c a k' t ∈ turnRect e →
    ∃ x ∈ Icc (-3 : ℝ) 3, SameParam k' k t (s₀ + ℓ * x)

/-- The germs agree off the inner windows about the parameters `s i` of the cores `k i`. -/
def EqOffWindows (c' c : Fin n → ℝ × ℝ → S × ℝ) (a' a : Fin m → ℝ × ℝ → S × ℝ)
    (k : ι → Fin n ⊕ Fin m) (s ℓ : ι → ℝ) : Prop :=
  ∀ k', ∀ t ∈ coreDom (n := n) (m := m) k',
    (∀ i, ¬∃ s' ∈ Icc (s i - 2 * ℓ i) (s i + 2 * ℓ i), SameParam k' (k i) t s') →
      ∀ u, Sum.elim c' a' k' (t, u) = Sum.elim c a k' (t, u)

/-- A parameter lies in one of the open windows, or all parameters near it lie off the inner
windows. -/
theorem exists_mem_window_or_eventually_off [Finite ι] {k : ι → Fin n ⊕ Fin m} {s ℓ : ι → ℝ}
    (hℓ : ∀ i, 0 < ℓ i) (k' : Fin n ⊕ Fin m) (t : ℝ) :
    (∃ i, ∃ x ∈ Ioo (-3 : ℝ) 3, SameParam k' (k i) t (s i + ℓ i * x)) ∨
      ∀ᶠ r in 𝓝 t, ∀ i,
        ¬∃ s' ∈ Icc (s i - 2 * ℓ i) (s i + 2 * ℓ i), SameParam k' (k i) r s' := by
  refine or_iff_not_imp_left.2 fun hn => Filter.eventually_all.2 fun i => ?_
  filter_upwards [Metric.ball_mem_nhds t (hℓ i)] with r hr
  rintro ⟨s', hs', hk, hsame⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
  refine hn ⟨i, (s' + (t - r) - s i) / ℓ i, ⟨?_, ?_⟩, hk, ?_⟩
  · rw [lt_div_iff₀ (hℓ i)]
    linarith [hs'.1]
  · rw [div_lt_iff₀ (hℓ i)]
    linarith [hs'.2]
  · rw [mul_div_cancel₀ _ (hℓ i).ne']
    rcases hsame with rfl | ⟨hl, z, rfl⟩
    · exact Or.inl (by ring)
    · exact Or.inr ⟨hl, z, by ring⟩

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- A system of windows of the germ `(c, a)` with disjoint chart domains. -/
structure IsTurnWindows (o : Manifold.Orientation (𝓡∂ 2) S) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (k : ι → Fin n ⊕ Fin m) (s ℓ : ι → ℝ)
    (e : ι → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (ψ : ι → EuclideanSpace ℝ (Fin 3) → S × ℝ) : Prop where
  /-- They are windows. -/
  window : ∀ i, IsTurnWindow o c a (k i) (s i) (ℓ i) (e i) (ψ i)
  /-- Their charts are apart. -/
  disjoint : Pairwise fun i j => Disjoint (e i).source (e j).source

variable {o : Manifold.Orientation (𝓡∂ 2) S} {X : Set S} {c c' c'' : Fin n → ℝ × ℝ → S × ℝ}
  {a a' a'' : Fin m → ℝ × ℝ → S × ℝ} {k : ι → Fin n ⊕ Fin m} {s ℓ : ι → ℝ}
  {e : ι → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : ι → EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The parameters of a window are inner parameters in the interior of the domain. -/
theorem IsTurnWindow.mem_interior {k₀ : Fin n ⊕ Fin m} {s₀ ℓ₀ : ℝ}
    {e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hw : IsTurnWindow o c a k₀ s₀ ℓ₀ e₀ ψ₀) {x : ℝ}
    (hx : x ∈ Icc (-4 : ℝ) 4) :
    s₀ + ℓ₀ * x ∈ innerDom k₀ ∧ s₀ + ℓ₀ * x ∈ interior (coreDom (n := n) (m := m) k₀) := by
  have h : s₀ + ℓ₀ * x ∈ innerDom k₀ := hw.inner
    ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.1 hw.len_pos.le],
      by nlinarith [mul_le_mul_of_nonneg_left hx.2 hw.len_pos.le]⟩
  exact ⟨h, interior_maximal (innerDom_subset k₀) (isOpen_innerDom k₀) h⟩

/-- A window lies over its chart. -/
theorem IsTurnWindow.mem_source {k₀ : Fin n ⊕ Fin m} {s₀ ℓ₀ : ℝ}
    {e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hw : IsTurnWindow o c a k₀ s₀ ℓ₀ e₀ ψ₀) {x : ℝ}
    (hx : x ∈ Icc (-4 : ℝ) 4) : coreShadow c a k₀ (s₀ + ℓ₀ * x) ∈ e₀.source := by
  rw [hw.straight x hx]
  exact hw.wallChart.symm_mem_source _

/-- Different windows share no parameter. -/
theorem IsTurnWindows.not_sameParam (hW : IsTurnWindows o c a k s ℓ e ψ)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) {i j : ι} (hij : i ≠ j) {x y : ℝ}
    (hx : x ∈ Icc (-4 : ℝ) 4) (hy : y ∈ Icc (-4 : ℝ) 4) :
    ¬SameParam (k i) (k j) (s i + ℓ i * x) (s j + ℓ j * y) := fun h => by
  have h1 := (hW.window i).mem_source hx
  rw [show coreShadow c a (k i) (s i + ℓ i * x) = coreShadow c a (k j) (s j + ℓ j * y) from
    congrArg Prod.fst (h.core_eq hg)] at h1
  exact disjoint_left.1 (hW.disjoint hij) h1 ((hW.window j).mem_source hy)

/-- A parameter of an inner window in the coordinate of the window. -/
theorem IsTurnWindow.exists_coord {k₀ : Fin n ⊕ Fin m} {s₀ ℓ₀ : ℝ}
    {e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hw : IsTurnWindow o c a k₀ s₀ ℓ₀ e₀ ψ₀) {s' : ℝ}
    (hs' : s' ∈ Icc (s₀ - 2 * ℓ₀) (s₀ + 2 * ℓ₀)) :
    ∃ y ∈ Icc (-2 : ℝ) 2, s' = s₀ + ℓ₀ * y := by
  refine ⟨(s' - s₀) / ℓ₀, ⟨?_, ?_⟩, by field_simp [hw.len_pos.ne']; ring⟩
  · rw [le_div_iff₀ hw.len_pos]
    linarith [hs'.1]
  · rw [div_le_iff₀ hw.len_pos]
    linarith [hs'.2]

/-- **All windows modified.**  If a germ which is `ψ i ∘ M₀` along a window can be changed in
the inner window only to one which is `ψ i ∘ M₁` there, keeping the property `P`, then all
windows can be changed so. -/
theorem IsTurnWindows.exists_modify [Finite ι] (hW : IsTurnWindows o c a k s ℓ e ψ)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (hg' : IsTangleGerm (𝓡∂ 2) X c' a')
    {M₀ M₁ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM₀ : ∀ i, IsWindowForm c' a' (k i) (s i) (ℓ i) (ψ i) (M₀ i))
    (halone : ∀ i, IsAloneOver c' a' (e i) (k i) (s i) (ℓ i))
    {P : (Fin n → ℝ × ℝ → S × ℝ) → (Fin m → ℝ × ℝ → S × ℝ) → Prop} (h0 : P c' a')
    (step : ∀ i c₁ a₁, IsTangleGerm (𝓡∂ 2) X c₁ a₁ → P c₁ a₁ →
      IsWindowForm c₁ a₁ (k i) (s i) (ℓ i) (ψ i) (M₀ i) →
      IsAloneOver c₁ a₁ (e i) (k i) (s i) (ℓ i) → ∃ c₂ a₂, IsTangleGerm (𝓡∂ 2) X c₂ a₂ ∧
        EqOffArc c₂ c₁ a₂ a₁ (k i) (s i - 2 * ℓ i) (s i + 2 * ℓ i) ∧
        IsWindowForm c₂ a₂ (k i) (s i) (ℓ i) (ψ i) (M₁ i) ∧ P c₂ a₂) :
    ∃ c₂ a₂, IsTangleGerm (𝓡∂ 2) X c₂ a₂ ∧ P c₂ a₂ ∧
      EqOffWindows c₂ c' a₂ a' k s ℓ ∧
      (∀ i, IsWindowForm c₂ a₂ (k i) (s i) (ℓ i) (ψ i) (M₁ i)) ∧
      ∀ i, IsAloneOver c₂ a₂ (e i) (k i) (s i) (ℓ i) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ D : Finset ι, ∃ c₂ a₂, IsTangleGerm (𝓡∂ 2) X c₂ a₂ ∧ P c₂ a₂ ∧
      EqOffWindows c₂ c' a₂ a' k s ℓ ∧
      (∀ i, IsWindowForm c₂ a₂ (k i) (s i) (ℓ i) (ψ i) (if i ∈ D then M₁ i else M₀ i)) ∧
      ∀ i, IsAloneOver c₂ a₂ (e i) (k i) (s i) (ℓ i) by
    simpa using h Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty => exact ⟨c', a', hg', h0, fun _ _ _ _ _ => rfl, by simpa using hM₀, halone⟩
  | insert i D hi ih =>
    obtain ⟨c₁, a₁, hg₁, hP₁, hoff₁, hform₁, hal₁⟩ := ih
    obtain ⟨c₂, a₂, hg₂, hoff, hform, hP₂⟩ := step i c₁ a₁ hg₁ hP₁
      (by simpa [hi] using hform₁ i) (hal₁ i)
    -- the new shadow of the inner window stays over its chart
    have hsrc : ∀ k', ∀ t ∈ coreDom (n := n) (m := m) k',
        ∀ s' ∈ Icc (s i - 2 * ℓ i) (s i + 2 * ℓ i), SameParam k' (k i) t s' →
          coreShadow c₂ a₂ k' t ∈ (e i).source := by
      intro k' t _ s' hs' hsame
      obtain ⟨y, hy, rfl⟩ := (hW.window i).exists_coord hs'
      obtain ⟨τ, hτ, hf⟩ := hform
      rw [coreShadow, hsame.core_eq hg₂, core_eq_sumElim,
        hf y ⟨by linarith [hy.1], by linarith [hy.2]⟩ 0 (by simpa using hτ.le),
        (hW.window i).wallChart.apply_eq]
      exact (hW.window i).wallChart.symm_mem_source _
    refine ⟨c₂, a₂, hg₂, hP₂, fun k' t ht hn u => ?_, fun j => ?_, fun j k' t ht hmem => ?_⟩
    · exact (hoff k' t ht (hn i) u).trans (hoff₁ k' t ht hn u)
    · by_cases hj : j = i
      · subst hj
        simpa using hform
      · obtain ⟨τ, hτ, hf⟩ := hform₁ j
        refine ⟨τ, hτ, fun x hx u hu => ?_⟩
        have hx4 : x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [hoff _ _ (innerDom_subset _ ((hW.window j).mem_interior hx4).1)
          (fun ⟨s', hs', hsame⟩ => ?_) u, hf x hx u hu]
        · simp [hj]
        · obtain ⟨y, hy, rfl⟩ := (hW.window i).exists_coord hs'
          exact hW.not_sameParam hg hj hx4 ⟨by linarith [hy.1], by linarith [hy.2]⟩ hsame
    · by_cases hin : ∃ s' ∈ Icc (s i - 2 * ℓ i) (s i + 2 * ℓ i), SameParam k' (k i) t s'
      · obtain ⟨s', hs', hsame⟩ := hin
        by_cases hj : j = i
        · subst hj
          obtain ⟨y, hy, rfl⟩ := (hW.window j).exists_coord hs'
          exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, hsame⟩
        · obtain ⟨w, -, hw⟩ := hmem
          exact absurd (hw ▸ (hW.window j).wallChart.symm_mem_source w)
            (disjoint_left.1 (hW.disjoint (Ne.symm hj)) (hsrc k' t ht s' hs' hsame))
      · refine hal₁ j k' t ht ?_
        rwa [coreShadow, core_eq_sumElim, ← hoff k' t ht hin 0, ← core_eq_sumElim]

end Skein.KRel
