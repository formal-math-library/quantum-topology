/-
The vertical bands over a diagram meet the ball of a chart at a crossing in the standard
crossing of ribbons.
-/
import Canon.Lemmas.QuantumTrace.Unique.DiagramCrossing
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle

/-!
# The crossing of a diagram in the ball of its chart

Let `κ` be a chart at a crossing of a diagram over a triangulated surface
(`Skein.IsCrossingChart`), let the heights over the two branches be those of the standard
crossing of ribbons, scaled by `ρ` about the height `h₀` (`Skein.IsHillAt`), and let the bands
have the half-width `ρ / 4`.  Then in the product ball `q ↦ (κ (q 0, q 1), h₀ + ρ q 2)` of the
thickened surface the vertical bands over the diagram are the standard crossing of ribbons, and
the two ribbons are lengthwise pieces of the two branches.

## Main statements

* `Skein.IsCrossingChart.strip_over`, `Skein.IsCrossingChart.strip_under`: the two ribbons are
  lengthwise pieces of the bands over the two branches.
* `Skein.IsCrossingChart.bandSystemSet_inter_image_standardBall`: the bands meet the ball in the
  standard crossing.
* `Skein.IsCrossingChart.elim_mem_image_standardBall_iff`: a point of the bands is in the ball
  exactly when the point of the diagram under it is in the square of half-side `3` of the chart.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation KRel

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
  {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ}
  {κ : ℝ × ℝ → Fin 3 → ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {τ₁ τ₂ c₁ c₂ h₀ ρ : ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {f₀ : F}

/-- The point of the vertical bands over a diagram at the time `τ` of the curve `k` and the
transversal variable `s`. -/
theorem elim_loopBands_arcBands (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
    (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ) (r : ℝ) (k : Fin n ⊕ Fin m) (τ s : ℝ) :
    Sum.elim (loopBands lam g y ηc r) (arcBands lam f x ηa r) k (τ, s) =
      (lam.arcCurve (diagramFace g f k) (diagramCurve y x k) τ,
        diagramHeight ηc ηa k τ + r * s) := by
  rcases k with i | j <;> rfl

/-- The points of the square of a chart at a crossing are points of the ideal triangle. -/
theorem IsCrossingChart.mem_idealTriangle (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    {u v : ℝ} (hu : u ∈ Icc (-4 : ℝ) 4) (hv : v ∈ Icc (-4 : ℝ) 4) :
    κ (u, v) ∈ idealTriangle := by
  have hpos := hκ.pos u hu v hv
  have hs := hκ.sum_eq u hu v hv
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  refine ⟨⟨fun i => (hpos i).le, ?_⟩, fun i => ?_⟩
  · rw [Fin.sum_univ_three]
    exact hs
  · fin_cases i
    · exact (show κ (u, v) 0 < 1 by linarith).ne
    · exact (show κ (u, v) 1 < 1 by linarith).ne
    · exact (show κ (u, v) 2 < 1 by linarith).ne

/-- The second branch is run through at a nonzero speed. -/
theorem IsCrossingChart.speed_ne₂ (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) : c₂ ≠ 0 := by
  rcases hκ.speed with h | h
  · rw [h]
    exact hκ.speed_ne
  · rw [h]
    exact neg_ne_zero.2 hκ.speed_ne

/-- The times of the first branch in the square of the chart are times of its curve. -/
theorem IsCrossingChart.mem_coreDom₁ (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) {u : ℝ}
    (hu : u ∈ Icc (-4 : ℝ) 4) : τ₁ + c₁ * u ∈ coreDom (n := n) (m := m) k₁ := by
  rcases k₁ with i | j
  · exact mem_univ _
  · obtain ⟨h1, h2⟩ := hκ.window₁ rfl
    have h3 : |c₁ * u| ≤ 4 * |c₁| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hu) (abs_nonneg _)
    have h4 := abs_le.1 h3
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

/-- The times of the second branch in the square of the chart are times of its curve. -/
theorem IsCrossingChart.mem_coreDom₂ (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂) {v : ℝ}
    (hv : v ∈ Icc (-4 : ℝ) 4) : τ₂ + c₂ * v ∈ coreDom (n := n) (m := m) k₂ := by
  rcases k₂ with i | j
  · exact mem_univ _
  · obtain ⟨h1, h2⟩ := hκ.window₂ rfl
    have h3 : |c₂ * v| ≤ 4 * |c₂| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hv) (abs_nonneg _)
    have h4 := abs_le.1 h3
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

variable (hφ : ∀ q ∈ standardBall, φ q =
  (lam.arcCurve f₀ (fun _ => κ (q 0, q 1)) 0, h₀ + ρ * q 2))

include hφ

/-- **The upper ribbon.**  In the product ball of a chart at a crossing, the upper ribbon of the
standard crossing is the lengthwise piece of the band over the first branch. -/
theorem IsCrossingChart.elim_eq_overRibbon (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hf : ∀ k, diagramFace g f k = f₀) (hhill : IsHillAt ηc ηa k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ)
    {u s : ℝ} (hu : u ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    Sum.elim (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k₁ (τ₁ + c₁ * u, s) =
      φ (overRibbon (u, s)) := by
  have hu4 : u ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [elim_loopBands_arcBands, hφ _ (overRibbon_mem_standardBall ⟨hu, hs⟩), (hhill u hu).1,
    overRibbon_apply_zero, overRibbon_apply_one, overRibbon_apply_two]
  refine Prod.ext ?_ ?_
  · exact lam.arcCurve_congr (hf k₁) (hκ.axis₁ u hu4).symm
  · show h₀ + ρ * hill u + ρ / 4 * s = h₀ + ρ * (hill u + s / 4)
    ring

/-- **The lower ribbon.**  In the product ball of a chart at a crossing, the lower ribbon of the
standard crossing is the lengthwise piece of the band over the second branch. -/
theorem IsCrossingChart.elim_eq_underRibbon (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hf : ∀ k, diagramFace g f k = f₀) (hhill : IsHillAt ηc ηa k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ)
    {v s : ℝ} (hv : v ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    Sum.elim (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k₂ (τ₂ + c₂ * v, s) =
      φ (underRibbon (v, s)) := by
  have hv4 : v ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [elim_loopBands_arcBands, hφ _ (underRibbon_mem_standardBall ⟨hv, hs⟩), (hhill v hv).2,
    underRibbon_apply_zero, underRibbon_apply_one, underRibbon_apply_two]
  refine Prod.ext ?_ ?_
  · exact lam.arcCurve_congr (hf k₂) (hκ.axis₂ v hv4).symm
  · show h₀ - ρ * hill v + ρ / 4 * s = h₀ + ρ * (-hill v + s / 4)
    ring

/-- The upper ribbon of the standard crossing, in the product ball of a chart at a crossing, is
a lengthwise piece of the band over the first branch, run through at the speed of the chart with
the transversal variable of the band. -/
theorem IsCrossingChart.strip_over (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hf : ∀ k, diagramFace g f k = f₀) (hhill : IsHillAt ηc ηa k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ) :
    ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, τ₁ + c₁ * u ∈ coreDom (n := n) (m := m) k₁ ∧
      Sum.elim (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k₁
        (τ₁ + c₁ * u, 1 * s) = φ (overRibbon (u, s)) := fun u hu s hs =>
  ⟨hκ.mem_coreDom₁ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    by rw [one_mul]; exact hκ.elim_eq_overRibbon hφ hf hhill hu hs⟩

/-- The lower ribbon of the standard crossing, in the product ball of a chart at a crossing, is
a lengthwise piece of the band over the second branch, run through at the speed of the chart
with the transversal variable of the band. -/
theorem IsCrossingChart.strip_under (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hf : ∀ k, diagramFace g f k = f₀) (hhill : IsHillAt ηc ηa k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ) :
    ∀ v ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, τ₂ + c₂ * v ∈ coreDom (n := n) (m := m) k₂ ∧
      Sum.elim (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k₂
        (τ₂ + c₂ * v, 1 * s) = φ (underRibbon (v, s)) := fun v hv s hs =>
  ⟨hκ.mem_coreDom₂ ⟨by linarith [hv.1], by linarith [hv.2]⟩,
    by rw [one_mul]; exact hκ.elim_eq_underRibbon hφ hf hhill hv hs⟩

/-- **The crossing in the ball.**  In the product ball of a chart at a crossing of a diagram,
the vertical bands over the diagram, with the heights of the standard crossing of ribbons over
the two branches, are the standard crossing of ribbons. -/
theorem IsCrossingChart.bandSystemSet_inter_image_standardBall
    (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) (hf : ∀ k, diagramFace g f k = f₀)
    (hper : ∀ i s t, loopBands lam g y ηc (ρ / 4) i (s + 1, t) =
      loopBands lam g y ηc (ρ / 4) i (s, t))
    (hhill : IsHillAt ηc ηa k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ) :
    bandSystemSet (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) ∩
        φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) := by
  have h34 : ∀ {u : ℝ}, u ∈ Icc (-3 : ℝ) 3 → u ∈ Icc (-4 : ℝ) 4 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [ribbonCrossing_inter_standardBall, image_union]
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hp, q, hq, rfl⟩
    -- the point is on a transversal at a time of the diagram
    obtain ⟨k, τ, t, hτ, ht, he⟩ : ∃ (k : Fin n ⊕ Fin m) (τ t : ℝ), τ ∈ diagramDom n m k ∧
        t ∈ Icc (-1 : ℝ) 1 ∧ Sum.elim (loopBands lam g y ηc (ρ / 4))
          (arcBands lam f x ηa (ρ / 4)) k (τ, t) = φ q := by
      rcases hp with ⟨i, s, t, ht, hst⟩ | hp
      · refine ⟨Sum.inl i, Int.fract s, t, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
          abs_le.1 ht, ?_⟩
        rw [← hst]
        refine (RibbonSurgery.elim_eq_of_sameParam hper
          (⟨rfl, Or.inr ⟨rfl, -⌊s⌋, ?_⟩⟩ : SameParam (Sum.inl i) (Sum.inl i) s (Int.fract s))
          t).symm
        rw [Int.fract, Int.cast_neg]
        ring
      · obtain ⟨j, ⟨s, t⟩, hst, he⟩ := mem_iUnion.1 hp
        exact ⟨Sum.inr j, s, t, hst.1, hst.2, he⟩
    have hq0 : q 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 ((mem_standardBall_iff q).1 hq).1
    have hq1 : q 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 ((mem_standardBall_iff q).1 hq).2.1
    have he' := he
    rw [elim_loopBands_arcBands, hφ q hq] at he'
    have h2 := ((lam.arcCurve_eq_arcCurve_iff_of_injective hside (hd.curve_mem k hτ)
      (hκ.mem_idealTriangle (h34 hq0) (h34 hq1))).1 (congrArg Prod.fst he')).2
    rcases hκ.column k τ hτ (q 0) (h34 hq0) (q 1) (h34 hq1) h2 with ⟨-, hsame⟩ | ⟨-, hsame⟩
    · refine Or.inl ⟨overRibbon (q 0, t), mem_image_of_mem _ ⟨hq0, ht⟩, ?_⟩
      rw [← hκ.elim_eq_overRibbon hφ hf hhill hq0 ht, ← he]
      exact (RibbonSurgery.elim_eq_of_sameParam hper hsame t).symm
    · refine Or.inr ⟨underRibbon (q 1, t), mem_image_of_mem _ ⟨hq1, ht⟩, ?_⟩
      rw [← hκ.elim_eq_underRibbon hφ hf hhill hq1 ht, ← he]
      exact (RibbonSurgery.elim_eq_of_sameParam hper hsame t).symm
  · rintro p (⟨_, ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨v, s⟩, ⟨hv, hs⟩, rfl⟩, rfl⟩)
    · refine ⟨?_, mem_image_of_mem _ (overRibbon_mem_standardBall ⟨hu, hs⟩)⟩
      rw [← hκ.elim_eq_overRibbon hφ hf hhill hu hs]
      exact RibbonSurgery.elim_mem_bandSystemSet (hκ.mem_coreDom₁ (h34 hu)) hs
    · refine ⟨?_, mem_image_of_mem _ (underRibbon_mem_standardBall ⟨hv, hs⟩)⟩
      rw [← hκ.elim_eq_underRibbon hφ hf hhill hv hs]
      exact RibbonSurgery.elim_mem_bandSystemSet (hκ.mem_coreDom₂ (h34 hv)) hs

/-- **The dictionary of the ball.**  A point of the vertical bands over the diagram lies in the
product ball of a chart at a crossing exactly when the point of the diagram under it lies in
the square of half-side `3` of the chart. -/
theorem IsCrossingChart.elim_mem_image_standardBall_iff
    (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) (hf : ∀ k, diagramFace g f k = f₀)
    (hper : ∀ i s t, loopBands lam g y ηc (ρ / 4) i (s + 1, t) =
      loopBands lam g y ηc (ρ / 4) i (s, t))
    (hhill : IsHillAt ηc ηa k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ) {k : Fin n ⊕ Fin m} {s t : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (ht : t ∈ Icc (-1 : ℝ) 1) :
    Sum.elim (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k (s, t) ∈
        φ '' standardBall ↔
      diagramCurve y x k s ∈ κ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) := by
  have h34 : ∀ {u : ℝ}, u ∈ Icc (-3 : ℝ) 3 → u ∈ Icc (-4 : ℝ) 4 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmem : diagramCurve y x k s ∈ idealTriangle := by
    rcases k with i | j
    · exact (hd.isFaceLoop i).mem s
    · exact (hd.isFaceStrand j).mem s hs
  constructor
  · rintro ⟨q, hq, he⟩
    have hq0 : q 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 ((mem_standardBall_iff q).1 hq).1
    have hq1 : q 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 ((mem_standardBall_iff q).1 hq).2.1
    rw [hφ q hq, elim_loopBands_arcBands] at he
    have h2 := ((lam.arcCurve_eq_arcCurve_iff_of_injective hside
      (x := fun _ => κ (q 0, q 1)) (τ := 0) (hκ.mem_idealTriangle (h34 hq0) (h34 hq1)) hmem).1
        (congrArg Prod.fst he)).2
    exact ⟨(q 0, q 1), ⟨hq0, hq1⟩, h2⟩
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩
    -- a time of the diagram which is the same point of the bands
    obtain ⟨τ, hτ, hsame, hcurve⟩ : ∃ τ ∈ diagramDom n m k, SameParam k k s τ ∧
        diagramCurve y x k τ = diagramCurve y x k s := by
      rcases k with i | j
      · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
          ⟨rfl, Or.inr ⟨rfl, -⌊s⌋, ?_⟩⟩, (hd.isFaceLoop i).apply_fract s⟩
        rw [Int.fract, Int.cast_neg]
        ring
      · exact ⟨s, hs, ⟨rfl, Or.inl rfl⟩, rfl⟩
    rw [RibbonSurgery.elim_eq_of_sameParam hper hsame t]
    rcases hκ.column k τ hτ u (h34 hu) v (h34 hv) (hcurve.trans huv.symm) with
      ⟨-, hsame'⟩ | ⟨-, hsame'⟩
    · rw [RibbonSurgery.elim_eq_of_sameParam hper hsame' t,
        hκ.elim_eq_overRibbon hφ hf hhill hu ht]
      exact mem_image_of_mem _ (overRibbon_mem_standardBall ⟨hu, ht⟩)
    · rw [RibbonSurgery.elim_eq_of_sameParam hper hsame' t,
        hκ.elim_eq_underRibbon hφ hf hhill hv ht]
      exact mem_image_of_mem _ (underRibbon_mem_standardBall ⟨hv, ht⟩)

end Skein
