/-
The curves under a smoothing of a crossing of a diagram of a tangle form a diagram with fewer
crossings.
-/
import Canon.Lemmas.QuantumTrace.Unique.CrossingStrips
import Canon.Lemmas.QuantumTrace.Unique.DiagramHill
import Canon.Lemmas.QuantumTrace.Unique.DiagramRunsAlong
import Canon.Lemmas.QuantumTrace.Unique.DiagramSplice
import Canon.Lemmas.Skein.RibbonSurgery.SkeinTriple
import Canon.Lemmas.Skein.Wall.Ends

/-!
# The crossings of a smoothing of a diagram

A smoothing of the tangle of a diagram, in the ball of a chart at a crossing
(`Skein.RibbonSurgery.IsSmoothingParam`), is again a tangle of vertical bands.  This file shows
that curves of barycentric coordinates under the cores of its bands form a diagram, with fewer
crossings than the given one: the cores in the ball lie at one height, so the new curves do not
cross in the square of the chart; and a time of a new curve outside the square runs along a
time of an old curve, with the same point and height.

## Main results

* `Skein.IsCrossingChart.isTangleDiagram_of_isSmoothingParam_of_dictionary`: the curves under
  the cores of a smoothing form a diagram with fewer crossings, when the points of the bands of
  the old tangle over the square of the chart lie in the ball.
* `Skein.IsCrossingChart.isTangleDiagram_of_isSmoothingParam`: the curves under the cores of a
  smoothing of the tangle of a diagram with the heights of the standard crossing form a diagram
  with fewer crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u v t

noncomputable section

namespace Skein

open KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
  {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ}
  {κ : ℝ × ℝ → Fin 3 → ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {τ₁ τ₂ c₁ c₂ h₀ : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The crossings of a smoothing.**  Let the bands `c'`, `a'` sweep out a smoothing, in the
ball of a chart at a crossing, of the tangle of a diagram, let the points of the bands of that
tangle over the square of the chart lie in the ball, and let the cores of `c'`, `a'` lie over
closed curves `y₁ i` and collared strands `x₁ j`.  Then these curves form a diagram, with fewer
crossings than the given one: two times of the new curves over one point are times outside the
ball which run along two different times of the old curves over that point. -/
theorem IsCrossingChart.isTangleDiagram_of_isSmoothingParam_of_dictionary [Subsingleton F]
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) {ρ : ℝ}
    (hp : IsDiagramParam lam g y f x ηc ηa (ρ / 4))
    (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ' : ∀ q ∈ standardBall, φ q =
      (lam.arcCurve (diagramFace g f k₁) (fun _ => κ (q 0, q 1)) 0, h₀ + ρ * q 2))
    (hdict : ∀ (k : Fin n ⊕ Fin m), ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t ∈ Icc (-1 : ℝ) 1,
      diagramCurve y x k s ∈ κ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) →
      Sum.elim (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k (s, t) ∈
        φ '' standardBall)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a')
    (hs : RibbonSurgery.IsSmoothingParam (𝓡∂ 2) (loopBands lam g y ηc (ρ / 4))
      (arcBands lam f x ηa (ρ / 4)) φ 1 Q c' a')
    (hwin : ∀ (j : Fin m') (b : Bool), ∃ (j₀ : Fin m) (b₀ : Bool) (v δ : ℝ), 0 < δ ∧ v ≠ 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ →
        endParam b₀ + v * (s - endParam b) ∈ Icc (0 : ℝ) 1 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, a' j (s, t) =
          arcBands lam f x ηa (ρ / 4) j₀ (endParam b₀ + v * (s - endParam b), t))
    {g₁ : Fin n' → F} {y₁ : Fin n' → ℝ → Fin 3 → ℝ} {f₁ : Fin m' → F}
    {x₁ : Fin m' → ℝ → Fin 3 → ℝ} {ηc₁ : Fin n' → ℝ → ℝ} {ηa₁ : Fin m' → ℝ → ℝ}
    (hloop : ∀ i, IsFaceLoop (y₁ i)) (hstrand : ∀ j, IsFaceStrand lam.side (f₁ j) (x₁ j))
    (hcollar : ∀ (j : Fin m') (b : Bool), ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
        x₁ j τ = Surface.collarPoint k t (c * |τ - endParam b|))
    (hc : ∀ i s, c' i (s, 0) = (lam.arcCurve (g₁ i) (y₁ i) s, ηc₁ i s))
    (ha : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a' j (s, 0) = (lam.arcCurve (f₁ j) (x₁ j) s, ηa₁ j s)) :
    IsTangleDiagram lam g₁ y₁ f₁ x₁ ∧
      (diagramCrossings g₁ y₁ f₁ x₁).ncard < (diagramCrossings g y f x).ncard := by
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the cores of the new bands, and the points of the old bands
  have hcore' : ∀ (k : Fin n' ⊕ Fin m') (τ : ℝ), τ ∈ coreDom (n := n') (m := m') k →
      Sum.elim c' a' k (τ, 0) = (lam.arcCurve (diagramFace g₁ f₁ k) (diagramCurve y₁ x₁ k) τ,
        diagramHeight ηc₁ ηa₁ k τ) := by
    rintro (i | j) τ hτ
    · exact hc i τ
    · exact ha j τ hτ
  have hdom' : ∀ (k : Fin n' ⊕ Fin m') (τ : ℝ), τ ∈ diagramDom n' m' k →
      τ ∈ coreDom (n := n') (m := m') k := by
    rintro (i | j) τ hτ
    · exact mem_univ _
    · exact hτ
  have hmem' : ∀ (k : Fin n' ⊕ Fin m') (τ : ℝ), τ ∈ coreDom (n := n') (m := m') k →
      diagramCurve y₁ x₁ k τ ∈ Surface.idealTriangle := by
    rintro (i | j) τ hτ
    · exact (hloop i).mem τ
    · exact (hstrand j).mem τ hτ
  have hold : ∀ (k : Fin n ⊕ Fin m) (s t : ℝ),
      Sum.elim (loopBands lam g y ηc (ρ / 4)) (arcBands lam f x ηa (ρ / 4)) k (s, t) =
        (lam.arcCurve (diagramFace g f k) (diagramCurve y x k) s,
          diagramHeight ηc ηa k s + ρ / 4 * t) := by
    rintro (i | j) s t <;> rfl
  have hmem : ∀ (k : Fin n ⊕ Fin m) (s : ℝ), s ∈ coreDom (n := n) (m := m) k →
      diagramCurve y x k s ∈ Surface.idealTriangle := by
    rintro (i | j) s hs
    · exact (hd.isFaceLoop i).mem s
    · exact (hd.isFaceStrand j).mem s hs
  -- the points of the ball lie over the square of the chart
  have hsq : ∀ q ∈ standardBall, (q 0, q 1) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := fun q hq =>
    ⟨abs_le.1 (hq 0), abs_le.1 (hq 1)⟩
  have hκmem : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3, κ p ∈ Surface.idealTriangle := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu' : u ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv' : v ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact mem_idealTriangle_of_pos (hκ.sum_eq u hu' v hv') (hκ.pos u hu' v hv')
  -- a core point of the new bands in the ball lies over the square, at the height `h₀`
  have hin : ∀ (k : Fin n' ⊕ Fin m') (τ : ℝ), τ ∈ coreDom (n := n') (m := m') k →
      Sum.elim c' a' k (τ, 0) ∈ φ '' standardBall →
      diagramCurve y₁ x₁ k τ ∈ κ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) ∧
        diagramHeight ηc₁ ηa₁ k τ = h₀ := by
    intro k τ hτ hball
    have hball' : core c' a' k τ ∈ φ '' standardBall := by
      rcases k with i | j <;> exact hball
    obtain ⟨q, hq, hq2, hst⟩ := hs.standing k τ hτ hball'
    have h1 := hst 0 h0mem
    have hq' : (!₂[q 0, q 1, 1 * 0 / 4] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
      intro l
      fin_cases l
      · simpa using hq 0
      · simpa using hq 1
      · simp
    rw [hφ' _ hq', hcore' k τ hτ] at h1
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 := (lam.arcCurve_eq_arcCurve_iff_of_injective hside (hmem' k τ hτ)
      (x' := fun _ => κ (q 0, q 1)) (τ' := 0) (hκmem _ (hsq q hq))).1 (by simpa using h2)
    refine ⟨⟨(q 0, q 1), hsq q hq, h4.2.symm⟩, ?_⟩
    simpa using h3
  -- a core point of the new bands over the square lies in the ball
  have hover : ∀ (k : Fin n' ⊕ Fin m') (τ : ℝ), τ ∈ coreDom (n := n') (m := m') k →
      diagramCurve y₁ x₁ k τ ∈ κ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) →
      Sum.elim c' a' k (τ, 0) ∈ φ '' standardBall := by
    intro k τ hτ hsqk
    have hX : Sum.elim c' a' k (τ, 0) ∈ bandSystemSet c' a' :=
      RibbonSurgery.elim_mem_bandSystemSet hτ h0mem
    rw [hs.bandSystemSet_eq] at hX
    rcases hX with ⟨hX, hnot⟩ | hX
    · exfalso
      obtain ⟨k₀, s₀, hs₀, t₀, ht₀, he⟩ := mem_bandSystemSet_iff_elim.1 hX
      apply hnot
      rw [← he]
      refine hdict k₀ s₀ hs₀ t₀ ht₀ ?_
      rw [hold, hcore' k τ hτ] at he
      have h2 := (lam.arcCurve_eq_arcCurve_iff_of_injective hside (hmem k₀ s₀ hs₀)
        (hmem' k τ hτ)).1 (congrArg Prod.fst he)
      rw [h2.2]
      exact hsqk
    · exact image_mono inter_subset_right hX
  -- the region of the smoothing and the resolved crossing
  let U : Set (F × (Fin 3 → ℝ)) := {P | P.2 ∈ κ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3)}
  have h0' : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have hP₁ : diagramCurve y x k₁ τ₁ = κ (0, 0) := by
    have h1 := hκ.axis₁ 0 h0'
    rw [mul_zero, add_zero] at h1
    exact h1.symm
  have hP₂ : diagramCurve y x k₂ τ₂ = κ (0, 0) := by
    have h1 := hκ.axis₂ 0 h0'
    rw [mul_zero, add_zero] at h1
    exact h1.symm
  have hP₀ : (diagramFace g f k₁, κ (0, 0)) ∈ diagramCrossings g y f x :=
    ⟨k₁, k₂, τ₁, τ₂, hκ.mem₁, hκ.mem₂, hκ.ne, by rw [hP₁],
      Prod.ext (Subsingleton.elim _ _) hP₂⟩
  have hP₀U : (diagramFace g f k₁, κ (0, 0)) ∈ U :=
    ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  suffices hmain : IsTangleDiagram lam g₁ y₁ f₁ x₁ ∧
      diagramCrossings g₁ y₁ f₁ x₁ ⊆ diagramCrossings g y f x \ U from
    ⟨hmain.1, hd.ncard_diagramCrossings_lt_of_subset hmain.2 hP₀ hP₀U⟩
  refine hd.of_runsAlong hloop hstrand hcollar (η := diagramHeight ηc ηa) hp.2.1
    (η' := diagramHeight ηc₁ ηa₁) (U := U) ?_ ?_
  · -- the heights separate the times over one point, and no such point lies over the square
    intro k k' τ τ' hτ hτ' hne hface hcurve
    have hηne : diagramHeight ηc₁ ηa₁ k τ ≠ diagramHeight ηc₁ ηa₁ k' τ' := by
      intro hη
      have he : Sum.elim c' a' k (τ, 0) = Sum.elim c' a' k' (τ', 0) := by
        rw [hcore' k τ (hdom' k τ hτ), hcore' k' τ' (hdom' k' τ' hτ'), hη,
          lam.arcCurve_congr hface hcurve]
      have hsame := (RibbonSurgery.sameParam_of_elim_eq hp'.1 (hdom' k τ hτ) (hdom' k' τ' hτ')
        h0mem h0mem he).1
      exact hne (eq_of_sameParam hτ hτ' hsame ⟨rfl, Or.inl rfl⟩)
    refine ⟨hηne, fun hU => ?_⟩
    have hU' : diagramCurve y₁ x₁ k' τ' ∈ κ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) := by
      rw [← hcurve]
      exact hU
    have h1 := (hin k τ (hdom' k τ hτ) (hover k τ (hdom' k τ hτ) hU)).2
    have h2 := (hin k' τ' (hdom' k' τ' hτ') (hover k' τ' (hdom' k' τ' hτ') hU')).2
    exact hηne (h1.trans h2.symm)
  · -- a time outside the square runs along a time of an old curve
    intro k τ hτ hU
    have hU' : diagramCurve y₁ x₁ k τ ∉ κ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) := hU
    have hXball : core c' a' k τ ∉ φ '' standardBall := by
      intro hb
      refine hU' (hin k τ (hdom' k τ hτ) ?_).1
      rcases k with i | j <;> exact hb
    by_cases hend : ∃ (j : Fin m') (b : Bool), k = Sum.inr j ∧ τ = endParam b
    · -- an end of an arc: the end window
      obtain ⟨j, b, rfl, rfl⟩ := hend
      obtain ⟨j₀, b₀, v, δ, hδ, hv, hw⟩ := hwin j b
      have he01 : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
      have he₀01 : endParam b₀ ∈ Icc (0 : ℝ) 1 := by cases b₀ <;> simp [endParam]
      have hpt : ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ →
          x₁ j s = x j₀ (endParam b₀ + v * (s - endParam b)) ∧
            ηa₁ j s = ηa j₀ (endParam b₀ + v * (s - endParam b)) := by
        intro s hs hsδ
        obtain ⟨h1, h2⟩ := hw s hs hsδ
        have h3 := h2 0 h0mem
        rw [ha j s hs] at h3
        have h4 : arcBands lam f x ηa (ρ / 4) j₀ (endParam b₀ + v * (s - endParam b), 0) =
            (lam.arcCurve (f j₀) (x j₀) (endParam b₀ + v * (s - endParam b)),
              ηa j₀ (endParam b₀ + v * (s - endParam b)) + ρ / 4 * 0) := rfl
        rw [h4, mul_zero, add_zero] at h3
        obtain ⟨h5, h6⟩ := Prod.mk.inj h3
        exact ⟨((lam.arcCurve_eq_arcCurve_iff_of_injective hside ((hstrand j).mem s hs)
          ((hd.isFaceStrand j₀).mem _ h1)).1 h5).2, h6⟩
      refine ⟨Sum.inr j₀, endParam b₀, v, he₀01, Subsingleton.elim _ _, ?_, ?_⟩
      · have h1 := (hpt (endParam b) he01 (by simpa using hδ.le)).2
        rw [sub_self, mul_zero, add_zero] at h1
        exact h1.symm
      · cases b
        · -- the end `0`
          have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), diagramCurve y₁ x₁ (Sum.inr j) s =
              diagramCurve y x (Sum.inr j₀) (endParam b₀ + v * (s - endParam false)) := by
            have hmemI : Ioc (0 : ℝ) (min δ 1) ∈ 𝓝[>] (0 : ℝ) :=
              Ioc_mem_nhdsGT (lt_min hδ one_pos)
            filter_upwards [hmemI] with s hs
            have hs1 : s ≤ 1 := hs.2.trans (min_le_right _ _)
            have hs2 : s ≤ δ := hs.2.trans (min_le_left _ _)
            refine (hpt s ⟨hs.1.le, hs1⟩ ?_).1
            simp only [endParam, Bool.cond_false, sub_zero]
            rw [abs_of_pos hs.1]
            exact hs2
          exact hev.frequently.filter_mono
            (nhdsWithin_mono _ fun s (hs : (0 : ℝ) < s) => hs.ne')
        · -- the end `1`
          have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), diagramCurve y₁ x₁ (Sum.inr j) s =
              diagramCurve y x (Sum.inr j₀) (endParam b₀ + v * (s - endParam true)) := by
            have hmemI : Ico (max (1 - δ) 0) (1 : ℝ) ∈ 𝓝[<] (1 : ℝ) :=
              Ico_mem_nhdsLT (max_lt (by linarith) one_pos)
            filter_upwards [hmemI] with s hs
            have hs1 : 0 ≤ s := (le_max_right _ _).trans hs.1
            have hs2 : 1 - δ ≤ s := (le_max_left _ _).trans hs.1
            refine (hpt s ⟨hs1, hs.2.le⟩ ?_).1
            simp only [endParam, Bool.cond_true]
            rw [abs_of_neg (by linarith [hs.2]), neg_sub]
            linarith
          exact hev.frequently.filter_mono
            (nhdsWithin_mono _ fun s (hs : s < (1 : ℝ)) => hs.ne)
    · -- another time: the new bands run along the old ones
      have hbd : (core c' a' k τ).1 ∉ (𝓡∂ 2).boundary S := by
        rw [← mem_boundary_prod_iff]
        rcases k with i | j
        · exact ((((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (hp'.1.1.2.2.2.2 i τ 0 (by simp)))
        · intro hb
          have h1 := (hp'.1.2.2.2.2.1 j (τ, 0) ⟨hτ, h0mem⟩).1 hb
          rcases h1 with h1 | h1
          · exact hend ⟨j, false, rfl, h1⟩
          · exact hend ⟨j, true, rfl, h1⟩
      obtain ⟨k₀, s₀, hs₀, w, hw, hev⟩ := hs.runsAlong k τ (hdom' k τ hτ) hXball hbd
      have hdomev : ∀ᶠ s₁ in 𝓝 τ, s₁ ∈ coreDom (n := n') (m := m') k := by
        rcases k with i | j
        · exact Eventually.of_forall fun _ => mem_univ _
        · have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by
            refine ⟨lt_of_le_of_ne hτ.1 fun h => hend ⟨j, false, rfl, h.symm⟩,
              lt_of_le_of_ne hτ.2 fun h => hend ⟨j, true, rfl, h⟩⟩
          exact Filter.mem_of_superset (Ioo_mem_nhds hτ'.1 hτ'.2) Ioo_subset_Icc_self
      have hdomev₀ : ∀ᶠ s₁ in 𝓝 τ, s₀ + w * (s₁ - τ) ∈ coreDom (n := n) (m := m) k₀ := by
        have hcont : ContinuousAt (fun s₁ : ℝ => s₀ + w * (s₁ - τ)) τ := by fun_prop
        have hnh : coreDom (n := n) (m := m) k₀ ∈ 𝓝 (s₀ + w * (τ - τ)) := by
          rw [sub_self, mul_zero, add_zero]
          exact mem_interior_iff_mem_nhds.1 hs₀
        exact hcont.eventually hnh
      have hpt : ∀ᶠ s₁ in 𝓝 τ,
          diagramCurve y₁ x₁ k s₁ = diagramCurve y x k₀ (s₀ + w * (s₁ - τ)) ∧
            diagramHeight ηc₁ ηa₁ k s₁ = diagramHeight ηc ηa k₀ (s₀ + w * (s₁ - τ)) := by
        filter_upwards [hev, hdomev, hdomev₀] with s₁ h1 h2 h3
        have h4 := h1 0 h0mem
        rw [hold, hcore' k s₁ h2, mul_zero, add_zero] at h4
        obtain ⟨h5, h6⟩ := Prod.mk.inj h4
        exact ⟨((lam.arcCurve_eq_arcCurve_iff_of_injective hside (hmem k₀ _ h3)
          (hmem' k s₁ h2)).1 h5).2.symm, h6.symm⟩
      refine ⟨k₀, s₀, w, interior_subset hs₀, Subsingleton.elim _ _, ?_, ?_⟩
      · have h1 := hpt.self_of_nhds.2
        rw [sub_self, mul_zero, add_zero] at h1
        exact h1.symm
      · exact ((hpt.mono fun s₁ h => h.1).filter_mono nhdsWithin_le_nhds).frequently

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The crossings of a smoothing of a standard crossing.**  Let the bands `c'`, `a'` sweep out
a smoothing, in the ball of a chart at a crossing, of the tangle of a diagram with the heights
of the standard crossing, and let their cores lie over closed curves `y₁ i` and collared strands
`x₁ j`.  Then these curves form a diagram, with fewer crossings than the given one. -/
theorem IsCrossingChart.isTangleDiagram_of_isSmoothingParam [Subsingleton F]
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) {ρ : ℝ}
    (hp : IsDiagramParam lam g y f x ηc ηa (ρ / 4))
    (hκ : IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂)
    (hhill : IsHillAt ηc ηa k₁ k₂ τ₁ τ₂ c₁ c₂ h₀ ρ)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ' : ∀ q ∈ standardBall, φ q =
      (lam.arcCurve (diagramFace g f k₁) (fun _ => κ (q 0, q 1)) 0, h₀ + ρ * q 2))
    {Q : Set (EuclideanSpace ℝ (Fin 3))} {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a')
    (hs : RibbonSurgery.IsSmoothingParam (𝓡∂ 2) (loopBands lam g y ηc (ρ / 4))
      (arcBands lam f x ηa (ρ / 4)) φ 1 Q c' a')
    (hwin : ∀ (j : Fin m') (b : Bool), ∃ (j₀ : Fin m) (b₀ : Bool) (v δ : ℝ), 0 < δ ∧ v ≠ 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ →
        endParam b₀ + v * (s - endParam b) ∈ Icc (0 : ℝ) 1 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, a' j (s, t) =
          arcBands lam f x ηa (ρ / 4) j₀ (endParam b₀ + v * (s - endParam b), t))
    {g₁ : Fin n' → F} {y₁ : Fin n' → ℝ → Fin 3 → ℝ} {f₁ : Fin m' → F}
    {x₁ : Fin m' → ℝ → Fin 3 → ℝ} {ηc₁ : Fin n' → ℝ → ℝ} {ηa₁ : Fin m' → ℝ → ℝ}
    (hloop : ∀ i, IsFaceLoop (y₁ i)) (hstrand : ∀ j, IsFaceStrand lam.side (f₁ j) (x₁ j))
    (hcollar : ∀ (j : Fin m') (b : Bool), ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
        x₁ j τ = Surface.collarPoint k t (c * |τ - endParam b|))
    (hc : ∀ i s, c' i (s, 0) = (lam.arcCurve (g₁ i) (y₁ i) s, ηc₁ i s))
    (ha : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a' j (s, 0) = (lam.arcCurve (f₁ j) (x₁ j) s, ηa₁ j s)) :
    IsTangleDiagram lam g₁ y₁ f₁ x₁ ∧
      (diagramCrossings g₁ y₁ f₁ x₁).ncard < (diagramCrossings g y f x).ncard :=
  hκ.isTangleDiagram_of_isSmoothingParam_of_dictionary hside hd hp hφ'
    (fun _ _ hs _ ht => (hκ.elim_mem_image_standardBall_iff hφ' hside hd
      (fun _ => Subsingleton.elim _ _) hp.2.2.2.2.1.1.2.1 hhill hs ht).2)
    hp' hs hwin hloop hstrand hcollar hc ha

end Skein
