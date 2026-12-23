/-
Smooth curve diagrams without crossings.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.Parallel.Product
import Canon.Skein.Bracelet.Basic

/-!
# Smooth curve diagrams without crossings

A curve diagram `D` on a marked surface is a family of parametrised curves, `CurveDiagram`, or the
set of its points, `MarkedSurface.IsCurveDiagram`. This file compares the two when there are no
crossings: `D` has no crossing exactly when its points form a locally flat set off the marked
points, and this set is then a curve diagram.

## Main statements

* `SharedLemmasB.isCurveDiagram_support`: the points of a diagram without crossings.
* `SharedLemmasB.cross_eq_empty_of_planarAt`: a diagram with locally flat points has no crossing. Two
  strands through a point of a line would have infinitely many points in common.
-/

open Set Topology MarkedSurface CurveDiagram
open scoped Manifold ContDiff

namespace SharedLemmasB

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
  {D : CurveDiagram (𝓡∂ 2) S P}

/-- Without crossings, a point inside a curve belongs to one parameter. -/
theorem eq_of_cross_eq_empty (h : D.cross = ∅) {c d : Fin D.nA ⊕ Fin D.nL} {s t : ℝ}
    (hs : s ∈ openDom c) (ht : t ∈ openDom d) (hst : D.path c s = D.path d t) :
    c = d ∧ s = t := by
  by_contra hne
  have hx : D.path c s ∈ D.cross :=
    ⟨(c, s), (d, t), fun h => hne (Prod.mk.inj h), hs, ht, rfl, hst.symm⟩
  rw [h] at hx
  exact hx

/-- A loop of a diagram depends on the fractional part of the parameter. -/
theorem path_fract (j : Fin D.nL) (s : ℝ) : D.path (.inr j) (Int.fract s) = D.path (.inr j) s := by
  have h := ((D.periodic j).int_mul ⌊s⌋) (Int.fract s)
  rw [mul_one, Int.fract_add_floor] at h
  exact h.symm

/-- An unmarked point of a curve has an inner parameter. -/
theorem exists_mem_openDom {c : Fin D.nA ⊕ Fin D.nL} {x : S} (hx : x ∈ D.path c '' dom c)
    (hxP : x ∉ P) : ∃ s ∈ openDom c, D.path c s = x := by
  obtain ⟨s, hs, rfl⟩ := hx
  rcases c with i | j
  · refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hxP ?_, lt_of_le_of_ne hs.2 fun h => hxP ?_⟩, rfl⟩
    · exact h ▸ (D.end_mem i).1
    · exact h ▸ (D.end_mem i).2
  · exact ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, path_fract j s⟩

variable [T2Space S]

/-- Without crossings, every curve of a diagram is a curve diagram and locally flat at its unmarked
points. -/
theorem isCurveDiagram_component (h : D.cross = ∅) (c : Fin D.nA ⊕ Fin D.nL) :
    IsCurveDiagram ↑P (D.path c '' dom c) ∧
      ∀ x ∈ D.path c '' dom c, x ∉ P → PlanarAt (D.path c '' dom c) x {z | z.im = 0} := by
  have hcont := (D.contMDiffOn c).continuousOn
  rcases c with i | j
  · -- an arc
    obtain ⟨γ, hγ⟩ : ∃ γ : unitInterval → S, γ = fun t : unitInterval => D.path (.inl i) t :=
      ⟨_, rfl⟩
    have hγc : Continuous γ := hγ ▸ hcont.comp_continuous continuous_subtype_val fun t => t.2
    have hmem : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        (t : ℝ) ∈ openDom (.inl i : Fin D.nA ⊕ Fin D.nL) := fun t h0 h1 =>
      ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
    have h0 : γ 0 ∈ (P : Set S) := hγ ▸ (D.end_mem i).1
    have h1 : γ 1 ∈ (P : Set S) := hγ ▸ (D.end_mem i).2
    have hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ (P : Set S) ∧ γ t ∉ (𝓡∂ 2).boundary S :=
      fun t ht0 ht1 => by
        have h := D.notMem (.inl i) t (hmem t ht0 ht1)
        subst hγ
        exact ⟨fun h' => h (Or.inr h'), fun h' => h (Or.inl h')⟩
    have hend : ∀ t, γ t ∈ (P : Set S) → t = 0 ∨ t = 1 := fun t ht => by
      by_contra! hne
      exact (hint t hne.1 hne.2).1 ht
    have hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := fun s t hst => by
      by_cases hs : γ s ∈ (P : Set S)
      · rcases hend s hs with rfl | rfl <;> rcases hend t (hst ▸ hs) with rfl | rfl <;> simp
      · have hs' : s ≠ 0 ∧ s ≠ 1 := ⟨fun h => hs (h ▸ h0), fun h => hs (h ▸ h1)⟩
        have ht' : t ≠ 0 ∧ t ≠ 1 := ⟨fun h => hs (hst ▸ h ▸ h0), fun h => hs (hst ▸ h ▸ h1)⟩
        subst hγ
        exact Or.inl (Subtype.ext (eq_of_cross_eq_empty h (hmem s hs'.1 hs'.2)
          (hmem t ht'.1 ht'.2) hst).2)
    have hr : D.path (.inl i) '' dom (.inl i : Fin D.nA ⊕ Fin D.nL) = range γ := by
      rw [hγ]
      exact image_eq_range _ _
    rw [hr]
    exact ⟨isCurveDiagram_range hγc h0 h1 hinj hint,
      fun x hx hxP => planarAt_line_range hγc h0 h1 hinj hint hx hxP⟩
  · -- a loop
    have hf : Continuous (D.path (.inr j)) := continuousOn_univ.1 hcont
    have hfr : ∀ s, Int.fract s ∈ openDom (.inr j : Fin D.nA ⊕ Fin D.nL) := fun s =>
      ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    have hoff : ∀ s, D.path (.inr j) s ∉ (𝓡∂ 2).boundary S ∪ ↑P := fun s => by
      rw [← path_fract]
      exact D.notMem _ _ (hfr s)
    have hinj : ∀ s t, D.path (.inr j) s = D.path (.inr j) t → ∃ n : ℤ, s - t = n := by
      intro s t hst
      rw [← path_fract, ← path_fract j t] at hst
      exact Int.fract_eq_fract.1 (eq_of_cross_eq_empty h (hfr s) (hfr t) hst).2
    have hflat : ∀ x ∈ range (D.path (.inr j)), PlanarAt (range (D.path (.inr j))) x
        {z | z.im = 0} := by
      rintro _ ⟨s₀, rfl⟩
      obtain ⟨γ, hγ⟩ : ∃ γ : unitInterval → S,
          γ = fun t : unitInterval => D.path (.inr j) (s₀ + 1 / 2 + t) := ⟨_, rfl⟩
      have hγt : ∀ t, γ t = D.path (.inr j) (s₀ + 1 / 2 + t) := fun t => by rw [hγ]
      have h1 : γ 1 = γ 0 := by
        rw [hγt, hγt, Icc.coe_one, Icc.coe_zero, add_zero]
        exact D.periodic j _
      have hγi : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := fun s t hst => by
        rw [hγt, hγt] at hst
        obtain ⟨n, hn⟩ := hinj _ _ hst
        have hn' : (s : ℝ) - t = n := by linarith
        have h1 : (-2 : ℝ) < n := by linarith [s.2.1, t.2.2]
        have h2 : (n : ℝ) < 2 := by linarith [s.2.2, t.2.1]
        have h1' : -2 < n := by exact_mod_cast h1
        have h2' : n < 2 := by exact_mod_cast h2
        obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
        · push_cast at hn'
          have h3 : (s : ℝ) = 0 := by linarith [s.2.1, t.2.2]
          have h4 : (t : ℝ) = 1 := by linarith [s.2.1, t.2.2]
          exact Or.inr (Or.inl ⟨Subtype.ext h3, Subtype.ext h4⟩)
        · exact Or.inl (Subtype.ext (by simpa [sub_eq_zero] using hn'))
        · push_cast at hn'
          have h3 : (s : ℝ) = 1 := by linarith [s.2.2, t.2.1]
          have h4 : (t : ℝ) = 0 := by linarith [s.2.2, t.2.1]
          exact Or.inr (Or.inr ⟨Subtype.ext h3, Subtype.ext h4⟩)
      have hr : range (D.path (.inr j)) = range γ := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨s, rfl⟩
          refine ⟨⟨Int.fract (s - (s₀ + 1 / 2)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
          rw [hγt, ← path_fract, ← path_fract j s]
          congr 1
          exact Int.fract_eq_fract.2 ⟨-⌊s - (s₀ + 1 / 2)⌋, by
            change s₀ + 1 / 2 + Int.fract (s - (s₀ + 1 / 2)) - s = _
            rw [Int.fract]
            push_cast
            ring⟩
        · rintro _ ⟨t, rfl⟩
          exact ⟨_, (hγt t).symm⟩
      have hx : D.path (.inr j) s₀ ∈ range γ := hr ▸ mem_range_self s₀
      rw [hr]
      refine planarAt_line_range (M := {γ 0}) ?_ rfl h1 hγi (fun t h0 h1 => ⟨fun h => ?_, ?_⟩) hx
        fun h => ?_
      · rw [hγ]
        exact hf.comp (by fun_prop)
      · rcases hγi t 0 h with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact h0 h
        · exact h0 h
        · exact h1 h
      · rw [hγt]
        exact fun h => hoff _ (Or.inl h)
      · rw [mem_singleton_iff, hγt, Icc.coe_zero, add_zero] at h
        obtain ⟨n, hn⟩ := hinj _ _ h
        have h1 : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
        have h2 : 2 * n = -1 := by exact_mod_cast h1
        omega
    have hr : D.path (.inr j) '' dom (.inr j : Fin D.nA ⊕ Fin D.nL) = range (D.path (.inr j)) :=
      image_univ
    rw [hr]
    refine ⟨⟨?_, fun x hx _ => Or.inl (hflat x hx), ?_, ?_⟩, fun x hx _ => hflat x hx⟩
    · have h01 : range (D.path (.inr j)) = D.path (.inr j) '' Icc 0 1 := by
        refine Subset.antisymm ?_ (image_subset_range _ _)
        rintro _ ⟨s, rfl⟩
        exact ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, path_fract j s⟩
      rw [h01]
      exact isCompact_Icc.image hf
    · rintro _ ⟨s, rfl⟩ hs
      exact absurd (Or.inr hs) (hoff s)
    · refine finite_empty.subset ?_
      rintro _ ⟨⟨s, rfl⟩, hs⟩
      exact hoff s (Or.inr hs)

/-- Without crossings, the points of a diagram form a curve diagram that is locally flat at its
unmarked points. -/
theorem isCurveDiagram_support (h : D.cross = ∅) :
    IsCurveDiagram ↑P D.support ∧
      ∀ x ∈ D.support, x ∉ P → PlanarAt D.support x {z | z.im = 0} := by
  have hd : ∀ c d, c ≠ d → ∀ x ∈ D.path c '' dom c, x ∈ D.path d '' dom d → x ∈ P :=
    fun c d hcd x hc hd => by
      by_contra hxP
      obtain ⟨s, hs, rfl⟩ := exists_mem_openDom hc hxP
      obtain ⟨t, ht, hts⟩ := exists_mem_openDom hd hxP
      exact hcd (eq_of_cross_eq_empty h hs ht hts.symm).1
  constructor
  · have h' := isCurveDiagram_biUnion (M := (P : Set S)) (Q := fun c => D.path c '' dom c)
      Finset.univ (fun c _ => (isCurveDiagram_component h c).1)
      fun c _ d _ hcd x hx => hd c d hcd x hx.1 hx.2
    simpa [support] using h'
  · intro x hx hxP
    obtain ⟨c, hc⟩ := mem_iUnion.1 hx
    refine ((isCurveDiagram_component h c).2 x hc hxP).of_inter_eq
      (U := (⋃ d ∈ {d | d ≠ c}, D.path d '' dom d)ᶜ)
      ((toFinite _).isClosed_biUnion fun d _ =>
        (isCurveDiagram_component h d).1.isCompact.isClosed).isOpen_compl (fun h => ?_) ?_
    · obtain ⟨d, hdc, hxd⟩ := mem_iUnion₂.1 h
      exact hxP (hd d c hdc x hxd hc)
    · ext y
      constructor
      · rintro ⟨hy, hyU⟩
        exact ⟨mem_iUnion.2 ⟨c, hy⟩, hyU⟩
      · rintro ⟨hy, hyU⟩
        obtain ⟨d, hyd⟩ := mem_iUnion.1 hy
        by_cases hdc : d = c
        · exact ⟨hdc ▸ hyd, hyU⟩
        · exact absurd (mem_biUnion (s := {d | d ≠ c}) hdc hyd) hyU

omit [T2Space S]

/-- An inner parameter of a loop may be taken in `[0, 1)`. -/
theorem exists_mem_openDom_add {c : Fin D.nA ⊕ Fin D.nL} {t : ℝ} (ht : t ∈ interior (dom c)) :
    ∃ u ∈ openDom c, D.path c u = D.path c t ∧ ∃ n : ℤ, t = u + n := by
  rcases c with i | j
  · exact ⟨t, by simpa [dom, openDom] using ht, rfl, 0, by simp⟩
  · exact ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, path_fract j t, ⌊t⌋,
      (Int.fract_add_floor t).symm⟩

/-- A point with two inner parameters is a crossing. -/
theorem mem_cross_of_eq {c d : Fin D.nA ⊕ Fin D.nL} {t t' : ℝ} (ht : t ∈ interior (dom c))
    (ht' : t' ∈ interior (dom d)) (h : D.path c t = D.path d t')
    (hne : c = d → 0 < |t - t'| ∧ |t - t'| < 1) : D.path c t ∈ D.cross := by
  obtain ⟨u, hu, hut, n, hn⟩ := exists_mem_openDom_add ht
  obtain ⟨u', hu', hut', n', hn'⟩ := exists_mem_openDom_add ht'
  refine ⟨(c, u), (d, u'), fun he => ?_, hu, hu', hut, hut'.trans h.symm⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨h1, h2⟩ := hne rfl
  have h3 : t - t' = ((n - n' : ℤ) : ℝ) := by push_cast; linarith
  rw [h3, ← Int.cast_abs] at h1 h2
  have h1' : 0 < |n - n'| := by exact_mod_cast h1
  have h2' : |n - n'| < 1 := by exact_mod_cast h2
  omega

/-- A strand that leaves the point `0` of a line in a planar chart runs over a part of the line on
one side of this point. -/
theorem exists_side {c : Fin D.nA ⊕ Fin D.nL} {t₀ σ δ : ℝ} (ht₀ : t₀ ∈ interior (dom c))
    {E : OpenPartialHomeomorph S ℂ} (hx : D.path c t₀ ∈ E.source) (hx0 : E (D.path c t₀) = 0)
    (hE : ∀ y ∈ D.support, y ∈ E.source → (E y).im = 0) (hσ : |σ| = 1) (hδ : 0 < δ) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ r ∈ uIcc 0 ε, r ≠ 0 → ∃ s ∈ Ioc 0 δ, t₀ + σ * s ∈ interior (dom c) ∧
      D.path c (t₀ + σ * s) ∈ E.source ∧ E (D.path c (t₀ + σ * s)) = r := by
  have hcont := (D.contMDiffOn c).continuousOn
  -- a neighbourhood of the parameter
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
    ((hcont.mono interior_subset).isOpen_inter_preimage isOpen_interior E.open_source) t₀ ⟨ht₀, hx⟩
  obtain ⟨η, hη, hηδ, hηρ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η < ρ ∧ η < 1 :=
    ⟨min δ (min (ρ / 2) (1 / 2)), by positivity, min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)⟩
  have hin : ∀ s ∈ Icc 0 η, t₀ + σ * s ∈ interior (dom c) ∧ D.path c (t₀ + σ * s) ∈ E.source :=
    fun s hs => hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, hσ, one_mul,
        abs_of_nonneg hs.1]
      exact hs.2.trans_lt hηρ)
  -- the strand leaves the point
  obtain ⟨s₁, hs₁, hne⟩ : ∃ s₁ ∈ Ioc 0 η, D.path c (t₀ + σ * s₁) ≠ D.path c t₀ := by
    by_contra! hall
    have h0 : t₀ + σ * 0 = t₀ := by ring
    have hval : ∀ s ∈ Icc 0 η, ∃ u ∈ openDom c, D.path c u = D.path c t₀ ∧
        ∃ n : ℤ, t₀ + σ * s = u + n := fun s hs => by
      obtain ⟨u, hu, hus, hn⟩ := exists_mem_openDom_add (hin s hs).1
      refine ⟨u, hu, hus.trans ?_, hn⟩
      rcases eq_or_lt_of_le hs.1 with rfl | h
      · rw [h0]
      · exact hall s ⟨h, hs.2⟩
    have hdist : ∀ s ∈ Icc 0 η, ∀ s' ∈ Icc 0 η, s ≠ s' → ∀ u u' : ℝ, ∀ n n' : ℤ,
        t₀ + σ * s = u + n → t₀ + σ * s' = u' + n' → u ≠ u' := by
      rintro s hs s' hs' hss u _ n n' hn hn' rfl
      have h1 : σ * (s - s') = ((n - n' : ℤ) : ℝ) := by push_cast; linarith
      have h2 := congrArg abs h1
      rw [abs_mul, hσ, one_mul, ← Int.cast_abs] at h2
      have h3 : 0 < |s - s'| := abs_pos.2 (sub_ne_zero.2 hss)
      have h4 : |s - s'| < 1 := (abs_sub_le_of_nonneg_of_le hs.1 hs.2 hs'.1 hs'.2).trans_lt hη1
      rw [h2] at h3 h4
      have h3' : 0 < |n - n'| := by exact_mod_cast h3
      have h4' : |n - n'| < 1 := by exact_mod_cast h4
      omega
    have m0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
    have m1 : η / 2 ∈ Icc 0 η := ⟨by linarith, by linarith⟩
    have m2 : η ∈ Icc 0 η := ⟨hη.le, le_rfl⟩
    obtain ⟨u₀, hu₀, he₀, n₀, hn₀⟩ := hval 0 m0
    obtain ⟨u₁, hu₁, he₁, n₁, hn₁⟩ := hval _ m1
    obtain ⟨u₂, hu₂, he₂, n₂, hn₂⟩ := hval _ m2
    rcases D.simple (c, u₀) (c, u₁) (c, u₂) hu₀ hu₁ hu₂ (he₀.trans he₁.symm) (he₀.trans he₂.symm)
      with h | h | h
    · exact hdist _ m0 _ m1 (by linarith) _ _ _ _ hn₀ hn₁ (Prod.mk.inj h).2
    · exact hdist _ m0 _ m2 (by linarith) _ _ _ _ hn₀ hn₂ (Prod.mk.inj h).2
    · exact hdist _ m1 _ m2 (by linarith) _ _ _ _ hn₁ hn₂ (Prod.mk.inj h).2
  have hline : ∀ s ∈ Icc 0 η, E (D.path c (t₀ + σ * s)) =
      ((E (D.path c (t₀ + σ * s))).re : ℂ) := fun s hs =>
    Complex.ext (by simp) (by
      rw [Complex.ofReal_im]
      exact hE _ (mem_iUnion.2 ⟨c, mem_image_of_mem _ (interior_subset (hin s hs).1)⟩) (hin s hs).2)
  have hsub : Icc 0 s₁ ⊆ Icc 0 η := Icc_subset_Icc_right hs₁.2
  have hf : ContinuousOn (fun s => (E (D.path c (t₀ + σ * s))).re) (uIcc 0 s₁) := by
    rw [uIcc_of_le hs₁.1.le]
    exact Complex.continuous_re.comp_continuousOn (E.continuousOn.comp
      (hcont.comp (by fun_prop) fun s hs => interior_subset (hin s (hsub hs)).1)
      fun s hs => (hin s (hsub hs)).2)
  refine ⟨(E (D.path c (t₀ + σ * s₁))).re, fun h => hne ?_, fun r hr hr0 => ?_⟩
  · refine E.injOn (hin s₁ (Ioc_subset_Icc_self hs₁)).2 hx ?_
    rw [hline s₁ (Ioc_subset_Icc_self hs₁), h, hx0, Complex.ofReal_zero]
  · have hz : (E (D.path c (t₀ + σ * 0))).re = 0 := by
      rw [mul_zero, add_zero, hx0, Complex.zero_re]
    obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hf (by simpa only [hz] using hr)
    rw [uIcc_of_le hs₁.1.le] at hs
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hr0 (h ▸ hz), hs.2.trans (hs₁.2.trans hηδ)⟩,
      (hin s (hsub hs)).1, (hin s (hsub hs)).2, hline s (hsub hs)⟩

/-- A diagram whose points form a locally flat set off the marked points has no crossing. -/
theorem cross_eq_empty_of_planarAt
    (h : ∀ x ∈ D.support, x ∉ P → PlanarAt D.support x {z | z.im = 0}) : D.cross = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨⟨c, t⟩, ⟨d, t'⟩, hne, ht, ht', hx, hx'⟩
  simp only at ht ht' hx hx'
  have hint : ∀ (c : Fin D.nA ⊕ Fin D.nL) (t : ℝ), t ∈ openDom c → t ∈ interior (dom c) := by
    rintro (i | j) t ht
    · simpa [dom, openDom] using ht
    · simp [dom]
  have hxK : x ∈ D.support :=
    hx ▸ mem_iUnion.2 ⟨c, mem_image_of_mem _ (interior_subset (hint c t ht))⟩
  obtain ⟨E, hxE, hx0, hE⟩ := h x hxK fun hxP => D.notMem c t ht (Or.inr (hx ▸ hxP))
  have hE' : ∀ y ∈ D.support, y ∈ E.source → (E y).im = 0 := fun y hy hyE =>
    (hE.subset (mem_image_of_mem E ⟨hy, hyE⟩)).1
  -- the two parameters are apart
  obtain ⟨δ, hδ, hδ4, hap⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ 1 ∧
      (c = d → 4 * δ ≤ |t - t'| ∧ 4 * δ ≤ 1 - |t - t'|) := by
    by_cases hcd : c = d
    · subst hcd
      have htt : t ≠ t' := fun h => hne (by rw [h])
      have h1 : 0 < |t - t'| := abs_pos.2 (sub_ne_zero.2 htt)
      have h2 : |t - t'| < 1 := by
        rcases c with i | j
        · exact abs_sub_lt_iff.2 ⟨by linarith [ht.2, ht'.1], by linarith [ht'.2, ht.1]⟩
        · exact abs_sub_lt_iff.2 ⟨by linarith [ht.2, ht'.1], by linarith [ht'.2, ht.1]⟩
      refine ⟨min (|t - t'|) (1 - |t - t'|) / 4, by
        have : 0 < min (|t - t'|) (1 - |t - t'|) := lt_min h1 (by linarith)
        linarith, ?_, fun _ => ⟨?_, ?_⟩⟩
      · linarith [min_le_right (|t - t'|) (1 - |t - t'|)]
      · linarith [min_le_left (|t - t'|) (1 - |t - t'|)]
      · linarith [min_le_right (|t - t'|) (1 - |t - t'|)]
    · exact ⟨1 / 4, by norm_num, by norm_num, fun h => absurd h hcd⟩
  obtain ⟨ε₁, h₁, H₁⟩ := exists_side (hint c t ht) (hx.symm ▸ hxE) (hx.symm ▸ hx0) hE'
    (σ := 1) abs_one hδ
  obtain ⟨ε₂, h₂, H₂⟩ := exists_side (hint c t ht) (hx.symm ▸ hxE) (hx.symm ▸ hx0) hE'
    (σ := -1) (by norm_num) hδ
  obtain ⟨ε₃, h₃, H₃⟩ := exists_side (hint d t' ht') (hx'.symm ▸ hxE) (hx'.symm ▸ hx0) hE'
    (σ := 1) abs_one hδ
  -- two strands on the same side of the point have infinitely many points in common
  have key : ∀ ε ε' : ℝ, 0 < ε * ε' → (∀ r : ℝ, r ≠ 0 → r ∈ uIcc 0 ε → r ∈ uIcc 0 ε' →
      ∃ y ∈ D.cross, y ∈ E.source ∧ E y = r) → False := fun ε ε' hεε h => by
    have hinf : {r : ℝ | r ≠ 0 ∧ r ∈ uIcc 0 ε ∧ r ∈ uIcc 0 ε'}.Infinite := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hεε with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine (Ioo_infinite (lt_min h1 h2)).mono fun r hr => ⟨hr.1.ne', ?_, ?_⟩
        · rw [uIcc_of_le h1.le]
          exact ⟨hr.1.le, hr.2.le.trans (min_le_left _ _)⟩
        · rw [uIcc_of_le h2.le]
          exact ⟨hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
      · refine (Ioo_infinite (max_lt h1 h2)).mono fun r hr => ⟨hr.2.ne, ?_, ?_⟩
        · rw [uIcc_of_ge h1.le]
          exact ⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩
        · rw [uIcc_of_ge h2.le]
          exact ⟨(le_max_right _ _).trans hr.1.le, hr.2.le⟩
    refine hinf ((D.doublePoints_finite.image fun y => (E y).re).subset ?_)
    rintro r ⟨hr0, hr, hr'⟩
    obtain ⟨y, hy, -, hyr⟩ := h r hr0 hr hr'
    exact ⟨y, hy, by simp only [hyr, Complex.ofReal_re]⟩
  have h12 : ¬ 0 < ε₁ * ε₂ := fun hε => key ε₁ ε₂ hε fun r hr0 hr hr' => by
    obtain ⟨s, hs, hsd, hsE, hsr⟩ := H₁ r hr hr0
    obtain ⟨s', hs', hsd', hsE', hsr'⟩ := H₂ r hr' hr0
    refine ⟨_, mem_cross_of_eq hsd hsd' (E.injOn hsE hsE' (hsr.trans hsr'.symm)) fun _ => ?_, hsE,
      hsr⟩
    rw [show t + 1 * s - (t + -1 * s') = s + s' by ring,
      abs_of_pos (by linarith [hs.1, hs'.1])]
    exact ⟨by linarith [hs.1, hs'.1], by linarith [hs.2, hs'.2]⟩
  have hfar : ∀ σ : ℝ, |σ| = 1 → ∀ s ∈ Ioc 0 δ, ∀ s' ∈ Ioc 0 δ, c = d →
      0 < |t + σ * s - (t' + 1 * s')| ∧ |t + σ * s - (t' + 1 * s')| < 1 := by
    intro σ hσ s hs s' hs' hcd
    obtain ⟨h1, h2⟩ := hap hcd
    have h3 : |σ * s - s'| ≤ 2 * δ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, hσ, one_mul, abs_of_pos hs.1, abs_of_pos hs'.1]
      linarith [hs.2, hs'.2]
    have h4 : t + σ * s - (t' + 1 * s') = (t - t') + (σ * s - s') := by ring
    rw [h4]
    constructor
    · have h5 := abs_sub_abs_le_abs_sub (t - t') (-(σ * s - s'))
      rw [abs_neg, sub_neg_eq_add] at h5
      linarith
    · linarith [abs_add_le (t - t') (σ * s - s')]
  have h13 : ¬ 0 < ε₁ * ε₃ := fun hε => key ε₁ ε₃ hε fun r hr0 hr hr' => by
    obtain ⟨s, hs, hsd, hsE, hsr⟩ := H₁ r hr hr0
    obtain ⟨s', hs', hsd', hsE', hsr'⟩ := H₃ r hr' hr0
    exact ⟨_, mem_cross_of_eq hsd hsd' (E.injOn hsE hsE' (hsr.trans hsr'.symm))
      (hfar 1 abs_one s hs s' hs'), hsE, hsr⟩
  have h23 : ¬ 0 < ε₂ * ε₃ := fun hε => key ε₂ ε₃ hε fun r hr0 hr hr' => by
    obtain ⟨s, hs, hsd, hsE, hsr⟩ := H₂ r hr hr0
    obtain ⟨s', hs', hsd', hsE', hsr'⟩ := H₃ r hr' hr0
    exact ⟨_, mem_cross_of_eq hsd hsd' (E.injOn hsE hsE' (hsr.trans hsr'.symm))
      (hfar (-1) (by norm_num) s hs s' hs'), hsE, hsr⟩
  -- of three signs two agree
  rcases lt_or_gt_of_ne h₁ with h1 | h1 <;> rcases lt_or_gt_of_ne h₂ with h2 | h2 <;>
    rcases lt_or_gt_of_ne h₃ with h3 | h3
  · exact h12 (mul_pos_of_neg_of_neg h1 h2)
  · exact h12 (mul_pos_of_neg_of_neg h1 h2)
  · exact h13 (mul_pos_of_neg_of_neg h1 h3)
  · exact h23 (mul_pos h2 h3)
  · exact h23 (mul_pos_of_neg_of_neg h2 h3)
  · exact h13 (mul_pos h1 h3)
  · exact h12 (mul_pos h1 h2)
  · exact h12 (mul_pos h1 h2)

end SharedLemmasB
