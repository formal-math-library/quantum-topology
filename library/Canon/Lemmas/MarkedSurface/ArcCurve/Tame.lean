/-
A simple curve between marked points is a curve diagram.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Charts
import Canon.Lemmas.MarkedSurface.ArcCurve.Germ
import Canon.Lemmas.MarkedSurface.Moves.FlatArc
import Canon.Lemmas.MarkedSurface.PlanarLocal
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# Simple curves between marked points are curve diagrams

Let `γ` be a path on a surface with boundary which starts and ends at marked points, takes no
value twice except possibly that its ends coincide, and meets neither a marked point nor the
boundary in between.  No further regularity is assumed.  Its image is a curve diagram: an arc of
a surface is locally flat, and at a marked end the one or two ends of the path are straightened
to radii by the cone lemma.

## Main results

* `MarkedSurface.exists_endArcs`: the ends of the path at a marked point.
* `MarkedSurface.planarAt_star_or_halfPlanarAt_star_iUnion`: the star at a marked end.
* `MarkedSurface.isCurveDiagram_range`, `MarkedSurface.isCurveDiagram_iUnion_range`: the image,
  and a union of images meeting in marked points only, is a curve diagram.
-/

open Set Metric Topology
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- **The ends of a simple path at a marked point.**  At a marked point `p` on a path between
marked points which is simple, apart from possibly coinciding ends, and avoids `M ∪ B` in
between, the path is near `p` a union of one or two arcs from `p` inside a given neighbourhood,
which meet one another at `p` only and avoid `M ∪ B` elsewhere. -/
theorem exists_endArcs {B : Set S} {γ : unitInterval → S} (hγ : Continuous γ)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ B) {p : S} (hpM : p ∈ M) (hp : p ∈ range γ)
    {V : Set S} (hV : V ∈ 𝓝 p) :
    ∃ (I : Finset Bool) (g : Bool → ℝ → S), I.Nonempty ∧
      (∀ b, ContinuousOn (g b) (Icc 0 1)) ∧ (∀ b ∈ I, g b 0 = p) ∧
      (∀ b ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, g b t ∈ range γ ∩ V) ∧
      (∀ b ∈ I, ∀ t ∈ Ioc (0 : ℝ) 1, g b t ∉ B) ∧
      (∀ b ∈ I, ∀ b' ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g b s = g b' t → (b = b' ∧ s = t) ∨ (s = 0 ∧ t = 0)) ∧
      ∃ W ∈ 𝓝 p, range γ ∩ W ⊆ ⋃ b ∈ I, g b '' Icc 0 1 := by
  classical
  set f : ℝ → S := IccExtend zero_le_one γ with hf
  have hfc : Continuous f := hγ.Icc_extend'
  have hfr : ∀ s, f s ∈ range γ := fun s => ⟨_, rfl⟩
  have hfs : ∀ s : unitInterval, f s = γ s := fun s => IccExtend_val zero_le_one γ s
  have hfint : ∀ s, 0 < s → s < 1 → f s ∉ M ∧ f s ∉ B := by
    intro s h0 h1
    rw [hf, IccExtend_of_mem zero_le_one γ ⟨h0.le, h1.le⟩]
    exact hint _ (fun h => h0.ne' (congrArg Subtype.val h)) fun h => h1.ne (congrArg Subtype.val h)
  have hfinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f s = f t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s hs t ht h
    rw [hf, IccExtend_of_mem zero_le_one γ hs, IccExtend_of_mem zero_le_one γ ht] at h
    rcases hinj _ _ h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
    · exact Or.inr (Or.inr ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
  -- the length of the arcs
  have hex : ∀ a : ℝ, ∃ η > 0, f a = p → ∀ s, |s - a| < η → f s ∈ V := by
    intro a
    by_cases ha : f a = p
    · have h1 : f ⁻¹' V ∈ 𝓝 a := hfc.continuousAt.preimage_mem_nhds (by rw [ha]; exact hV)
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 h1
      exact ⟨η, hη, fun _ s hs => hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  obtain ⟨η₀, hη₀, hV₀⟩ := hex 0
  obtain ⟨η₁, hη₁, hV₁⟩ := hex 1
  obtain ⟨ε, hε, hε₀, hε₁, hε2⟩ : ∃ ε > 0, ε < η₀ ∧ ε < η₁ ∧ ε ≤ 1 / 4 := by
    refine ⟨min (min η₀ η₁ / 2) (1 / 4), by positivity, ?_, ?_, min_le_right _ _⟩
    · exact (min_le_left _ _).trans_lt
        ((half_lt_self (lt_min hη₀ hη₁)).trans_le (min_le_left _ _))
    · exact (min_le_left _ _).trans_lt
        ((half_lt_self (lt_min hη₀ hη₁)).trans_le (min_le_right _ _))
  have hpar : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ε * t ∧ ε * t ≤ ε := fun t ht =>
    ⟨mul_nonneg hε.le ht.1, mul_le_of_le_one_right hε.le ht.2⟩
  set I : Finset Bool := Finset.univ.filter fun b : Bool => f (bif b then 1 else 0) = p with hI
  -- the part of the path away from the ends at `p`
  set Z : Set unitInterval := {s | (f 0 = p → ε ≤ (s : ℝ)) ∧ (f 1 = p → (s : ℝ) ≤ 1 - ε)}
    with hZ
  have hZc : IsClosed Z := by
    have h0 : IsClosed {s : unitInterval | f 0 = p → ε ≤ (s : ℝ)} := by
      by_cases h : f 0 = p
      · simpa [h] using isClosed_le continuous_const continuous_subtype_val
      · simp [h]
    have h1 : IsClosed {s : unitInterval | f 1 = p → (s : ℝ) ≤ 1 - ε} := by
      by_cases h : f 1 = p
      · simpa [h] using isClosed_le continuous_subtype_val continuous_const
      · simp [h]
    exact h0.inter h1
  have hpZ : p ∉ γ '' Z := by
    rintro ⟨s, hs, hsp⟩
    by_cases h0 : s = 0
    · have h2 := hs.1 (by rw [← hsp, h0, ← hfs]; rfl)
      rw [h0] at h2
      exact absurd h2 (not_le.2 hε)
    · by_cases h1 : s = 1
      · have h2 := hs.2 (by rw [← hsp, h1, ← hfs]; rfl)
        rw [h1] at h2
        have h3 : ((1 : unitInterval) : ℝ) = 1 := rfl
        linarith
      · exact (hint s h0 h1).1 (hsp ▸ hpM)
  set par : Bool → ℝ → ℝ := fun b t => bif b then 1 - ε * t else ε * t with hparam
  have hparI : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, par b t ∈ Icc (0 : ℝ) 1 := fun b t ht => by
    have h := hpar t ht
    cases b <;> simp only [hparam, cond_false, cond_true] <;> constructor <;> linarith
  refine ⟨I, fun b t => f (par b t), ?_, fun b => ?_, fun b hb => ?_, fun b hb t ht => ⟨hfr _, ?_⟩,
    fun b _ t ht => ?_, fun b hb b' hb' s hs t ht h => ?_, (γ '' Z)ᶜ,
    (hZc.isCompact.image hγ).isClosed.isOpen_compl.mem_nhds hpZ, ?_⟩
  · obtain ⟨t, rfl⟩ := hp
    by_cases h0 : t = 0
    · exact ⟨false, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h0, ← hfs]; rfl⟩⟩
    · by_cases h1 : t = 1
      · exact ⟨true, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h1, ← hfs]; rfl⟩⟩
      · exact absurd hpM (hint t h0 h1).1
  · cases b
    · exact (hfc.comp (f := fun t : ℝ => ε * t) (by fun_prop)).continuousOn
    · exact (hfc.comp (f := fun t : ℝ => 1 - ε * t) (by fun_prop)).continuousOn
  · have hb' := (Finset.mem_filter.1 hb).2
    cases b <;> simpa [hparam] using hb'
  · have h1 := hpar t ht
    have hb' := (Finset.mem_filter.1 hb).2
    cases b
    · refine hV₀ hb' _ ?_
      show |ε * t - 0| < η₀
      rw [sub_zero, abs_of_nonneg h1.1]
      exact h1.2.trans_lt hε₀
    · refine hV₁ hb' _ ?_
      show |1 - ε * t - 1| < η₁
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg h1.1]
      exact h1.2.trans_lt hε₁
  · have h1 := hpar t (Ioc_subset_Icc_self ht)
    have h2 : 0 < ε * t := mul_pos hε ht.1
    cases b
    · exact (hfint (ε * t) h2 (by linarith)).2
    · exact (hfint (1 - ε * t) (by linarith) (by linarith)).2
  · have hs' := hpar s hs
    have ht' := hpar t ht
    rcases hfinj _ (hparI b s hs) _ (hparI b' t ht) h with e | ⟨e, e'⟩ | ⟨e, e'⟩
    all_goals cases b <;> cases b'
    all_goals simp only [hparam, cond_false, cond_true] at *
    all_goals
      first
        | (exfalso; linarith)
        | exact Or.inl ⟨trivial, mul_left_cancel₀ hε.ne' (by linarith)⟩
        | exact Or.inr ⟨(mul_eq_zero.1 (by linarith : ε * s = 0)).resolve_left hε.ne',
            (mul_eq_zero.1 (by linarith : ε * t = 0)).resolve_left hε.ne'⟩
  · rintro _ ⟨⟨s, rfl⟩, hsZ⟩
    have hs : s ∉ Z := fun h => hsZ ⟨s, h, rfl⟩
    rcases not_and_or.1 hs with hs | hs
    · push Not at hs
      refine mem_iUnion₂.2 ⟨false, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.1⟩,
        (s : ℝ) / ε, ⟨div_nonneg s.2.1 hε.le, (div_le_one hε).2 hs.2.le⟩, ?_⟩
      change f (ε * ((s : ℝ) / ε)) = γ s
      rw [mul_div_cancel₀ _ hε.ne', hfs]
    · push Not at hs
      refine mem_iUnion₂.2 ⟨true, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.1⟩,
        (1 - (s : ℝ)) / ε, ⟨div_nonneg (sub_nonneg.2 s.2.2) hε.le,
          (div_le_one hε).2 (by linarith [hs.2])⟩, ?_⟩
      change f (1 - ε * ((1 - (s : ℝ)) / ε)) = γ s
      rw [mul_div_cancel₀ _ hε.ne', sub_sub_cancel, hfs]

omit [T2Space S] in
/-- In the picture of a chart of a set which near the centre is a union of arcs inside the set
and the domain, the membership of the set near the centre is membership of the pictures. -/
theorem exists_pos_forall_mem_iff_of_cover {T : Type*} [MetricSpace T]
    (e : OpenPartialHomeomorph S T) {c : T → ℂ} (hc : Isometry c) {X : Set S} {p : S}
    (hpe : p ∈ e.source) {ι : Type*} {g : ι → ℝ → S}
    (hg : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g i t ∈ X ∩ e.source) {W : Set S} (hW : W ∈ 𝓝 p)
    (hcov : X ∩ W ⊆ ⋃ i, g i '' Icc 0 1) :
    ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ U ⊆ e.source ∧
      ∀ x ∈ U, (x ∈ X ↔ ∃ i, c (e x) ∈ (fun t => c (e (g i t))) '' Icc 0 1) := by
  obtain ⟨U₀, hU₀W, hU₀, hpU₀⟩ := mem_nhds_iff.1 hW
  refine ⟨U₀ ∩ e.source, hU₀.inter e.open_source, ⟨hpU₀, hpe⟩, inter_subset_right,
    fun x hx => ⟨fun hxX => ?_, ?_⟩⟩
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hcov ⟨hxX, hU₀W hx.1⟩)
    exact ⟨i, t, ht, rfl⟩
  · rintro ⟨i, t, ht, h⟩
    rw [← e.injOn (hg i t ht).2 hx.2 (hc.injective h)]
    exact (hg i t ht).1

/-- **The ends of finitely many simple paths at a marked point.**  Finitely many simple paths
between marked points which meet one another in marked points only are near a marked point on
their union a union of finitely many arcs from it inside a given neighbourhood, which meet one
another at it only and avoid `B` elsewhere. -/
theorem exists_endArcs_iUnion {B : Set S} {κ : Type*} [Finite κ] {γ : κ → unitInterval → S}
    (hγ : ∀ i, Continuous (γ i))
    (hinj : ∀ i s t, γ i s = γ i t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ M ∧ γ i t ∉ B)
    (hdisj : ∀ i j, i ≠ j → range (γ i) ∩ range (γ j) ⊆ M) {p : S} (hpM : p ∈ M)
    (hp : p ∈ ⋃ i, range (γ i)) {V : Set S} (hV : V ∈ 𝓝 p) :
    ∃ (J : Set (κ × Bool)) (g : J → ℝ → S), J.Nonempty ∧
      (∀ b, ContinuousOn (g b) (Icc 0 1)) ∧ (∀ b, g b 0 = p) ∧
      (∀ b, ∀ t ∈ Icc (0 : ℝ) 1, g b t ∈ (⋃ i, range (γ i)) ∩ V) ∧
      (∀ b, ∀ t ∈ Ioc (0 : ℝ) 1, g b t ∉ B) ∧
      (∀ b b', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g b s = g b' t → (b = b' ∧ s = t) ∨ (s = 0 ∧ t = 0)) ∧
      ∃ W ∈ 𝓝 p, (⋃ i, range (γ i)) ∩ W ⊆ ⋃ b, g b '' Icc 0 1 := by
  classical
  -- the end arcs of each path through the point
  have hone : ∀ i, ∃ (I : Finset Bool) (g : Bool → ℝ → S) (W : Set S), p ∈ range (γ i) →
      I.Nonempty ∧ (∀ b, ContinuousOn (g b) (Icc 0 1)) ∧ (∀ b ∈ I, g b 0 = p) ∧
      (∀ b ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, g b t ∈ range (γ i) ∩ V) ∧
      (∀ b ∈ I, ∀ t ∈ Ioc (0 : ℝ) 1, g b t ∉ B) ∧
      (∀ b ∈ I, ∀ b' ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g b s = g b' t → (b = b' ∧ s = t) ∨ (s = 0 ∧ t = 0)) ∧
      (∀ b ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, g b t ∈ M → t = 0) ∧ W ∈ 𝓝 p ∧
      range (γ i) ∩ W ⊆ ⋃ b ∈ I, g b '' Icc 0 1 := by
    intro i
    by_cases hpi : p ∈ range (γ i)
    · have hne : ({γ i 0, γ i 1} \ {p})ᶜ ∈ 𝓝 p :=
        (((Set.finite_singleton _).insert _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 rfl
      obtain ⟨I, g, h1, h2, h3, h4, h5, h6, W, hW, h7⟩ :=
        exists_endArcs (hγ i) (hinj i) (hint i) hpM hpi (Filter.inter_mem hV hne)
      refine ⟨I, g, W, fun _ => ⟨h1, h2, h3,
        fun b hb t ht => ⟨(h4 b hb t ht).1, (h4 b hb t ht).2.1⟩,
        h5, h6, fun b hb t ht hm => ?_, hW, h7⟩⟩
      obtain ⟨⟨r, hr⟩, -, hnp⟩ := h4 b hb t ht
      have hgp : g b t = p := by
        by_contra hne'
        refine hnp ⟨?_, hne'⟩
        by_cases hr0 : r = 0
        · exact Or.inl (hr0 ▸ hr.symm)
        by_cases hr1 : r = 1
        · exact Or.inr (hr1 ▸ hr.symm)
        exact absurd (hr ▸ hm) (hint i r hr0 hr1).1
      rcases h6 b hb b hb t ht 0 (left_mem_Icc.2 zero_le_one) (hgp.trans (h3 b hb).symm) with h | h
      exacts [h.2, h.1]
    · exact ⟨∅, fun _ _ => p, univ, fun h => absurd h hpi⟩
  choose I g W hg using hone
  refine ⟨{q | p ∈ range (γ q.1) ∧ q.2 ∈ I q.1}, fun q => g q.1.1 q.1.2, ?_,
    fun q => (hg _ q.2.1).2.1 _, fun q => (hg _ q.2.1).2.2.1 _ q.2.2,
    fun q t ht => ⟨mem_iUnion.2 ⟨_, ((hg _ q.2.1).2.2.2.1 _ q.2.2 t ht).1⟩,
      ((hg _ q.2.1).2.2.2.1 _ q.2.2 t ht).2⟩,
    fun q => (hg _ q.2.1).2.2.2.2.1 _ q.2.2, fun q q' s hs t ht h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨b, hb⟩ := (hg i hi).1
    exact ⟨(i, b), hi, hb⟩
  · obtain ⟨⟨i, b⟩, hi, hb⟩ := q
    obtain ⟨⟨j, b'⟩, hj, hb'⟩ := q'
    change g i b s = g j b' t at h
    by_cases hij : i = j
    · subst hij
      exact ((hg i hi).2.2.2.2.2.1 b hb b' hb' s hs t ht h).imp_left fun e =>
        ⟨Subtype.ext (Prod.ext rfl e.1), e.2⟩
    have hm : g i b s ∈ M := hdisj i j hij ⟨((hg i hi).2.2.2.1 b hb s hs).1,
      h.symm ▸ ((hg j hj).2.2.2.1 b' hb' t ht).1⟩
    exact Or.inr ⟨(hg i hi).2.2.2.2.2.2.1 b hb s hs hm,
      (hg j hj).2.2.2.2.2.2.1 b' hb' t ht (h ▸ hm)⟩
  · refine ⟨⋂ i, if p ∈ range (γ i) then W i else (range (γ i))ᶜ,
      Filter.iInter_mem.2 fun i => ?_, ?_⟩
    · split_ifs with hi
      · exact (hg i hi).2.2.2.2.2.2.2.1
      · exact (isCompact_range (hγ i)).isClosed.isOpen_compl.mem_nhds hi
    rintro x ⟨hx, hxW⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    have hxW' := mem_iInter.1 hxW i
    split_ifs at hxW' with hi
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 ((hg i hi).2.2.2.2.2.2.2.2 ⟨hxi, hxW'⟩)
      exact mem_iUnion.2 ⟨⟨(i, b), hi, hb⟩, hxb⟩
    · exact absurd hxi hxW'

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The star at a marked end of simple paths.**  At a marked point on the union of finitely
many simple paths between marked points which avoid the marked points and the boundary in between
and meet one another in marked points only, the union is a star, in a planar chart at a puncture
and in a half-planar chart at a boundary point. -/
theorem planarAt_star_or_halfPlanarAt_star_iUnion {κ : Type*} [Finite κ]
    {γ : κ → unitInterval → S} (hγ : ∀ i, Continuous (γ i))
    (hinj : ∀ i s t, γ i s = γ i t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ M ∧ γ i t ∉ (𝓡∂ 2).boundary S)
    (hdisj : ∀ i j, i ≠ j → range (γ i) ∩ range (γ j) ⊆ M) {p : S} (hpM : p ∈ M)
    (hp : p ∈ ⋃ i, range (γ i)) :
    ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      (PlanarAt (⋃ i, range (γ i)) p (star dirs) ∨
        ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt (⋃ i, range (γ i)) p (star dirs))) := by
  classical
  by_cases hpb : p ∈ (𝓡∂ 2).boundary S
  · obtain ⟨e, hpe, hp0⟩ := exists_halfPlanarChart_of_mem_boundary hpb
    obtain ⟨J, g, hJ, hgc, hg0, hgV, hgB, hginj, W, hW, hcov⟩ :=
      exists_endArcs_iUnion hγ hinj hint hdisj hpM hp (e.open_source.mem_nhds hpe)
    obtain ⟨U, hU, hpU, hUs, hiff⟩ := exists_pos_forall_mem_iff_of_cover e
      (c := fun z : halfPlane => (z : ℂ)) isometry_subtype_coe hpe
      (g := g) hgV hW hcov
    obtain ⟨Φ, dirs, hΦ0, hΦim, hn, him, hne, δ, hδ, hΦ⟩ :=
      exists_homeomorph_germ_halfStar (γ := fun (i : J) t => (e (g i t) : ℂ))
        (fun i => continuous_subtype_val.comp_continuousOn
          (e.continuousOn.comp (hgc i) fun t ht => (hgV i t ht).2))
        (fun i => by rw [hg0 i, hp0])
        (fun i t ht => im_pos_of_notMem_boundary e (hgV i t (Ioc_subset_Icc_self ht)).2
          (hgB i t ht))
        (fun i j s hs t ht h => by
          have h' := e.injOn (hgV i s hs).2 (hgV j t ht).2 (Subtype.ext h)
          exact hginj i j s hs t ht h')
    refine ⟨dirs, hne hJ.to_subtype, hn, Or.inr ⟨him, ?_⟩⟩
    have hball : IsOpen (e.source ∩ (fun x => (e x : ℂ)) ⁻¹' ball 0 δ) :=
      (continuous_subtype_val.comp_continuousOn e.continuousOn).isOpen_inter_preimage
        e.open_source isOpen_ball
    refine ⟨(e.restrOpen _ (hU.inter hball)).transHomeomorph
      (Φ.subtype fun z => (hΦim z).symm), ⟨hpe, hpU, hpe, ?_⟩, ?_, ?_⟩
    · show (e p : ℂ) ∈ ball 0 δ
      rw [hp0]
      exact mem_ball_self hδ
    · show Φ (e p : ℂ) = 0
      rw [hp0, hΦ0]
    · rw [image_inter_source_eq_iff]
      rintro x ⟨hxe, hxU, -, hxδ⟩
      exact (hiff x hxU).trans (hΦ _ (mem_ball_zero_iff.1 hxδ))
  · obtain ⟨e, hpe, hp0⟩ := exists_planarChart_of_notMem_boundary hpb
    obtain ⟨J, g, hJ, hgc, hg0, hgV, hgB, hginj, W, hW, hcov⟩ :=
      exists_endArcs_iUnion hγ hinj hint hdisj hpM hp (e.open_source.mem_nhds hpe)
    obtain ⟨U, hU, hpU, hUs, hiff⟩ := exists_pos_forall_mem_iff_of_cover e
      (c := fun z : ℂ => z) isometry_id hpe
      (g := g) hgV hW hcov
    obtain ⟨Φ, dirs, hΦ0, hn, hne, δ, hδ, hΦ⟩ :=
      exists_homeomorph_germ_star (γ := fun (i : J) t => e (g i t))
        (fun i => e.continuousOn.comp (hgc i) fun t ht => (hgV i t ht).2)
        (fun i => by rw [hg0 i, hp0])
        (fun i j s hs t ht h => by
          have h' := e.injOn (hgV i s hs).2 (hgV j t ht).2 h
          exact hginj i j s hs t ht h')
    refine ⟨dirs, hne hJ.to_subtype, hn, Or.inl ?_⟩
    have hball : IsOpen (e.source ∩ e ⁻¹' ball 0 δ) := e.isOpen_inter_preimage isOpen_ball
    refine ⟨(e.restrOpen _ (hU.inter hball)).transHomeomorph Φ, ⟨hpe, hpU, hpe, ?_⟩, ?_, ?_⟩
    · show e p ∈ ball 0 δ
      rw [hp0]
      exact mem_ball_self hδ
    · show Φ (e p) = 0
      rw [hp0, hΦ0]
    · rw [image_inter_source_eq_iff]
      rintro x ⟨hxe, hxU, -, hxδ⟩
      exact (hiff x hxU).trans (hΦ _ (mem_ball_zero_iff.1 hxδ))

/-- **A simple path is a line away from its ends.**  A simple path between marked points which
avoids the marked points and the boundary in between is a line in a planar chart at each of its
points which is not marked. -/
theorem planarAt_line_range {γ : unitInterval → S} (hγ : Continuous γ) (h0 : γ 0 ∈ M)
    (h1 : γ 1 ∈ M) (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S) {x : S}
    (hx : x ∈ range γ) (hxM : x ∉ M) : PlanarAt (range γ) x {z | z.im = 0} := by
  obtain ⟨t₀, rfl⟩ := hx
  have ht0 : t₀ ≠ 0 := fun h => hxM (h ▸ h0)
  have ht1 : t₀ ≠ 1 := fun h => hxM (h ▸ h1)
  obtain ⟨E, hxE, -⟩ := exists_planarChart_of_notMem_boundary (hint t₀ ht0 ht1).2
  set f : ℝ → S := IccExtend zero_le_one γ with hf
  have hfc : Continuous f := hγ.Icc_extend'
  have hfs : ∀ s : unitInterval, f s = γ s := fun s => IccExtend_val zero_le_one γ s
  have h0' : (0 : ℝ) < t₀ := unitInterval.pos_iff_ne_zero.2 ht0
  have h1' : (t₀ : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 ht1
  obtain ⟨a, b, ha, hat, htb, hb⟩ : ∃ a b : ℝ, 0 < a ∧ a < t₀ ∧ (t₀ : ℝ) < b ∧ b < 1 :=
    ⟨(t₀ : ℝ) / 2, ((t₀ : ℝ) + 1) / 2, by linarith, by linarith, by linarith, by linarith⟩
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
  have hI : InjOn f (Icc a b) := fun s hs t ht h => by
    rw [hf, IccExtend_of_mem zero_le_one γ (hsub hs), IccExtend_of_mem zero_le_one γ (hsub ht)]
      at h
    rcases hinj _ _ h with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact congrArg Subtype.val h
    · exact absurd (congrArg Subtype.val h) (show s ≠ 0 by linarith [hs.1] )
    · exact absurd (congrArg Subtype.val h) (show s ≠ 1 by linarith [hs.2] )
  have harc : Jordan.IsArc (f '' Icc a b) (f a) (f b) :=
    Jordan.IsArc.of_Icc (hat.trans htb) hfc.continuousOn hI
  have hl : a ∈ Icc a b := left_mem_Icc.2 (hat.trans htb).le
  have hr : b ∈ Icc a b := right_mem_Icc.2 (hat.trans htb).le
  have hmem : γ t₀ ∈ f '' Icc a b := ⟨t₀, ⟨hat.le, htb.le⟩, hfs t₀⟩
  have hflat := planarAt_of_isArc_of_mem_source E harc hmem
    (fun h => hat.ne' (hI ⟨hat.le, htb.le⟩ hl ((hfs t₀).trans h)))
    (fun h => htb.ne (hI ⟨hat.le, htb.le⟩ hr ((hfs t₀).trans h))) hxE
  -- the rest of the path is closed and misses the point
  set Z : Set unitInterval := {s | (s : ℝ) ≤ a} ∪ {s | b ≤ (s : ℝ)} with hZ
  have hZc : IsClosed Z := (isClosed_le continuous_subtype_val continuous_const).union
    (isClosed_le continuous_const continuous_subtype_val)
  have hxZ : γ t₀ ∉ γ '' Z := by
    rintro ⟨s, hs, hsx⟩
    rcases hinj _ _ hsx with rfl | ⟨-, h⟩ | ⟨-, h⟩
    · rcases hs with hs | hs
      · exact absurd hs (not_le.2 hat)
      · exact absurd hs (not_le.2 htb)
    · exact ht1 h
    · exact ht0 h
  refine hflat.of_inter_eq (hZc.isCompact.image hγ).isClosed.isOpen_compl hxZ ?_
  ext y
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hy⟩
    exact ⟨⟨_, rfl⟩, hy⟩
  · rintro ⟨⟨s, rfl⟩, hy⟩
    refine ⟨⟨s, ⟨(not_le.1 fun h => hy ⟨s, Or.inl h, rfl⟩).le,
      (not_le.1 fun h => hy ⟨s, Or.inr h, rfl⟩).le⟩, hfs s⟩, hy⟩

/-- **Simple curves meeting in marked points form a curve diagram.**  The union of the images of
finitely many paths, each of which starts and ends at marked points, takes no value twice except
possibly that its ends coincide, and avoids the marked points and the boundary in between, is a
curve diagram, when two of them meet in marked points only. -/
theorem isCurveDiagram_iUnion_range {κ : Type*} [Finite κ] {γ : κ → unitInterval → S}
    (hγ : ∀ i, Continuous (γ i)) (h0 : ∀ i, γ i 0 ∈ M) (h1 : ∀ i, γ i 1 ∈ M)
    (hinj : ∀ i s t, γ i s = γ i t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ M ∧ γ i t ∉ (𝓡∂ 2).boundary S)
    (hdisj : ∀ i j, i ≠ j → range (γ i) ∩ range (γ j) ⊆ M) :
    IsCurveDiagram M (⋃ i, range (γ i)) where
  isCompact := isCompact_iUnion fun i => isCompact_range (hγ i)
  unmarked x hx hxM := by
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    refine Or.inl ((planarAt_line_range (hγ i) (h0 i) (h1 i) (hinj i) (hint i) hxi hxM).of_inter_eq
      (U := (⋃ j ∈ {j | j ≠ i}, range (γ j))ᶜ)
      ((Set.toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (hγ j)).isClosed).isOpen_compl (fun h => ?_) ?_)
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      exact hxM (hdisj j i hj ⟨hxj, hxi⟩)
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨mem_iUnion.2 ⟨i, hy⟩, hyU⟩
    · rintro ⟨hy, hyU⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hji : j = i
      · exact ⟨hji ▸ hj, hyU⟩
      · exact absurd (mem_biUnion (s := {j | j ≠ i}) hji hj) hyU
  marked p hp hpM := planarAt_star_or_halfPlanarAt_star_iUnion hγ hinj hint hdisj hpM hp
  finite_marked := by
    refine (Set.finite_iUnion fun i => (Set.finite_singleton (γ i 1)).insert (γ i 0)).subset ?_
    rintro _ ⟨hy, hyM⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨i, ?_⟩
    by_cases ht0 : t = 0
    · exact Or.inl (by rw [ht0])
    by_cases ht1 : t = 1
    · exact Or.inr (mem_singleton_iff.2 (by rw [ht1]))
    exact absurd hyM (hint i t ht0 ht1).1

/-- **A simple curve between marked points is a curve diagram.**  The image of a path which
starts and ends at marked points, takes no value twice except possibly that its ends coincide,
and avoids the marked points and the boundary in between is a curve diagram. -/
theorem isCurveDiagram_range {γ : unitInterval → S} (hγ : Continuous γ) (h0 : γ 0 ∈ M)
    (h1 : γ 1 ∈ M) (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S) :
    IsCurveDiagram M (range γ) := by
  simpa only [iUnion_const] using isCurveDiagram_iUnion_range (κ := Unit) (fun _ => hγ)
    (fun _ => h0) (fun _ => h1) (fun _ => hinj) (fun _ => hint)
    fun i j h => absurd (Subsingleton.elim i j) h

end MarkedSurface
