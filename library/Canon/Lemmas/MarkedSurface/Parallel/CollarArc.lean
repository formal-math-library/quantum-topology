/-
A simple arc between marked points has a collar that is pinched at its two ends.
-/
import Canon.Lemmas.MarkedSurface.Parallel.Admissible
import Canon.Lemmas.MarkedSurface.Parallel.EndPiece
import Canon.Lemmas.MarkedSurface.Parallel.OpenImage
import Canon.Lemmas.MarkedSurface.Parallel.StripChain

/-!
# The collar of an arc between marked points

Let `γ` be a simple arc between marked points of a surface, flat away from its ends, and `W` an
open set round the arc without its ends.  The arc has a collar inside `W`: a continuous map `c`
of the rectangle `[0, 1] × [-1, 1]` with `c (t, 0) = γ t`, pinched to the two ends of the arc on
the two vertical sides, injective elsewhere, with open image of the open rectangle.

The collar is glued from three pieces: the pinched end pieces in end charts at the two marked
points (`MarkedSurface.endPiece`) and, over the middle of the arc, a strip that starts and ends
as a rectangle in these two charts (`MarkedSurface.exists_strip_of_isAdmissible`).

* `MarkedSurface.exists_glue`: three maps of consecutive overlapping rectangles that agree on
  the overlaps glue to one map.
* `MarkedSurface.exists_collar_arc`: the collar of an arc between marked points of an oriented
  surface.
-/

open Set Topology

namespace MarkedSurface

/-! ### Gluing three pieces -/

/-- Three maps `c₀`, `σ`, `c₂` of the rectangles over `[0, a']`, `[a, b]`, `[b', 1]`, with
`0 < a < a' < b' < b < 1`, that agree on the two overlaps, glue to a map of the rectangle over
`[0, 1]`, which is continuous if they are, and injective over `(0, 1)` if they are injective
there and their images do not meet outside the overlaps. -/
theorem exists_glue {X : Type*} [TopologicalSpace X] {a a' b' b : ℝ} (ha : 0 < a) (haa' : a < a')
    (hab : a' < b') (hbb' : b' < b) (hb : b < 1) {c₀ σ c₂ : ℝ × ℝ → X}
    (h₀c : ContinuousOn c₀ (Icc 0 a' ×ˢ Icc (-1) 1))
    (hσc : ContinuousOn σ (Icc a b ×ˢ Icc (-1) 1))
    (h₂c : ContinuousOn c₂ (Icc b' 1 ×ˢ Icc (-1) 1))
    (h₀i : InjOn c₀ (Ioc 0 a' ×ˢ Icc (-1) 1)) (hσi : InjOn σ (Icc a b ×ˢ Icc (-1) 1))
    (h₂i : InjOn c₂ (Ico b' 1 ×ˢ Icc (-1) 1))
    (h₀σ : ∀ t ∈ Icc a a', ∀ y ∈ Icc (-1 : ℝ) 1, σ (t, y) = c₀ (t, y))
    (h₂σ : ∀ t ∈ Icc b' b, ∀ y ∈ Icc (-1 : ℝ) 1, σ (t, y) = c₂ (t, y))
    (hd₀σ : Disjoint (c₀ '' (Ioo 0 a ×ˢ Icc (-1) 1)) (σ '' (Ioc a' b ×ˢ Icc (-1) 1)))
    (hd₀₂ : Disjoint (c₀ '' (Ioo 0 a ×ˢ Icc (-1) 1)) (c₂ '' (Ioo b 1 ×ˢ Icc (-1) 1)))
    (hdσ₂ : Disjoint (σ '' (Icc a b' ×ˢ Icc (-1) 1)) (c₂ '' (Ioo b 1 ×ˢ Icc (-1) 1))) :
    ∃ c : ℝ × ℝ → X, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ t ∈ Icc 0 a', ∀ y ∈ Icc (-1 : ℝ) 1, c (t, y) = c₀ (t, y)) ∧
      (∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, c (t, y) = σ (t, y)) ∧
      (∀ t ∈ Icc b' 1, ∀ y ∈ Icc (-1 : ℝ) 1, c (t, y) = c₂ (t, y)) ∧
      ∀ J ⊆ Icc (-1 : ℝ) 1, c '' (Ioo 0 1 ×ˢ J) =
        c₀ '' (Ioo 0 a' ×ˢ J) ∪ σ '' (Ioo a b ×ˢ J) ∪ c₂ '' (Ioo b' 1 ×ˢ J) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ → X,
      c = fun q => if q.1 < a then c₀ q else if q.1 ≤ b then σ q else c₂ q := ⟨_, rfl⟩
  have eσ : ∀ t ∈ Icc a b, ∀ y : ℝ, c (t, y) = σ (t, y) := by
    intro t ht y
    rw [hc]
    dsimp only
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have e₀ : ∀ t ∈ Icc 0 a', ∀ y ∈ Icc (-1 : ℝ) 1, c (t, y) = c₀ (t, y) := by
    intro t ht y hy
    by_cases hta : t < a
    · rw [hc]
      exact if_pos hta
    · rw [eσ t ⟨not_lt.1 hta, ht.2.trans (hab.le.trans hbb'.le)⟩ y]
      exact h₀σ t ⟨not_lt.1 hta, ht.2⟩ y hy
  have e₂ : ∀ t ∈ Icc b' 1, ∀ y ∈ Icc (-1 : ℝ) 1, c (t, y) = c₂ (t, y) := by
    intro t ht y hy
    by_cases htb : t ≤ b
    · rw [eσ t ⟨(haa'.trans hab).le.trans ht.1, htb⟩ y]
      exact h₂σ t ⟨ht.1, htb⟩ y hy
    · rw [hc]
      dsimp only
      rw [if_neg (not_lt.2 ((haa'.trans (hab.trans hbb')).le.trans (not_le.1 htb).le)),
        if_neg htb]
  refine ⟨c, ?_, ?_, e₀, fun t ht y _ => eσ t ht y, e₂, ?_⟩
  · -- continuity
    have hI : IsClosed (Icc (-1 : ℝ) 1) := isClosed_Icc
    have hc₀ : ContinuousOn c (Icc 0 a' ×ˢ Icc (-1) 1) :=
      h₀c.congr fun q hq => e₀ q.1 hq.1 q.2 hq.2
    have hcσ : ContinuousOn c (Icc a b ×ˢ Icc (-1) 1) := hσc.congr fun q hq => eσ q.1 hq.1 q.2
    have hc₂ : ContinuousOn c (Icc b' 1 ×ˢ Icc (-1) 1) :=
      h₂c.congr fun q hq => e₂ q.1 hq.1 q.2 hq.2
    have hu := (hc₀.union_of_isClosed hcσ (isClosed_Icc.prod hI)
      (isClosed_Icc.prod hI)).union_of_isClosed hc₂
        ((isClosed_Icc.prod hI).union (isClosed_Icc.prod hI)) (isClosed_Icc.prod hI)
    refine hu.mono ?_
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    by_cases h1 : t ≤ a'
    · exact Or.inl (Or.inl ⟨⟨ht.1, h1⟩, hy⟩)
    · by_cases h2 : t ≤ b
      · exact Or.inl (Or.inr ⟨⟨haa'.le.trans (not_le.1 h1).le, h2⟩, hy⟩)
      · exact Or.inr ⟨⟨hbb'.le.trans (not_le.1 h2).le, ht.2⟩, hy⟩
  · -- injectivity
    have key : ∀ t y t' y', t ∈ Ioo (0 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 →
        y' ∈ Icc (-1 : ℝ) 1 → t ≤ t' → c (t, y) = c (t', y') → (t, y) = (t', y') := by
      intro t y t' y' ht hy ht' hy' htt heq
      by_cases hta : t < a
      · have h1 : c (t, y) = c₀ (t, y) := e₀ t ⟨ht.1.le, (hta.trans haa').le⟩ y hy
        have hm : c₀ (t, y) ∈ c₀ '' (Ioo 0 a ×ˢ Icc (-1) 1) := ⟨(t, y), ⟨⟨ht.1, hta⟩, hy⟩, rfl⟩
        by_cases h2 : t' ≤ a'
        · rw [h1, e₀ t' ⟨ht'.1.le, h2⟩ y' hy'] at heq
          exact h₀i ⟨⟨ht.1, (hta.trans haa').le⟩, hy⟩ ⟨⟨ht'.1, h2⟩, hy'⟩ heq
        · by_cases h3 : t' ≤ b
          · rw [h1, eσ t' ⟨haa'.le.trans (not_le.1 h2).le, h3⟩ y'] at heq
            exact absurd (⟨(t', y'), ⟨⟨not_le.1 h2, h3⟩, hy'⟩, heq.symm⟩ :
              c₀ (t, y) ∈ σ '' (Ioc a' b ×ˢ Icc (-1) 1)) (disjoint_left.1 hd₀σ hm)
          · rw [h1, e₂ t' ⟨hbb'.le.trans (not_le.1 h3).le, ht'.2.le⟩ y' hy'] at heq
            exact absurd (⟨(t', y'), ⟨⟨not_le.1 h3, ht'.2⟩, hy'⟩, heq.symm⟩ :
              c₀ (t, y) ∈ c₂ '' (Ioo b 1 ×ˢ Icc (-1) 1)) (disjoint_left.1 hd₀₂ hm)
      · have hat : a ≤ t := not_lt.1 hta
        by_cases h3 : t' ≤ b
        · rw [eσ t ⟨hat, htt.trans h3⟩ y, eσ t' ⟨hat.trans htt, h3⟩ y'] at heq
          exact hσi ⟨⟨hat, htt.trans h3⟩, hy⟩ ⟨⟨hat.trans htt, h3⟩, hy'⟩ heq
        · have hbt' : b < t' := not_le.1 h3
          have h2' : c (t', y') = c₂ (t', y') := e₂ t' ⟨hbb'.le.trans hbt'.le, ht'.2.le⟩ y' hy'
          have hm' : c₂ (t', y') ∈ c₂ '' (Ioo b 1 ×ˢ Icc (-1) 1) :=
            ⟨(t', y'), ⟨⟨hbt', ht'.2⟩, hy'⟩, rfl⟩
          by_cases h4 : t ≤ b'
          · rw [eσ t ⟨hat, h4.trans hbb'.le⟩ y, h2'] at heq
            exact absurd (heq ▸ hm') (disjoint_left.1 hdσ₂ ⟨(t, y), ⟨⟨hat, h4⟩, hy⟩, rfl⟩)
          · rw [e₂ t ⟨(not_le.1 h4).le, ht.2.le⟩ y hy, h2'] at heq
            exact h₂i ⟨⟨(not_le.1 h4).le, ht.2⟩, hy⟩ ⟨⟨hbb'.le.trans hbt'.le, ht'.2⟩, hy'⟩ heq
    rintro ⟨t, y⟩ ⟨ht, hy⟩ ⟨t', y'⟩ ⟨ht', hy'⟩ heq
    rcases le_total t t' with h | h
    · exact key t y t' y' ht hy ht' hy' h heq
    · exact (key t' y' t y ht' hy' ht hy h heq.symm).symm
  · -- the images
    intro J hJ
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      by_cases h1 : t < a'
      · exact Or.inl (Or.inl ⟨(t, y), ⟨⟨ht.1, h1⟩, hy⟩, (e₀ t ⟨ht.1.le, h1.le⟩ y (hJ hy)).symm⟩)
      · by_cases h2 : t < b
        · exact Or.inl (Or.inr ⟨(t, y), ⟨⟨haa'.trans_le (not_lt.1 h1), h2⟩, hy⟩,
            (eσ t ⟨haa'.le.trans (not_lt.1 h1), h2.le⟩ y).symm⟩)
        · exact Or.inr ⟨(t, y), ⟨⟨hbb'.trans_le (not_lt.1 h2), ht.2⟩, hy⟩,
            (e₂ t ⟨hbb'.le.trans (not_lt.1 h2), ht.2.le⟩ y (hJ hy)).symm⟩
    · rintro ((⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩) | ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩)
      · exact ⟨(t, y), ⟨⟨ht.1, ht.2.trans (hab.trans (hbb'.trans hb))⟩, hy⟩,
          e₀ t ⟨ht.1.le, ht.2.le⟩ y (hJ hy)⟩
      · exact ⟨(t, y), ⟨⟨ha.trans ht.1, ht.2.trans hb⟩, hy⟩, eσ t ⟨ht.1.le, ht.2.le⟩ y⟩
      · exact ⟨(t, y), ⟨⟨(ha.trans (haa'.trans hab)).trans ht.1, ht.2⟩, hy⟩,
          e₂ t ⟨ht.1.le, ht.2.le⟩ y (hJ hy)⟩

variable {S : Type*} [TopologicalSpace S]

/-! ### End charts in a family of charts -/

/-- If a family of charts contains, up to complex conjugation, every connected flat chart in
which the path runs to the right on `[a, b]`, then it contains an end chart of the path at its
start. -/
theorem IsEndChart.exists_mem {γ : ℝ → S} {e : OpenPartialHomeomorph S ℂ} {τ a b : ℝ}
    (hE : IsEndChart γ e τ) (ha : 0 ≤ a) (hb : b ≤ 1) {𝒜 : Set (OpenPartialHomeomorph S ℂ)}
    (h𝒜 : ∀ e : OpenPartialHomeomorph S ℂ,
      e '' (γ '' Icc 0 1 ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target →
      IsPreconnected (γ '' Icc 0 1 ∩ e.source) →
      (∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
        (e (γ s)).re < (e (γ t)).re) →
      e ∈ 𝒜 ∨ e.transHomeomorph Complex.conjLIE.toHomeomorph ∈ 𝒜) :
    ∃ e', IsEndChart γ e' τ ∧ e' ∈ 𝒜 := by
  have hdir : ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
      (e (γ s)).re < (e (γ t)).re := by
    intro s t has hst htb hsub
    have hs : s ∈ Ioo 0 τ := (hE.mem_source_iff s ⟨ha.trans has, (hst.le.trans htb).trans hb⟩).1
      (hsub ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩)
    have ht : t ∈ Ioo 0 τ := (hE.mem_source_iff t ⟨(ha.trans has).trans hst.le, htb.trans hb⟩).1
      (hsub ⟨t, ⟨hst.le, le_rfl⟩, rfl⟩)
    exact hE.strictMonoOn hs ht hst
  rcases h𝒜 e hE.flat hE.isPreconnected hdir with h | h
  · exact ⟨e, hE, h⟩
  · exact ⟨_, hE.conj, h⟩

/-- If a family of charts contains, up to complex conjugation, every connected flat chart in
which the path runs to the right on `[a, b]`, then it contains the reflection in the imaginary
axis of an end chart of the reversed path at its start. -/
theorem IsEndChart.exists_mem_reflect {γ : ℝ → S} {e : OpenPartialHomeomorph S ℂ} {τ a b : ℝ}
    (hE : IsEndChart (fun s => γ (1 - s)) e τ) (ha : 0 ≤ a) (hb : b ≤ 1)
    {𝒜 : Set (OpenPartialHomeomorph S ℂ)}
    (h𝒜 : ∀ e : OpenPartialHomeomorph S ℂ,
      e '' (γ '' Icc 0 1 ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target →
      IsPreconnected (γ '' Icc 0 1 ∩ e.source) →
      (∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
        (e (γ s)).re < (e (γ t)).re) →
      e ∈ 𝒜 ∨ e.transHomeomorph Complex.conjLIE.toHomeomorph ∈ 𝒜) :
    ∃ e', IsEndChart (fun s => γ (1 - s)) e' τ ∧ e'.transHomeomorph reflectIm ∈ 𝒜 := by
  have hflat := hE.flat_reflect
  have hconn := hE.isPreconnected
  rw [image_reverse γ] at hflat hconn
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source → 1 - t ∈ Ioo 0 τ := by
    intro t ht hts
    refine (hE.mem_source_iff (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩).1 ?_
    rwa [sub_sub_cancel]
  have hdir : ∀ s t : ℝ, a ≤ s → s < t → t ≤ b →
      γ '' Icc s t ⊆ (e.transHomeomorph reflectIm).source →
      ((e.transHomeomorph reflectIm) (γ s)).re < ((e.transHomeomorph reflectIm) (γ t)).re := by
    intro s t has hst htb hsub
    have hs := hmem s ⟨ha.trans has, (hst.le.trans htb).trans hb⟩ (hsub ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩)
    have ht := hmem t ⟨(ha.trans has).trans hst.le, htb.trans hb⟩ (hsub ⟨t, ⟨hst.le, le_rfl⟩, rfl⟩)
    have h1 : (e (γ (1 - (1 - t)))).re < (e (γ (1 - (1 - s)))).re :=
      hE.strictMonoOn ht hs (sub_lt_sub_left hst 1)
    rw [sub_sub_cancel, sub_sub_cancel] at h1
    change (-(starRingEnd ℂ) (e (γ s))).re < (-(starRingEnd ℂ) (e (γ t))).re
    rw [Complex.neg_re, Complex.neg_re, Complex.conj_re, Complex.conj_re]
    exact neg_lt_neg h1
  rcases h𝒜 _ hflat hconn hdir with h | h
  · exact ⟨e, hE, h⟩
  · rw [transHomeomorph_reflectIm_conj] at h
    exact ⟨_, hE.conj, h⟩

/-! ### The collar -/

section Oriented

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [ChartedSpace H S] [IsManifold I 1 S]

/-- A simple arc between marked points of an oriented surface, flat away from its ends, has a
collar that is pinched at its two ends, inside any given neighbourhood of the arc without its
ends.

The collar is glued from the pinched end pieces in end charts at the two marked points and a
strip along the middle of the arc (`MarkedSurface.exists_strip_of_isAdmissible`) which starts
and ends as a rectangle in these two charts; the end charts are taken, up to complex
conjugation, in an admissible family of charts along the middle of the arc
(`MarkedSurface.exists_isAdmissible`), and this is where the orientation is used. -/
theorem exists_collar_arc (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    {M : Set S} {γ : ℝ → S} (hγ : IsCurveDiagram M (γ '' Icc 0 1))
    (hγc : ContinuousOn γ (Icc 0 1))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hflat : ∀ t ∈ Ioo (0 : ℝ) 1, PlanarAt (γ '' Icc 0 1) (γ t) {w | w.im = 0})
    (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M) {W : Set S} (hW : IsOpen W) (hγW : γ '' Ioo 0 1 ⊆ W) :
    ∃ c : ℝ × ℝ → S, ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = γ 0 ∧ c (1, y) = γ 1) ∧
      InjOn c (Ioo 0 1 ×ˢ Icc (-1) 1) ∧
      IsOpen (c '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) ∧
      c '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ t ∈ Icc (0 : ℝ) 1, c (t, 0) = γ t := by
  classical
  -- the reversed path
  obtain ⟨γr, hγr⟩ : ∃ γr : ℝ → S, γr = fun s => γ (1 - s) := ⟨_, rfl⟩
  have hγrs : ∀ s, γr s = γ (1 - s) := fun s => by rw [hγr]
  have hγrt : ∀ t, γr (1 - t) = γ t := fun t => by rw [hγrs, sub_sub_cancel]
  have hKr : γr '' Icc 0 1 = γ '' Icc 0 1 := by rw [hγr]; exact image_reverse γ
  have hγrc : ContinuousOn γr (Icc 0 1) := by
    rw [hγr]
    exact hγc.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs => ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  have hinjr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γr s = γr t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s hs t ht h
    rw [hγrs, hγrs] at h
    rcases hinj (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩ (1 - t)
      ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩ h with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
  -- a point of the arc between its ends is met once
  have hinjI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ s = γ t → s = t := by
    intro s hs t ht h
    rcases hinj s hs t ⟨ht.1.le, ht.2.le⟩ h with h | h | h
    · exact h
    · exact absurd h.2 ht.2.ne
    · exact absurd h.2 ht.1.ne'
  -- end charts at the two ends, and the parameters
  obtain ⟨e₀', τ₀, hE₀'⟩ := exists_isEndChart hγ hγc hinj h0
  obtain ⟨e₁', τ₁, hE₁'⟩ := exists_isEndChart (γ := γr) (by rw [hKr]; exact hγ) hγrc hinjr
    (by rw [hγrs, sub_zero]; exact h1)
  obtain ⟨a, a', ha, haa', ha'τ, ha'3⟩ : ∃ a a' : ℝ, 0 < a ∧ a < a' ∧ a' < τ₀ ∧ a' < 1 / 3 := by
    have hm : 0 < min τ₀ (1 / 3) := lt_min hE₀'.pos (by norm_num)
    exact ⟨min τ₀ (1 / 3) / 4, min τ₀ (1 / 3) / 2, by linarith, by linarith,
      by linarith [min_le_left τ₀ (1 / 3)], by linarith [min_le_right τ₀ (1 / 3)]⟩
  obtain ⟨c, c', hc, hcc', hc'τ, hc'3⟩ : ∃ c c' : ℝ, 0 < c ∧ c < c' ∧ c' < τ₁ ∧ c' < 1 / 3 := by
    have hm : 0 < min τ₁ (1 / 3) := lt_min hE₁'.pos (by norm_num)
    exact ⟨min τ₁ (1 / 3) / 4, min τ₁ (1 / 3) / 2, by linarith, by linarith,
      by linarith [min_le_left τ₁ (1 / 3)], by linarith [min_le_right τ₁ (1 / 3)]⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 - c := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = 1 - c' := ⟨_, rfl⟩
  have ha'b' : a' < b' := by linarith
  have hb'b : b' < b := by linarith
  have hb1 : b < 1 := by linarith
  have hab : Icc a b ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ha.le.trans ht.1, ht.2.trans hb1.le⟩
  have hinjab : InjOn γ (Icc a b) := fun s hs t ht h =>
    hinjI s (hab hs) t ⟨ha.trans_le ht.1, ht.2.trans_lt hb1⟩ h
  -- the admissible family, and end charts in it
  obtain ⟨𝒜, h𝒜, hrestr, hconj⟩ := exists_isAdmissible o hE (haa'.trans (ha'b'.trans hb'b))
    (hγc.mono hab) hinjab (image_mono hab)
  obtain ⟨e₀, hE₀, he₀⟩ := hE₀'.exists_mem ha.le hb1.le hconj
  obtain ⟨e₁, hE₁, he₁⟩ : ∃ e₁, IsEndChart γr e₁ τ₁ ∧ e₁.transHomeomorph reflectIm ∈ 𝒜 := by
    subst hγr
    exact hE₁'.exists_mem_reflect ha.le hb1.le hconj
  -- the end piece at `γ 1`, of the height of the room over `W`
  have hrW : ∀ s ∈ Ioo (0 : ℝ) 1, γr s ∈ W := fun s hs =>
    hγW ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, (hγrs s).symm⟩
  have hh₁ : ∀ s ∈ Ioc 0 c', 0 < endRoom e₁ W (e₁ (γr s)).re ∧
      endRoom e₁ W (e₁ (γr s)).re ≤ endRoom e₁ W (e₁ (γr s)).re := fun s hs =>
    ⟨hE₁.endRoom_pos hW ⟨hs.1, hs.2.trans_lt hc'τ⟩ (hrW s ⟨hs.1, by linarith [hs.2]⟩), le_rfl⟩
  have hD₁c : ContinuousOn (endPiece γr e₁ (endRoom e₁ W)) (Icc 0 c' ×ˢ Icc (-1) 1) :=
    hE₁.continuousOn_endPiece hγrc hc'τ (continuous_endRoom e₁ W) hh₁
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Set S,
      D₁ = endPiece γr e₁ (endRoom e₁ W) '' (Icc 0 c' ×ˢ Icc (-1) 1) := ⟨_, rfl⟩
  obtain ⟨D₁', hD₁'⟩ : ∃ D₁' : Set S,
      D₁' = endPiece γr e₁ (endRoom e₁ W) '' (Icc 0 c ×ˢ Icc (-1) 1) := ⟨_, rfl⟩
  have hD₁cl : IsClosed D₁ := by
    rw [hD₁]
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hD₁c).isClosed
  have hD₁'cl : IsClosed D₁' := by
    rw [hD₁']
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hD₁c.mono (prod_mono (Icc_subset_Icc_right hcc'.le) subset_rfl))).isClosed
  -- the points of the arc on the end piece at `γ 1`
  have hD₁K : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D₁ → ∃ s ∈ Icc 0 c', γ (1 - s) = γ t := by
    intro t ht hD
    rw [hD₁] at hD
    obtain ⟨s, hs, hst⟩ := hE₁.image_endPiece_inter_subset hc'τ hh₁
      ⟨hD, by rw [hKr]; exact ⟨t, ht, rfl⟩⟩
    exact ⟨s, hs, by rw [← hγrs]; exact hst⟩
  have hD₁'K : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D₁' → ∃ s ∈ Icc 0 c, γ (1 - s) = γ t := by
    intro t ht hD
    rw [hD₁'] at hD
    obtain ⟨s, hs, hst⟩ := hE₁.image_endPiece_inter_subset (hcc'.trans hc'τ)
      (fun s hs => hh₁ s ⟨hs.1, hs.2.trans hcc'.le⟩) ⟨hD, by rw [hKr]; exact ⟨t, ht, rfl⟩⟩
    exact ⟨s, hs, by rw [← hγrs]; exact hst⟩
  -- the end piece at `γ 0`, of the height of the room over `W` without the first piece
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : Set S, G₀ = W \ D₁ := ⟨_, rfl⟩
  have hG₀o : IsOpen G₀ := by rw [hG₀]; exact hW.sdiff hD₁cl
  have hγG₀ : ∀ t ∈ Ioc 0 a', γ t ∈ G₀ := by
    intro t ht
    rw [hG₀]
    refine ⟨hγW ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩, fun hD => ?_⟩
    obtain ⟨s, hs, hst⟩ := hD₁K t ⟨ht.1.le, by linarith [ht.2]⟩ hD
    have := hinjI (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t
      ⟨ht.1, by linarith [ht.2]⟩ hst
    linarith [hs.2, ht.2]
  have hh₀ : ∀ t ∈ Ioc 0 a', 0 < endRoom e₀ G₀ (e₀ (γ t)).re ∧
      endRoom e₀ G₀ (e₀ (γ t)).re ≤ endRoom e₀ G₀ (e₀ (γ t)).re := fun t ht =>
    ⟨hE₀.endRoom_pos hG₀o ⟨ht.1, ht.2.trans_lt ha'τ⟩ (hγG₀ t ht), le_rfl⟩
  have hD₀c : ContinuousOn (endPiece γ e₀ (endRoom e₀ G₀)) (Icc 0 a' ×ˢ Icc (-1) 1) :=
    hE₀.continuousOn_endPiece hγc ha'τ (continuous_endRoom e₀ G₀) hh₀
  obtain ⟨D₀', hD₀'⟩ : ∃ D₀' : Set S,
      D₀' = endPiece γ e₀ (endRoom e₀ G₀) '' (Icc 0 a ×ˢ Icc (-1) 1) := ⟨_, rfl⟩
  have hD₀'cl : IsClosed D₀' := by
    rw [hD₀']
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hD₀c.mono (prod_mono (Icc_subset_Icc_right haa'.le) subset_rfl))).isClosed
  have hD₀'K : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D₀' → ∃ s ∈ Icc 0 a, γ s = γ t := by
    intro t ht hD
    rw [hD₀'] at hD
    exact hE₀.image_endPiece_inter_subset (haa'.trans ha'τ)
      (fun s hs => hh₀ s ⟨hs.1, hs.2.trans haa'.le⟩) ⟨hD, ⟨t, ht, rfl⟩⟩
  -- the open set for the middle of the strip
  obtain ⟨W', hW'⟩ : ∃ W' : Set S, W' = W \ (D₀' ∪ D₁') := ⟨_, rfl⟩
  have hW'o : IsOpen W' := by rw [hW']; exact hW.sdiff (hD₀'cl.union hD₁'cl)
  have hγW' : γ '' Icc a' b' ⊆ W' := by
    rintro _ ⟨t, ht, rfl⟩
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hW']
    refine ⟨hγW ⟨t, ht01, rfl⟩, ?_⟩
    rintro (hD | hD)
    · obtain ⟨s, hs, hst⟩ := hD₀'K t ⟨ht01.1.le, ht01.2.le⟩ hD
      have := hinjI s ⟨hs.1, by linarith [hs.2]⟩ t ht01 hst
      linarith [hs.2, ht.1]
    · obtain ⟨s, hs, hst⟩ := hD₁'K t ⟨ht01.1.le, ht01.2.le⟩ hD
      have := hinjI (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht01 hst
      linarith [hs.2, ht.2]
  -- a common lower bound of the two rooms over the overlaps
  obtain ⟨κ, hκ, hκ₀, hκ₁⟩ : ∃ κ : ℝ, 0 < κ ∧
      (∀ t ∈ Icc a a', κ ≤ endRoom e₀ G₀ (e₀ (γ t)).re) ∧
      ∀ s ∈ Icc c c', κ ≤ endRoom e₁ W (e₁ (γr s)).re := by
    have hc₀ : ContinuousOn (fun t => endRoom e₀ G₀ (e₀ (γ t)).re) (Icc a a') :=
      (continuous_endRoom e₀ G₀).comp_continuousOn (Complex.continuous_re.comp_continuousOn
        (e₀.continuousOn.comp (hγc.mono fun t ht => ⟨ha.le.trans ht.1, by linarith [ht.2]⟩)
          fun t ht => hE₀.mem_source ⟨ha.trans_le ht.1, ht.2.trans_lt ha'τ⟩))
    have hc₁ : ContinuousOn (fun s => endRoom e₁ W (e₁ (γr s)).re) (Icc c c') :=
      (continuous_endRoom e₁ W).comp_continuousOn (Complex.continuous_re.comp_continuousOn
        (e₁.continuousOn.comp (hγrc.mono fun s hs => ⟨hc.le.trans hs.1, by linarith [hs.2]⟩)
          fun s hs => hE₁.mem_source ⟨hc.trans_le hs.1, hs.2.trans_lt hc'τ⟩))
    obtain ⟨κ₀, hκ₀, hκ₀'⟩ := isCompact_Icc.exists_forall_le' hc₀ (a := 0)
      fun t ht => (hh₀ t ⟨ha.trans_le ht.1, ht.2⟩).1
    obtain ⟨κ₁, hκ₁, hκ₁'⟩ := isCompact_Icc.exists_forall_le' hc₁ (a := 0)
      fun s hs => (hh₁ s ⟨hc.trans_le hs.1, hs.2⟩).1
    exact ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, fun t ht => (min_le_left _ _).trans (hκ₀' t ht),
      fun s hs => (min_le_right _ _).trans (hκ₁' s hs)⟩
  -- the strip over the middle of the arc
  have hcov : ∀ t ∈ Icc a b, ∃ e ∈ 𝒜, γ t ∈ e.source := by
    intro t ht
    obtain ⟨e, hte, -, hK⟩ := hflat t ⟨ha.trans_le ht.1, ht.2.trans_lt hb1⟩
    obtain ⟨e', he', hte', -⟩ := hrestr e hK t ht hte
    exact ⟨e', he', hte'⟩
  have hsa : γ '' Icc a a' ⊆ e₀.source := by
    rintro _ ⟨t, ht, rfl⟩
    exact hE₀.mem_source ⟨ha.trans_le ht.1, ht.2.trans_lt ha'τ⟩
  have hsb : γ '' Icc b' b ⊆ (e₁.transHomeomorph reflectIm).source := by
    rintro _ ⟨t, ht, rfl⟩
    have h2 : γr (1 - t) ∈ e₁.source :=
      hE₁.mem_source ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hγrt] at h2
    exact h2
  obtain ⟨κa, κb, hκa, hκaκ, hκb, hκbκ, σ, hσc, hσi, hσγ, hσa, hσb, hσW, hσo⟩ :=
    exists_strip_of_isAdmissible haa' ha'b' hb'b (hγc.mono hab) hinjab (image_mono hab) h𝒜 hcov
      he₀ he₁ hsa hsb hW'o hγW' hκ
  -- the two end pieces, of the heights of the strip where they meet it
  obtain ⟨h₀, hh₀def⟩ : ∃ h₀ : ℝ → ℝ, h₀ = fun X => min κa (endRoom e₀ G₀ X) := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁def⟩ : ∃ h₁ : ℝ → ℝ, h₁ = fun X => min κb (endRoom e₁ W X) := ⟨_, rfl⟩
  have hh₀c : Continuous h₀ := by
    rw [hh₀def]; exact continuous_const.min (continuous_endRoom e₀ G₀)
  have hh₁c : Continuous h₁ := by
    rw [hh₁def]; exact continuous_const.min (continuous_endRoom e₁ W)
  have hh₀' : ∀ t ∈ Ioc 0 a', 0 < h₀ (e₀ (γ t)).re ∧
      h₀ (e₀ (γ t)).re ≤ endRoom e₀ G₀ (e₀ (γ t)).re := fun t ht => by
    rw [hh₀def]; exact ⟨lt_min hκa (hh₀ t ht).1, min_le_right _ _⟩
  have hh₁' : ∀ s ∈ Ioc 0 c', 0 < h₁ (e₁ (γr s)).re ∧
      h₁ (e₁ (γr s)).re ≤ endRoom e₁ W (e₁ (γr s)).re := fun s hs => by
    rw [hh₁def]; exact ⟨lt_min hκb (hh₁ s hs).1, min_le_right _ _⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ × ℝ → S, c₂ = fun q => endPiece γr e₁ h₁ (1 - q.1, q.2) :=
    ⟨_, rfl⟩
  have hc₂a : ∀ t y, c₂ (t, y) = endPiece γr e₁ h₁ (1 - t, y) := fun t y => by rw [hc₂]
  have hflip : ∀ {t : ℝ}, t ∈ Ico b' 1 → 1 - t ∈ Ioc 0 c' := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- where the pieces lie
  have hc₀G : ∀ t ∈ Ioc 0 a', ∀ y ∈ Icc (-1 : ℝ) 1, endPiece γ e₀ h₀ (t, y) ∈ G₀ :=
    fun t ht y hy => (endPiece_mem hh₀' ht hy).1
  have hc₀D : ∀ t ∈ Ioc 0 a, ∀ y ∈ Icc (-1 : ℝ) 1, endPiece γ e₀ h₀ (t, y) ∈ D₀' := by
    intro t ht y hy
    have ht' : t ∈ Ioc 0 a' := ⟨ht.1, ht.2.trans haa'.le⟩
    rw [hD₀']
    exact endPiece_mem_image ht hy (hh₀ t ht').1 (hh₀' t ht').1.le (hh₀' t ht').2
  have hc₂W : ∀ t ∈ Ico b' 1, ∀ y ∈ Icc (-1 : ℝ) 1, c₂ (t, y) ∈ W := fun t ht y hy => by
    rw [hc₂a]; exact (endPiece_mem hh₁' (hflip ht) hy).1
  have hc₂D : ∀ t ∈ Ico b' 1, ∀ y ∈ Icc (-1 : ℝ) 1, c₂ (t, y) ∈ D₁ := by
    intro t ht y hy
    rw [hc₂a, hD₁]
    exact endPiece_mem_image (hflip ht) hy (hh₁ _ (hflip ht)).1 (hh₁' _ (hflip ht)).1.le
      (hh₁' _ (hflip ht)).2
  have hc₂D' : ∀ t ∈ Ico b 1, ∀ y ∈ Icc (-1 : ℝ) 1, c₂ (t, y) ∈ D₁' := by
    intro t ht y hy
    have ht' : 1 - t ∈ Ioc 0 c' := hflip ⟨hb'b.le.trans ht.1, ht.2⟩
    rw [hc₂a, hD₁']
    exact endPiece_mem_image (t₁ := c) ⟨ht'.1, by linarith [ht.1]⟩ hy (hh₁ _ ht').1
      (hh₁' _ ht').1.le (hh₁' _ ht').2
  -- the pieces agree with the strip on the overlaps
  have h₀σ : ∀ t ∈ Icc a a', ∀ y ∈ Icc (-1 : ℝ) 1, σ (t, y) = endPiece γ e₀ h₀ (t, y) := by
    intro t ht y hy
    rw [(hσa t ht y hy).2]
    refine (hE₀.endPiece_eq_symm ⟨ha.trans_le ht.1, ht.2.trans_lt ha'τ⟩ ?_ y).symm
    rw [hh₀def]
    exact min_eq_left (hκaκ.trans (hκ₀ t ht))
  have h₂σ : ∀ t ∈ Icc b' b, ∀ y ∈ Icc (-1 : ℝ) 1, σ (t, y) = c₂ (t, y) := by
    intro t ht y hy
    have ht1 : 1 - t ∈ Icc c c' := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hκt : h₁ (e₁ (γ t)).re = κb := by
      have h3 := hκ₁ (1 - t) ht1
      rw [hγrt] at h3
      rw [hh₁def]
      exact min_eq_left (hκbκ.trans h3)
    rw [(hσb t ht y hy).2, hc₂a]
    subst hγr
    exact (hE₁.endPiece_eq_symm_reflect ⟨hc.trans_le ht1.1, ht1.2.trans_lt hc'τ⟩ hκt y).symm
  -- gluing
  obtain ⟨cc, hccc, hcci, hcc₀, hccσ, hcc₂, hccim⟩ := exists_glue ha haa' ha'b' hb'b hb1
    (hE₀.continuousOn_endPiece hγc ha'τ hh₀c hh₀') hσc
    (c₂ := c₂) (by
      rw [hc₂]
      exact (hE₁.continuousOn_endPiece hγrc hc'τ hh₁c hh₁').comp
        ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩)
    (hE₀.injOn_endPiece ha'τ hh₀') hσi
    (by
      rintro ⟨t, y⟩ ⟨ht, hy⟩ ⟨t', y'⟩ ⟨ht', hy'⟩ heq
      rw [hc₂a, hc₂a] at heq
      have hi := hE₁.injOn_endPiece hc'τ hh₁'
      have h2 : ((1 - t, y) : ℝ × ℝ) = (1 - t', y') :=
        @hi (1 - t, y) ⟨hflip ht, hy⟩ (1 - t', y') ⟨hflip ht', hy'⟩ heq
      rw [Prod.mk.injEq] at h2 ⊢
      exact ⟨by linarith [h2.1], h2.2⟩)
    h₀σ h₂σ
    (by
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ ⟨⟨t', y'⟩, ⟨ht', hy'⟩, heq⟩
      by_cases h2 : t' ≤ b'
      · have h3 : σ (t', y') ∈ W' := hσW ⟨(t', y'), ⟨⟨ht'.1.le, h2⟩, hy'⟩, rfl⟩
        rw [heq, hW'] at h3
        exact h3.2 (Or.inl (hc₀D t ⟨ht.1, ht.2.le⟩ y hy))
      · have h3 : σ (t', y') ∈ D₁ := by
          rw [h₂σ t' ⟨(not_le.1 h2).le, ht'.2⟩ y' hy']
          exact hc₂D t' ⟨(not_le.1 h2).le, ht'.2.trans_lt hb1⟩ y' hy'
        have h4 := hc₀G t ⟨ht.1, ht.2.le.trans haa'.le⟩ y hy
        rw [hG₀] at h4
        exact h4.2 (heq ▸ h3))
    (by
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ ⟨⟨t', y'⟩, ⟨ht', hy'⟩, heq⟩
      have h4 := hc₀G t ⟨ht.1, ht.2.le.trans haa'.le⟩ y hy
      rw [hG₀] at h4
      exact h4.2 (heq ▸ hc₂D t' ⟨hb'b.le.trans ht'.1.le, ht'.2⟩ y' hy'))
    (by
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ ⟨⟨t', y'⟩, ⟨ht', hy'⟩, heq⟩
      by_cases h2 : t ≤ a'
      · have h4 : σ (t, y) ∈ G₀ := by
          rw [h₀σ t ⟨ht.1, h2⟩ y hy]
          exact hc₀G t ⟨ha.trans_le ht.1, h2⟩ y hy
        rw [hG₀] at h4
        exact h4.2 (heq ▸ hc₂D t' ⟨hb'b.le.trans ht'.1.le, ht'.2⟩ y' hy')
      · have h3 : σ (t, y) ∈ W' := hσW ⟨(t, y), ⟨⟨(not_le.1 h2).le, ht.2⟩, hy⟩, rfl⟩
        rw [hW'] at h3
        exact h3.2 (Or.inr (heq ▸ hc₂D' t' ⟨ht'.1.le, ht'.2⟩ y' hy')))
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨cc, hccc, fun y hy => ⟨?_, ?_⟩, hcci, ?_, ?_, fun t ht => ?_⟩
  · rw [hcc₀ 0 ⟨le_rfl, (ha.trans haa').le⟩ y hy]
    exact endPiece_of_nonpos γ e₀ h₀ (q := (0, y)) le_rfl
  · rw [hcc₂ 1 ⟨by linarith, le_rfl⟩ y hy, hc₂a,
      endPiece_of_nonpos γr e₁ h₁ (q := (1 - 1, y)) (by simp), hγrs, sub_zero]
  · -- the image of the open rectangle is open
    rw [hccim (Ioo (-1) 1) Ioo_subset_Icc_self]
    refine (IsOpen.union ?_ hσo).union ?_
    · refine isOpen_image_of_continuousOn_of_injOn_prod (isOpen_Ioo.prod isOpen_Ioo)
        ((hE₀.continuousOn_endPiece hγc ha'τ hh₀c hh₀').mono
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
        ((hE₀.injOn_endPiece ha'τ hh₀').mono (prod_mono Ioo_subset_Ioc_self Ioo_subset_Icc_self))
        fun q hq => ⟨e₀, ?_⟩
      exact (endPiece_mem hh₀' (t := q.1) (y := q.2) ⟨hq.1.1, hq.1.2.le⟩
        (Ioo_subset_Icc_self hq.2)).2.1
    · have h3 : c₂ '' (Ioo b' 1 ×ˢ Ioo (-1) 1) =
          endPiece γr e₁ h₁ '' (Ioo 0 c' ×ˢ Ioo (-1) 1) := by
        ext x
        constructor
        · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
          exact ⟨(1 - t, y), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hy⟩, (hc₂a t y).symm⟩
        · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
          refine ⟨(1 - s, y), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hy⟩, ?_⟩
          rw [hc₂a, sub_sub_cancel]
      rw [h3]
      refine isOpen_image_of_continuousOn_of_injOn_prod (isOpen_Ioo.prod isOpen_Ioo)
        ((hE₁.continuousOn_endPiece hγrc hc'τ hh₁c hh₁').mono
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
        ((hE₁.injOn_endPiece hc'τ hh₁').mono (prod_mono Ioo_subset_Ioc_self Ioo_subset_Icc_self))
        fun q hq => ⟨e₁, ?_⟩
      exact (endPiece_mem hh₁' (t := q.1) (y := q.2) ⟨hq.1.1, hq.1.2.le⟩
        (Ioo_subset_Icc_self hq.2)).2.1
  · -- the collar lies in `W`
    have hG₀W : G₀ ⊆ W := by rw [hG₀]; exact sdiff_subset
    have hW'W : W' ⊆ W := by rw [hW']; exact sdiff_subset
    rw [hccim (Icc (-1) 1) subset_rfl]
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      exact hG₀W (hc₀G t ⟨ht.1, ht.2.le⟩ y hy)
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      by_cases h2 : t ≤ a'
      · rw [h₀σ t ⟨ht.1.le, h2⟩ y hy]
        exact hG₀W (hc₀G t ⟨ha.trans ht.1, h2⟩ y hy)
      · by_cases h3 : t ≤ b'
        · exact hW'W (hσW ⟨(t, y), ⟨⟨(not_le.1 h2).le, h3⟩, hy⟩, rfl⟩)
        · rw [h₂σ t ⟨(not_le.1 h3).le, ht.2.le⟩ y hy]
          exact hc₂W t ⟨(not_le.1 h3).le, ht.2.trans hb1⟩ y hy
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      exact hc₂W t ⟨ht.1.le, ht.2⟩ y hy
  · -- the axis of the collar is the arc
    by_cases h2 : t ≤ a'
    · rw [hcc₀ t ⟨ht.1, h2⟩ 0 h0I]
      exact hE₀.endPiece_self ⟨ht.1, h2.trans_lt ha'τ⟩
    · by_cases h3 : t ≤ b
      · rw [hccσ t ⟨haa'.le.trans (not_le.1 h2).le, h3⟩ 0 h0I]
        exact hσγ t ⟨haa'.le.trans (not_le.1 h2).le, h3⟩
      · have h4 : b < t := not_le.1 h3
        rw [hcc₂ t ⟨hb'b.le.trans h4.le, ht.2⟩ 0 h0I, hc₂a,
          hE₁.endPiece_self ⟨by linarith [ht.2], by linarith⟩, hγrt]

end Oriented

end MarkedSurface
