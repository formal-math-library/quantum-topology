/-
The strands of a tangle over a rectangle of the plane are parameter windows of its components,
for the proof that Reidemeister moves of tangle diagrams do not change the isotopy class
(Khovanov, A functor-valued invariant of tangles, Proposition 10, easy direction).
-/
import Canon.Lemmas.Tangle.Windowing
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Tangle.DiagramMoves

/-!
# The strands of a tangle over a rectangle are parameter windows

A Reidemeister move is described by the strands of a tangle over a rectangle of the plane: arcs
`α j`, pairwise disjoint, whose union is the part of the tangle over the rectangle.  This file
turns that description into one by parameters of the components of the tangle
(`TangleB.IsWindowing`): each strand is the image of a closed interval of parameters of one
component, run forwards or backwards.

## Main statements

* `TangleB.isClosed_comp_image`, `TangleB.disjoint_comp_image`: the components of a tangle are
  closed and pairwise disjoint.
* `TangleB.proj_comp_zero_notMem`, `TangleB.proj_comp_one_notMem`: the two ends of a component are
  not over a rectangle inside the open strip, if the base points of the closed curves are not.
* `TangleB.exists_isWindowing`: the strands over a rectangle are parameter windows, and the
  layering of the strands is the same statement in terms of the parameters.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {a c k : ℕ}

/-- The image of the parameter interval under a component of a tangle is closed. -/
theorem isClosed_comp_image (T : TangleB a c) (κ₀ : Fin a ⊕ Fin c) :
    IsClosed (T.comp κ₀ '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image (T.comp_contDiff κ₀).continuous).isClosed

/-- Two different components of a tangle are disjoint. -/
theorem disjoint_comp_image (T : TangleB a c) {κ₀ κ₁ : Fin a ⊕ Fin c} (h : κ₀ ≠ κ₁) :
    Disjoint (T.comp κ₀ '' Icc (0 : ℝ) 1) (T.comp κ₁ '' Icc (0 : ℝ) 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  rcases κ₀ with i | j <;> rcases κ₁ with i' | j'
  · exact h (congrArg Sum.inl (T.arc_injective i' i t' ht' t ht e).1.symm)
  · exact T.arc_ne_circle i j' t ht t' e.symm
  · exact T.arc_ne_circle i' j t' ht' t e
  · have e' : T.circle j' (Int.fract t') = T.circle j (Int.fract t) := by
      rw [T.circle_fract, T.circle_fract]
      exact e
    exact h (congrArg Sum.inr (T.circle_injective j' j _
      ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      e').1.symm)

/-- The beginning of a component of a tangle is not over a rectangle that lies inside the open
strip of the plane, if the base points of the closed curves are not over it. -/
theorem proj_comp_zero_notMem (T : TangleB a c) {V : Set (ℝ × ℝ)}
    (hV : V ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height) (hb : ∀ i, proj (T.circle i 0) ∉ V)
    (κ₀ : Fin a ⊕ Fin c) : proj (T.comp κ₀ 0) ∉ V := by
  rcases κ₀ with i | j
  · intro h
    have h1 := (hV h).2
    rcases (T.arc_zero_mem i).2.2.2 with h0 | h0
    · exact absurd h1.1 (by simp [proj, comp, h0])
    · exact absurd h1.2 (by simp [proj, comp, h0])
  · exact hb j

/-- The end of a component of a tangle is not over a rectangle that lies inside the open strip
of the plane, if the base points of the closed curves are not over it. -/
theorem proj_comp_one_notMem (T : TangleB a c) {V : Set (ℝ × ℝ)}
    (hV : V ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height) (hb : ∀ i, proj (T.circle i 0) ∉ V)
    (κ₀ : Fin a ⊕ Fin c) : proj (T.comp κ₀ 1) ∉ V := by
  rcases κ₀ with i | j
  · intro h
    have h1 := (hV h).2
    rcases (T.arc_one_mem i).2.2.2 with h0 | h0
    · exact absurd h1.1 (by simp [proj, comp, h0])
    · exact absurd h1.2 (by simp [proj, comp, h0])
  · have h1 : T.circle j 1 = T.circle j 0 := by simpa using T.circle_periodic j 0
    show proj (T.circle j 1) ∉ V
    rw [h1]
    exact hb j

/-- Multiplication by a sign `±1` turns a strictly monotone change of parameter into the same
comparison, read with the same sign. -/
theorem sign_mul_lt_iff_of_strictMonoOn {f : ℝ → ℝ} {D : Set ℝ} (hf : StrictMonoOn f D)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s s' : ℝ} (hs : s ∈ D) (hs' : s' ∈ D) :
    ε * s < ε * s' ↔ ε * f s < ε * f s' := by
  rcases hε with rfl | rfl
  · simp only [one_mul]
    exact (hf.lt_iff_lt hs hs').symm
  · simp only [neg_mul, one_mul, neg_lt_neg_iff]
    exact (hf.lt_iff_lt hs' hs).symm

/-- Multiplication by a sign `±1` turns a strictly antitone change of parameter into the
comparison read with the opposite sign. -/
theorem sign_mul_lt_iff_of_strictAntiOn {f : ℝ → ℝ} {D : Set ℝ} (hf : StrictAntiOn f D)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s s' : ℝ} (hs : s ∈ D) (hs' : s' ∈ D) :
    ε * s < ε * s' ↔ -ε * f s < -ε * f s' := by
  rcases hε with rfl | rfl
  · simp only [one_mul, neg_mul, neg_lt_neg_iff]
    exact (hf.lt_iff_gt hs' hs).symm
  · simp only [neg_mul, one_mul, neg_lt_neg_iff, neg_neg]
    exact (hf.lt_iff_gt hs hs').symm

/-- **The strands of a tangle over a rectangle are parameter windows.**  If the part of `T` over
the rectangle is the union of `k` pairwise disjoint arcs `α j '' [0, 1]`, and the base points of
the closed components are not over the rectangle, then each arc is the image of a closed window
`[t₀ j, t₁ j] ⊆ (0, 1)` of parameters of one component `κ j`, run forwards or backwards, and the
layering of the strands (`hord`: which of two points over one point of the plane is in front, in
terms of ranks `r` and of the order of the parameters along one strand, read with the sign `ε`)
is the same statement in terms of the parameters of the windows, with the sign `e j = ε j` for a
strand run forwards and `e j = -ε j` for a strand run backwards. -/
theorem exists_isWindowing {T : TangleB a c} {p q : ℝ × ℝ}
    (hrect : rect p q ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height)
    {α : Fin k → ℝ → ℝ × ℝ × ℝ} (hα : ∀ j, ContinuousOn (α j) (Icc 0 1))
    (hαinj : ∀ j, InjOn (α j) (Icc 0 1))
    (hT : T.carrier ∩ proj ⁻¹' rect p q = ⋃ j, α j '' Icc 0 1)
    (hdisj : ∀ j l, j ≠ l → Disjoint (α j '' Icc 0 1) (α l '' Icc 0 1))
    (hb : ∀ i, proj (T.circle i 0) ∉ rect p q)
    (r ε : Fin k → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hord : ∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, proj (α j s) = proj (α l s') →
      α j s ≠ α l s' →
      ((α j s).2.1 < (α l s').2.1 ↔ (r j < r l ∨ (j = l ∧ ε j * s < ε j * s')))) :
    ∃ (κ : Fin k → Fin a ⊕ Fin c) (t₀ t₁ e : Fin k → ℝ),
      IsWindowing T (rect p q) κ t₀ t₁ ∧
      (∀ j, (T.comp (κ j) (t₀ j) = α j 0 ∧ T.comp (κ j) (t₁ j) = α j 1 ∧ e j = ε j) ∨
        (T.comp (κ j) (t₀ j) = α j 1 ∧ T.comp (κ j) (t₁ j) = α j 0 ∧ e j = -ε j)) ∧
      ∀ j l, ∀ t ∈ Icc (t₀ j) (t₁ j), ∀ t' ∈ Icc (t₀ l) (t₁ l),
        proj (T.comp (κ j) t) = proj (T.comp (κ l) t') → T.comp (κ j) t ≠ T.comp (κ l) t' →
        ((T.comp (κ j) t).2.1 < (T.comp (κ l) t').2.1 ↔
          (r j < r l ∨ (j = l ∧ e j * t < e j * t'))) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- every strand lies over the rectangle, on the tangle
  have hmem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, α j s ∈ T.carrier ∧ proj (α j s) ∈ rect p q := by
    intro j s hs
    have : α j s ∈ T.carrier ∩ proj ⁻¹' rect p q := by
      rw [hT]
      exact mem_iUnion.2 ⟨j, s, hs, rfl⟩
    exact this
  -- every strand lies on one component, and there it is a window
  have hwin : ∀ j, ∃ (κ₀ : Fin a ⊕ Fin c) (f : ℝ → ℝ) (t₀ t₁ : ℝ), 0 < t₀ ∧ t₀ < t₁ ∧ t₁ < 1 ∧
      (StrictMonoOn f (Icc 0 1) ∧ f 0 = t₀ ∧ f 1 = t₁ ∨
        StrictAntiOn f (Icc 0 1) ∧ f 0 = t₁ ∧ f 1 = t₀) ∧
      f '' Icc 0 1 = Icc t₀ t₁ ∧ ∀ s ∈ Icc (0 : ℝ) 1, T.comp κ₀ (f s) = α j s := by
    intro j
    obtain ⟨κ₀, hκ₀⟩ := exists_subset_of_isPreconnected
      ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image _ (hα j)) ⟨α j 0, 0, h0, rfl⟩
      (C := fun κ₀ : Fin a ⊕ Fin c => T.comp κ₀ '' Icc (0 : ℝ) 1)
      (fun κ₀ => T.isClosed_comp_image κ₀) (fun κ₀ κ₁ h => T.disjoint_comp_image h) (by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨κ₀, t, ht, e⟩ := T.mem_carrier_iff_comp.1 (hmem j s hs).1
        exact mem_iUnion.2 ⟨κ₀, t, ht, e⟩)
    have hu : T.comp κ₀ 0 ∉ α j '' Icc 0 1 := by
      rintro ⟨s, hs, e⟩
      exact T.proj_comp_zero_notMem hrect hb κ₀ (e ▸ (hmem j s hs).2)
    have hv : T.comp κ₀ 1 ∉ α j '' Icc 0 1 := by
      rintro ⟨s, hs, e⟩
      exact T.proj_comp_one_notMem hrect hb κ₀ (e ▸ (hmem j s hs).2)
    have hsub : α j '' Icc 0 1 ⊆ T.comp κ₀ '' Ioo 0 1 := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, e⟩ := hκ₀ ⟨s, hs, rfl⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hu ⟨s, hs, ?_⟩,
        lt_of_le_of_ne ht.2 fun h => hv ⟨s, hs, ?_⟩⟩, e⟩
      · rw [h, e]
      · rw [← h, e]
    obtain ⟨f, t₀, t₁, ht₀, hlt, ht₁, -, hmono, himg, hf⟩ := exists_window
      (T.comp_contDiff κ₀).continuous.continuousOn
      (fun t ht t' ht' e => (T.comp_injective ht (Ioo_subset_Icc_self ht') e).2)
      (hα j) (hαinj j) hsub hu hv
    exact ⟨κ₀, f, t₀, t₁, ht₀, hlt, ht₁, hmono, himg, hf⟩
  choose κ f t₀ t₁ ht₀ hlt ht₁ hmono himg hf using hwin
  classical
  have hsub : ∀ j, Icc (t₀ j) (t₁ j) ⊆ Ioo (0 : ℝ) 1 := fun j t ht =>
    ⟨(ht₀ j).trans_le ht.1, ht.2.trans_lt (ht₁ j)⟩
  -- the sign with which the parameter of the window reads the order along the strand
  refine ⟨κ, t₀, t₁, fun j => if StrictMonoOn (f j) (Icc 0 1) then ε j else -ε j,
    ⟨ht₀, hlt, ht₁, ?_, ?_⟩, ?_, ?_⟩
  · -- the points over the rectangle
    intro κ₀ t ht
    constructor
    · intro hV
      have hc : T.comp κ₀ t ∈ T.carrier ∩ proj ⁻¹' rect p q :=
        ⟨T.mem_carrier_iff_comp.2 ⟨κ₀, t, ht, rfl⟩, hV⟩
      rw [hT] at hc
      obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 hc
      have hfs : f j s ∈ Icc (t₀ j) (t₁ j) := himg j ▸ mem_image_of_mem _ hs
      obtain ⟨e1, e2⟩ := T.comp_injective (hsub j hfs) ht ((hf j s hs).trans e)
      exact ⟨j, e1.symm, e2 ▸ hfs⟩
    · rintro ⟨j, rfl, htj⟩
      rw [← himg j] at htj
      obtain ⟨s, hs, rfl⟩ := htj
      rw [hf j s hs]
      exact (hmem j s hs).2
  · -- two windows of one component are disjoint
    intro j l hjl hκ
    rw [Set.disjoint_left]
    intro t htj htl
    rw [← himg j] at htj
    rw [← himg l] at htl
    obtain ⟨s, hs, rfl⟩ := htj
    obtain ⟨s', hs', e⟩ := htl
    refine (hdisj j l hjl).le_bot ⟨⟨s, hs, rfl⟩, ⟨s', hs', ?_⟩⟩
    rw [← hf l s' hs', ← hf j s hs, e, hκ]
  · -- the ends of the windows
    intro j
    rcases hmono j with ⟨hm, e0, e1⟩ | ⟨ha, e0, e1⟩
    · refine Or.inl ⟨?_, ?_, if_pos hm⟩
      · rw [← e0, hf j 0 h0]
      · rw [← e1, hf j 1 h1]
    · have hnm : ¬ StrictMonoOn (f j) (Icc 0 1) := fun hm =>
        absurd (hm h0 h1 zero_lt_one) (not_lt.2 (ha h0 h1 zero_lt_one).le)
      refine Or.inr ⟨?_, ?_, if_neg hnm⟩
      · rw [← e1, hf j 1 h1]
      · rw [← e0, hf j 0 h0]
  · -- the layering
    intro j l t htj t' htl hproj hne
    rw [← himg j] at htj
    rw [← himg l] at htl
    obtain ⟨s, hs, rfl⟩ := htj
    obtain ⟨s', hs', rfl⟩ := htl
    rw [hf j s hs, hf l s' hs'] at hproj hne ⊢
    rw [hord j l s hs s' hs' hproj hne]
    refine or_congr_right (and_congr_right ?_)
    rintro rfl
    beta_reduce
    rcases hmono j with ⟨hm, -, -⟩ | ⟨ha, -, -⟩
    · rw [if_pos hm]
      exact sign_mul_lt_iff_of_strictMonoOn hm (hε j) hs hs'
    · have hnm : ¬ StrictMonoOn (f j) (Icc 0 1) := fun hm =>
        absurd (hm h0 h1 zero_lt_one) (not_lt.2 (ha h0 h1 zero_lt_one).le)
      rw [if_neg hnm]
      exact sign_mul_lt_iff_of_strictAntiOn ha (hε j) hs hs'

end TangleB
