import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPlanar
import Canon.Tangle.Framed

/-!
# Planar bands as tangles with the blackboard framing

`Canon.IsPlanarBand e γ` says that the curves `γ` in the slab `ℝ² × [0, 1]` lie in the plane of the
projection and, framed by the line of sight, form a band whose ends are numbered by `e`.  These are
the curves of the framed tangles in boxes of height one that lie in the plane of the projection and
have the blackboard framing `FramedTangleB.IsBlackboard`, if their arcs cross the faces and end
there in the order given by `e`.

## Main results

* `Published3.Links.PlanarBand.isPlanarBand_iff`: the planar bands are these tangles.
-/

noncomputable section

open Set Function Canon
open scoped ContDiff

namespace Published3.Links.PlanarBand

variable {n m a l : ℕ}

/-- The point `p` of space after a translation by `s` along the `x`-axis. -/
def shifted (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ := (p 0 + s, p 1, p 2)

/-- The framed tangle `T` lies in a box of height one and runs along the curves `γ`, up to a
translation along the `x`-axis. -/
def RunsAlong (T : FramedTangleB a l) (γ : Fin a ⊕ Fin l → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  T.height = 1 ∧ ∃ s, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = shifted s (γ (.inl i) t)) ∧
    ∀ j t, T.circle j t = shifted s (γ (.inr j) t)

/-- The arcs end on the faces at `z = 0` and `z = 1` as the numbering `e` says, in the order of the
`x`-coordinates of their ends, and cross the faces transversally. -/
structure HasOrderedEnds (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m)
    (γ : Fin a ⊕ Fin l → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  end_height : ∀ i (b : Fin 2), γ (.inl i) ((b : ℕ) : ℝ) 2 = tangleBoundaryPoint (e (i, b)) 2
  bottom_strictMono : StrictMono fun j : Fin n =>
    γ (.inl (e.symm (.inl j)).1) (((e.symm (.inl j)).2 : ℕ) : ℝ) 0
  top_strictMono : StrictMono fun j : Fin m =>
    γ (.inl (e.symm (.inr j)).1) (((e.symm (.inr j)).2 : ℕ) : ℝ) 0
  transverse : ∀ i (b : Fin 2), 0 < faceSign (e (i, b)) *
    (endDir b * derivWithin (γ (.inl i)) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) 2)

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ : Fin a ⊕ Fin l → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The translation is injective. -/
theorem shifted_injective (s : ℝ) : Injective (shifted s) := fun p q h => PiLp.ext fun k => by
  simp only [shifted, Prod.mk.injEq, add_left_inj] at h
  fin_cases k
  exacts [h.1, h.2.1, h.2.2]

/-- The coordinates of the velocity of a translated curve. -/
theorem hasDerivWithinAt_shifted {f : ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} {t : ℝ} (s : ℝ)
    (hf : DifferentiableWithinAt ℝ f S t) :
    HasDerivWithinAt (fun t => shifted s (f t)) (shifted 0 (derivWithin f S t)) S t := by
  have h (k : Fin 3) : HasDerivWithinAt (fun t => f t k) (derivWithin f S t k) S t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt t hf.hasDerivWithinAt
  simpa [shifted] using ((h 0).add_const s).prodMk ((h 1).prodMk (h 2))

/-- A vector and the line of sight are linearly independent exactly when, in coordinates, the vector
is not zero and the line of sight is not a multiple of it. -/
theorem linearIndependent_iff {v : EuclideanSpace ℝ (Fin 3)} :
    LinearIndependent ℝ ![v, sightVector] ↔
      shifted 0 v ≠ 0 ∧ ∀ r : ℝ, ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ r • shifted 0 v := by
  have h0 : shifted 0 v = 0 ↔ v = 0 :=
    ⟨fun h => shifted_injective 0 (h.trans (by simp [shifted, Prod.mk_zero_zero])),
      fun h => by simp [h, shifted]⟩
  rw [ne_eq, h0]
  refine ⟨fun h => ⟨h.ne_zero 0, fun r hr => ?_⟩, fun ⟨h, h'⟩ =>
    (LinearIndependent.pair_iff' h).2 fun r hr => h' r ?_⟩
  · refine (LinearIndependent.pair_iff' (h.ne_zero 0)).1 h r (shifted_injective 0 ?_)
    simpa [shifted, sightVector] using hr.symm
  · simpa [shifted, sightVector] using (congrArg (shifted 0) hr).symm

/-- A closed component takes its values on one period. -/
theorem circle_fract {β : Type*} {f : ℝ → β} (hf : Periodic f 1) (t : ℝ) :
    f (Int.fract t) = f t := by
  simpa using hf.sub_int_mul_eq ⌊t⌋ (x := t)

/-- The curves of a planar band are those of a tangle with the blackboard framing. -/
theorem exists_isBlackboard (h : IsPlanarBand e γ) :
    ∃ T : FramedTangleB a l, RunsAlong T γ ∧ T.IsBlackboard := by
  have hc (c : Fin a ⊕ Fin l) (k : Fin 3) : ContDiffOn ℝ ∞ (fun t => γ c t k) (slabTimes c) :=
    contDiffOn_euclidean.1 (h.band.smooth c) k
  -- the curves are bounded
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ c, ∀ t ∈ slabTimes c, |γ c t 0| < B := by
    have h1 : ∀ c : Fin a ⊕ Fin l, ∃ B : ℝ, ∀ t ∈ slabTimes c, |γ c t 0| ≤ B := by
      intro c
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hc c 0).continuousOn.mono (Icc_subset_slabTimes c))
      rcases c with i | j
      · exact ⟨B, hB⟩
      · refine ⟨B, fun t _ => ?_⟩
        rw [← circle_fract (h.band.periodic j)]
        exact hB (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    choose B hB using h1
    obtain ⟨M, hM⟩ := Finite.exists_le B
    exact ⟨|M| + 1, by positivity, fun c t ht =>
      (((hB c t ht).trans (hM c)).trans (le_abs_self M)).trans_lt (lt_add_one _)⟩
  choose f hf hf' using fun (i : Fin a) (k : Fin 3) =>
    Skein.KRel.exists_contDiff_extension_Icc zero_lt_one (hc (.inl i) k)
  have harc (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ((f i 0 t + B, f i 1 t, f i 2 t) : ℝ × ℝ × ℝ) = shifted B (γ (.inl i) t) := by
    rw [hf' i 0 t ht, hf' i 1 t ht, hf' i 2 t ht, shifted]
  have hbox {c : Fin a ⊕ Fin l} {t : ℝ} (ht : t ∈ slabTimes c) (hz : γ c t 2 ∈ Ioo (0 : ℝ) 1) :
      shifted B (γ c t) ∈ TangleB.openBox (2 * B) 1 := by
    have := abs_lt.1 (hB c t ht)
    have h1 := h.apply_one c t ht
    exact ⟨by simp only [shifted]; linarith, by simp only [shifted]; linarith,
      by simp [shifted, h1], by simp [shifted, h1], hz.1, hz.2⟩
  have hend (i : Fin a) (b : Fin 2) : shifted B (γ (.inl i) ((b : ℕ) : ℝ)) ∈
      TangleB.endLines (2 * B) 1 := by
    have ht : ((b : ℕ) : ℝ) ∈ slabTimes (a := a) (l := l) (.inl i) := by
      fin_cases b <;> simp [slabTimes]
    have := abs_lt.1 (hB _ _ ht)
    refine ⟨by simp only [shifted]; linarith, by simp only [shifted]; linarith,
      h.apply_one _ _ ht, ?_⟩
    simp only [shifted, h.band.end_height]
    rcases e (i, b) with k | k <;> simp [tangleBoundaryPoint]
  have hind_arc (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      let v : ℝ × ℝ × ℝ := deriv (fun t => (f i 0 t + B, f i 1 t, f i 2 t)) t
      v ≠ 0 ∧ ∀ r : ℝ, (0, -1, 0) ≠ r • v := by
    have h1 := linearIndependent_iff.1 (h.band.independent (.inl i) t ht)
    have h2 : deriv (fun t => (f i 0 t + B, f i 1 t, f i 2 t)) t =
        shifted 0 (derivWithin (γ (.inl i)) (Icc 0 1) t) := by
      have h3 := hasDerivWithinAt_shifted B
        ((h.band.smooth (.inl i)).differentiableOn (by simp) t ht)
      have h4 : ContDiff ℝ ∞ fun t => (f i 0 t + B, f i 1 t, f i 2 t) :=
        ((hf i 0).add contDiff_const).prodMk ((hf i 1).prodMk (hf i 2))
      exact (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _
        ((h4.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
        (h3.congr (fun s hs => harc i hs) (harc i ht))
    intro v
    rwa [show v = _ from h2]
  have hind_circle (j : Fin l) (t : ℝ) :
      let v : ℝ × ℝ × ℝ := deriv (fun t => shifted B (γ (.inr j) t)) t
      v ≠ 0 ∧ ∀ r : ℝ, (0, -1, 0) ≠ r • v := by
    have h1 := linearIndependent_iff.1 (h.band.independent (.inr j) t (mem_univ t))
    have h3 := hasDerivWithinAt_shifted B
      ((h.band.smooth (.inr j)).differentiableOn (by simp) t (mem_univ t))
    intro v
    rwa [show v = _ from (hasDerivWithinAt_univ.1 h3).deriv]
  refine ⟨{
    width := 2 * B
    height := 1
    width_pos := by positivity
    height_pos := one_pos
    arc i t := (f i 0 t + B, f i 1 t, f i 2 t)
    circle j t := shifted B (γ (.inr j) t)
    arc_contDiff i := ((hf i 0).add contDiff_const).prodMk ((hf i 1).prodMk (hf i 2))
    circle_contDiff j := ((contDiffOn_univ.1 (hc (.inr j) 0)).add contDiff_const).prodMk
      ((contDiffOn_univ.1 (hc (.inr j) 1)).prodMk (contDiffOn_univ.1 (hc (.inr j) 2)))
    circle_periodic j t := congrArg (shifted B) (h.band.periodic j t)
    arc_deriv_ne_zero i t ht := (hind_arc i ht).1
    circle_deriv_ne_zero j t := (hind_circle j t).1
    arc_injective i i' t ht t' ht' h0 := by
      rw [harc i ht, harc i' ht'] at h0
      simpa using h.band.eq_imp (.inl i) (.inl i') t ht t' ht' (shifted_injective B h0)
    circle_injective j j' t ht t' ht' h0 := by
      obtain ⟨h1, h2⟩ := h.band.eq_imp (.inr j) (.inr j') t (mem_univ t) t' (mem_univ t')
        (shifted_injective B h0)
      refine ⟨Sum.inr_injective h1, h2.elim id fun ⟨_, k, hk⟩ => ?_⟩
      have h3 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩
      have h4 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      simp [hk, h4]
    arc_ne_circle i j t ht t' h0 := by
      rw [harc i ht] at h0
      simpa using (h.band.eq_imp (.inl i) (.inr j) t ht t' (mem_univ t')
        (shifted_injective B h0)).1
    arc_mem_openBox i t ht := by
      rw [harc i (Ioo_subset_Icc_self ht)]
      exact hbox (c := .inl i) (Ioo_subset_Icc_self ht) (h.band.arc_mem_slab i t ht)
    circle_mem_openBox j t := hbox (mem_univ t) (h.band.circle_mem_slab j t)
    arc_zero_mem i := by
      rw [harc i ⟨le_rfl, zero_le_one⟩]
      simpa using hend i 0
    arc_one_mem i := by
      rw [harc i ⟨zero_le_one, le_rfl⟩]
      simpa using hend i 1
    arcFrame _ _ := (0, -1, 0)
    circleFrame _ _ := (0, -1, 0)
    arcFrame_not_tangent i t ht := (hind_arc i ht).2
    arcFrame_zero _ := rfl
    arcFrame_one _ := rfl
    arcFrame_contDiff _ := contDiff_const
    circleFrame_not_tangent j t := (hind_circle j t).2
    circleFrame_periodic _ _ := rfl
    circleFrame_contDiff _ := contDiff_const }, ?_, ?_⟩
  · exact ⟨rfl, B, fun i t ht => harc i ht, fun _ _ => rfl⟩
  · exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The curves of a tangle with the blackboard framing are a planar band when they lie in the plane
of the projection and end in order. -/
theorem isPlanarBand_of_isBlackboard (he : HasOrderedEnds e γ)
    (h1 : ∀ c, ∀ t ∈ slabTimes c, γ c t 1 = 0) {T : FramedTangleB a l} (hT : RunsAlong T γ)
    (hb : T.IsBlackboard) : IsPlanarBand e γ := by
  obtain ⟨hh, s, harc, hcircle⟩ := hT
  have hper (j : Fin l) : Periodic (γ (.inr j)) 1 := fun t => shifted_injective s (by
    rw [← hcircle, ← hcircle, T.circle_periodic])
  have hcurve (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ slabTimes c) :
      shifted s (γ c t) = Sum.elim T.arc T.circle c t := by
    rcases c with i | j
    exacts [(harc i t ht).symm, (hcircle j t).symm]
  have hT (c : Fin a ⊕ Fin l) : ContDiff ℝ ∞ (Sum.elim T.arc T.circle c) := by
    rcases c with i | j
    exacts [T.arc_contDiff i, T.circle_contDiff j]
  have hsmooth (c : Fin a ⊕ Fin l) : ContDiffOn ℝ ∞ (γ c) (slabTimes c) := by
    refine contDiffOn_euclidean.2 fun k => ?_
    fin_cases k
    · refine ((contDiff_fst.comp (hT c)).sub (contDiff_const (c := s))).contDiffOn.congr
        fun t ht => ?_
      simp [← hcurve c ht, shifted]
    · refine (contDiff_fst.comp (contDiff_snd.comp (hT c))).contDiffOn.congr fun t ht => ?_
      simp [← hcurve c ht, shifted]
    · refine (contDiff_snd.comp (contDiff_snd.comp (hT c))).contDiffOn.congr fun t ht => ?_
      simp [← hcurve c ht, shifted]
  refine ⟨{
    smooth := hsmooth
    smooth_field _ := contDiffOn_const
    periodic := hper
    periodic_field _ _ := rfl
    independent c t ht := linearIndependent_iff.2 ?_
    eq_imp c d t ht t' ht' h0 := ?_
    arc_mem_slab i t ht := ?_
    circle_mem_slab j t := ?_
    end_height := he.end_height
    bottom_strictMono := he.bottom_strictMono
    top_strictMono := he.top_strictMono
    transverse := he.transverse
    end_field i b := by simp [sightVector] }, h1⟩
  · have h2 : shifted 0 (derivWithin (γ c) (slabTimes c) t) =
        deriv (Sum.elim T.arc T.circle c) t :=
      (uniqueDiffOn_slabTimes c t ht).eq_deriv _
        (hasDerivWithinAt_shifted s ((hsmooth c).differentiableOn (by simp) t ht))
        (((hT c).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.congr
          (fun r hr => hcurve c hr) (hcurve c ht))
    rw [h2]
    rcases c with i | j
    · exact ⟨T.arc_deriv_ne_zero i t ht, hb.1 i t ht ▸ T.arcFrame_not_tangent i t ht⟩
    · exact ⟨T.circle_deriv_ne_zero j t, hb.2 j t ▸ T.circleFrame_not_tangent j t⟩
  · have h2 := congrArg (shifted s) h0
    rw [hcurve c ht, hcurve d ht'] at h2
    rcases c with i | j <;> rcases d with i' | j'
    · simpa using T.arc_injective i i' t ht t' ht' h2
    · exact (T.arc_ne_circle i j' t ht t' h2).elim
    · exact (T.arc_ne_circle i' j t' ht' t h2.symm).elim
    · have h3 : T.circle j (Int.fract t) = T.circle j' (Int.fract t') := by
        rw [circle_fract (T.circle_periodic j), circle_fract (T.circle_periodic j')]
        exact h2
      obtain ⟨rfl, h4⟩ := T.circle_injective j j' _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
        ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ h3
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h4.symm
      exact ⟨rfl, .inr ⟨⟨j, rfl⟩, k, by linarith⟩⟩
  · have h2 := T.arc_mem_openBox i t ht
    rw [harc i t (Ioo_subset_Icc_self ht), hh] at h2
    exact ⟨h2.2.2.2.2.1, h2.2.2.2.2.2⟩
  · have h2 := T.circle_mem_openBox j t
    rw [hcircle, hh] at h2
    exact ⟨h2.2.2.2.2.1, h2.2.2.2.2.2⟩

/-- **Planar bands.**  The curves `γ` form a planar band exactly when they lie in the plane of the
projection, run along a framed tangle with the blackboard framing, and end in the order given by
`e`. -/
theorem isPlanarBand_iff : IsPlanarBand e γ ↔ HasOrderedEnds e γ ∧
    (∀ c, ∀ t ∈ slabTimes c, γ c t 1 = 0) ∧
      ∃ T : FramedTangleB a l, RunsAlong T γ ∧ T.IsBlackboard :=
  ⟨fun h => ⟨⟨h.band.end_height, h.band.bottom_strictMono, h.band.top_strictMono,
    h.band.transverse⟩, h.apply_one, exists_isBlackboard h⟩,
    fun ⟨he, h1, _, hT, hb⟩ => isPlanarBand_of_isBlackboard he h1 hT hb⟩

end Published3.Links.PlanarBand
