/-
The stretched map on the long sides of the rectangles of gluing data.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.Rectangles

/-!
# The stretched map on long sides

Near a cusp the stretched boundary is first folded onto itself, strand by neighbouring strand,
and what is left runs along the outermost strands over the image piece of a boundary cycle.  So
the two sides of a cusp have glued images, and the ends of the folds go to ends of folds.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.related_of_along_rel`,
  `Surface.FatGraph.FatMap.GluingData.exists_along_zero`: what the map keeps.
-/

noncomputable section

open Classical
open Surface.Contour (IsAt)

namespace Surface

/-- A related list split where the second one is. -/
theorem exists_split_of_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {A : List β} {x : β} {B : List β}, List.Forall₂ R l (A ++ x :: B) →
      ∃ A' a B', l = A' ++ a :: B' ∧ List.Forall₂ R A' A ∧ R a x
  | _, [], x, B, h => by
    rcases h with _ | ⟨h, _⟩
    exact ⟨[], _, _, rfl, .nil, h⟩
  | _, y :: A, x, B, h => by
    rcases h with _ | ⟨h, h'⟩
    obtain ⟨A', a, B', rfl, hA, ha⟩ := exists_split_of_forall₂ h'
    exact ⟨_ :: A', a, B', rfl, .cons h hA, ha⟩

namespace FatGraph

namespace FatMap.GluingData

variable {G : FatGraph} {g : FatMap G G} {D : g.GluingData} {c d : G.Dart} {t : ℝ}

/-- The strand next on the right starts where a strand ends. -/
theorem strandPos_of_isLtSucc (D : g.GluingData) {u f : g.Strands} (h : g.IsLtSucc u f) :
    g.strandPos D.v g.growth f = g.strandPos D.v g.growth u + D.v u.1 / g.growth := by
  have hset : Finset.univ.filter (fun t => g.lt t f) =
      insert u (Finset.univ.filter fun t => g.lt t u) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun ht => ?_, ?_⟩
    · rcases eq_or_ne t u with rfl | hne
      · exact Or.inl rfl
      · refine Or.inr ((g.lt_total t u ((g.lt_over _ _ ht).trans (g.lt_over _ _ h.1).symm)
          hne).resolve_right fun h' => h.2 t h' ht)
    · rintro (rfl | ht)
      exacts [h.1, g.lt_trans _ _ _ ht h.1]
  rw [strandPos, hset, Finset.sum_insert (show u ∉ Finset.univ.filter (fun t => g.lt t u) from
    fun h' => g.lt_irrefl u (Finset.mem_filter.1 h').2), add_comm, add_div]
  rfl

/-- Folded strands cover the same lengths. -/
theorem sum_eq_of_fold {A' A : List g.Strands}
    (h : List.Forall₂ (fun b f => ∃ u, b.IsRev u ∧ g.IsLtSucc u f) A' A) :
    (A'.map fun s => D.w s.over).sum = (A.map fun s => D.w s.over).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨u, hu, hsucc⟩ := h
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih,
      ← g.lt_over _ _ hsucc.1, g.toWalkMap.over_of_isRev hu, D.isLength_w.2]

/-- The lengths of the three parts of the stretched segment after a cusp. -/
theorem sum_parts (hc : c ∈ D.cusps) :
    ((D.forth c).map fun s => D.w s.over).sum = g.growth * D.h c - D.h (D.cuspMap c) ∧
      ((D.back c).map fun s => D.w s.over).sum = g.growth * D.h c - D.h (D.cuspMap c) ∧
      ((D.rest c).map fun s => D.w s.over).sum =
        D.h (D.cuspMap c) + D.h (D.cuspMap (G.next^[D.segLen c] c)) := by
  have hδ : ((D.forth c).map fun s => D.w s.over).sum =
      g.growth * D.h c - D.h (D.cuspMap c) := by
    rw [D.h_cuspMap c hc]
    simp
  refine ⟨hδ, ?_, ?_⟩
  · rw [← hδ, ← sum_eq_of_fold (D.fold c hc), List.map_reverse, List.sum_reverse]
  · have hπ := D.bijOn_cuspMap.mapsTo hc
    rw [D.cuspMap_next c hc, ← D.h_segment _ hπ, ← (D.rest_outer c hc).2, List.map_map]
    rfl

/-- A strand which stays on the boundary takes the points of its dart to the segment after the
image of the cusp. -/
theorem exists_image_rest_split (hc : c ∈ D.cusps) {A B : List g.Strands} {s : g.Strands}
    (hsplit : D.rest c = A ++ s :: B) {x : ℝ} (hx : x ∈ Set.Icc 0 (D.w s.over)) :
    IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c))
        (D.cuspPos c + (g.growth * D.h c - D.h (D.cuspMap c) +
          ((A.map fun u => D.w u.over).sum + x)) / g.growth)
        (s.1, (g.before D.w s + x) / g.growth) ∧
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next (D.cuspMap c)))
        (D.cuspPos (D.cuspMap c) + ((A.map fun u => D.w u.over).sum + x)) (s.over, x) ∧
      D.rectangles.IsImage (s.1, (g.before D.w s + x) / g.growth, 0) (s.over, x, 0) := by
  obtain ⟨hδ, -, -⟩ := sum_parts hc
  have hseg := D.segment_eq c hc
  rw [hsplit] at hseg
  obtain ⟨hmem, himg⟩ := isImage_of_strand (D := D) hx
  obtain ⟨A₁, A₂, hds, hsum⟩ := flatMap_strandList_split (D := D)
    (A := D.forth c ++ A) (B := B ++ D.back (G.next^[D.segLen c] c)) (s := s)
    (ds := G.boundarySegment c (D.segLen c)) (by rw [hseg]; simp)
  obtain ⟨-, he, hA₁⟩ := boundarySegment_split hds
  have hp := isAt_segment (D := D) c A₁.length (x := (g.before D.w s + x) / g.growth) (he ▸ hmem)
  rw [← hA₁, ← he] at hp
  rw [List.map_append, List.sum_append, hδ] at hsum
  obtain ⟨houter, hover⟩ := D.rest_outer c hc
  rw [hsplit, List.map_append, List.map_cons] at hover
  obtain ⟨-, he', hA⟩ := boundarySegment_split hover.symm
  have hq := isAt_segment (D := D) (D.cuspMap c) (A.map Strand.over).length (x := x) (he' ▸ hx)
  rw [← hA, ← he', List.map_map, add_assoc] at hq
  have hpos : g.strandPos D.v g.growth s = 0 := by
    rw [strandPos, Finset.sum_eq_zero, zero_div]
    intro u hu
    exact absurd (Finset.mem_filter.1 hu).2 (houter s (by simp [hsplit]) u)
  refine ⟨?_, hq, by rwa [hpos] at himg⟩
  rwa [← add_assoc (g.growth * D.h c - D.h (D.cuspMap c)), hsum, add_assoc (g.growth * _),
    add_div, mul_div_cancel_left₀ _ D.growth_pos.ne', ← add_assoc]

/-- The images of the points of the segment after a cusp beyond the fold run along the segment
after the image of the cusp. -/
theorem exists_image_rest (hc : c ∈ D.cusps) {y : ℝ} (hy₀ : 0 ≤ y)
    (hy₁ : y ≤ D.h (D.cuspMap c) + D.h (D.cuspMap (G.next^[D.segLen c] c))) :
    ∃ p q : G.Dart × ℝ,
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c))
        (D.cuspPos c + (g.growth * D.h c - D.h (D.cuspMap c) + y) / g.growth) p ∧
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next (D.cuspMap c)))
        (D.cuspPos (D.cuspMap c) + y) q ∧
      D.rectangles.IsImage (p.1, p.2, 0) (q.1, q.2, 0) := by
  obtain ⟨-, -, hrest⟩ := sum_parts hc
  have hπ := D.bijOn_cuspMap.mapsTo hc
  have hπ' := D.bijOn_cuspMap.mapsTo (D.segLen_spec c hc).2.1
  have hne : D.rest c ≠ [] := fun h => by
    rw [h] at hrest
    simp only [List.map_nil, List.sum_nil] at hrest
    linarith [D.h_pos _ hπ, D.h_pos _ hπ']
  obtain ⟨A, s, B, hsplit, hA, hB⟩ := exists_split_of_mem_sum (fun u : g.Strands => D.w u.over)
    hne hy₀ (hrest.symm ▸ hy₁)
  obtain ⟨hp, hq, himg⟩ := exists_image_rest_split hc hsplit
    (x := y - (A.map fun u => D.w u.over).sum) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel] at hp hq
  exact ⟨_, (s.over, _), hp, hq, himg⟩

/-- Within the fold the points at one distance on the two sides of a cusp have one image. -/
theorem exists_image_fold (hc : c ∈ D.cusps) {c' : G.Dart} (hc' : c' ∈ D.cusps)
    (he : G.next^[D.segLen c'] c' = c) {S : ℝ} (hS₀ : 0 ≤ S)
    (hS₁ : S ≤ g.growth * D.h c - D.h (D.cuspMap c)) (hne : D.forth c ≠ []) :
    ∃ (p q : G.Dart × ℝ) (P Q : RectPoint G),
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c))
        (D.cuspPos c + S / g.growth) p ∧
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c'))
        (D.cuspPos c' + (g.growth * (D.h c' + D.h c) - S) / g.growth) q ∧
      D.rectangles.IsImage (p.1, p.2, 0) P ∧ D.rectangles.IsImage (q.1, q.2, 0) Q ∧
      D.rectangles.Related P Q := by
  obtain ⟨hδ, -, -⟩ := sum_parts hc
  obtain ⟨A, f, B, hsplit, hA, hB⟩ := exists_split_of_mem_sum (fun u : g.Strands => D.w u.over)
    hne hS₀ (hδ.symm ▸ hS₁)
  have hx : S - (A.map fun u => D.w u.over).sum ∈ Set.Icc 0 (D.w f.over) :=
    ⟨by linarith, by linarith⟩
  have hseg := D.segment_eq c hc
  obtain ⟨p, hp, hP⟩ := exists_isImage_of_split (D := D) (c := c) (n := D.segLen c)
    (A := A) (B := B ++ D.rest c ++ D.back (G.next^[D.segLen c] c)) (s := f)
    (by rw [hseg, hsplit]; simp) hx
  have hfold := D.fold c hc
  rw [hsplit] at hfold
  obtain ⟨A', b, B', hback, hAA, u, hu, hsucc⟩ := exists_split_of_forall₂ hfold
  have hback' : D.back c = B'.reverse ++ b :: A'.reverse := by
    rw [← List.reverse_reverse (D.back c), hback]
    simp
  have hover : u.over = G.τ b.over := g.toWalkMap.over_of_isRev hu
  have hfu : f.over = u.over := (g.lt_over _ _ hsucc.1).symm
  have hwb : D.w b.over = D.w f.over := by rw [hfu, hover, D.isLength_w.2]
  have hseg' := D.segment_eq c' hc'
  rw [he, hback'] at hseg'
  have hx' : D.w b.over - (S - (A.map fun u => D.w u.over).sum) ∈ Set.Icc 0 (D.w b.over) :=
    ⟨by rw [hwb]; linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨q, hq, hQ⟩ := exists_isImage_of_split (D := D) (c := c') (n := D.segLen c')
    (A := D.forth c' ++ D.rest c' ++ B'.reverse) (B := A'.reverse) (s := b)
    (by rw [hseg']; simp) hx'
  have htotal : ((D.forth c' ++ D.rest c' ++ B'.reverse).map fun u => D.w u.over).sum +
      (D.w b.over + (A'.map fun u => D.w u.over).sum) = g.growth * (D.h c' + D.h c) := by
    have h := sum_flatMap_strandList (D := D) (G.boundarySegment c' (D.segLen c'))
    rw [D.h_segment c' hc', he, hseg'] at h
    rw [← h]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_reverse,
      List.sum_reverse]
    ring
  rw [sum_eq_of_fold hAA] at htotal
  refine ⟨p, q, _, _, ?_, ?_, hP, hQ, ?_⟩
  · rwa [add_sub_cancel] at hp
  · rwa [show ((D.forth c' ++ D.rest c' ++ B'.reverse).map fun u => D.w u.over).sum +
      (D.w b.over - (S - (A.map fun u => D.w u.over).sum)) = g.growth * (D.h c' + D.h c) - S by
      linarith] at hq
  · have hyb : g.strandPos D.v g.growth b ∈ Set.Icc 0 (D.v b.over) :=
      ⟨D.strandPos_nonneg b, by
        linarith [D.strandPos_add_le b, div_nonneg (D.isLength_v.1 b.1).le D.growth_pos.le]⟩
    have h := related_turn (D := D) hx' hyb
    rw [sub_sub_cancel] at h
    have hf : g.strandPos D.v g.growth f = D.v b.over - g.strandPos D.v g.growth b := by
      rw [D.strandPos_of_isLtSucc hsucc, D.strandPos_of_isRev hu, hu.1, D.isLength_v.2]
      ring
    rw [hfu, hf, hover]
    exact .symm _ _ h

/-- The two sides of a cusp have glued images. -/
theorem related_pair (hc : c ∈ D.cusps) (ht₀ : 0 ≤ t) (ht₁ : t ≤ D.h c) {p q : G.Dart × ℝ}
    (hp : IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c - t) p)
    (hq : IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next c)) (D.cuspPos c + t) q)
    {P Q : RectPoint G} (hP : D.rectangles.IsImage (p.1, p.2, 0) P)
    (hQ : D.rectangles.IsImage (q.1, q.2, 0) Q) : D.rectangles.Related P Q := by
  obtain ⟨c', hc', he⟩ := exists_segment_before hc
  have hgr := D.growth_pos
  -- the position of the cusp from the one before it
  have key : ∀ {e e' : G.Dart} (_ : e' ∈ D.cusps) (_ : G.next^[D.segLen e'] e' = e) (u : ℝ) {r},
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next e')) (D.cuspPos e' + u) r →
      IsAt G.nextPerm D.w (cycleBase G.nextPerm (G.next e))
        (D.cuspPos e - (D.h e' + D.h e - u)) r := by
    intro e e' he' hee u r hr
    obtain ⟨hb, hr', z, hz⟩ := hr
    obtain ⟨w, hw⟩ := exists_coord_pow (π := G.nextPerm) (ℓ := D.w) (G.next e') (D.segLen e')
    have hseg := D.h_segment e' he'
    rw [sum_boundarySegment, hee] at hseg
    have hpow : (G.nextPerm ^ D.segLen e') (G.next e') = G.next e := by
      rw [nextPerm_pow_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hee]
    have hbe : cycleBase G.nextPerm (G.next e) = cycleBase G.nextPerm (G.next e') := by
      rw [← hpow, cycleBase_pow]
    rw [hpow, hseg] at hw
    refine hbe.symm ▸ ⟨hb, hr', z - w, ?_⟩
    simp only [cuspPos] at hz ⊢
    rw [sub_smul]
    linarith
  by_cases hfold : g.growth * t < g.growth * D.h c - D.h (D.cuspMap c)
  · -- both sides are folded onto each other
    obtain ⟨hδ, -, -⟩ := sum_parts hc
    have hne : D.forth c ≠ [] := fun h => by
      rw [h] at hδ
      simp only [List.map_nil, List.sum_nil] at hδ
      linarith [mul_nonneg hgr.le ht₀]
    obtain ⟨p', q', P', Q', hp', hq', hP', hQ', hPQ⟩ :=
      exists_image_fold hc hc' he (mul_nonneg hgr.le ht₀) hfold.le hne
    rw [mul_div_cancel_left₀ _ hgr.ne'] at hp'
    have hq'' := key hc' he _ hq'
    rw [show D.h c' + D.h c - (g.growth * (D.h c' + D.h c) - g.growth * t) / g.growth = t by
      field_simp; ring] at hq''
    exact .trans _ _ _ (related_of_isAt hp hq'' hP hQ')
      (.trans _ _ _ (.symm _ _ hPQ) (related_of_isAt hp' hq hP' hQ))
  · -- both sides go to the sides of the image cusp
    rw [not_lt] at hfold
    have hT₀ : 0 ≤ g.growth * t - (g.growth * D.h c - D.h (D.cuspMap c)) := sub_nonneg.2 hfold
    set y := g.growth * t - (g.growth * D.h c - D.h (D.cuspMap c)) with hy
    have hyle : y ≤ D.h (D.cuspMap c) := by
      have := mul_le_mul_of_nonneg_left ht₁ hgr.le
      linarith
    have hπ := D.bijOn_cuspMap.mapsTo hc
    have hπ' := D.bijOn_cuspMap.mapsTo hc'
    obtain ⟨p₁, q₁, hp₁, hq₁, h₁⟩ := exists_image_rest hc hT₀ (by
      linarith [D.h_pos _ (D.bijOn_cuspMap.mapsTo (D.segLen_spec c hc).2.1)])
    obtain ⟨p₂, q₂, hp₂, hq₂, h₂⟩ := exists_image_rest hc'
      (y := D.h (D.cuspMap c') + D.h (D.cuspMap c) - y)
      (by linarith [D.h_pos _ hπ']) (by rw [he]; linarith)
    rw [show (g.growth * D.h c - D.h (D.cuspMap c) + y) / g.growth = t by
      rw [hy, add_sub_cancel, mul_div_cancel_left₀ _ hgr.ne']] at hp₁
    have hp₂' := key hc' he _ hp₂
    rw [show D.h c' + D.h c - (g.growth * D.h c' - D.h (D.cuspMap c') +
        (D.h (D.cuspMap c') + D.h (D.cuspMap c) - y)) / g.growth = t by
      rw [hy]; field_simp; ring] at hp₂'
    have hnext : G.next^[D.segLen (D.cuspMap c')] (D.cuspMap c') = D.cuspMap c := by
      rw [← D.cuspMap_next c' hc', he]
    have hq₂' := key hπ' hnext _ hq₂
    rw [sub_sub_cancel] at hq₂'
    have hrel := along_rel_pair hπ hT₀ hyle hq₂' hq₁
    refine .trans _ _ _ (related_of_isAt hp hp₂' hP h₂) (.trans _ _ _ (.rel _ _ ?_)
      (related_of_isAt hp₁ hq h₁ hQ))
    exact .long _ _ _ _ hq₂'.2.1 hq₁.2.1 hrel

/-- Glued points of the long sides have glued images. -/
theorem related_of_along_rel {p q : G.Dart × ℝ} (hp : p.2 ∈ Set.Icc 0 (D.w p.1))
    (hq : q.2 ∈ Set.Icc 0 (D.w q.1)) (h : D.along.Rel p q) {P Q : RectPoint G}
    (hP : D.rectangles.IsImage (p.1, p.2, 0) P) (hQ : D.rectangles.IsImage (q.1, q.2, 0) Q) :
    D.rectangles.Related P Q := by
  refine along_induction (S := fun p q => ∀ P Q, D.rectangles.IsImage (p.1, p.2, 0) P →
      D.rectangles.IsImage (q.1, q.2, 0) Q → D.rectangles.Related P Q)
    (fun d t _ P Q hP hQ => related_images hP hQ)
    (fun p q h P Q hP hQ => .symm _ _ (h Q P hQ hP)) (fun p q r hq h h' P R hP hR => ?_)
    (fun d P Q hP hQ => related_corner hP hQ)
    (fun c t p q hc ht₀ ht₁ hp hq P Q hP hQ => related_pair hc ht₀ ht₁ hp hq hP hQ) hp hq h P Q
    hP hQ
  obtain ⟨M, hM⟩ := exists_isImage (D := D) hq
  exact .trans _ _ _ (h P M hP hM) (h' M R hM hR)

/-- Punctures of boundary cycles go to punctures of boundary cycles. -/
theorem exists_along_zero (ht : t ∈ Set.Icc 0 (D.w d)) (h : D.along.height d t = 0)
    {P : RectPoint G} (hP : D.rectangles.IsImage (d, t, 0) P) :
    ∃ d' t', t' ∈ Set.Icc 0 (D.w d') ∧ D.along.height d' t' = 0 ∧
      D.rectangles.Related P (d', t', 0) := by
  obtain ⟨c, hc, hat⟩ := exists_cusp_of_along_eq_zero ht h
  have hπ := D.bijOn_cuspMap.mapsTo hc
  have hh := D.h_pos _ hπ
  obtain ⟨p, q, hp, hq, himg⟩ := exists_image_rest hc hh.le (by
    linarith [D.h_pos _ (D.bijOn_cuspMap.mapsTo (D.segLen_spec c hc).2.1)])
  rw [sub_add_cancel, mul_div_cancel_left₀ _ D.growth_pos.ne'] at hp
  refine ⟨q.1, q.2, hq.2.1, ?_, related_of_isAt hat hp hP himg⟩
  rw [along_height_of_isAt hπ (abs_of_pos hh).le hq, abs_of_pos hh, sub_self]

end FatMap.GluingData

end FatGraph

end Surface

end
