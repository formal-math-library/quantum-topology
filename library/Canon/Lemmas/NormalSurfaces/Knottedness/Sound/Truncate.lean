/-
Useful after truncating opened bridges implies useful.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.TruncateSectors

/-!
# Truncation keeps uselessness

A walk that is null in an opened complex gives one in the truncated complex with as many crossings
of marks. If that one is trivial, so is the first: a seam is a piece of the line of marks through
the vertex whose corner it cuts off, so slides along the lines and the vertices of three marks
come back to the old complex.

## Main results

* `PatternedComplex.IsOpenedStage.isPiUseful_of_truncateSeamed`: useful after the truncation of
  the opened bridges, so is the complex.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge) (hF : C.HasSeparateFans)
include hC hE hF

/-- The slide past a vertex from a seam. -/
theorem slide_seam {u v : C.TruncDart C.openBridge} (hu : ∀ x, u ≠ .old x)
    (h : (C.truncateSeamed hE).Sector (seamDart hE u) (seamDart hE v)) :
    C.Slide (slideDart u)
      ((slidePre u)⁻¹ * (seamCorner u * (seamCorner (truncNext hE (truncFlip v)))⁻¹) *
        slidePre (truncFlip v))
      (slideDart (truncFlip v))
      (slidePost (truncFlip v) * (seamCorner v * (seamCorner (truncNext hE (truncFlip u)))⁻¹) *
        (slidePost u)⁻¹) := by
  rcases u with x | e | e | e
  · exact absurd rfl (hu x)
  · simpa [seamDart_mark, truncSeamMark] using h.1
  · rcases hC.sector_across hE hF h with ⟨hs, hv⟩ | ⟨hs, hlast, hv⟩
    · obtain rfl := (seamDart hE).injective hv
      have hl : C.chainLast (C.edgeStep e.1) = C.chainLast e.1 :=
        chainLast_edgeStep (kind_of_openBridge e.2) (hC.openBridge_iff_reaches.1 e.2).2.2
      simp only [truncFlip, truncNext, slideDart, slidePre, slidePost, seamCorner, C.flip_flip, hl]
      convert Slide.refl (C := C) (C.boundaryMate (C.rot (C.rot (C.chainLast e.1)))) using 1 <;>
        group
    · obtain rfl := (seamDart hE).injective hv
      have hm := hC.mark_rot_rot_chainLast hF e.2
      rw [hlast] at hm
      have hb : ¬ C.openBridge (C.rot (C.rot (C.edgeStep e.1))) = true := fun h => by
        have := kind_of_openBridge h
        rw [(hC.marksOnSeams _ hm).1] at this
        exact RegionKind.noConfusion this
      have hfl : truncFlip (E := C.openBridge) (.old (C.rot (C.rot (C.edgeStep e.1)))) =
          .old (C.flip (C.rot (C.rot (C.edgeStep e.1)))) := dif_neg hb
      rw [hfl, seamCorner_next_old, C.next_flip, C.rot_rot_rot]
      simp only [truncFlip, truncNext, slideDart, slidePre, slidePost, seamCorner,
        hC.boundaryMate_of_mark hm, hlast]
      convert Slide.refl (C := C) (C.flip (C.rot (C.rot (C.edgeStep e.1)))) using 1 <;>
        group
  · rcases hC.sector_back hE hF h with ⟨hg, hv⟩ | ⟨hg, hv⟩
    · obtain rfl := (seamDart hE).injective hv
      have hl : C.chainLast (C.glue (C.flip e.1)) = C.chainLast e.1 := by
        rw [← chainLast_edgeStep (kind_of_openBridge hg)
          (hC.openBridge_iff_reaches.1 hg).2.2, edgeStep_glue_flip]
      simp only [truncFlip, truncNext, slideDart, slidePre, slidePost, seamCorner, C.flip_flip, hl]
      convert Slide.refl (C := C) (C.rot (C.rot (C.chainLast e.1))) using 1 <;> group
    · obtain rfl := (seamDart hE).injective hv
      have hef := hC.openBridge_flip e.2
      have hr := (hC.openBridge_iff_reaches.1 hef).2.2
      have hk : C.kind (C.edgeStep (C.flip e.1)) ≠ .glued := fun hk => hg
        (hC.openBridge_of_glued ((C.kind_glue _).trans (kind_of_openBridge hef)) hk
          (reachesBoundary_glue hr))
      have hm : C.edgeStep (C.flip e.1) = C.boundaryMate (C.chainLast e.1) := by
        rw [← chainLast_glue (kind_of_openBridge e.2) (hC.openBridge_iff_reaches.1 e.2).2.2,
          hC.chainLast_glue_eq_flip e.2, ← chainLast_edgeStep (kind_of_openBridge hef) hr,
          chainLast_of_ne hk]
      obtain ⟨hs₁, hs₂, hne, hturn⟩ := hC.sectors_end hF e.2
      have hs := Slide.vertex hs₁ hs₂ hne
      rw [hturn, hC.boundaryMate_of_mark hs₁.2.1, turn_apply,
        hC.boundaryMate_of_mark hs₁.2.1] at hs
      have hb : ¬ C.openBridge (C.next (C.edgeStep (C.flip e.1))) = true := fun h => by
        have h₁ := kind_of_openBridge h
        rw [next_apply, C.kind_next] at h₁
        exact hk h₁
      have hfl : truncFlip (E := C.openBridge) (.old (C.next (C.edgeStep (C.flip e.1)))) =
          .old (C.flip (C.next (C.edgeStep (C.flip e.1)))) := dif_neg hb
      rw [hfl, seamCorner_next_old, hm]
      simp only [truncFlip, truncNext, slideDart, slidePre, slidePost, seamCorner, C.flip_flip]
      convert hs using 1 <;> group

/-- The slide past a vertex. -/
theorem slide_vertex {u v : C.TruncDart C.openBridge}
    (h₁ : (C.truncateSeamed hE).Sector (seamDart hE u) (seamDart hE v))
    (h₂ : (C.truncateSeamed hE).Sector (seamDart hE v) (seamDart hE u))
    (hne : seamDart hE u ≠ seamDart hE v) :
    C.Slide (slideDart u)
      ((slidePre u)⁻¹ * (seamCorner u * (seamCorner (truncNext hE (truncFlip v)))⁻¹) *
        slidePre (truncFlip v))
      (slideDart (truncFlip v))
      (slidePost (truncFlip v) * (seamCorner v * (seamCorner (truncNext hE (truncFlip u)))⁻¹) *
        (slidePost u)⁻¹) := by
  by_cases hu : ∀ x, u ≠ .old x
  · exact hC.slide_seam hE hF hu h₁
  push Not at hu
  obtain ⟨x, rfl⟩ := hu
  by_cases hv : ∀ y, v ≠ .old y
  · have hmu : truncSeamMark (.old x : C.TruncDart C.openBridge) = true := by
      rw [← seamDart_mark hE]; exact h₁.1
    have hmv : truncSeamMark v = true := by rw [← seamDart_mark hE]; exact h₁.2.1
    obtain ⟨-, eu, pu, qu⟩ := hC.boundaryMate_seamDart hE hmu
    obtain ⟨-, ev, pv, qv⟩ := hC.boundaryMate_seamDart hE hmv
    have := (hC.slide_seam hE hF hv h₂).reverse.symm
    simp only [eu, boundaryMate_boundaryMate] at this
    rw [pu, qu] at this
    rw [ev, pv, qv]
    simpa [mul_assoc] using this
  push Not at hv
  obtain ⟨y, rfl⟩ := hv
  obtain ⟨hxy, hx⟩ := hC.sector_old hE h₁
  obtain ⟨hyx, hy⟩ := hC.sector_old hE h₂
  have hmu : truncSeamMark (.old x : C.TruncDart C.openBridge) = true := hxy.1
  have hmv : truncSeamMark (.old y : C.TruncDart C.openBridge) = true := hxy.2.1
  obtain ⟨mu, -⟩ := hC.boundaryMate_seamDart hE hmu
  obtain ⟨mv, ev, pv, qv⟩ := hC.boundaryMate_seamDart hE hmv
  rw [turn_apply, mu, seamDart_next] at hx
  rw [turn_apply, mv, seamDart_next] at hy
  rw [(seamDart hE).injective hx, (seamDart hE).injective hy, ev, pv, qv]
  have hs := Slide.vertex hxy hyx fun e => hne (by rw [e])
  simpa [slideDart, slidePre, slidePost, seamCorner] using hs

/-- **Slides come back** to the old complex. -/
theorem slide_slideDart {y y' : Fin (C.truncateSeamed hE).size}
    {a b : (C.truncateSeamed hE).FacePi} (h : (C.truncateSeamed hE).Slide y a y' b) :
    (C.truncateSeamed hE).mark y = (C.truncateSeamed hE).mark y' ∧
      ((C.truncateSeamed hE).mark y = true →
        C.Slide (slideDart ((seamDart hE).symm y))
          ((slidePre ((seamDart hE).symm y))⁻¹ * hC.seamFace hE a *
            slidePre ((seamDart hE).symm y'))
          (slideDart ((seamDart hE).symm y'))
          (slidePost ((seamDart hE).symm y') * hC.seamFace hE b *
            (slidePost ((seamDart hE).symm y))⁻¹)) := by
  induction h with
  | refl d =>
    refine ⟨rfl, fun _ => ?_⟩
    simpa using Slide.refl (C := C) (slideDart ((seamDart hE).symm d))
  | @vertex d x hdx hxd hne =>
    obtain ⟨u, rfl⟩ := (seamDart hE).surjective d
    obtain ⟨v, rfl⟩ := (seamDart hE).surjective x
    refine ⟨by rw [mark_boundaryMate, hdx.1, hdx.2.1], fun _ => ?_⟩
    have hu : truncSeamMark u = true := by rw [← seamDart_mark hE]; exact hdx.1
    have hv : truncSeamMark v = true := by rw [← seamDart_mark hE]; exact hdx.2.1
    rw [turn_apply (seamDart hE v), turn_apply (seamDart hE u),
      (hC.boundaryMate_seamDart hE hu).1, (hC.boundaryMate_seamDart hE hv).1, seamDart_next,
      seamDart_next]
    simp only [map_mul, map_inv, seamFace_faceCorner, symm_apply_apply]
    exact hC.slide_vertex hE hF hdx hxd hne
  | @reverse d d' a b _ ih =>
    obtain ⟨hm, ih⟩ := ih
    refine ⟨by rw [mark_boundaryMate, mark_boundaryMate, hm], fun hd => ?_⟩
    rw [mark_boundaryMate] at hd
    obtain ⟨u, rfl⟩ := (seamDart hE).surjective d
    obtain ⟨v, rfl⟩ := (seamDart hE).surjective d'
    have hu : truncSeamMark u = true := by rw [← seamDart_mark hE]; exact hd
    have hv : truncSeamMark v = true := by rw [← seamDart_mark hE, ← hm]; exact hd
    obtain ⟨mu, eu, pu, qu⟩ := hC.boundaryMate_seamDart hE hu
    obtain ⟨mv, ev, pv, qv⟩ := hC.boundaryMate_seamDart hE hv
    have := (ih hd).reverse
    simp only [symm_apply_apply, mu, mv, eu, ev, pu, pv, qu, qv, map_inv] at this ⊢
    simpa [mul_assoc] using this
  | symm _ ih =>
    refine ⟨ih.1.symm, fun hd => ?_⟩
    simpa [mul_assoc] using (ih.2 (ih.1.trans hd)).symm
  | trans _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hd => ?_⟩
    have := (ih.2 hd).trans (ih'.2 (ih.1.symm.trans hd))
    simpa [mul_assoc] using this

/-- A slide between old crossings is one of the old complex. -/
theorem slide_old {x x' : Fin C.size} {a b : (C.truncateSeamed hE).FacePi}
    (h : (C.truncateSeamed hE).Slide (seamDart hE (.old x)) a (seamDart hE (.old x')) b)
    (hx : C.mark x = true) : C.Slide x (hC.seamFace hE a) x' (hC.seamFace hE b) := by
  have := (hC.slide_slideDart hE hF h).2 (by rw [seamDart_mark]; exact hx)
  simpa [slideDart, slidePre, slidePost] using this

omit hF in
/-- **A mark of the truncated walk** is the old one of a mark of the walk. -/
theorem exists_of_flatMap_eq {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d ≠ .glued)
    {A B : List (Fin (C.truncateSeamed hE).size)} {y : Fin (C.truncateSeamed hE).size}
    (h : l.flatMap (truncPath hE) = A ++ y :: B) (hy : (C.truncateSeamed hE).mark y = true) :
    ∃ A₀ d B₀, l = A₀ ++ d :: B₀ ∧ C.mark d = true ∧ A = A₀.flatMap (truncPath hE) ∧
      y = seamDart hE (.old d) ∧ B = B₀.flatMap (truncPath hE) := by
  induction l generalizing A with
  | nil => simp at h
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨r, rfl, hr⟩ | ⟨r, hr, hr'⟩
    · obtain ⟨A₀, d', B₀, rfl, hd', rfl, rfl, rfl⟩ := ih hl.2 hr
      exact ⟨d :: A₀, d', B₀, rfl, hd', List.flatMap_cons.symm, rfl, rfl⟩
    · cases r with
      | nil =>
        rw [List.append_nil] at hr
        obtain ⟨A₀, d', B₀, rfl, hd', hA, rfl, rfl⟩ := ih hl.2 (A := []) hr'.symm
        exact ⟨d :: A₀, d', B₀, rfl, hd', by rw [List.flatMap_cons, ← hA, List.append_nil, hr],
          rfl, rfl⟩
      | cons y' r =>
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hr'
        obtain ⟨rfl, hd, hsingle⟩ := hC.mark_truncPath hE hl.1 (by rw [hr]; simp) hy
        rw [hsingle] at hr
        have hA : A = [] ∧ r = [] := by
          rcases A with _ | ⟨a, A⟩
          · simpa using hr
          · simp at hr
        obtain ⟨rfl, rfl⟩ := hA
        exact ⟨[], d, l, rfl, hd, rfl, rfl, by simp⟩

omit hF in
/-- A marked dart begins a rotation of both walks. -/
theorem exists_rotate_of_flatMap {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d ≠ .glued) {n : ℕ}
    {y : Fin (C.truncateSeamed hE).size} {R : List (Fin (C.truncateSeamed hE).size)}
    (h : (l.flatMap (truncPath hE)).rotate n = y :: R)
    (hy : (C.truncateSeamed hE).mark y = true) :
    ∃ k d R₀, l.rotate k = d :: R₀ ∧ C.mark d = true ∧ y = seamDart hE (.old d) ∧
      R = R₀.flatMap (truncPath hE) := by
  obtain ⟨L₁, L₂, hL, rfl⟩ := exists_of_rotate h
  obtain ⟨A₀, d, B₀, rfl, hd, rfl, rfl, rfl⟩ := hC.exists_of_flatMap_eq hE hl hL hy
  exact ⟨A₀.length, d, B₀ ++ A₀, by rw [List.rotate_append_length_eq]; rfl, hd, rfl,
    List.flatMap_append.symm⟩

omit hC hF in
/-- The unmarked pieces of the truncated walk come from unmarked pieces of the walk. -/
theorem mark_eq_false_of_flatMap {s : List (Fin C.size)}
    (h : ∀ y ∈ s.flatMap (truncPath hE), (C.truncateSeamed hE).mark y = false) {d : Fin C.size}
    (hd : d ∈ s) : C.mark d = false := by
  have := h _ (List.mem_flatMap.2 ⟨d, hd, List.mem_cons_self ..⟩)
  rwa [seamDart_mark] at this

/-- The marks round a vertex of three are old ones. -/
theorem exists_old_of_sectors {x : Fin 3 → Fin (C.truncateSeamed hE).size}
    (hx : Function.Injective x)
    (h : (∀ i, (C.truncateSeamed hE).Sector (x i) (x (i + 1))) ∨
      ∀ i, (C.truncateSeamed hE).Sector (x (i + 1)) (x i)) (i : Fin 3) :
    ∃ z, x i = seamDart hE (.old z) := by
  by_contra hno
  obtain ⟨u, hu⟩ := (seamDart hE).surjective (x i)
  have hu' : ∀ z, u ≠ .old z := fun z e => hno ⟨z, by rw [← hu, e]⟩
  have h3 : ∀ j : Fin 3, j + 1 + 1 + 1 = j := by decide
  have h2 : ∀ j : Fin 3, j + 1 + 1 ≠ j := by decide
  have h1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  rcases h with h | h
  · have h₁ := h i
    rw [← hu] at h₁
    have := hC.eq_of_sector_seam hE hF hu' h₁ (h (i + 1))
    rw [hu] at this
    exact absurd (hx this) (h2 i)
  · have h₁ := h (i + 1 + 1)
    rw [h3, ← hu] at h₁
    have := hC.eq_of_sector_seam hE hF hu' h₁ (h (i + 1))
    rw [hu] at this
    exact absurd (hx this) (h1 i)

/-- **Trivial after truncation is trivial**. -/
theorem isTrivialWalk_of_truncPath {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d ≠ .glued)
    (h : (C.truncateSeamed hE).IsTrivialWalk (l.flatMap (truncPath hE))) : C.IsTrivialWalk l := by
  have hrot : ∀ {k : ℕ} {L : List (Fin C.size)}, l.rotate k = L → ∀ d ∈ L, C.kind d ≠ .glued :=
    fun e d hd => hl d (List.mem_rotate.1 (e ▸ hd))
  cases h with
  | null hm hv =>
    refine .null (fun d hd => mark_eq_false_of_flatMap hE hm hd) ?_
    rw [← hC.seamFace_faceValue hE hl, hv, map_one]
  | @line n d x s t a b he hd hx hst hsl hb ha =>
    rw [List.cons_append] at he
    obtain ⟨k, d, R, hk, hdm, rfl, hR⟩ := hC.exists_rotate_of_flatMap hE hl he hd
    have hLk := hrot hk
    rw [List.forall_mem_cons] at hLk
    obtain ⟨s, z, t, rfl, hzm, rfl, hxz, rfl⟩ :=
      hC.exists_of_flatMap_eq hE hLk.2 hR.symm (by rw [mark_boundaryMate]; exact hx)
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at hLk
    obtain ⟨-, hs, -, ht⟩ := hLk
    have hzm' : C.mark (C.boundaryMate z) = true := by rw [mark_boundaryMate]; exact hzm
    obtain ⟨mz, ez, -⟩ := hC.boundaryMate_seamDart hE
      (u := .old z) (show truncSeamMark (.old z) = true from hzm)
    have hxo : x = seamDart hE (.old (C.boundaryMate z)) := by
      rw [← boundaryMate_boundaryMate x, hxz, mz]
      have hb : ¬ C.openBridge z = true := fun h => by
        simpa [(hC.marksOnSeams z hzm).1] using kind_of_openBridge h
      simp [truncFlip, hb, hC.boundaryMate_of_mark hzm]
    subst hxo
    simp only [List.mem_append, or_imp, forall_and] at hst
    refine .line k (s := s) (t := t) (x := C.boundaryMate z) ?_ hdm hzm'
      (fun e he => (List.mem_append.1 he).elim (mark_eq_false_of_flatMap hE hst.1)
        (mark_eq_false_of_flatMap hE hst.2))
      (hC.slide_old hE hF hsl hdm) ?_ ?_
    · rw [boundaryMate_boundaryMate, hk]
      simp
    · rw [← hC.seamFace_faceValue hE hs, ← map_mul, hb, map_one]
    · rw [← hC.seamFace_faceValue hE ht, ← map_mul, ha, map_one]
  | @tripod n d x s a b he hd hs hx hsec =>
    have he' : (l.flatMap (truncPath hE)).rotate n =
        d 0 :: (s 0 ++ d 1 :: (s 1 ++ d 2 :: s 2)) := by simpa using he
    obtain ⟨k, d₀, R, hk, hd₀, e₀, hR⟩ := hC.exists_rotate_of_flatMap hE hl he' (hd 0)
    have hLk := hrot hk
    rw [List.forall_mem_cons] at hLk
    obtain ⟨s₀, d₁, R₁, rfl, hd₁, es₀, e₁, hR₁⟩ :=
      hC.exists_of_flatMap_eq hE hLk.2 hR.symm (hd 1)
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at hLk
    obtain ⟨-, hk₀, -, hkR⟩ := hLk
    obtain ⟨s₁, d₂, s₂, rfl, hd₂, es₁, e₂, es₂⟩ :=
      hC.exists_of_flatMap_eq hE hkR hR₁.symm (hd 2)
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at hkR
    let d' : Fin 3 → Fin C.size := ![d₀, d₁, d₂]
    let s' : Fin 3 → List (Fin C.size) := ![s₀, s₁, s₂]
    have hd' : ∀ i, C.mark (d' i) = true ∧ d i = seamDart hE (.old (d' i)) := by
      intro i; fin_cases i
      exacts [⟨hd₀, e₀⟩, ⟨hd₁, e₁⟩, ⟨hd₂, e₂⟩]
    have hs' : ∀ i, s i = (s' i).flatMap (truncPath hE) ∧
        ∀ e ∈ s' i, C.kind e ≠ .glued := by
      intro i; fin_cases i
      exacts [⟨es₀, hk₀⟩, ⟨es₁, hkR.1⟩, ⟨es₂, hkR.2.2⟩]
    -- the vertices of three marks are old ones
    have hold := hC.exists_old_of_sectors hE hF hx
      (hsec.imp (fun h i => (h i).1) fun h i => (h i).1)
    choose z hz using hold
    have hzinj : Function.Injective z := fun i j e => hx (by rw [hz, hz, e])
    have hv : ∀ i, hC.seamFace hE ((C.truncateSeamed hE).faceValue (s i)) = C.faceValue (s' i) :=
      fun i => by rw [(hs' i).1, hC.seamFace_faceValue hE (hs' i).2]
    refine .tripod k d' z s' (fun i => hC.seamFace hE (a i)) (fun i => hC.seamFace hE (b i))
      (by rw [hk]; simp [d', s']) (fun i => (hd' i).1)
      (fun i e he => mark_eq_false_of_flatMap hE (by rw [← (hs' i).1]; exact hs i) he)
      hzinj ?_
    rcases hsec with hsec | hsec
    · refine Or.inl fun i => ?_
      obtain ⟨h₁, h₂, h₃⟩ := hsec i
      rw [hz, hz] at h₁
      rw [(hd' i).2, hz] at h₂
      obtain ⟨hsect, hturn⟩ := hC.sector_old hE h₁
      refine ⟨hsect, hC.slide_old hE hF h₂ (hd' i).1, ?_⟩
      have := congrArg (hC.seamFace hE) h₃
      simpa [hv, hz, hturn, seamCorner] using this
    · refine Or.inr fun i => ?_
      obtain ⟨h₁, h₂, h₃⟩ := hsec i
      rw [hz, hz] at h₁
      obtain ⟨hsect, hturn⟩ := hC.sector_old hE h₁
      obtain ⟨mz, -⟩ := hC.boundaryMate_seamDart hE (u := .old (z i))
        (show truncSeamMark (.old (z i)) = true from hsect.2.1)
      have hb : ¬ C.openBridge (z i) = true := fun h => by
        simpa [(hC.marksOnSeams _ hsect.2.1).1] using kind_of_openBridge h
      rw [show truncFlip (E := C.openBridge) (.old (z i)) = .old (C.flip (z i)) from dif_neg hb,
        ← hC.boundaryMate_of_mark hsect.2.1] at mz
      rw [(hd' i).2, hz, mz] at h₂
      refine ⟨hsect, hC.slide_old hE hF h₂ (hd' i).1, ?_⟩
      have := congrArg (hC.seamFace hE) h₃
      simpa [hv, hz, hturn, seamCorner] using this

/-- **Useful after truncation, useful before**: when the fans of the opened bridges end at corners
with one glued region and the truncated complex is useful for the fundamental group, so is the
opened one. -/
theorem isPiUseful_of_truncateSeamed (h : (C.truncateSeamed hE).IsPiUseful) : C.IsPiUseful := by
  intro l hl h3 hv
  have hk : ∀ d ∈ l, C.kind d ≠ .glued := fun d hd => by
    rw [hl.1 d hd]; exact RegionKind.noConfusion
  refine hC.isTrivialWalk_of_truncPath hE hF hk (h _ (hC.isWalk_truncPath hE hl) ?_
    (hC.piValue_truncPath hE hF hk hv))
  rw [hC.countP_truncPath hE hk]
  exact h3

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
