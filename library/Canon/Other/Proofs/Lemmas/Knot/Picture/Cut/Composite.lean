import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.GluedPlaces

/-!
# The piece of a refined region

Filling holes of a region with their pieces gives the piece of the refined region: its pairing is
that of the composite code, and its circles are those of the parts and one for each loop closed up
on gluing.

## Main results

* `Link.IsRefinedPiece.isPiece_comp`
-/

noncomputable section

open Set Function Sum

namespace Canon

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

namespace Link

lemma IsHoleList.mem_image {L : Link} {k : ℕ} {e : Fin k → PictureEnd} :
    ∀ {H : PictureHole}, L.IsHoleList H e → ∀ j, ∃ i, (e j).1 ∈ range (L.curve i)
  | .disc _ _, h, j => let ⟨i, s, hs, _⟩ := h.1 j; ⟨i, s, hs⟩
  | .crossing _, ⟨hk, u, w, _, _, _, _, _, _, _, he⟩, j => by
    rw [he j]
    generalize Fin.cast hk j = t
    fin_cases t <;> first | exact ⟨w.1, w.2, rfl⟩ | exact ⟨u.1, u.2, rfl⟩

variable (L : Link)

/-- The components through the places of a set. -/
def loopCircle (hole' : ∀ i j, Fin (k' i j) → PictureEnd) (hole : ∀ i, Fin (k i) → PictureEnd)
    (rim : Fin l → PictureEnd) (S : Finset (ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ (i) (_ : ∃ z ∈ S, (glueEnd hole' hole rim z).1 ∈ range (L.curve i)), range (L.curve i)

/-- The circles of a refined piece: those of the parts and the loops closed up on gluing. -/
def refinedCircle {A : ArcCode k l} {E : ∀ i, ArcCode (k' i) (k i)}
    (hole' : ∀ i j, Fin (k' i j) → PictureEnd) (hole : ∀ i, Fin (k i) → PictureEnd)
    (rim : Fin l → PictureEnd)
    (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (circle' : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) :
    Fin A.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
        {S // S ∈ A.loops fun i => (E i).arc} → Set (EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim circle (Sum.elim (fun p => circle' p.1 p.2) fun S =>
    L.loopCircle hole' hole rim S.1)

namespace IsRefinedPiece

variable {L} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {H' : ∀ i, Fin (d' i) → PictureHole} {E : ∀ i, ArcCode (k' i) (k i)}
  {hole' : ∀ i j, Fin (k' i j) → PictureEnd}
  {circle' : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  (h : L.IsRefinedPiece R A hole rim circle H' E hole' circle')

include h

/-- The points on the rims of filled discs lie in the refined region. -/
theorem rim_mem {i : Fin d} {c : ℝ × ℝ} {r : ℝ} (hH : R.hole i = .disc c r)
    (hp : L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc) (j : Fin (k i)) :
    ((hole i j).1 0, (hole i j).1 1) ∈ (R.refine H').interior :=
  roundDisc_diff_subset_refine h.isPiece.proper h.refines hH
    ⟨hp.isRimList.mem_roundDisc j, fun hmem =>
      let ⟨a, ha⟩ := mem_iUnion.1 hmem
      hp.isRimList.notMem_openRoundDisc j (hp.proper.subset a ha)⟩

theorem remaining_notMem (a : ArcCode.Remaining l fun i => Σ j, Fin (k' i j)) :
    ((glueEnd hole' hole rim (ArcCode.remainingIncl k a)).1 0,
      (glueEnd hole' hole rim (ArcCode.remainingIncl k a)).1 1) ∉ (R.refine H').interior := by
  intro hmem
  obtain ⟨i, c, r, j, -, -, hcase⟩ := h.place_of_mem hmem
  rcases a with ⟨i', x⟩ | o <;> simp [ArcCode.remainingIncl] at hcase
  obtain ⟨rfl, hh⟩ := hcase
  simp at hh

/-- A remaining place where a strand sets off is related to a moving one with the same end. -/
theorem exists_moving_start (a : ArcCode.Remaining l fun i => Σ j, Fin (k' i j)) :
    ∃ z, h.IsMoving z ∧
      glueEnd hole' hole rim z = glueEnd hole' hole rim (ArcCode.remainingIncl k a) ∧
      A.glueSetoid (fun i => (E i).arc) (ArcCode.remainingIncl k a) z := by
  rcases a with ⟨i, j, x⟩ | o
  · rcases h.refines i with hp | ⟨hk, -⟩
    · refine ⟨_, fun i' p hi => ?_, rfl, .refl _⟩
      simp [ArcCode.remainingIncl] at hi
      obtain ⟨rfl, -⟩ := hi
      exact hp
    · refine ⟨inr (inl ⟨i, Fin.cast (hk.card_eq j) x⟩), fun i' p hi => by simp at hi, ?_, ?_⟩
      · simp [glueEnd, setsOff, ArcCode.remainingIncl, hk.end_eq]
      · refine .trans _ (inl ⟨i, inr (Fin.cast (hk.card_eq j) x)⟩) _ (.rel _ _ (.inl ?_))
          (.rel _ _ (.inr rfl))
        simp [ArcCode.glueArc, ArcCode.remainingIncl, hk.arc_eq]
  · exact ⟨_, fun i p hi => by simp [ArcCode.remainingIncl] at hi, rfl, .refl _⟩

/-- A moving place outside the refined region is related to a remaining one with the same end. -/
theorem exists_remaining_end {w} (hw : h.IsMoving w)
    (hout : ((glueEnd hole' hole rim w).1 0, (glueEnd hole' hole rim w).1 1) ∉
      (R.refine H').interior) :
    ∃ b, glueEnd hole' hole rim (ArcCode.remainingIncl k b) = glueEnd hole' hole rim w ∧
      A.glueSetoid (fun i => (E i).arc) w (ArcCode.remainingIncl k b) := by
  rcases w with ⟨i, a | j⟩ | ⟨i, j⟩ | o
  · exact ⟨inl ⟨i, a⟩, rfl, .refl _⟩
  · obtain ⟨c, r, hH, hp⟩ := hw i (inr j) rfl
    exact absurd (h.rim_mem hH hp j) hout
  · rcases h.refines i with ⟨c, r, hH, hp⟩ | ⟨hk, -⟩
    · exact absurd (h.rim_mem hH hp j) hout
    · have hd : 0 < d' i := by rw [hk.eq_one]; exact one_pos
      set x : Fin (k' i ⟨0, hd⟩) := Fin.cast (hk.card_eq _).symm j
      refine ⟨inl ⟨i, ⟨⟨0, hd⟩, x⟩⟩, ?_, ?_⟩
      · simp [glueEnd, setsOff, ArcCode.remainingIncl, hk.end_eq, x]
      · refine .trans _ (inl ⟨i, inr j⟩) _ (.rel _ _ (.inr rfl))
          (.symm _ _ (.rel _ _ (.inl ?_)))
        simp [ArcCode.glueArc, ArcCode.remainingIncl, hk.arc_eq, x]
  · exact ⟨inr o, rfl, .refl _⟩

/-- The two ends of a step are on one component. -/
theorem exists_mem_range_step (z : ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j)) :
    ∃ i, (glueEnd hole' hole rim z).1 ∈ range (L.curve i) ∧
      (glueEnd hole' hole rim (A.glueArc (fun i => (E i).arc) z)).1 ∈ range (L.curve i) := by
  have key : ∀ z, h.IsMoving z → (glueEnd hole' hole rim z).2 = true →
      ∃ i, (glueEnd hole' hole rim z).1 ∈ range (L.curve i) ∧
        (glueEnd hole' hole rim (A.glueArc (fun i => (E i).arc) z)).1 ∈ range (L.curve i) :=
    fun z hz hflag => by
      obtain ⟨W, -, ⟨i, s, δ, -, h₁, h₂, -⟩, -⟩ := h.exists_run hz hflag
      exact ⟨i, ⟨s, h₁⟩, ⟨s + δ, h₂⟩⟩
  by_cases hz : h.IsMoving z
  · by_cases hflag : (glueEnd hole' hole rim z).2 = true
    · exact key z hz hflag
    · obtain ⟨i, h₁, h₂⟩ := key _ (h.isMoving_glueArc hz)
        (by rw [h.glueEnd_glueArc_flag]; simpa using hflag)
      rw [A.glueArc_involutive (fun i => (E i).arc_arc) z] at h₂
      exact ⟨i, h₂, h₁⟩
  · rcases z with ⟨i, p⟩ | x
    · rcases h.refines i with hp | ⟨hk, -⟩
      · exact absurd (fun i' p' hi => by
          obtain ⟨rfl, -⟩ : i = i' ∧ HEq p p' := by simpa using hi
          exact hp) hz
      · rcases p with ⟨j, x⟩ | o
        · obtain ⟨m, hm⟩ := (h.isPiece.isHoleList i).mem_image (Fin.cast (hk.card_eq j) x)
          refine ⟨m, ?_, ?_⟩
          · simpa [glueEnd, setsOff, hk.end_eq] using hm
          · simpa [glueEnd, setsOff, ArcCode.glueArc, hk.arc_eq] using hm
        · obtain ⟨m, hm⟩ := (h.isPiece.isHoleList i).mem_image o
          have hd : 0 < d' i := by rw [hk.eq_one]; exact one_pos
          have he : (E i).arc (inl ⟨⟨0, hd⟩, Fin.cast (hk.card_eq _).symm o⟩) = inr o := by
            rw [hk.arc_eq]; simp
          have he' : (E i).arc (inr o) = inl ⟨⟨0, hd⟩, Fin.cast (hk.card_eq _).symm o⟩ := by
            rw [← he, (E i).arc_arc]
          refine ⟨m, ?_, ?_⟩
          · simpa [glueEnd, setsOff] using hm
          · simpa [glueEnd, setsOff, ArcCode.glueArc, he', hk.end_eq] using hm
    · exact absurd (fun i p hi => by simp at hi) hz

/-- Related places are on one component. -/
theorem mem_range_of_glueSetoid {z z'} (hzz : A.glueSetoid (fun i => (E i).arc) z z')
    (i : Fin L.numComponents) :
    (glueEnd hole' hole rim z).1 ∈ range (L.curve i) ↔
      (glueEnd hole' hole rim z').1 ∈ range (L.curve i) := by
  induction hzz with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · obtain ⟨m, hm, hm'⟩ := h.exists_mem_range_step x
      have key : ∀ p, p ∈ range (L.curve m) → (p ∈ range (L.curve i) ↔ i = m) := by
        rintro _ ⟨s, rfl⟩
        exact ⟨fun ⟨t, ht⟩ => (L.eq_imp i m t s ht).1, fun he => he ▸ ⟨s, rfl⟩⟩
      rw [key _ hm, key _ hm']
    · by_cases hx : ArcCode.glueSwap x = x
      · rw [hx]
      · rw [glueEnd_glueSwap _ _ _ _ hx]
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The other end of the path at a remaining place where a strand sets off is the place at which
the strand next leaves the refined region. -/
theorem runsThrough_pathPartner (a : ArcCode.Remaining l fun i => Σ j, Fin (k' i j))
    (ha : (glueEnd hole' hole rim (ArcCode.remainingIncl k a)).2 = true) :
    L.RunsThrough (R.refine H').interior (glueEnd hole' hole rim (ArcCode.remainingIncl k a)).1
      (glueEnd hole' hole rim (ArcCode.remainingIncl k
        (A.pathPartner (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
          (fun i => (E i).arc_ne) a))).1 := by
  obtain ⟨z, hz, hze, hrel⟩ := h.exists_moving_start a
  obtain ⟨W, hW, ⟨i, s, δ, hδ, hs, -, -, -, hthrough⟩, -⟩ := h.exists_run hz (by rw [hze, ha])
  have hout : L.shadow i s ∉ (R.refine H').interior := by
    have := h.remaining_notMem a
    rwa [← hze, ← hs] at this
  obtain ⟨η, hη, hη1, hstop, hinside⟩ := exists_exit (R.refine H').isOpen_interior hout hδ
    fun u hu => hW (hthrough u hu)
  have he : glueEnd hole' hole rim z = (L.curve i s, true) :=
    Prod.ext hs.symm (by rw [hze, ha])
  obtain ⟨w, hw, hwe, hrel'⟩ := h.exists_landing hz he (lt_add_of_pos_right s hη) (by linarith)
    (.inl hstop) hinside
  obtain ⟨b, hbe, hrel''⟩ := h.exists_remaining_end hw (by rw [hwe]; exact hstop)
  have hab : a ≠ b := fun hab => by
    subst hab
    rw [hwe, ← hze, he] at hbe
    exact Bool.noConfusion (congrArg Prod.snd hbe)
  rw [(A.pathPartner_eq_iff _ _).2 ⟨hab, (A.mem_glueClass_iff fun i => (E i).arc_arc).2
    (.trans _ _ _ hrel (.trans _ _ _ hrel' hrel''))⟩, hbe, hwe, ← hze, he]
  exact ⟨i, s, η, hη, rfl, rfl, hout, hstop, hinside⟩

/-- The flags at the two ends of a path differ. -/
theorem flag_pathPartner (a : ArcCode.Remaining l fun i => Σ j, Fin (k' i j)) :
    (glueEnd hole' hole rim (ArcCode.remainingIncl k
      (A.pathPartner (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
        (fun i => (E i).arc_ne) a))).2 =
      !(glueEnd hole' hole rim (ArcCode.remainingIncl k a)).2 := by
  have hb : ∀ p q : Bool, (if p then (1 : ZMod 2) else 0) = (if q then 1 else 0) + 1 ↔ p = !q := by
    decide
  refine (hb _ _).1 (A.apply_pathPartner _ _ a
    (fun z => if (glueEnd hole' hole rim z).2 then 1 else 0) 1 (fun z _ => ?_) fun z _ hz => ?_)
  · exact (hb _ _).2 (h.glueEnd_glueArc_flag z)
  · exact (hb _ _).2 (by rw [glueEnd_glueSwap _ _ _ _ hz])

end IsRefinedPiece

end Link

end Canon
