import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Regions

/-!
# Following a strand through a refined region

A strand of the link in a refined region runs alternately through the old region and the filled
discs, and each of its steps is a step of the glued pairing. So the two ends of a strand in the
refined region are the two ends of a path.
-/

noncomputable section

open Set Function Sum

namespace Canon

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- The end at a place of the pairings glued along the holes, as a strand that sets off into the
region of its piece. -/
def glueEnd (hole' : ∀ i j, Fin (k' i j) → PictureEnd) (hole : ∀ i, Fin (k i) → PictureEnd)
    (rim : Fin l → PictureEnd) :
    ArcCode.GluePlace k l (fun i => Σ j, Fin (k' i j)) → PictureEnd :=
  Sum.elim (fun z => setsOff (hole' z.1) (hole z.1) z.2) (setsOff hole rim)

theorem setsOff_compPointEquiv (hole' : ∀ i j, Fin (k' i j) → PictureEnd)
    (hole : ∀ i, Fin (k i) → PictureEnd) (rim : Fin l → PictureEnd)
    (a : ArcCode.Remaining l fun i => Σ j, Fin (k' i j)) :
    setsOff (refinedEnds hole') rim (ArcCode.compPointEquiv k' l a) =
      glueEnd hole' hole rim (ArcCode.remainingIncl k a) := by
  obtain ⟨y, rfl⟩ := (ArcCode.compPointEquiv k' l).symm.surjective a
  rw [Equiv.apply_symm_apply]
  rcases y with ⟨p, r⟩ | o <;> rfl

theorem glueEnd_glueSwap (hole' : ∀ i j, Fin (k' i j) → PictureEnd)
    (hole : ∀ i, Fin (k i) → PictureEnd) (rim : Fin l → PictureEnd)
    (z : ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j)) (hz : ArcCode.glueSwap z ≠ z) :
    glueEnd hole' hole rim (ArcCode.glueSwap z) =
      ((glueEnd hole' hole rim z).1, !(glueEnd hole' hole rim z).2) := by
  rcases z with ⟨i, a | j⟩ | ⟨i, j⟩ | o
  · exact absurd rfl hz
  · simp [glueEnd, setsOff, ArcCode.glueSwap]
  · simp [glueEnd, setsOff, ArcCode.glueSwap]
  · exact absurd rfl hz

namespace Link

/-- A region with its piece of the link, some of whose holes are filled with pieces and the
others kept. -/
structure IsRefinedPiece (L : Link) (R : PictureRegion d) (A : ArcCode k l)
    (hole : ∀ i, Fin (k i) → PictureEnd) (rim : Fin l → PictureEnd)
    (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (H' : ∀ i, Fin (d' i) → PictureHole) (E : ∀ i, ArcCode (k' i) (k i))
    (hole' : ∀ i j, Fin (k' i j) → PictureEnd)
    (circle' : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  isPiece : L.IsPiece R hole rim circle A.arc
  refines : ∀ i, L.RefinesHole (R.hole i) (hole i) (H' i) (hole' i) (circle' i) (E i).arc

namespace IsRefinedPiece

variable {L : Link} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {H' : ∀ i, Fin (d' i) → PictureHole} {E : ∀ i, ArcCode (k' i) (k i)}
  {hole' : ∀ i j, Fin (k' i j) → PictureEnd}
  {circle' : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  (h : L.IsRefinedPiece R A hole rim circle H' E hole' circle')

/-- A place in a filled disc or in the old region, where strands move. -/
def IsMoving (_ : L.IsRefinedPiece R A hole rim circle H' E hole' circle')
    (z : ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j)) : Prop :=
  ∀ i p, z = inl ⟨i, p⟩ →
    ∃ c r, R.hole i = .disc c r ∧ L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc

include h

theorem glueEnd_glueArc_flag (z : ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j)) :
    (glueEnd hole' hole rim (A.glueArc (fun i => (E i).arc) z)).2 =
      !(glueEnd hole' hole rim z).2 := by
  rcases z with ⟨i, p⟩ | x
  · show (setsOff (hole' i) (hole i) ((E i).arc p)).2 = !(setsOff (hole' i) (hole i) p).2
    rcases h.refines i with ⟨c, r, -, hp⟩ | ⟨hk, -⟩
    · exact hp.arc_flag p
    · rcases p with ⟨j, x⟩ | o
      · rw [hk.arc_eq]
        simp [setsOff, hk.end_eq]
      · have hd : 0 < d' i := by rw [hk.eq_one]; exact one_pos
        have he : (E i).arc (inl ⟨⟨0, hd⟩, Fin.cast (hk.card_eq _).symm o⟩) = inr o := by
          rw [hk.arc_eq]; simp
        rw [← he, (E i).arc_arc, he]
        simp [setsOff, hk.end_eq]
  · exact h.isPiece.arc_flag x

theorem isMoving_glueArc {z} (hz : h.IsMoving z) :
    h.IsMoving (A.glueArc (fun i => (E i).arc) z) := by
  rcases z with ⟨i, p⟩ | x
  · intro i' p' he
    obtain ⟨rfl, -⟩ : i = i' ∧ HEq ((E i).arc p) p' := by
      simpa [ArcCode.glueArc] using he
    exact hz i p rfl
  · intro i' p' he
    simp [ArcCode.glueArc] at he

/-- From a moving place where a strand sets off it runs to the next place, in an open set that
keeps away from the rims of the filled discs. -/
theorem exists_run {z} (hz : h.IsMoving z) (hflag : (glueEnd hole' hole rim z).2 = true) :
    ∃ W, W ⊆ (R.refine H').interior ∧
      L.RunsThrough W (glueEnd hole' hole rim z).1
        (glueEnd hole' hole rim (A.glueArc (fun i => (E i).arc) z)).1 ∧
      ∀ i c r, R.hole i = .disc c r → ∀ P ∈ W,
        (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 ≠ r ^ 2 := by
  rcases z with ⟨i, p⟩ | x
  · obtain ⟨c, r, hH, hp⟩ := hz i p rfl
    refine ⟨_, fun P hP => ?_, hp.runsThrough p hflag, fun i' c' r' hH' P hP => ?_⟩
    · exact roundDisc_diff_subset_refine h.isPiece.proper h.refines hH
        ⟨le_of_lt (show _ < r ^ 2 from hP.1), hP.2⟩
    · rcases eq_or_ne i' i with rfl | hne
      · obtain ⟨rfl, rfl⟩ : c' = c ∧ r' = r := by
          simpa using hH'.symm.trans hH
        exact (show _ < r' ^ 2 from hP.1).ne
      · intro hon
        refine Set.disjoint_left.1 (h.isPiece.proper.disjoint hne) ?_ (?_ : P ∈ (R.hole i).carrier)
        · rw [hH']; exact hon.le
        · rw [hH]; exact le_of_lt (show _ < r ^ 2 from hP.1)
  · refine ⟨_, interior_subset_refine h.refines, h.isPiece.runsThrough x hflag,
      fun i c r hH P hP hon => ?_⟩
    refine (mem_interior_iff.1 hP).2 i ?_
    rw [hH]; exact hon.le

/-- The places over the refined region are the two sides of the rims of filled discs. -/
theorem place_of_mem {z}
    (hz : ((glueEnd hole' hole rim z).1 0, (glueEnd hole' hole rim z).1 1) ∈
      (R.refine H').interior) :
    ∃ i c r j, R.hole i = .disc c r ∧
      L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc ∧
      (z = inl ⟨i, inr j⟩ ∨ z = inr (inl ⟨i, j⟩)) := by
  obtain ⟨hout, hholes⟩ := refine_carrier_cases.1 hz
  have hside : ∀ i (j : Fin (k i)),
      (∀ a, ((hole i j).1 0, (hole i j).1 1) ∉ (H' i a).carrier) →
      ∃ c r, R.hole i = .disc c r ∧
        L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc := by
    intro i j hj
    rcases h.refines i with hp | ⟨hk, -⟩
    · exact hp
    · refine absurd ?_ (hj ⟨0, by rw [hk.eq_one]; exact one_pos⟩)
      rw [hk.hole_eq]
      exact (h.isPiece.isHoleList i).shadow_mem j
  rcases z with ⟨i, ⟨a, x⟩ | j⟩ | ⟨i, j⟩ | o
  · exfalso
    have hmem : ((hole' i a x).1 0, (hole' i a x).1 1) ∈ (H' i a).carrier := by
      rcases h.refines i with ⟨c, r, -, hp⟩ | ⟨hk, -⟩
      · exact (hp.isHoleList a).shadow_mem x
      · rw [hk.hole_eq, hk.end_eq]
        exact (h.isPiece.isHoleList i).shadow_mem _
    exact hholes i a hmem
  · obtain ⟨c, r, hH, hp⟩ := hside i j (hholes i)
    exact ⟨i, c, r, j, hH, hp, .inl rfl⟩
  · obtain ⟨c, r, hH, hp⟩ := hside i j (hholes i)
    exact ⟨i, c, r, j, hH, hp, .inr rfl⟩
  · exact absurd hout (h.isPiece.isRimList.notMem_openRoundDisc o)

/-- A place over the refined region is determined by its end. -/
theorem place_unique {z z'}
    (hz : ((glueEnd hole' hole rim z).1 0, (glueEnd hole' hole rim z).1 1) ∈
      (R.refine H').interior)
    (he : glueEnd hole' hole rim z = glueEnd hole' hole rim z') : z = z' := by
  obtain ⟨i, c, r, j, hH, hp, hcase⟩ := h.place_of_mem hz
  obtain ⟨i', c', r', j', hH', hp', hcase'⟩ := h.place_of_mem (z := z') (by rw [← he]; exact hz)
  have hpt : ∀ (i : Fin d) (j : Fin (k i)) (w), w = inl ⟨i, inr j⟩ ∨ w = inr (inl ⟨i, j⟩) →
      (glueEnd hole' hole rim w).1 = (hole i j).1 := by
    rintro i j w (rfl | rfl) <;> rfl
  have heq : (hole i j).1 = (hole i' j').1 := by
    rw [← hpt i j z hcase, ← hpt i' j' z' hcase', he]
  obtain rfl : i = i' := by
    by_contra hne
    refine Set.disjoint_left.1 (h.isPiece.proper.disjoint hne)
      ((h.isPiece.isHoleList i).shadow_mem j) ?_
    rw [heq]
    exact (h.isPiece.isHoleList i').shadow_mem j'
  obtain rfl : j = j' := hp.isRimList.injective_shadow hp.proper.radius_pos (by simp only [heq])
  rcases hcase with rfl | rfl <;> rcases hcase' with rfl | rfl
  · rfl
  · simp [glueEnd, setsOff] at he
    simpa using congrArg Prod.snd he
  · simp [glueEnd, setsOff] at he
    simpa using congrArg Prod.snd he
  · rfl

/-- Following a strand: up to a parameter at which it is outside the refined region or on the rim
of a filled disc, it passes related places only. -/
theorem exists_landing {z} (hz : h.IsMoving z) {i : Fin L.numComponents} {u v : ℝ}
    (he : glueEnd hole' hole rim z = (L.curve i u, true)) (huv : u < v) (hv : v ≤ u + 1)
    (hstop : L.shadow i v ∉ (R.refine H').interior ∨ ∃ j c r, R.hole j = .disc c r ∧
      ((L.shadow i v).1 - c.1) ^ 2 + ((L.shadow i v).2 - c.2) ^ 2 = r ^ 2)
    (hin : ∀ t ∈ Ioo u v, L.shadow i t ∈ (R.refine H').interior) :
    ∃ w, h.IsMoving w ∧ glueEnd hole' hole rim w = (L.curve i v, false) ∧
      A.glueSetoid (fun i => (E i).arc) z w := by
  classical
  generalize hN : ({w | ∃ t ∈ Ioo u v, (glueEnd hole' hole rim w).1 = L.curve i t} :
    Set (ArcCode.GluePlace k l fun i => Σ j, Fin (k' i j))).ncard = N
  induction N using Nat.strong_induction_on generalizing z u with
  | _ N ih =>
    obtain ⟨W, hW, hrun, haway⟩ := h.exists_run hz (by rw [he])
    obtain ⟨i', s, δ, hδ, hs, hend, -, -, hthrough⟩ := hrun
    rw [he] at hs
    obtain ⟨rfl, n, rfl⟩ := L.eq_imp i' i s u hs
    set w₀ := A.glueArc (fun i => (E i).arc) z
    have hflag : (glueEnd hole' hole rim w₀).2 = false := by
      rw [h.glueEnd_glueArc_flag, he]; rfl
    have hrel : A.glueSetoid (fun i => (E i).arc) z w₀ := .rel _ _ (.inl rfl)
    have hend' : (glueEnd hole' hole rim w₀).1 = L.curve i' (s + n + δ) := by
      rw [← hend, add_right_comm, L.curve_add_int]
    have hle : s + n + δ ≤ v := by
      by_contra hlt
      have hvW : L.shadow i' v ∈ W := by
        rw [← L.shadow_add_int i' v (-n)]
        exact hthrough _ ⟨by push_cast; linarith, by push_cast; linarith⟩
      rcases hstop with hs' | ⟨j, c, r, hH, hon⟩
      · exact hs' (hW hvW)
      · exact haway j c r hH _ hvW hon
    rcases hle.eq_or_lt with heq | hlt
    · refine ⟨w₀, h.isMoving_glueArc hz, Prod.ext ?_ hflag, hrel⟩
      rw [hend', heq]
    · have hmem : ((glueEnd hole' hole rim w₀).1 0, (glueEnd hole' hole rim w₀).1 1) ∈
          (R.refine H').interior := by
        rw [hend']
        exact hin _ ⟨by linarith, hlt⟩
      obtain ⟨j, c, r, a, hH, hp, hcase⟩ := h.place_of_mem hmem
      have hne : ArcCode.glueSwap w₀ ≠ w₀ := by
        rcases hcase with h' | h' <;> simp [h', ArcCode.glueSwap]
      have hz' : h.IsMoving (ArcCode.glueSwap w₀) := by
        intro j' p hj'
        rcases hcase with h' | h' <;> simp [h', ArcCode.glueSwap] at hj'
        obtain ⟨rfl, -⟩ := hj'
        exact ⟨c, r, hH, hp⟩
      have he' : glueEnd hole' hole rim (ArcCode.glueSwap w₀) =
          (L.curve i' (s + n + δ), true) := by
        rw [glueEnd_glueSwap _ _ _ _ hne, hend', hflag]; rfl
      refine (ih _ ?_ hz' he' hlt (by linarith) (fun t ht => hin t ⟨by linarith [ht.1], ht.2⟩)
        rfl).imp fun w hw => ⟨hw.1, hw.2.1,
          .trans _ _ _ hrel (.trans _ _ _ (.rel _ _ (.inr rfl)) hw.2.2)⟩
      rw [← hN]
      refine Set.ncard_lt_ncard ⟨fun w ⟨t, ht, hw⟩ => ⟨t, ⟨by linarith [ht.1], ht.2⟩, hw⟩,
        fun hsub => ?_⟩ (Set.toFinite _)
      obtain ⟨t, ht, hw⟩ := hsub (a := w₀) ⟨s + n + δ, ⟨by linarith, hlt⟩, hend'⟩
      obtain ⟨-, m, hm⟩ := L.eq_imp _ _ _ _ (hend'.symm.trans hw)
      have hlo : ((0 : ℤ) : ℝ) < m := by push_cast; linarith [ht.1]
      have hhi : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
      rw [Int.cast_lt] at hlo hhi
      omega

end IsRefinedPiece

end Link

end Canon
