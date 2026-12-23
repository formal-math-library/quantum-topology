import Canon.Other.Proofs.Lemmas.Knot.Flyping.Regions

/-!
# Leaves of the tree of regions

In a region of the upper sphere the pieces of faces and the sides of curves number two more than
the chords that bound it in white faces, the bands in it and the edges without points at it. Some
region meets one curve only. At an open crossing the corners at one height lie in different
regions, at a band in one.
-/

namespace Canon.Flyping

variable {C : Type*} {F : Frame C}

namespace Marks

variable (S : Marks F)

/-- The sources of the gaps: triangles, points of white faces, clusters, bands and edges without
points that start at open crossings. -/
abbrev GapSource : Type _ :=
  S.Seam ⊕ S.FaceItem ⊕ S.Cluster ⊕ {c : C // S.band c = true} ⊕
    {k : C × Bool // S.band k.1 = false ∧ S.numEnds k = 0}

/-- The gap of a source. -/
def sourceGap : S.GapSource → S.Gap
  | .inl (k, false) => .whiteSide (Frame.flip k) 0
  | .inl (k, true) => .corner k (Fin.last _)
  | .inr (.inl p) => S.faceBefore p
  | .inr (.inr (.inl c)) => S.clusterGap c
  | .inr (.inr (.inr (.inl c))) => .blackSide (c.1, true) 0
  | .inr (.inr (.inr (.inr k))) => .blackSide k.1 (Fin.last _)

/-- The source of a gap. -/
def gapSource : S.Gap → S.GapSource
  | .corner k i => Fin.lastCases (.inl (k, true)) (fun i => .inr (.inl (.inr ⟨k, i⟩))) i
  | .whiteSide e j => j.cases (.inl (Frame.flip e, false)) fun j => .inr (.inl (.inl ⟨e, j⟩))
  | .blackSide e i =>
    if hb : S.band e.1 = true ∧ e.2 = true ∧ (i : ℕ) = 0 then
      .inr (.inr (.inr (.inl ⟨e.1, hb.1⟩)))
    else if h0 : S.band e.1 = false ∧ S.numEnds e = 0 ∧ (i : ℕ) ≠ 0 then
      .inr (.inr (.inr (.inr ⟨e, h0.1, h0.2.1⟩)))
    else .inr (.inr (.inl (S.blackCluster e i)))

/-- Each source is that of its gap. -/
theorem gapSource_sourceGap : ∀ x, S.gapSource (S.sourceGap x) = x := by
  rintro (⟨k, b⟩ | (p | v) | c | ⟨c, hc⟩ | ⟨k, hk, h0⟩)
  · cases b
    · simp only [sourceGap, gapSource, Fin.cases_zero, Frame.flip_flip]
    · simp [sourceGap, gapSource]
  · simp [sourceGap, gapSource, faceBefore]
  · simp [sourceGap, gapSource, faceBefore]
  · rcases c with ⟨e, i⟩ | ⟨c, hc⟩ | ⟨k, hk⟩
    · have := i.isLt
      simp only [sourceGap, clusterGap, gapSource]
      rw [dif_neg (by simp), dif_neg]
      · rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
        · have hl := S.listLength_open hb
          simp [blackCluster, hb, show S.numEnds e ≠ 0 by omega]
        · simp [blackCluster, hb]
      · rintro ⟨hb, h0, -⟩
        have hl := S.listLength_open hb
        omega
    · simp [sourceGap, clusterGap, gapSource, blackCluster, hc]
    · simp [sourceGap, clusterGap, gapSource, blackCluster, hk]
  · simp [sourceGap, gapSource, hc]
  · have hl := S.numLetters_of_open hk
    rw [if_pos h0] at hl
    simp [sourceGap, gapSource, hk, h0, hl]

/-- Each gap has a source. -/
theorem sourceGap_surjective : Function.Surjective S.sourceGap := by
  rintro (⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩)
  · induction i using Fin.lastCases with
    | last => exact ⟨.inl (k, true), rfl⟩
    | cast i => exact ⟨.inr (.inl (.inr ⟨k, i⟩)), rfl⟩
  · induction j using Fin.cases with
    | zero => exact ⟨.inl (Frame.flip e, false), S.whiteSide_flip_flip e⟩
    | succ j => exact ⟨.inr (.inl (.inl ⟨e, j⟩)), rfl⟩
  · by_cases hb : S.band e.1 = true ∧ e.2 = true ∧ (i : ℕ) = 0
    · obtain ⟨c, b⟩ := e
      obtain ⟨hc, rfl, hi⟩ := hb
      exact ⟨.inr (.inr (.inr (.inl ⟨c, hc⟩))), by simp [sourceGap, Fin.ext_iff, hi]⟩
    · by_cases h0 : S.band e.1 = false ∧ S.numEnds e = 0 ∧ (i : ℕ) ≠ 0
      · refine ⟨.inr (.inr (.inr (.inr ⟨e, h0.1, h0.2.1⟩))), ?_⟩
        have hl := S.numLetters_of_open h0.1
        rw [if_pos h0.2.1] at hl
        simp [sourceGap, Fin.ext_iff, hl]
        omega
      · refine ⟨.inr (.inr (.inl (S.blackCluster e i))), ?_⟩
        show S.clusterGap (S.blackCluster e i) = _
        unfold blackCluster
        obtain ⟨c, b⟩ := e
        rcases (S.band c).eq_false_or_eq_true.symm with hc | hc
        · by_cases hi : (i : ℕ) = 0
          · simp [hc, hi, clusterGap, Fin.ext_iff]
          · simp [hc, hi] at h0
            simp [hc, hi, h0, clusterGap, Fin.ext_iff]
            omega
        · by_cases hi : (i : ℕ) = 0
          · simp [hc, hi] at hb
            subst hb
            simp [hc, hi, clusterGap, Fin.ext_iff]
          · simp [hc, hi, clusterGap, Fin.ext_iff]
            omega

end Marks

namespace State

variable (S : State F) [Fintype C]

/-- The pieces of faces and the sides of curves in a region number two more than the chords of
white faces that bound it, the bands in it and the edges without points at it. -/
theorem card_pieces_add_card_sides (hF : F.IsSpherical) (hS : S.IsNonCrossing) (T : S.TopRegion) :
    Nat.card {q : S.FacePiece // S.vertexRegion (.inl q) = T} +
        Nat.card {q : S.HolePiece // S.vertexRegion (.inr (.inl q)) = T} +
        Nat.card {o // S.sideRegion o = T} =
      2 + Nat.card {p // S.regionAt (S.faceBefore p) = T} +
        Nat.card {c // S.band c = true ∧ S.regionAt (.corner (c, true) 0) = T} +
        Nat.card {k // (S.band k.1 = false ∧ S.numEnds k = 0) ∧
          S.regionAt (.blackSide k (Fin.last _)) = T} := by
  classical
  let := Fintype.ofFinite S.TopRegion
  have key := S.card_faces_add_card_vertices_eq hF hS T
  have hsource : Nat.card {g // S.regionAt g = T} = Nat.card
      {x : S.GapSource // Sum.elim (fun s => S.regionAt (S.seamGap s))
        (Sum.elim (fun p => S.regionAt (S.faceBefore p))
          (Sum.elim (fun c => S.vertexRegion (.inr (.inr c)))
            (Sum.elim (fun c => S.regionAt (.corner (c.1, true) 0))
              fun k => S.regionAt (.blackSide k.1 (Fin.last _))))) x = T} := by
    refine (Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective S.sourceGap
      ⟨Function.LeftInverse.injective S.gapSource_sourceGap, S.sourceGap_surjective⟩) ?_)).symm
    intro x
    have : S.regionAt (S.sourceGap x) = Sum.elim (fun s => S.regionAt (S.seamGap s))
        (Sum.elim (fun p => S.regionAt (S.faceBefore p))
          (Sum.elim (fun c => S.vertexRegion (.inr (.inr c)))
            (Sum.elim (fun c => S.regionAt (.corner (c.1, true) 0))
              fun k => S.regionAt (.blackSide k.1 (Fin.last _))))) x := by
      rcases x with ⟨k, b⟩ | p | c | c | k
      · cases b
        · exact S.regionAt_of_faceStep (.inl (.over k))
        · rfl
      · rfl
      · rfl
      · exact (S.regionAt_of_holeStep (.inl (.over (c.1, true)))).symm
      · rfl
    show _ ↔ S.regionAt (S.sourceGap x) = T
    rw [this]
  have : Finite S.Vertex := Finite.of_surjective _ S.vertex_surjective
  have : Finite S.HolePiece := Quotient.finite _
  have : Finite S.FacePiece := Quotient.finite _
  have hband : Nat.card
        {c : {c // S.band c = true} // S.regionAt (.corner (c.1, true) 0) = T} =
      Nat.card {c // S.band c = true ∧ S.regionAt (.corner (c, true) 0) = T} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _
      fun c => S.regionAt (.corner (c, true) 0) = T)
  have hempty : Nat.card {k : {k : C × Bool // S.band k.1 = false ∧ S.numEnds k = 0} //
        S.regionAt (.blackSide k.1 (Fin.last _)) = T} =
      Nat.card {k // (S.band k.1 = false ∧ S.numEnds k = 0) ∧
        S.regionAt (.blackSide k (Fin.last _)) = T} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun k : C × Bool => S.band k.1 = false ∧ S.numEnds k = 0)
      fun k => S.regionAt (.blackSide k (Fin.last _)) = T)
  rw [hsource, card_fiber_sumElim, card_fiber_sumElim, card_fiber_sumElim, card_fiber_sumElim,
    hband, hempty] at key
  have hfaces : Nat.card {l // S.faceRegion l = T} =
      Nat.card {s // S.regionAt (S.seamGap s) = T} + Nat.card {o // S.sideRegion o = T} :=
    card_fiber_sumElim _ _ _
  have hvert : Nat.card {v // S.vertexRegion v = T} =
      Nat.card {q : S.FacePiece // S.vertexRegion (.inl q) = T} +
        (Nat.card {q : S.HolePiece // S.vertexRegion (.inr (.inl q)) = T} +
          Nat.card {c : S.Cluster // S.vertexRegion (.inr (.inr c)) = T}) := by
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.card_congr Equiv.subtypeSum,
      Nat.card_sum]
  omega

/-- A region that meets one curve only has at least one piece of a face more than it has bounding
chords in white faces, bands and edges without points. -/
theorem le_card_pieces_of_leaf (hF : F.IsSpherical) (hS : S.IsNonCrossing) {T : S.TopRegion}
    {γ : S.TopNode} (hT : ∀ x, S.regionAt (S.before x) = T → S.node x = γ) :
    1 + Nat.card {p // S.regionAt (S.faceBefore p) = T} +
        Nat.card {c // S.band c = true ∧ S.regionAt (.corner (c, true) 0) = T} +
        Nat.card {k // (S.band k.1 = false ∧ S.numEnds k = 0) ∧
          S.regionAt (.blackSide k (Fin.last _)) = T} ≤
      Nat.card {q : S.FacePiece // S.vertexRegion (.inl q) = T} +
        Nat.card {q : S.HolePiece // S.vertexRegion (.inr (.inl q)) = T} := by
  have key := S.card_pieces_add_card_sides hF hS T
  have hd : Nat.card {o // S.sideRegion o = T} ≤ 1 := by
    refine Finite.card_le_one_iff_subsingleton.2 ⟨?_⟩
    rintro ⟨o, ho⟩ ⟨o', ho'⟩
    induction o, o' using Quotient.inductionOn₂ with | _ x y => ?_
    rw [sideRegion_mk] at ho ho'
    rcases S.curveSide_eq_or ((hT x ho).trans (hT y ho').symm) with h | h
    · exact Subtype.ext h
    · have h' := congrArg S.sideRegion h
      rw [sideRegion_mk, sideRegion_mk, ho', ← ho] at h'
      have hx := S.regionAt_before_chord (S.chord x)
      rw [S.chord_chord, h'] at hx
      exact (S.regionAt_before_ne_after hF hS x hx).elim
  omega

/-- If there is a curve, some region has one curve as its boundary. -/
theorem exists_leaf (hF : F.IsSpherical) (hS : S.IsNonCrossing) [Nonempty S.TopPoint] :
    ∃ T γ, ∀ x, S.node x = γ ↔
      S.regionAt (S.before x) = T ∨ S.regionAt (S.after x) = T := by
  classical
  let := Fintype.ofFinite S.TopRegion
  have hafter : ∀ x, S.regionAt (S.after x) = S.regionAt (S.before (S.chord x)) := fun x => by
    rw [S.regionAt_before_chord (S.chord x), S.chord_chord]
  have : Nonempty S.TopNode := Nonempty.map (Quotient.mk _) ‹Nonempty S.TopPoint›
  have hR := S.card_topRegion_eq hF hS
  have hpos : ∀ T, 1 ≤ Nat.card {o // S.sideRegion o = T} := by
    intro T
    by_contra hc
    have hno : ∀ x, S.regionAt (S.before x) ≠ T := fun x hx => by
      have := Finite.card_pos_iff.2 (⟨⟨⟦x⟧, hx⟩⟩ : Nonempty {o // S.sideRegion o = T})
      omega
    have hsub : Subsingleton S.TopRegion := ⟨fun T₁ T₂ => by
      have h := S.eq_of_forall_before_eq_after hF (fun R => if R = T then 1 else 0) fun x => by
        show (if _ then _ else _) = if _ then _ else _
        rw [hafter, if_neg (hno x), if_neg (hno _)]
      have e : ∀ R, R = T := fun R => by
        by_contra hne
        simpa [hne] using h R T
      rw [e T₁, e T₂]⟩
    have := Finite.card_le_one_iff_subsingleton.2 hsub
    have := Finite.card_pos_iff.2 ‹Nonempty S.TopNode›
    omega
  obtain ⟨T, hT⟩ : ∃ T, Nat.card {o // S.sideRegion o = T} ≤ 1 := by
    by_contra hc
    push Not at hc
    have h := Finset.sum_le_sum (s := Finset.univ) fun T (_ : T ∈ Finset.univ) =>
      Nat.succ_le_of_lt (hc T)
    rw [← card_eq_sum_card_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, S.card_curveSide] at h
    omega
  have hsub := Finite.card_le_one_iff_subsingleton.1 hT
  obtain ⟨⟨o, ho⟩⟩ := (Finite.card_pos_iff.1 (hpos T))
  induction o using Quotient.inductionOn with | _ y => ?_
  rw [sideRegion_mk] at ho
  refine ⟨T, S.node y, fun x => ⟨fun h => ?_, ?_⟩⟩
  · rcases S.curveSide_eq_or h with h | h
    · exact .inl ((congrArg S.sideRegion h).trans ho)
    · exact .inr ((hafter x).trans ((congrArg S.sideRegion h).trans ho))
  · have hpow : ∀ (i : ℤ) z, S.node (((S.link * S.chord) ^ i) z) = S.node z := by
      intro i
      induction i using Int.induction_on with
      | zero => exact fun z => rfl
      | succ j ih =>
        intro z
        rw [zpow_add_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, S.node_link,
          S.node_chord]
      | pred j ih =>
        intro z
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
        conv_rhs => rw [← show (S.link * S.chord) ((S.link * S.chord)⁻¹ z) = z from
          (S.link * S.chord).apply_symm_apply z, Equiv.Perm.mul_apply, S.node_link, S.node_chord]
    have hside : ∀ z, S.regionAt (S.before z) = T → S.node z = S.node y := fun z hz => by
      have h : (⟨⟦z⟧, hz⟩ : {o // S.sideRegion o = T}) = ⟨⟦y⟧, ho⟩ :=
        Subsingleton.elim _ _
      obtain ⟨i, hi⟩ := Quotient.exact (congrArg Subtype.val h)
      rw [← hi, hpow]
    rintro (h | h)
    · exact hside x h
    · rw [← S.node_chord]
      exact hside _ ((hafter x).symm.trans h)

omit [Fintype C] in
/-- At a band the two corners lie in one region. -/
theorem regionAt_corner_of_band (c : C) (hb : S.band c = true) :
    S.regionAt (.corner (c, false) 0) = S.regionAt (.corner (c, true) 0) := by
  rw [S.regionAt_of_holeStep (.inl (.over (c, false))),
    ← S.regionAt_of_faceStep (.inl (.over (c, true)))]
  refine S.regionAt_rung ?_ ?_
  · rw [S.listLength_band (show S.band (c, false).1 = true from hb)]; omega
  · simp [hb, show Frame.flip (c, true) = (c, false) from rfl]

/-- At an open crossing the corners at one height lie in different regions. -/
theorem regionAt_corner_ne (hF : F.IsSpherical) (hS : S.IsNonCrossing) (c : C)
    (hb : S.band c = false) (i : Fin (S.numEvents c + 1)) :
    S.regionAt (.corner (c, false) i) ≠ S.regionAt (.corner (c, true) i) := by
  obtain ⟨r, hr⟩ := S.exists_jump_eq hF hS fun _ => 1
  suffices h : r (S.regionAt (.corner (c, false) i)) + r (S.regionAt (.corner (c, true) i)) = 1 by
    intro e
    rw [e, CharTwo.add_self_eq_zero] at h
    exact zero_ne_one h
  induction i using Fin.induction with
  | zero =>
    have hfirst := hr (S.firstItem (c, false) hb)
    rw [S.regionAt_of_holeStep (.inl (.over (c, false))),
      ← S.regionAt_of_faceStep (.inl (.over (c, true)))]
    unfold Marks.firstItem at hfirst
    split at hfirst <;> rename_i h0
    · have hl := S.numLetters_of_open (show S.band (c, false).1 = false from hb)
      rw [if_pos h0] at hl
      have hlast : (Marks.Gap.blackSide (c, false) ⟨1, by omega⟩ : S.Gap) =
          .blackSide (c, false) (Fin.last _) := by simp [Fin.ext_iff, hl]
      have hzero : (Marks.Gap.whiteSide (c, false) (Fin.last _) : S.Gap) =
          .whiteSide (c, false) 0 := by simp [Fin.ext_iff, h0]
      refine Eq.trans ?_ hfirst
      congr 1
      refine congrArg r ?_
      show S.regionAt (.whiteSide (c, false) 0) = S.regionAt (.blackSide (c, false) ⟨1, _⟩)
      rw [hlast, S.regionAt_last, hzero]
    · refine Eq.trans ?_ hfirst
      congr 1
      refine congrArg r (S.regionAt_rung ?_ ?_)
      · rwa [S.listLength_open (show S.band (c, false).1 = false from hb)]
      · simp [hb]
  | succ i ih =>
    have h₀ := hr (.inl (.inr ⟨(c, false), i⟩))
    have h₁ := hr (.inl (.inr ⟨(c, true), i⟩))
    simp only [Marks.before, Marks.after, Sum.elim_inl, Marks.faceBefore, Marks.faceAfter]
      at h₀ h₁
    have key : ∀ a b a' b' : ZMod 2, a + b = 1 → a + a' = 1 → b + b' = 1 → a' + b' = 1 := by
      decide
    exact key _ _ _ _ ih h₀ h₁

end State

end Canon.Flyping
