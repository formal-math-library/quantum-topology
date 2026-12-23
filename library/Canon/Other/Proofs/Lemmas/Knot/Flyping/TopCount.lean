import Canon.Other.Proofs.Lemmas.Knot.Flyping.TopEuler

/-!
# Counting the cells of the upper sphere

On each region of the upper sphere the triangles, the sides of curves, the pieces and the clusters
number at most two more than the gaps. For a spherical frame and a noncrossing state all
triangles, pieces and clusters together number two more than all gaps.
-/

namespace Canon.Flyping

variable {C : Type*} {F : Frame C}

namespace State

variable (S : State F)

/-- A cluster lies in the region of each of its black sides. -/
theorem regionAt_clusterGap_blackCluster (e : C × Bool) (i : Fin (S.numLetters e + 1)) :
    S.regionAt (S.clusterGap (S.blackCluster e i)) = S.regionAt (.blackSide e i) := by
  unfold Marks.blackCluster
  split_ifs with hb hi hi h0
  · obtain rfl : i = 0 := Fin.ext hi
    obtain ⟨c, b⟩ := e
    cases b
    · rfl
    · have h := S.regionAt_of_topGlue (Marks.TopGlue.over (S := S.toMarks) (c, true))
      rw [← h]
      refine S.regionAt_rung (by rw [S.listLength_band (show S.band c = true from hb)]; omega) ?_
      simp [show S.band c = true from hb, show (Frame.flip (c, true)) = (c, false) from rfl]
  · exact congrArg S.regionAt (by simp [Marks.clusterGap, Fin.ext_iff]; omega)
  · obtain rfl : i = 0 := Fin.ext hi
    rfl
  · have hl := S.numLetters_of_open (eq_false_of_ne_true hb)
    rw [if_pos h0] at hl
    obtain rfl : i = Fin.last _ := Fin.ext (by simp [hl]; omega)
    rw [S.regionAt_last e]
    show S.regionAt (.blackSide (Frame.flip e) 0) = _
    rw [← S.regionAt_of_topGlue (Marks.TopGlue.over (S := S.toMarks) (Frame.flip e)),
      S.whiteSide_flip_flip]
    exact congrArg S.regionAt (by simp [Fin.ext_iff, h0])
  · exact congrArg S.regionAt (by simp [Marks.clusterGap, Fin.ext_iff]; omega)

/-- A cluster lies in the region of each of its white sides. -/
theorem regionAt_clusterGap_whiteCluster (e : C × Bool) (j : Fin (S.numEnds e + 1)) :
    S.regionAt (S.clusterGap (S.whiteCluster e j)) = S.regionAt (.whiteSide e j) := by
  rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
  · rw [Marks.whiteCluster, dif_neg (by simp [hb])]
    split_ifs with hj hj1
    · obtain rfl : j = 0 := Fin.ext hj
      show S.regionAt (.blackSide (Frame.flip e) 0) = _
      rw [← S.regionAt_of_topGlue (Marks.TopGlue.over (S := S.toMarks) (Frame.flip e)),
        S.whiteSide_flip_flip]
    · refine S.regionAt_rung ?_ ?_
      · rw [S.listLength_open hb]; omega
      · simp [hb, hj1]
    · refine S.regionAt_rung ?_ ?_
      · have := j.isLt; rw [S.listLength_open hb]; omega
      · simp [hb]; omega
  · have h0 := S.listLength_band hb
    have hi : (j : ℕ) < S.numLetters e + 1 := by
      rw [S.numLetters_of_band hb]; exact j.isLt
    have hc : S.whiteCluster e j = S.blackCluster e ⟨j, hi⟩ := by
      by_cases hj : (j : ℕ) = 0 <;> simp [Marks.whiteCluster, Marks.blackCluster, hb, hj]
    rw [hc, S.regionAt_clusterGap_blackCluster]
    refine S.regionAt_rung (by omega) ?_
    simp [hb]

/-- The piece or cluster at an end of a gap lies in the region of the gap. -/
theorem vertexRegion_vertex : ∀ h, S.vertexRegion (S.vertex h) = S.regionAt h.1 := by
  rintro ⟨g, b⟩
  rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩ <;> cases b
  · rfl
  · rfl
  · exact S.regionAt_clusterGap_whiteCluster e j
  · rfl
  · rfl
  · exact S.regionAt_clusterGap_blackCluster e i

/-- The chosen side of a cluster belongs to it. -/
theorem vertex_clusterGap : ∀ c, S.vertex (S.clusterGap c, true) = .inr (.inr c) := by
  rintro (⟨e, i⟩ | ⟨c, hc⟩ | ⟨k, hk⟩)
  · show Sum.inr (Sum.inr (S.blackCluster e _)) = _
    have := i.isLt
    rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
    · have hl := S.listLength_open hb
      simp [Marks.blackCluster, hb, show S.numEnds e ≠ 0 by omega]
    · simp [Marks.blackCluster, hb]
  · show Sum.inr (Sum.inr (S.blackCluster (c, false) 0)) = _
    simp [Marks.blackCluster, hc]
  · show Sum.inr (Sum.inr (S.blackCluster k 0)) = _
    simp [Marks.blackCluster, hk]

/-- Every piece and cluster has a gap. -/
theorem vertex_surjective : Function.Surjective S.vertex := by
  rintro (q | q | c)
  · induction q using Quotient.inductionOn with | _ g => ?_
    obtain ⟨g, hg⟩ := g
    refine ⟨(g, true), ?_⟩
    rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩
    exacts [rfl, rfl, hg.elim]
  · induction q using Quotient.inductionOn with | _ g => ?_
    obtain ⟨g, hg⟩ := g
    refine ⟨(g, false), ?_⟩
    rcases g with ⟨k, i⟩ | ⟨e, j⟩ | ⟨e, i⟩
    exacts [rfl, hg.elim, rfl]
  · exact ⟨_, S.vertex_clusterGap c⟩

/-- Every triangle and side of a curve has a gap. -/
theorem sideLabel_surjective : Function.Surjective S.sideLabel := by
  rintro (⟨k, b⟩ | o)
  · cases b
    · exact ⟨(.corner k 0, false), by simp [sideLabel, Marks.label]⟩
    · exact ⟨(.corner k (Fin.last _), true), by simp [sideLabel, Marks.label, Marks.gapLabel]⟩
  · induction o using Quotient.inductionOn with | _ x => ?_
    exact ⟨_, S.sideLabel_before x⟩

/-- A step round a white piece is a turn. -/
theorem rotation_of_faceStep {g g' : S.Gap} (h : S.FaceStep g g') :
    S.rotation (g, true) = (g', true) := by
  rcases h with h | ⟨p, rfl, rfl⟩
  · rcases h with k | k
    · simp [rotation]
    · simp only [rotation, Fin.cases_zero, S.corner_flip_flip]
  · exact S.rotation_before (.inl p)

/-- A step round a black piece is a turn. -/
theorem rotation_of_holeStep {g g' : S.Gap} (h : S.HoleStep g g') :
    S.rotation (g, false) = (g', false) := by
  rcases h with h | ⟨q, rfl, rfl⟩
  · rcases h with k | k <;> simp [rotation]
  · exact S.rotation_before (.inr q)

/-- Sides that meet follow each other in a turn. -/
theorem rotation_of_topGlue {g g' : S.Gap} (h : S.TopGlue g g') :
    S.rotation (g', true) = (g, false) ∨ S.rotation (g', false) = (g, true) := by
  rcases h with k | k | ⟨k, i, j, hk, h⟩
  · exact .inl (by simp only [rotation, Marks.blackTurn, Fin.val_zero, if_true])
  · exact .inr (S.whiteTurn_last k)
  · refine .inr ?_
    rcases (S.band k.1).eq_false_or_eq_true.symm with hb | hb
    · simp [hb] at h
      simp [rotation, Marks.whiteTurn, hb, show (j : ℕ) ≠ 0 by omega, Fin.ext_iff]
      omega
    · simp [hb] at h
      simp [rotation, Marks.whiteTurn, hb, Fin.ext_iff]
      omega

/-- On a region the triangles, sides of curves, pieces and clusters number at most two more than
the gaps. -/
theorem card_faces_add_card_vertices_le [Finite C] (T : S.TopRegion) :
    Nat.card {l // S.faceRegion l = T} + Nat.card {v // S.vertexRegion v = T} ≤
      Nat.card {g // S.regionAt g = T} + 2 := by
  classical
  let H := {h : S.Gap × Bool // S.regionAt h.1 = T}
  have : Finite S.Vertex := Finite.of_surjective _ S.vertex_surjective
  let := Fintype.ofFinite H
  let := Fintype.ofFinite {v // S.vertexRegion v = T}
  let α : H → H := fun h => ⟨(h.1.1, !h.1.2), h.2⟩
  let σ : H → H := fun h => ⟨S.rotation h.1, (S.regionAt_rotation h.1).trans h.2⟩
  have hα : α.Involutive := fun h => Subtype.ext (Prod.ext rfl (Bool.not_not _))
  have hne : ∀ h, α h ≠ h := fun h e => by
    simpa [α] using congrArg (fun x : H => x.1.2) e
  have hσ : σ.Injective := fun x y e =>
    Subtype.ext (S.rotation_injective (congrArg Subtype.val e))
  let v : H → {v // S.vertexRegion v = T} :=
    fun h => ⟨S.vertex h.1, (S.vertexRegion_vertex h.1).trans h.2⟩
  have hv : v.Surjective := by
    rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := S.vertex_surjective w
    exact ⟨⟨x, (S.vertexRegion_vertex x).symm.trans hw⟩, rfl⟩
  have key := SurfaceMap.euler_le hα hne hσ hv fun h => Subtype.ext (S.vertex_rotation h.1)
  -- the labels are met and kept on going round a face
  let f : H → {l // S.faceRegion l = T} :=
    fun h => ⟨S.sideLabel (α h).1, (S.faceRegion_sideLabel _).trans h.2⟩
  have hf : generatedSetoid (σ ∘ α) id ≤ Setoid.ker f := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact (Subtype.ext (S.sideLabel_rotation (α x).1)).symm
    · rfl
  have hfaces : Nat.card {l // S.faceRegion l = T} ≤
      Nat.card (Quotient (generatedSetoid (σ ∘ α) id)) := by
    refine Nat.card_le_card_of_surjective (Quotient.lift f fun _ _ h => hf h) ?_
    rintro ⟨l, hl⟩
    obtain ⟨x, rfl⟩ := S.sideLabel_surjective l
    let h : H := ⟨x, (S.faceRegion_sideLabel x).symm.trans hl⟩
    exact ⟨⟦α h⟧, Subtype.ext (congrArg (fun z : H => S.sideLabel z.1) (hα h))⟩
  -- the region is one piece
  have hpieces : Nat.card (Quotient (generatedSetoid α σ)) ≤ 1 := by
    let s := generatedSetoid α σ
    have hflip : ∀ h, s h (α h) := fun h => .rel _ _ (.inl rfl)
    have hturn : ∀ h h' : H, S.rotation h.1 = h'.1 → s h h' := fun h h' e =>
      .rel _ _ (.inr (Subtype.ext e))
    have hgen : ∀ g g', Relation.EqvGen S.TopRegionStep g g' →
        ∀ hg hg', s ⟨(g, true), hg⟩ ⟨(g', true), hg'⟩ := by
      intro g g' hgg
      induction hgg with
      | rel g g' h =>
        intro hg hg'
        rcases h with h | h | h
        · exact hturn _ _ (S.rotation_of_faceStep h)
        · exact s.trans (hflip _) (s.trans (hturn ⟨(g, false), hg⟩ ⟨(g', false), hg'⟩
            (S.rotation_of_holeStep h)) (hflip _))
        · rcases S.rotation_of_topGlue h with h | h
          · exact s.trans (hflip _) (s.symm (hturn ⟨(g', true), hg'⟩ ⟨(g, false), hg⟩ h))
          · exact s.symm (s.trans (hflip _) (hturn ⟨(g', false), hg'⟩ ⟨(g, true), hg⟩ h))
      | refl g => exact fun hg hg' => s.refl _
      | symm g g' _ ih => exact fun hg hg' => s.symm (ih hg' hg)
      | trans g g'' g' h _ ih ih' =>
        intro hg hg'
        have hm : S.regionAt g'' = T :=
          (Quotient.sound h : S.regionAt g = S.regionAt g'').symm.trans hg
        exact s.trans (ih hg hm) (ih' hm hg')
    have hall : ∀ h : H, s ⟨(h.1.1, true), h.2⟩ h := by
      rintro ⟨⟨g, b⟩, hg⟩
      cases b
      · exact hflip _
      · exact s.refl _
    have : Subsingleton (Quotient s) := ⟨fun p q => Quotient.inductionOn₂ p q fun x y =>
      Quotient.sound (s.trans (s.symm (hall x)) (s.trans
        (hgen _ _ (Quotient.exact (x.2.trans y.2.symm)) _ _) (hall y)))⟩
    exact Finite.card_le_one_iff_subsingleton.2 this
  have hH : Fintype.card H = 2 * Nat.card {g // S.regionAt g = T} := by
    let e : H ≃ {g // S.regionAt g = T} × Bool :=
      ⟨fun h => (⟨h.1.1, h.2⟩, h.1.2), fun p => ⟨(p.1.1, p.2), p.1.2⟩, fun _ => rfl,
        fun _ => rfl⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  rw [← Nat.card_eq_fintype_card (α := {v // S.vertexRegion v = T})] at key
  omega

/-- For a spherical frame and a noncrossing state the triangles, pieces and clusters number two
more than the gaps. -/
theorem card_vertex_add_card_seam [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing) :
    Nat.card S.Vertex + 4 * Fintype.card C = Nat.card S.Gap + 2 := by
  classical
  have hface : 2 * Nat.card S.FacePiece = Nat.card S.FaceItem + 2 * F.numWhite := hS.1
  have hhole : 2 * Nat.card S.HolePiece = Nat.card S.HoleItem + 2 * F.numBlack := hS.2
  have heuler : F.numBlack + F.numWhite = Fintype.card C + 2 := hF.2
  have hgap : Nat.card S.Gap = (∑ k : C × Bool, S.numEvents k.1) + (∑ e, S.numEnds e) +
      (∑ e, S.numLetters e) + 6 * Fintype.card C := by
    rw [Nat.card_congr S.gapEquiv, Nat.card_sum, Nat.card_sum, Nat.card_sigma, Nat.card_sigma,
      Nat.card_sigma]
    simp only [Nat.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, smul_eq_mul, mul_one]
    omega
  have hcluster : 2 * Nat.card S.Cluster =
      (∑ e, S.numEnds e) + (∑ e, S.numLetters e) + 2 * Fintype.card C := by
    have hb : Fintype.card {c // S.band c = true} = ∑ c, if S.band c = true then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
    have ho : Fintype.card {k : C × Bool // S.band k.1 = false} =
        ∑ k : C × Bool, if S.band k.1 = false then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
    have hsum : ∀ e : C × Bool,
        2 * (S.listLength e - 1) + 2 * (if S.band e.1 = false then 1 else 0) +
          (if S.band e.1 = true then 1 else 0) = S.numEnds e + S.numLetters e + 1 := by
      intro e
      rcases (S.band e.1).eq_false_or_eq_true.symm with hb | hb
      · rw [S.numLetters_of_open hb, S.listLength_open hb]
        by_cases h0 : S.numEnds e = 0 <;> simp [hb, h0]
        omega
      · rw [S.numLetters_of_band hb, S.listLength_band hb]
        simp [hb]
        omega
    have hC : ∑ k : C × Bool, (if S.band k.1 = true then 1 else 0) =
        2 * ∑ c, (if S.band c = true then 1 else 0 : ℕ) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        rw [Fintype.sum_bool]
        dsimp only
        omega
    have h := Finset.sum_congr rfl fun e (_ : e ∈ (Finset.univ : Finset (C × Bool))) => hsum e
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, smul_eq_mul, mul_one, hC] at h
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sigma, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hb, ho]
    simp only [Nat.card_fin]
    omega
  have hitems : Nat.card S.FaceItem + Nat.card S.HoleItem = (∑ e, S.numEnds e) +
      (∑ e, S.numLetters e) + 2 * ∑ k : C × Bool, S.numEvents k.1 := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sigma, Nat.card_sigma, Nat.card_sigma]
    simp only [Nat.card_fin]
    omega
  rw [Nat.card_sum, Nat.card_sum]
  omega

end State

end Canon.Flyping
