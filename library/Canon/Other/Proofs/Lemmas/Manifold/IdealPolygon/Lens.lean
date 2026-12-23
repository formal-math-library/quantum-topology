import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# An edge inside a polygon separates corners

In an ideal triangulation no face is a monogon or a bigon. So when an edge runs through a polygon
whose boundary lies in the skeleton, and is the only piece of the skeleton inside, it joins two
different corners with further corners on either side.
-/

noncomputable section

open scoped Real Topology Manifold
open Set Metric Function

namespace Canon

/-- An injective image of the closed disc in the plane has the image of the open disc as its
interior. -/
lemma interior_image_closedBall {P : ℂ → ℂ} (hc : ContinuousOn P (closedBall 0 1))
    (hi : InjOn P (closedBall 0 1)) :
    interior (P '' closedBall 0 1) ⊆ P '' ball 0 1 := by
  intro x hx
  have hV := isOpen_image_of_continuousOn_injOn (E := ℂ) isOpen_interior
    ((continuousOn_invFunOn_of_isCompact (isCompact_closedBall _ _) hc hi).mono interior_subset)
    fun a ha b hb e => by
      have ha' : a ∈ P '' closedBall 0 1 := interior_subset ha
      have hb' : b ∈ P '' closedBall 0 1 := interior_subset hb
      rw [← invFunOn_eq ha', e, invFunOn_eq hb']
  have hsub : invFunOn P (closedBall 0 1) '' interior (P '' closedBall 0 1) ⊆ ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_maximal ?_ hV
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ P '' closedBall 0 1 := interior_subset hy
    exact invFunOn_mem hy'
  have hx' : x ∈ P '' closedBall 0 1 := interior_subset hx
  exact ⟨_, hsub ⟨x, hx, rfl⟩, invFunOn_eq hx'⟩

variable {S : MarkedSurface}

namespace IdealTriangulation

/-- A point of an edge in the closure of some open faces has the edge as a side of one of them. -/
lemma exists_side_of_mem_closure (U : IdealTriangulation S) {W : Set S.carrier}
    {i : Fin U.numEdges} {x : S.carrier} (hx : x ∈ (U.edge i).inner) (hW : x ∈ closure W)
    (hsk : Disjoint W U.skeleton) :
    ∃ g k, (U.openFace g ∩ W).Nonempty ∧ U.side g k = i := by
  classical
  have hsub : W ⊆ ⋃ g ∈ {g | (U.openFace g ∩ W).Nonempty}, U.face g '' stdTriangle := by
    intro y hy
    rcases U.cover y with h | ⟨j, h⟩ | ⟨g, z, hz, rfl⟩
    · exact absurd (Or.inl h) (hsk.notMem_of_mem_left hy)
    · exact absurd (Or.inr (mem_iUnion.2 ⟨j, h⟩)) (hsk.notMem_of_mem_left hy)
    · exact mem_biUnion (x := g) ⟨_, ⟨z, hz, rfl⟩, hy⟩ ⟨z, stdTriangleInterior_subset hz, rfl⟩
  have hcl : IsClosed (⋃ g ∈ {g | (U.openFace g ∩ W).Nonempty}, U.face g '' stdTriangle) :=
    Set.Finite.isClosed_biUnion (toFinite _) fun g _ =>
      (isCompact_stdTriangle.image_of_continuousOn (U.face_continuousOn g)).isClosed
  obtain ⟨g, hg, z, hz, e⟩ := mem_iUnion₂.1 (closure_minimal hsub hcl hW)
  obtain ⟨k, -, hk⟩ := U.exists_side_of_face_mem_inner hz (e ▸ hx)
  exact ⟨g, k, hg, hk⟩

/-- No face is a lens: a connected open piece of the complement of the skeleton is not bounded by
two edges only, each of which is a boundary edge or also borders another face. -/
theorem false_of_lens (U : IdealTriangulation S) {L : Set S.carrier} (hL : IsOpen L)
    (hLc : IsPreconnected L) (hne : L.Nonempty) (hd : Disjoint L U.skeleton)
    {u j : Fin U.numEdges}
    (hcl : closure L ⊆ L ∪ S.marked ∪ (U.edge u).inner ∪ (U.edge j).inner)
    (hu : ∃ x ∈ (U.edge u).inner, x ∈ closure (L ∪ U.skeleton)ᶜ)
    (hj : (U.edge j).IsBoundary ∨ ∃ x ∈ (U.edge j).inner, x ∈ closure (L ∪ U.skeleton)ᶜ) :
    False := by
  classical
  obtain ⟨f, hLf⟩ := U.exists_subset_openFace hLc hne hd
  have hfL : U.openFace f ⊆ L := by
    obtain ⟨y, hy⟩ := hne
    refine (U.isPreconnected_openFace f).subset_left_of_subset_union hL
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun x hx => ?_) ⟨y, hLf hy, hy⟩
    by_cases h : x ∈ closure L
    · have hsk := (U.disjoint_openFace_skeleton f).notMem_of_mem_left hx
      rcases hcl h with ((h' | h') | h') | h'
      exacts [.inl h', absurd (Or.inl h') hsk, absurd (Or.inr (mem_iUnion.2 ⟨u, h'⟩)) hsk,
        absurd (Or.inr (mem_iUnion.2 ⟨j, h'⟩)) hsk]
    · exact .inr h
  have hside : ∀ k, U.side f k = u ∨ U.side f k = j := by
    intro k
    obtain ⟨z, hz⟩ : (stdTriangleSide k).Nonempty :=
      ⟨sidePath k (1 / 2),
        (sidePath_image k).subset (mem_image_of_mem _ ⟨one_half_pos, one_half_lt_one⟩)⟩
    have hx := (U.face_side f k).mapsTo hz
    have hzc : z ∈ closure stdTriangleInterior := by
      rw [← interior_stdTriangle,
        convex_stdTriangle.closure_interior_eq_closure_of_nonempty_interior
        ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
          rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩]
      exact subset_closure (stdTriangleSide_subset k hz)
    have hxL : U.face f z ∈ closure L := closure_mono hfL
      ((((U.face_continuousOn f) z (stdTriangleSide_subset k hz)).mono
        stdTriangleInterior_subset).mem_closure_image hzc)
    rcases hcl hxL with ((h | h) | h) | h
    · exact absurd (show U.face f z ∈ U.skeleton from Or.inr (mem_iUnion.2 ⟨_, hx⟩))
        (hd.notMem_of_mem_left h)
    · obtain ⟨t, ht, e⟩ := hx
      exact absurd (e ▸ h) ((U.edge _).notMem_marked t ht)
    · exact .inl (by_contra fun hne => (U.edge_disjoint hne).notMem_of_mem_left hx h)
    · exact .inr (by_contra fun hne => (U.edge_disjoint hne).notMem_of_mem_left hx h)
  have htwice : ∀ i : Fin U.numEdges,
      ((U.edge i).IsBoundary ∨ ∃ x ∈ (U.edge i).inner, x ∈ closure (L ∪ U.skeleton)ᶜ) →
        (Finset.univ.filter fun k => U.side f k = i).card ≤ 1 := by
    intro i hi
    let A := {p : Fin U.numFaces × Fin 3 | U.side p.1 p.2 = i}
    have hinj : Injective fun k : Fin 3 => (f, k) := fun a b h => (Prod.mk.inj h).2
    set B := (Finset.univ.filter fun k => U.side f k = i).image fun k => (f, k) with hB
    have hBc : B.card = (Finset.univ.filter fun k => U.side f k = i).card :=
      Finset.card_image_of_injective _ hinj
    have hBA : ↑B ⊆ A := by
      intro p hp
      simp only [hB, Finset.coe_image, mem_image] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      simpa [A] using hk
    rw [← hBc, ← ncard_coe_finset]
    rcases hi with hb | ⟨x, hx, hW⟩
    · exact (ncard_le_ncard hBA (toFinite _)).trans (U.ncard_boundary i hb).le
    · obtain ⟨g, k, ⟨y, hyg, hyW⟩, hgk⟩ := U.exists_side_of_mem_closure hx hW
        (disjoint_left.2 fun y hy h => hy (Or.inr h))
      have hgf : g ≠ f := fun e => hyW (Or.inl (hfL (e ▸ hyg)))
      have hnot : (g, k) ∉ (B : Set (Fin U.numFaces × Fin 3)) := by
        simp [hB, Ne.symm hgf]
      have h2 := ncard_le_ncard (insert_subset (show (g, k) ∈ A from hgk) hBA) (toFinite _)
      rw [ncard_insert_of_notMem hnot (toFinite _)] at h2
      have : A.ncard ≤ 2 := by
        rcases (U.edge i).isInterior_or_isBoundary with h | h
        · exact (U.ncard_interior i h).le
        · exact (U.ncard_boundary i h).le.trans (by norm_num)
      omega
  have h1 := htwice u (.inr hu)
  have h2 := htwice j hj
  have h3 : (Finset.univ : Finset (Fin 3)) ⊆ (Finset.univ.filter fun k => U.side f k = u) ∪
      Finset.univ.filter fun k => U.side f k = j := fun k _ => by simpa using hside k
  have := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  simp at this
  omega

end IdealTriangulation

namespace PolygonChart

variable (χ : PolygonChart S) (U : IdealTriangulation S)

/-- The boundary of the polygon lies in the skeleton of `U`; between corners it is injective; and
each of its points off the corners is on the boundary of the surface, or comes twice on the circle,
or borders a face outside the polygon. -/
structure IsBoundedBy : Prop where
  mem_skeleton : ∀ z ∈ sphere (0 : ℂ) 1, χ.toFun z ∈ U.skeleton
  injOn_arc : ∀ a b : ℝ, a < b → b ≤ a + 2 * π →
    (∀ θ ∈ Ioo a b, χ.toFun (Circle.exp θ) ∉ S.marked) →
      InjOn (fun θ => χ.toFun (Circle.exp θ)) (Ioo a b)
  other_side : ∀ z ∈ sphere (0 : ℂ) 1, χ.toFun z ∉ S.marked →
    χ.toFun z ∈ S.boundary ∨ (∃ w ∈ sphere (0 : ℂ) 1, w ≠ z ∧ χ.toFun w = χ.toFun z) ∨
      χ.toFun z ∈ closure (χ.region ∪ U.skeleton)ᶜ

variable {χ U}

/-- An edge through a polygon does not return to its corner if the rest of the skeleton in the
polygon is a connected piece which keeps away from it and reaches another point of the circle. -/
theorem lift_ne_of_preconnected {e : Fin U.numEdges} {K : Set ℂ} {u : ℝ → ℂ}
    (he : χ.region ∩ U.skeleton ⊆ (U.edge e).inner ∪ χ.toFun '' K) (hKb : K ⊆ ball 0 1)
    (hKc : IsPreconnected K) (hKu : ∀ s ∈ Ioo (0 : ℝ) 1, u s ∉ closure K)
    (hKend : K.Nonempty → ∃ z ∈ closure K, ‖z‖ = 1 ∧ z ≠ u 0) (huc : ContinuousOn u (Icc 0 1))
    (hui : InjOn u (Ioo 0 1)) (hum : MapsTo u (Ioo 0 1) (ball 0 1)) (h0 : ‖u 0‖ = 1)
    (hue : χ.toFun ∘ u '' Ioo 0 1 = (U.edge e).inner) (hm : χ.toFun (u 0) ∈ S.marked) :
    u 0 ≠ u 1 := by
  intro h01
  -- the loop as a Jordan curve
  let γ : ℝ → ℂ := fun s => u (s / 2)
  let δ : ℝ → ℂ := fun s => u ((1 + s) / 2)
  have hγ0 : γ 1 = δ 0 := by norm_num [γ, δ]
  have hδ1 : δ 1 = γ 0 := by norm_num [γ, δ, h01]
  have hu' : InjOn u (Ico 0 1) := by
    intro a ha b hb e
    rcases ha.1.eq_or_lt with rfl | ha' <;> rcases hb.1.eq_or_lt with rfl | hb'
    · rfl
    · exact absurd h0 (e ▸ mem_ball_zero_iff.1 (hum ⟨hb', hb.2⟩)).ne
    · exact absurd h0 (e.symm ▸ mem_ball_zero_iff.1 (hum ⟨ha', ha.2⟩)).ne
    · exact hui ⟨ha', ha.2⟩ ⟨hb', hb.2⟩ e
  have hcont := continuous_joinCurve hγ0 hδ1
    (huc.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (huc.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hinj : Injective (joinCurve γ δ) := by
    refine injective_joinCurve hγ0 hδ1 (fun a ha b hb e => ?_) (fun a ha b hb e => ?_)
      fun a ha b hb e => ?_
    · have := hu' ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ e
      linarith
    · have key : ∀ c ∈ Icc (0 : ℝ) 1, c ≠ 1 → δ 1 ≠ δ c := fun c hc hne h => by
        have h' := hu' (x₁ := (0 : ℝ)) ⟨le_rfl, zero_lt_one⟩ (x₂ := (1 + c) / 2)
          ⟨by linarith [hc.1], by linarith [hc.2.lt_of_ne hne]⟩ (by
            simp only [δ] at h
            rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, ← h01] at h
            exact h)
        linarith [hc.1]
      rcases ha.2.eq_or_lt with rfl | ha' <;> rcases hb.2.eq_or_lt with rfl | hb'
      · rfl
      · exact absurd e (key b hb hb'.ne)
      · exact absurd e.symm (key a ha ha'.ne)
      · have := hu' ⟨by linarith [ha.1], by linarith⟩ ⟨by linarith [hb.1], by linarith⟩ e
        linarith
    · have := hu' ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ e
      linarith [ha.1, hb.2]
  obtain ⟨P, hPc, hPi, hPS, hPo, hPb, hPf⟩ := exists_jordan_disc_param hcont hinj
  have hr : range (joinCurve γ δ) = u '' Icc 0 1 := by
    rw [range_joinCurve hγ0 hδ1]
    refine subset_antisymm ?_ fun x ⟨s, hs, e⟩ => ?_
    · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;>
        exact ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    · rcases le_or_gt s (1 / 2) with h | h
      · exact .inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, by simp [γ, ← e]⟩
      · exact .inr ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by simp [δ, ← e]⟩
  have huD : u '' Icc 0 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    exacts [mem_closedBall_zero_iff.2 h0.le, mem_closedBall_zero_iff.2 (h01 ▸ h0.le),
      ball_subset_closedBall (hum hs')]
  have hcl : closure (P '' ball 0 1) ⊆ closedBall 0 1 :=
    closure_subset_of_frontier_subset isBounded_closedBall (isPreconnected_compl_closedBall 0 1)
      hPo hPb (hPf ▸ hr ▸ huD)
  have hΩ : P '' ball 0 1 ⊆ ball 0 1 := by
    exact (interior_maximal (subset_closure.trans hcl) hPo).trans
      (interior_closedBall (0 : ℂ) one_ne_zero).subset
  have hclΩ : closure (P '' ball 0 1) = P '' ball 0 1 ∪ u '' Icc 0 1 := by
    rw [closure_eq_self_union_frontier, hPf, hr]
  set L := χ.toFun '' (P '' ball 0 1) with hLdef
  have hLo : IsOpen L := χ.isOpen_image_of_subset_ball hPo hΩ
  have hsk : ∀ x ∈ ball (0 : ℂ) 1, χ.toFun x ∈ U.skeleton → x ∈ u '' Ioo 0 1 ∨ x ∈ K :=
    fun x hx h => by
      rcases he ⟨mem_image_of_mem _ hx, h⟩ with h | ⟨y, hy, e⟩
      · obtain ⟨s, hs, e⟩ := hue.symm.subset h
        exact .inl ⟨s, hs, χ.injOn (hum hs) hx e⟩
      · exact .inr (χ.injOn (hKb hy) hx e ▸ hy)
  -- the rest of the skeleton keeps out of the disc bounded by the loop
  have hKP : Disjoint K (P '' ball 0 1) := by
    rw [disjoint_left]
    intro x hxK hxP
    have hsub : K ⊆ P '' ball 0 1 := by
      refine hKc.subset_left_of_subset_union hPo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_) ⟨x, hxK, hxP⟩
      by_contra hn
      rw [mem_union, mem_compl_iff, not_or, not_not] at hn
      rcases hclΩ.subset hn.2 with h | ⟨s, hs, rfl⟩
      · exact hn.1 h
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
        · exact (mem_ball_zero_iff.1 (hKb hy)).ne h0
        · exact (mem_ball_zero_iff.1 (hKb hy)).ne (h01 ▸ h0)
        · exact hKu s hs' (subset_closure hy)
    obtain ⟨z, hz, hz1, hz0⟩ := hKend ⟨x, hxK⟩
    rcases hclΩ.subset (closure_mono hsub hz) with h | ⟨s, hs, rfl⟩
    · exact (mem_ball_zero_iff.1 (hΩ h)).ne hz1
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      exacts [hz0 rfl, hz0 h01.symm, (mem_ball_zero_iff.1 (hum hs')).ne hz1]
  have hd : Disjoint L U.skeleton := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨s, hs, rfl⟩ := (hsk x (hΩ hx) h).resolve_right fun hK => hKP.notMem_of_mem_left hK hx
    have : u s ∈ frontier (P '' ball 0 1) := hPf ▸ hr ▸ ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    exact (hPo.frontier_eq ▸ this).2 hx
  refine U.false_of_lens hLo ?_ ?_ hd (u := e) (j := e) ?_ ?_ ?_
  · exact ((convex_ball (0 : ℂ) 1).isPreconnected.image P (hPc.mono ball_subset_closedBall)).image
      _ (χ.continuousOn.mono (hΩ.trans ball_subset_closedBall))
  · exact ((nonempty_ball.2 one_pos).image P).image _
  · refine (closure_minimal (t := χ.toFun '' closure (P '' ball 0 1)) (image_mono subset_closure)
      ((hPb.isCompact_closure).image_of_continuousOn (χ.continuousOn.mono hcl)).isClosed).trans ?_
    rw [hclΩ, image_union]
    refine union_subset (fun y hy => .inl (.inl (.inl hy))) ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    exacts [.inl (.inl (.inr hm)), .inl (.inl (.inr (h01 ▸ hm))), .inr (hue ▸ ⟨s, hs', rfl⟩)]
  all_goals
    have hw : ∃ x ∈ (U.edge e).inner, x ∈ closure (L ∪ U.skeleton)ᶜ := by
      have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      refine ⟨χ.toFun (u (1 / 2)), hue ▸ ⟨_, hs, rfl⟩, ?_⟩
      have hx : u (1 / 2) ∈ closure (ball (0 : ℂ) 1 \ (P '' closedBall 0 1 ∪ K)) := by
        by_contra h
        obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 (isClosed_closure.isOpen_compl.mem_nhds h)
        have : u (1 / 2) ∈ interior (P '' closedBall 0 1) :=
          ⟨V ∩ ball 0 1 ∩ (closure K)ᶜ,
            ⟨(hVo.inter isOpen_ball).inter isClosed_closure.isOpen_compl, fun y hy =>
              by_contra fun hn => hV hy.1.1
                (subset_closure ⟨hy.1.2, fun h => h.elim hn fun hK => hy.2 (subset_closure hK)⟩)⟩,
            ⟨hxV, hum hs⟩, hKu _ hs⟩
        have hfr : u (1 / 2) ∈ frontier (P '' ball 0 1) :=
          hPf ▸ hr ▸ ⟨_, Ioo_subset_Icc_self hs, rfl⟩
        exact (hPo.frontier_eq ▸ hfr).2 (interior_image_closedBall hPc hPi this)
      refine closure_mono ?_ (((χ.continuousOn _ (ball_subset_closedBall (hum hs))).mono
        (sdiff_subset.trans ball_subset_closedBall)).mem_closure_image hx)
      rintro _ ⟨y, ⟨hy, hyP⟩, rfl⟩ (⟨x, hx', e'⟩ | h)
      · exact hyP (.inl (χ.injOn (hΩ hx') hy e' ▸ image_mono ball_subset_closedBall hx'))
      · obtain ⟨s, hs', rfl⟩ := (hsk y hy h).resolve_right fun hK => hyP (.inr hK)
        refine hyP (.inl ?_)
        have : u s ∈ range (joinCurve γ δ) := hr.symm ▸ ⟨s, Ioo_subset_Icc_self hs', rfl⟩
        obtain ⟨z, hz⟩ := this
        exact ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le, (hPS z).trans hz⟩
  · exact hw
  · exact .inr hw

/-- A connected set in the skeleton off the marked points lies in one edge. -/
lemma exists_edge_of_preconnected {C : Set S.carrier} (hC : IsPreconnected C) (hne : C.Nonempty)
    (hsub : C ⊆ U.skeleton) (hm : Disjoint C S.marked) :
    ∃ j, C ⊆ (U.edge j).inner := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 ((hsub hx).resolve_left (hm.notMem_of_mem_left hx))
  refine ⟨j, fun y hy => ?_⟩
  have h := hC.subset_left_of_subset_union (U.isOpen_edgeStar j)
    (isOpen_biUnion fun i (_ : i ∈ ({j}ᶜ : Set _)) => U.isOpen_edgeStar i)
    (disjoint_iUnion₂_right.2 fun i hi => U.edgeStar_disjoint (Ne.symm hi))
    (fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hsub hz).resolve_left (hm.notMem_of_mem_left hz))
      rcases eq_or_ne i j with rfl | hne
      exacts [.inl (.inl hi), .inr (mem_biUnion hne (.inl hi))]) ⟨x, hx, .inl hj⟩ hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((hsub hy).resolve_left (hm.notMem_of_mem_left hy))
  rcases eq_or_ne i j with rfl | hij
  · exact hi
  · exact absurd h ((U.edgeStar_disjoint hij).notMem_of_mem_left (.inl hi))

/-- An edge through a polygon has further corners on both sides. -/
theorem exists_corner_between (hb : χ.IsBoundedBy U) {e : Fin U.numEdges}
    (he : χ.region ∩ U.skeleton ⊆ (U.edge e).inner) {u : ℝ → ℂ} (hu : IsDiscArc u)
    (hue : χ.toFun ∘ u '' Ioo 0 1 = (U.edge e).inner) (hm0 : χ.toFun (u 0) ∈ S.marked)
    (hm1 : χ.toFun (u 1) ∈ S.marked) {α β : ℝ} (hαβ : α < β) (hβα : β < α + 2 * π)
    (h0 : Circle.exp α = u 0) (h1 : Circle.exp β = u 1) :
    (∃ θ ∈ Ioo α β, χ.toFun (Circle.exp θ) ∈ S.marked) ∧
      ∃ θ ∈ Ioo β (α + 2 * π), χ.toFun (Circle.exp θ) ∈ S.marked := by
  classical
  obtain ⟨P₁, P₂, ⟨hc₁, hi₁, hS₁⟩, ⟨hc₂, hi₂, hS₂⟩, hK, hI, hb₁, hb₂⟩ :=
    exists_sides hu hαβ hβα h0 h1
  set D := closedBall (0 : ℂ) 1 with hD
  have hcb : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ D := fun t =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have hsk : ∀ x ∈ ball (0 : ℂ) 1, χ.toFun x ∈ U.skeleton → x ∈ u '' Icc 0 1 := fun x hx h => by
    obtain ⟨s, hs, e⟩ := hue.symm.subset (he ⟨mem_image_of_mem _ hx, h⟩)
    exact ⟨s, Ioo_subset_Icc_self hs, χ.injOn (hu.mapsTo hs) hx e⟩
  have key : ∀ (P Q : ℂ → ℂ) (b c : ℝ), ContinuousOn P D → ContinuousOn Q D →
      InjOn P D → InjOn Q D → MapsTo P (ball 0 1) (ball 0 1) → MapsTo Q (ball 0 1) (ball 0 1) →
      P '' D ∩ Q '' D ⊆ u '' Icc 0 1 → u 1 = circularArc β b 0 → circularArc β b 1 = u 0 →
      u 1 = circularArc β c 0 → circularArc β c 1 = u 0 →
      (∀ z : Circle, P z = joinCurve u (circularArc β b) z) →
      (∀ z : Circle, Q z = joinCurve u (circularArc β c) z) →
      P '' D ∪ Q '' D = D →
      InjOn (fun s => χ.toFun (circularArc β b s)) (Ioo 0 1) ∨
        (∃ s ∈ Ioo (0 : ℝ) 1, χ.toFun (circularArc β b s) ∈ S.marked) →
      ∃ s ∈ Ioo (0 : ℝ) 1, χ.toFun (circularArc β b s) ∈ S.marked := by
    intro P Q b c hPc hQc hPi hQi hPb hQb hPQ a0 a1 c0 c1 hPS hQS hPQD hinj
    rcases hinj with hinj | h
    swap
    · exact h
    by_contra! hno
    have hA : ∀ s, (circularArc β b s) ∈ sphere (0 : ℂ) 1 := fun s =>
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
    have hAc : ContinuousOn (fun s => χ.toFun (circularArc β b s)) (Ioo 0 1) :=
      χ.continuousOn.comp (Continuous.continuousOn (by unfold circularArc; fun_prop))
        fun s _ => sphere_subset_closedBall (hA s)
    obtain ⟨j, hj⟩ := exists_edge_of_preconnected (U := U)
      (isPreconnected_Ioo.image _ hAc) ((nonempty_Ioo.2 zero_lt_one).image _)
      (image_subset_iff.2 fun s _ => hb.mem_skeleton _ (hA s))
      (disjoint_left.2 fun y ⟨s, hs, e⟩ h =>
        hno s hs (by rw [← e] at h; exact h))
    have hPu : ∀ s ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * s)) = u s ∧
        Q (Circle.exp (π * s)) = u s := fun s hs => by
      rw [hPS, hQS, joinCurve_exp a0 a1 ⟨hs.1, by linarith [hs.2]⟩,
        joinCurve_exp c0 c1 ⟨hs.1, by linarith [hs.2]⟩]
      simp [joinArcs, hs.2]
    have hPA : ∀ s ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * (1 + s))) = circularArc β b s :=
      fun s hs => by
        rw [hPS, joinCurve_exp a0 a1 ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          joinArcs_one_add a0 hs.1]
    have hPball := notMem_arc_of_mem_image_ball hPi fun s hs => (hPu s hs).1
    have hQball := notMem_arc_of_mem_image_ball hQi fun s hs => (hPu s hs).2
    set L := χ.toFun '' (P '' ball 0 1) with hLdef
    have hPbs : P '' ball 0 1 ⊆ ball 0 1 := hPb.image_subset
    have hLo : IsOpen L := by
      exact χ.isOpen_image_of_subset_ball (isOpen_image_of_continuousOn_injOn (E := ℂ) isOpen_ball
        (hPc.mono ball_subset_closedBall) (hPi.mono ball_subset_closedBall)) hPbs
    have hd : Disjoint L U.skeleton := by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ h
      exact hPball x hx (hsk x (hPbs hx) h)
    -- what lies just beyond the piece
    have hbeyond : χ.toFun '' (Q '' ball 0 1) ⊆ (L ∪ U.skeleton)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ (⟨x, hx, e'⟩ | h)
      · have hxy : x = y := χ.injOn (hPbs hx) (hQb.image_subset hy) e'
        subst hxy
        exact hQball x hy
          (hPQ ⟨image_mono ball_subset_closedBall hx, image_mono ball_subset_closedBall hy⟩)
      · exact hQball y hy (hsk y (hQb.image_subset hy) h)
    have hQD : ∀ z ∈ D, Q z ∈ D := fun z hz => hPQD.subset (Or.inr (mem_image_of_mem Q hz))
    have hclQ : ∀ z ∈ D, χ.toFun (Q z) ∈ closure (L ∪ U.skeleton)ᶜ := fun z hz => by
      refine closure_mono (image_comp χ.toFun Q (ball 0 1) ▸ hbeyond) ?_
      refine (((χ.continuousOn.comp hQc hQD) z hz).mono ball_subset_closedBall).mem_closure_image ?_
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    refine U.false_of_lens hLo
      (((convex_ball (0 : ℂ) 1).isPreconnected.image P (hPc.mono ball_subset_closedBall)).image _
        (χ.continuousOn.mono (hPbs.trans ball_subset_closedBall)))
      (((nonempty_ball.2 one_pos).image P).image _) hd (u := e) (j := j) ?_ ?_ ?_
    · have hPDD : P '' D ⊆ D := fun x hx => hPQD.subset (Or.inl hx)
      refine (closure_minimal (t := χ.toFun '' (P '' D))
        (image_mono (image_mono ball_subset_closedBall))
        (((isCompact_closedBall _ _).image_of_continuousOn hPc).image_of_continuousOn
          (χ.continuousOn.mono hPDD)).isClosed).trans ?_
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hD, ← ball_union_sphere] at hz
      rcases hz with hz | hz
      · exact .inl (.inl (.inl ⟨P z, mem_image_of_mem _ hz, rfl⟩))
      obtain ⟨x, hx, he'⟩ := exists_exp_pi_mul_eq ⟨z, hz⟩
      have hzx : z = Circle.exp (π * x) := (congrArg Subtype.val he').symm
      rcases le_or_gt x 1 with h | h
      · rw [hzx, (hPu x ⟨hx.1, h⟩).1]
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (⟨hx.1, h⟩ : x ∈ Icc (0 : ℝ) 1) with
          rfl | rfl | hx'
        exacts [.inl (.inl (.inr hm0)), .inl (.inl (.inr hm1)),
          .inl (.inr (hue ▸ ⟨x, hx', rfl⟩))]
      · rw [hzx, show π * x = π * (1 + (x - 1)) by ring, hPA _ ⟨by linarith, by linarith [hx.2]⟩]
        exact .inr (hj ⟨x - 1, ⟨by linarith, by linarith [hx.2]⟩, rfl⟩)
    · have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      refine ⟨χ.toFun (u (1 / 2)), hue ▸ ⟨_, hs, rfl⟩, ?_⟩
      rw [← (hPu _ (Ioo_subset_Icc_self hs)).2]
      exact hclQ _ (hcb _)
    · have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      have hxj := hj (mem_image_of_mem _ hs)
      rcases hb.other_side _ (hA (1 / 2)) (hno _ hs) with h | ⟨w, hw, hwz, e'⟩ | h
      · rcases (U.edge j).isInterior_or_isBoundary with h' | h'
        · exact absurd (h' hxj) ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right h)
        · exact .inl h'
      · refine .inr ⟨_, hxj, e' ▸ ?_⟩
        rcases (hPQD.symm ▸ (sphere_subset_closedBall hw : w ∈ D) :
          w ∈ P '' D ∪ Q '' D) with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
        · exfalso
          rw [hD, ← ball_union_sphere] at hz
          rcases hz with hz | hz
          · exact (mem_ball_zero_iff.1 (hPb hz)).ne (mem_sphere_zero_iff_norm.1 hw)
          obtain ⟨x, hx, he'⟩ := exists_exp_pi_mul_eq ⟨z, hz⟩
          have hzx : z = Circle.exp (π * x) := (congrArg Subtype.val he').symm
          rcases le_or_gt x 1 with h | h
          · rw [hzx, (hPu x ⟨hx.1, h⟩).1] at hw e'
            rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (⟨hx.1, h⟩ : x ∈ Icc (0 : ℝ) 1) with
              rfl | rfl | hx'
            · exact hno _ hs (e' ▸ hm0)
            · exact hno _ hs (e' ▸ hm1)
            · exact (mem_ball_zero_iff.1 (hu.mapsTo hx')).ne (mem_sphere_zero_iff_norm.1 hw)
          · rw [hzx, show π * x = π * (1 + (x - 1)) by ring,
              hPA _ ⟨by linarith, by linarith [hx.2]⟩] at hwz e'
            exact hwz (congrArg _
              (hinj ⟨by linarith, by linarith [hx.2]⟩ hs e'))
        · exact hclQ z hz
      · refine .inr ⟨_, hxj, closure_mono (compl_subset_compl.2 ?_) h⟩
        exact union_subset_union_left _ (image_mono hPbs)
  have e₀ : ∀ b, u 1 = circularArc β b 0 := fun b => by simp [circularArc, h1]
  have e₁ : circularArc β α 1 = u 0 := by simp [circularArc, h0]
  have e₂ : circularArc β (α + 2 * π) 1 = u 0 := by simp [circularArc, Circle.exp_add, h0]
  have hinjA : ∀ a c : ℝ, a < c → c ≤ a + 2 * π →
      InjOn (fun θ => χ.toFun (Circle.exp θ)) (Ioo a c) ∨
        ∃ θ ∈ Ioo a c, χ.toFun (Circle.exp θ) ∈ S.marked := fun a c h h' =>
    or_iff_not_imp_right.2 fun hn => hb.injOn_arc a c h h' fun θ hθ hm => hn ⟨θ, hθ, hm⟩
  constructor
  · obtain ⟨s, hs, h⟩ := key P₁ P₂ α (α + 2 * π) hc₁ hc₂ hi₁ hi₂ hb₁ hb₂ hI (e₀ _) e₁ (e₀ _) e₂
      hS₁ hS₂ hK (by
        rcases hinjA α β hαβ (by linarith) with h | ⟨θ, hθ, h⟩
        · refine .inl fun s hs t ht e => ?_
          have := h (x₁ := β + s * (α - β)) ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1]⟩
            (x₂ := β + t * (α - β)) ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1]⟩ e
          nlinarith
        · refine .inr ⟨(β - θ) / (β - α), ⟨div_pos (by linarith [hθ.2]) (by linarith),
            (div_lt_one (by linarith)).2 (by linarith [hθ.1])⟩, ?_⟩
          have hθ' : β + (β - θ) / (β - α) * (α - β) = θ := by
            field_simp [show β - α ≠ 0 by linarith]
            ring
          rw [circularArc, hθ']
          exact h)
    exact ⟨β + s * (α - β), ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1]⟩, h⟩
  · obtain ⟨s, hs, h⟩ := key P₂ P₁ (α + 2 * π) α hc₂ hc₁ hi₂ hi₁ hb₂ hb₁
      ((inter_comm _ _).trans_subset hI) (e₀ _) e₂ (e₀ _) e₁ hS₂ hS₁
      ((union_comm _ _).trans hK) (by
        rcases hinjA β (α + 2 * π) hβα (by linarith) with h | ⟨θ, hθ, h⟩
        · refine .inl fun s hs t ht e => ?_
          have := h (x₁ := β + s * (α + 2 * π - β))
            ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
            (x₂ := β + t * (α + 2 * π - β))
            ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩ e
          nlinarith
        · refine .inr ⟨(θ - β) / (α + 2 * π - β), ⟨div_pos (by linarith [hθ.1]) (by linarith),
            (div_lt_one (by linarith)).2 (by linarith [hθ.2])⟩, ?_⟩
          have hθ' : β + (θ - β) / (α + 2 * π - β) * (α + 2 * π - β) = θ := by
            field_simp [show α + 2 * π - β ≠ 0 by linarith]
            ring
          rw [circularArc, hθ']
          exact h)
    exact ⟨β + s * (α + 2 * π - β), ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩, h⟩

end PolygonChart

end Canon

end
