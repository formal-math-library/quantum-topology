import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Backtrack
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ArcLift
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FareyCocycle
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitPieces
import Mathlib.Data.Finset.Sort

/-!
# A path along an edge returns to a side

The lift of a transverse path to the Farey covering runs through one triangle after the other. If
the cusps at its ends span a Farey edge, as they do for a path isotopic to an edge, and the path
meets an edge at all, then one of its pieces has both ends on one closed side of its triangle: the
path comes back over the side by which it entered, or it leaves its corner over a side at that
corner.

## Main results

* `Canon.IdealTriangulation.exists_isReturn`
* `Canon.IdealTriangulation.IsFacePiece.ends_ne_of_isEdge`
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

open ModularWord FareyCusp

private abbrev E := EuclideanSpace ℝ (Fin 2)

variable {S : MarkedSurface} {T : IdealTriangulation S} {γ : ℝ → S.carrier} {u v : ℝ}
  {f : Fin T.numFaces} {z : ℝ → E}

/-- A piece with both ends on the closed side `k` of its triangle, one of them at a hit. -/
def IsReturn (T : IdealTriangulation S) (γ : ℝ → S.carrier) (f : Fin T.numFaces) (k : Fin 3)
    (u v : ℝ) (z : ℝ → E) : Prop :=
  T.IsFacePiece γ f u v z ∧ z u ∈ sidePath k '' Icc 0 1 ∧ z v ∈ sidePath k '' Icc 0 1 ∧
    (u ∈ T.edgeHits γ ∨ v ∈ T.edgeHits γ)

/-- An open side is in the closed side. -/
lemma stdTriangleSide_subset_image_sidePath (k : Fin 3) :
    stdTriangleSide k ⊆ sidePath k '' Icc 0 1 := by
  rw [← sidePath_image]
  exact image_mono Ioo_subset_Icc_self

/-- The corners at the ends of a side are on the closed side. -/
lemma stdTriangleVertex_mem_image_sidePath {k n : Fin 3} (h : n ≠ k + 2) :
    stdTriangleVertex n ∈ sidePath k '' Icc 0 1 := by
  rcases (show ∀ n k : Fin 3, n ≠ k + 2 → n = k ∨ n = k + 1 by decide) n k h with rfl | rfl
  · exact ⟨0, left_mem_Icc.2 zero_le_one, by simp [sidePath]⟩
  · exact ⟨1, right_mem_Icc.2 zero_le_one, by simp [sidePath]⟩

variable [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]
  {G : ℝ → T.CrossingSpace T.fareyCocycle} {c c' : T.Cusp T.fareyCocycle}

/-- Over a piece the sheet of the lift in the face is constant. -/
lemma IsFacePiece.sheet_eq (h : T.IsFacePiece γ f u v z)
    (hG : T.LiftJoins T.fareyCocycle γ G c c') {s t : ℝ} (hs : s ∈ Ioo u v) (ht : t ∈ Ioo u v) :
    T.sheet T.fareyCocycle (.inl f) (G s) = T.sheet T.fareyCocycle (.inl f) (G t) :=
  T.sheet_eq_of_isPreconnected _ isPreconnected_Ioo (hG.1.mono h.Ioo_subset)
    (fun r hr => by
      show (T.crossingProj T.fareyCocycle (G r)).1 ∈ T.openFace f
      rw [hG.2.1 r (h.Ioo_subset hr), ← h.face_eq r (Ioo_subset_Icc_self hr)]
      exact mem_image_of_mem _ (h.mapsTo hr)) hs ht

/-- Near an end at the corner `n` the lift is in that corner of its triangle. -/
lemma IsFacePiece.cuspFarey_eq (h : T.IsFacePiece γ f u v z)
    (hG : T.LiftJoins T.fareyCocycle γ G c c') {e : ℝ} {d : T.Cusp T.fareyCocycle} {l : Filter ℝ}
    [l.NeBot] (hle : l ≤ 𝓝 e) (hmem : Ioo u v ∈ l) (he : e ∈ Icc u v)
    (hd : ∀ᶠ s in l, T.HasCusp T.fareyCocycle (G s) d) {n : Fin 3}
    (hn : z e = stdTriangleVertex n) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo u v) :
    T.cuspFarey d = corner (T.sheet T.fareyCocycle (.inl f) (G s₀)) n := by
  have hlim : Tendsto z l (𝓝 (stdTriangleVertex n)) := hn ▸ Tendsto.mono_left (h.continuousOn e he)
    (le_inf hle (le_principal_iff.2 (mem_of_superset hmem Ioo_subset_Icc_self)))
  have hcorner : ∀ᶠ s in l, 1 - T.depth < stdTriangleCoord n (z s) :=
    ((continuous_stdTriangleCoord n).tendsto _ |>.comp hlim).eventually (lt_mem_nhds (by
      rw [stdTriangleCoord_vertex, if_pos rfl]; linarith [T.isSmallDepth_depth.1]))
  obtain ⟨s, hs, hsc, hsd⟩ :=
    (Filter.Eventually.and (p := (· ∈ Ioo u v)) hmem (hcorner.and hd)).exists
  rw [← cusp_unique (⟨((f, n), T.sheet T.fareyCocycle (.inl f) (G s)), ⟨z s, ?_, hsc,
    .inl ⟨h.mapsTo hs, rfl⟩⟩, rfl⟩ : T.HasCusp T.fareyCocycle (G s) _) hsd, h.sheet_eq hG hs hs₀]
  · rfl
  · rw [h.face_eq s (Ioo_subset_Icc_self hs), hG.2.1 s (h.Ioo_subset hs)]

/-- A path without hits along an edge runs between two different corners. -/
theorem IsFacePiece.ends_ne_of_isEdge (h : T.IsFacePiece γ f 0 1 z) (hγ : IsMarkedPath γ)
    (hG : T.LiftJoins T.fareyCocycle γ G c c') (he : IsEdge (T.cuspFarey c) (T.cuspFarey c')) :
    z 0 ≠ z 1 := by
  intro hz
  obtain ⟨n, hn⟩ := h.exists_vertex_eq (left_mem_Icc.2 zero_le_one) hγ.zero_mem
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rw [h.cuspFarey_eq hG (e := 0) nhdsWithin_le_nhds (Ioo_mem_nhdsGT one_pos)
      (left_mem_Icc.2 zero_le_one) hG.2.2.1 hn hmid,
    h.cuspFarey_eq hG (e := 1) nhdsWithin_le_nhds (Ioo_mem_nhdsLT zero_lt_one)
      (right_mem_Icc.2 zero_le_one) hG.2.2.2 (hz ▸ hn) hmid] at he
  exact he.ne rfl

/-- At a hit the sheets of the two pieces are glued along the two sides of the crossing. -/
lemma corner_eq_of_crossing (hG : T.LiftJoins T.fareyCocycle γ G c c') {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (hs : T.side p.1 p.2 = T.side q.1 q.2) (hm : γ t ∈ (T.edge (T.side p.1 p.2)).inner)
    (hl : ∀ᶠ s in 𝓝[<] t, γ s ∈ T.face p.1 '' stdTriangleSector p.2)
    (hr : ∀ᶠ s in 𝓝[>] t, γ s ∈ T.face q.1 '' stdTriangleSector q.2) {a b : ModularWord}
    (ha : ∀ᶠ s in 𝓝[<] t, T.sheet T.fareyCocycle (.inl p.1) (G s) = a)
    (hb : ∀ᶠ s in 𝓝[>] t, T.sheet T.fareyCocycle (.inl q.1) (G s) = b) :
    corner b q.2 = corner a (p.2 + 1) ∧ corner b (q.2 + 1) = corner a p.2 := by
  have hproj : ∀ s ∈ Ioo (0 : ℝ) 1, (T.crossingProj T.fareyCocycle (G s)).1 = γ s := hG.2.1
  have hev : ∀ᶠ s in 𝓝 t, T.sheet T.fareyCocycle (.inr (T.side p.1 p.2)) (G s) =
      T.sheet T.fareyCocycle (.inr (T.side p.1 p.2)) (G t) :=
    (hG.1.continuousAt (isOpen_Ioo.mem_nhds ht)).eventually
      (T.eventually_sheet_eq _ (c := .inr (T.side p.1 p.2))
        (show (T.crossingProj T.fareyCocycle (G t)).1 ∈ T.edgeStar _ from
          .inl (hproj t ht ▸ hm)))
  have hI := eventually_mem_nhds_iff.2 (isOpen_Ioo.mem_nhds ht)
  obtain ⟨s, hs₁, hsa, hse, hsI⟩ := (hl.and (ha.and ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds ht))))).exists
  obtain ⟨r, hr₁, hrb, hre, hrI⟩ := (hr.and (hb.and ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds ht))))).exists
  have e₁ := T.sheet_edgeStar T.fareyCocycle (e := G s) (hproj s hsI ▸ hs₁)
  have e₂ := T.sheet_edgeStar T.fareyCocycle (e := G r) (hproj r hrI ▸ hr₁)
  rw [hse, hsa, fareyCocycle_apply] at e₁
  rw [← hs, hre, hrb, fareyCocycle_apply] at e₂
  exact corner_of_turn (T.crossingWord_eq hne hs (e₁.symm.trans e₂))

/-- **A path along an edge returns**: a transverse path with a hit whose lift joins the ends of a
Farey edge has a piece with both ends on one closed side. -/
theorem exists_isReturn (hγ : IsMarkedPath γ) (htr : T.IsTransverse γ)
    (hG : T.LiftJoins T.fareyCocycle γ G c c') (he : IsEdge (T.cuspFarey c) (T.cuspFarey c'))
    (hne : (T.edgeHits γ).Nonempty) : ∃ f k u v z, T.IsReturn γ f k u v z := by
  classical
  set H := htr.1.toFinset
  obtain ⟨n, hn⟩ : ∃ n, H.card = n + 1 :=
    ⟨H.card - 1, by have : 0 < H.card := Finset.card_pos.2 ((htr.1.toFinset_nonempty).2 hne); omega⟩
  -- the times `τ 0 = 0`, the hits, `τ (n + 2) = 1`
  let τ : ℕ → ℝ := fun j =>
    if h : 0 < j ∧ j ≤ n + 1 then H.orderEmbOfFin hn ⟨j - 1, by omega⟩
    else if j = 0 then 0 else 1
  have τ0 : τ 0 = 0 := by simp [τ]
  have τ1 : τ (n + 2) = 1 := by simp [τ]
  have τhit : ∀ j, 0 < j → j ≤ n + 1 → τ j ∈ T.edgeHits γ := fun j h₁ h₂ => by
    simp only [τ, dif_pos (And.intro h₁ h₂)]
    exact htr.1.mem_toFinset.1 (H.orderEmbOfFin_mem hn _)
  have τlt : ∀ j ≤ n + 1, τ j < τ (j + 1) := fun j hj => by
    rcases j.eq_zero_or_pos with rfl | h0
    · rw [τ0]
      exact (τhit 1 one_pos (by omega)).1.1
    · rcases hj.eq_or_lt with rfl | hj'
      · rw [τ1]
        exact (τhit (n + 1) h0 le_rfl).1.2
      · simp only [τ, dif_pos (And.intro h0 hj),
          dif_pos (And.intro (Nat.succ_pos j) (show j + 1 ≤ n + 1 by omega))]
        exact (H.orderEmbOfFin hn).strictMono (show j - 1 < j + 1 - 1 by omega)
  have τmem : ∀ j ≤ n + 2, τ j ∈ Icc (0 : ℝ) 1 := fun j hj => by
    rcases j.eq_zero_or_pos with rfl | h0
    · rw [τ0]; exact left_mem_Icc.2 zero_le_one
    · rcases hj.eq_or_lt with rfl | hj'
      · rw [τ1]; exact right_mem_Icc.2 zero_le_one
      · exact Ioo_subset_Icc_self (τhit j h0 (by omega)).1
  have τmono : ∀ j k, j ≤ k → k ≤ n + 2 → τ j ≤ τ k := fun j k hjk => by
    induction hjk with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun hk => (ih (by omega)).trans (τlt _ (by omega)).le
  have hno : ∀ j ≤ n + 1, ∀ s ∈ Ioo (τ j) (τ (j + 1)), s ∉ T.edgeHits γ := fun j hj s hs hsH => by
    obtain ⟨i, hi⟩ : ∃ i, H.orderEmbOfFin hn i = s := by
      have : s ∈ Set.range (H.orderEmbOfFin hn) := by
        rw [Finset.range_orderEmbOfFin]; exact htr.1.mem_toFinset.2 hsH
      exact this
    have hi' : τ (i.1 + 1) = s := by
      rw [← hi]
      simp only [τ, dif_pos (And.intro (Nat.succ_pos i.1) (show i.1 + 1 ≤ n + 1 by omega))]
      rfl
    rcases Nat.lt_or_ge j (i.1 + 1) with h | h
    · exact absurd (τmono (j + 1) (i.1 + 1) h (by omega)) (by rw [hi']; exact hs.2.not_ge)
    · exact absurd (τmono (i.1 + 1) j h (by omega)) (by rw [hi']; exact hs.1.not_ge)
  have hpiece : ∀ j : ℕ, ∃ f z, j ≤ n + 1 → T.IsFacePiece γ f (τ j) (τ (j + 1)) z := fun j => by
    by_cases hj : j ≤ n + 1
    · obtain ⟨f, z, hz⟩ := exists_isFacePiece hγ htr (τmem j (by omega)).1 (τlt j hj)
        (τmem (j + 1) (by omega)).2
        (j.eq_zero_or_pos.imp (fun h : j = 0 => h ▸ τ0) fun h => τhit j h hj)
        (hj.eq_or_lt.imp (fun h : j = n + 1 => h ▸ τ1) fun h => τhit (j + 1) (Nat.succ_pos j) h)
        (hno j hj)
      exact ⟨f, z, fun _ => hz⟩
    · obtain ⟨f, -⟩ : ∃ f : Fin T.numFaces, True := by
        obtain ⟨t, ht⟩ := hne
        obtain ⟨p, -⟩ := htr.2 t ht
        exact ⟨p.1, trivial⟩
      exact ⟨f, fun _ => 0, fun h => absurd h hj⟩
  choose fs zs hzs using hpiece
  let a : ℕ → ModularWord := fun j =>
    T.sheet T.fareyCocycle (.inl (fs j)) (G ((τ j + τ (j + 1)) / 2))
  have hmid : ∀ j ≤ n + 1, (τ j + τ (j + 1)) / 2 ∈ Ioo (τ j) (τ (j + 1)) := fun j hj => by
    have := τlt j hj; constructor <;> linarith
  have hcross : ∀ j ≤ n, ∃ k l : Fin 3,
      zs j (τ (j + 1)) ∈ stdTriangleSide k ∧ zs (j + 1) (τ (j + 1)) ∈ stdTriangleSide l ∧
        corner (a (j + 1)) l = corner (a j) (k + 1) ∧
        corner (a (j + 1)) (l + 1) = corner (a j) k := fun j hj => by
    have hh := τhit (j + 1) (Nat.succ_pos j) (by omega)
    obtain ⟨p, q, hpq, hs, hm, hl, hr⟩ := htr.2 _ hh
    obtain ⟨hp, hk⟩ := (hzs j (by omega)).right_side hh hl
    obtain ⟨hq, hl'⟩ := (hzs (j + 1) (by omega)).left_side hh hr
    refine ⟨p.2, q.2, hk, hl', corner_eq_of_crossing hG hh.1 hpq hs hm hl hr ?_ ?_⟩
    · rw [hp]
      filter_upwards [Ioo_mem_nhdsLT (τlt j (by omega))] with s hs'
      exact (hzs j (by omega)).sheet_eq hG hs' (hmid j (by omega))
    · rw [hq]
      filter_upwards [Ioo_mem_nhdsGT (τlt (j + 1) (by omega))] with s hs'
      exact (hzs (j + 1) (by omega)).sheet_eq hG hs' (hmid (j + 1) (by omega))
  choose! K L hK hL h₁ h₂ using hcross
  obtain ⟨m₀, hm₀⟩ := (hzs 0 (by omega)).exists_vertex_eq
    (left_mem_Icc.2 (τlt 0 (by omega)).le) (τ0 ▸ hγ.zero_mem)
  obtain ⟨m₁, hm₁⟩ := (hzs (n + 1) le_rfl).exists_vertex_eq
    (right_mem_Icc.2 (τlt (n + 1) le_rfl).le)
    (show γ (τ (n + 2)) ∈ S.marked from τ1 ▸ hγ.one_mem)
  have hc : T.cuspFarey c = corner (a 0) m₀ := (hzs 0 (by omega)).cuspFarey_eq hG
    (e := τ 0) nhdsWithin_le_nhds (Ioo_mem_nhdsGT (τlt 0 (by omega)))
    (left_mem_Icc.2 (τlt 0 (by omega)).le) (τ0 ▸ hG.2.2.1) hm₀ (hmid 0 (by omega))
  have hc' : T.cuspFarey c' = corner (a (n + 1)) m₁ := (hzs (n + 1) le_rfl).cuspFarey_eq hG
    (e := τ (n + 2)) nhdsWithin_le_nhds (Ioo_mem_nhdsLT (τlt (n + 1) le_rfl))
    (right_mem_Icc.2 (τlt (n + 1) le_rfl).le) (τ1 ▸ hG.2.2.2) hm₁ (hmid (n + 1) le_rfl)
  rw [hc, hc'] at he
  rcases exists_backtrack (N := n + 1) n.succ_pos (a := a) (k := K) (l := fun j => L (j - 1))
      (fun j hj => by simpa using h₁ j (by omega)) (fun j hj => by simpa using h₂ j (by omega)) he
    with ⟨j, hj₀, hj, hjk⟩ | h | h
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine ⟨_, K (i + 1), _, _, _, hzs (i + 1) (by omega), ?_,
      stdTriangleSide_subset_image_sidePath _ (hK (i + 1) (by omega)), .inl (τhit _ hj₀ hj.le)⟩
    rw [hjk]
    exact stdTriangleSide_subset_image_sidePath _ (by simpa using hL i (by omega))
  · exact ⟨_, K 0, _, _, _, hzs 0 (by omega), hm₀ ▸ stdTriangleVertex_mem_image_sidePath h,
      stdTriangleSide_subset_image_sidePath _ (hK 0 (by omega)),
      .inr (τhit 1 one_pos (by omega))⟩
  · exact ⟨_, L n, _, _, _, hzs (n + 1) le_rfl,
      stdTriangleSide_subset_image_sidePath _ (hL n le_rfl),
      (show zs (n + 1) (τ (n + 2)) = stdTriangleVertex m₁ from hm₁) ▸
        stdTriangleVertex_mem_image_sidePath (by simpa using h),
      .inl (τhit (n + 1) n.succ_pos le_rfl)⟩

end Canon.IdealTriangulation

end
