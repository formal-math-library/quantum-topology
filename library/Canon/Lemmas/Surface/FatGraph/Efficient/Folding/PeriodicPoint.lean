/-
A periodic point of the stretched map of one orbit of monogons.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.CuspFaces
import Canon.Lemmas.Surface.FatGraph.Efficient.Folding.MonogonProngs
import Canon.Lemmas.Surface.FatGraph.Gluing.PeriodicPoint
import Canon.Lemmas.Surface.FatGraph.Gluing.PunctureClasses

/-!
# One orbit of monogons

When the stretched map of gluing data permutes the punctures transitively, no vertex is marked and
the permutation of the boundary cycles is transitive.  A cycle whose image is a monogon is a
monogon, so one monogon makes every cycle one.  Then there is no link and one cusp on every
cycle, so the map has a periodic point off the punctures.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.GluingData.marked_eq_empty`: no puncture is on the graph.
* `Surface.FatGraph.FatMap.GluingData.forall_isMonogonFace`: all cycles are monogons.
* `Surface.FatGraph.FatMap.GluingData.exists_periodic`: the periodic point.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- Darts with one boundary cycle. -/
theorem sameFace_iff_face_eq {d e : G.Dart} : G.SameFace d e ↔ G.face d = G.face e :=
  ⟨fun ⟨n, h⟩ => h ▸ (face_iterate_next d n).symm, fun h => FatMap.GluingData.sameFace_iff.2
    (Equiv.Perm.sameCycle_apply_right.2 (Quotient.exact h))⟩

namespace FatMap.GluingData

open Folding Rectangles

variable {g : FatMap G G} {D : g.GluingData}

/-- A monogon has one cusp and no link. -/
theorem IsMonogonFace.eq_of_cusps {e c c' : G.Dart} (h : D.IsMonogonFace e) (hc : c ∈ D.cusps)
    (hc' : c' ∈ D.cusps) (he : G.face e = G.face c) (he' : G.face e = G.face c') : c = c' :=
  h.1 c hc c' hc' (sameFace_iff_face_eq.2 he) (sameFace_iff_face_eq.2 he')

/-- The corners of a monogon other than its cusp are leaves. -/
theorem IsMonogonFace.isPeak {e d : G.Dart} (h : D.IsMonogonFace e) (he : G.face e = G.face d)
    (hd : ¬ D.along.IsPeak d) : D.cross.IsPeak d := by
  obtain ⟨c, rfl, -⟩ := exists_next_eq d
  exact (cross_isPeak_iff (D := D)).2 (h.2 c (sameFace_iff_face_eq.2 (he.trans (face_next c)))
    fun hc => hd ((along_isPeak_iff (D := D)).2 ⟨c, hc, rfl⟩))

variable {π : Equiv.Perm G.Face}
  (hπ : ∀ c ∈ D.cusps, π (G.face c) = G.face (D.cuspMap c))
  (horb : ∀ x ∈ D.toFolding.punctures, ∀ y ∈ D.toFolding.punctures,
    ∃ i : ℕ, D.toFolding.stretch^[i] x = y)

include hπ in
/-- The iterates carry the zero of a cycle to the zero of the cycle at its iterated image. -/
theorem exists_iterate_zero {d : G.Dart} {t : ℝ} (ht : t ∈ Set.Icc 0 (D.w d))
    (h0 : D.along.height d t = 0) : ∀ i : ℕ, ∃ (a : G.Dart × ℝ)
      (ha : a.2 ∈ Set.Icc 0 (D.toFolding.len a.1)), D.along.height a.1 a.2 = 0 ∧
      G.face a.1 = (π ^ i) (G.face d) ∧
      D.toFolding.stretch^[i] (D.toFolding.panels.pt (D.toFolding.point (longPt (d, t))
        (inRect_longPt (R := D.toFolding.toRectangles) ht))) =
        D.toFolding.panels.pt (D.toFolding.point (longPt a) (inRect_longPt ha))
  | 0 => ⟨(d, t), ht, h0, by simp, rfl⟩
  | i + 1 => by
    obtain ⟨⟨e, u⟩, hu, h0', hf, he⟩ := exists_iterate_zero ht h0 i
    obtain ⟨d', t', himg, hz, hf'⟩ := D.exists_image_zero hπ hu h0'
    refine ⟨(d', t'), (inRect_of_isImage himg).1, hz, ?_, ?_⟩
    · rw [hf', show G.face e = _ from hf, pow_succ', Equiv.Perm.mul_apply]
    · rw [Function.iterate_succ_apply', he]
      exact D.toFolding.stretch_point _ _ himg

variable (D) in
/-- A zero on every boundary cycle. -/
theorem exists_zero_mem (O : G.Face) : ∃ d t, G.face d = O ∧ t ∈ Set.Icc 0 (D.w d) ∧
    D.along.height d t = 0 := by
  obtain ⟨e, rfl⟩ := Quotient.exists_rep O
  obtain ⟨⟨d, t⟩, hd, ht, h0⟩ := D.toFolding.exists_zero_along e
  exact ⟨d, t, Quotient.sound hd.symm, Set.Ico_subset_Icc_self ht, h0⟩

include hπ horb in
/-- **No puncture is on the graph**, as some puncture is off it. -/
theorem marked_eq_empty (e : G.Dart) : G.marked = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun u hu => ?_
  obtain ⟨z, hz⟩ := D.cross.exists_height_eq_zero u
  obtain ⟨⟨d, t⟩, hd, ht, hred⟩ := D.cross.exists_loc D.isLength_v.1 u z
  have h0 : D.cross.height d t = 0 := by
    rw [← D.cross.height_pos u (p := (d, t)) hd, ← D.cross.height_red D.isLength_v.1 u 0, hred 0,
      D.cross.height_red, hz]
  have hdm : d ∈ G.marked := (SameVertex.mem_marked (G := G) hd).1 hu
  have ht' := Set.Ico_subset_Icc_self ht
  obtain ⟨d₀, t₀, -, ht₀, h₀⟩ := D.exists_zero_mem (G.face e)
  have hin : D.toFolding.InRect (shortPt (d, t)) := inRect_shortPt ht'
  obtain ⟨i, hi⟩ := horb _ (D.toFolding.pt_longPt_mem_punctures (a := (d₀, t₀)) ht₀ h₀) _
    (mem_punctures_of hin (Or.inr ⟨(d, t), hdm, ht', h0, rfl⟩)
      (p := D.toFolding.point _ hin) (by rw [D.toFolding.unzee_point]; exact .refl _))
  obtain ⟨a, ha, -, -, he⟩ := exists_iterate_zero hπ ht₀ h₀ i
  rw [he] at hi
  exact D.toFolding.not_related_shortPt_longPt (a := a) hdm ht' h0
    ((D.toFolding.pt_eq_pt_iff _ _).1 hi.symm)

include hπ horb in
/-- The boundary cycles are permuted transitively. -/
theorem exists_pow_eq (O O' : G.Face) : ∃ i : ℕ, (π ^ i) O = O' := by
  obtain ⟨d, t, rfl, ht, h0⟩ := D.exists_zero_mem O
  obtain ⟨d', t', rfl, ht', h0'⟩ := D.exists_zero_mem O'
  obtain ⟨i, hi⟩ := horb _ (D.toFolding.pt_longPt_mem_punctures (a := (d, t)) ht h0) _
    (D.toFolding.pt_longPt_mem_punctures (a := (d', t')) ht' h0')
  obtain ⟨a, ha, -, hf, he⟩ := exists_iterate_zero hπ ht h0 i
  rw [he] at hi
  exact ⟨i, hf.symm.trans (D.toFolding.face_eq_of_related (b := (d', t')) ha ht'
    ((D.toFolding.pt_eq_pt_iff _ _).1 hi))⟩

include hπ in
/-- A cycle whose image is a monogon is a monogon, if no vertex is marked. -/
theorem isMonogonFace_of_image (hmarked : G.marked = ∅) {d e : G.Dart}
    (he : D.IsMonogonFace e) (h : π (G.face d) = G.face e) : D.IsMonogonFace d := by
  refine ⟨fun c hc c' hc' h₁ h₂ => D.bijOn_cuspMap.injOn hc hc' (he.eq_of_cusps
    (D.bijOn_cuspMap.mapsTo hc) (D.bijOn_cuspMap.mapsTo hc') ?_ ?_), fun c hcd hc => ?_⟩
  · rw [← h, sameFace_iff_face_eq.1 h₁, hπ c hc]
  · rw [← h, sameFace_iff_face_eq.1 h₂, hπ c' hc']
  by_contra hne
  have hlen : 2 ≤ (D.chain (G.τ c)).length := by
    have := List.length_pos_of_ne_nil (D.chain_ne_nil (G.τ c))
    omega
  have hnp : ¬ D.cross.IsPeak (G.next c) := fun hp => hne ((cross_isPeak_iff (D := D)).1 hp)
  refine hnp ?_
  -- the corner is at the zero, so its image is the corner at the zero of the image
  obtain ⟨d', t', ⟨s, hs, hmem, heq⟩, hz, hf⟩ := D.exists_image_zero hπ (d := G.next c) (t := 0)
    ⟨le_rfl, (D.isLength_w.1 _).le⟩ (along_height_link hc hlen)
  change g.growth * 0 - g.before D.w s ∈ _ at hmem
  have hb : g.before D.w s = 0 := le_antisymm (by linarith [hmem.1]) (before_mem (D := D) s).1
  obtain rfl : g.first (G.next c) = s := by
    rcases Nat.eq_zero_or_pos (s.2 : ℕ) with h0 | h0
    · exact strand_ext hs.symm h0.symm
    · have h1 := (before_add_le_of_lt (D := D) (s := g.first (G.next c)) hs h0).1
      have h2 := D.isLength_w.1 (g.first (G.next c)).over
      linarith [(before_mem (D := D) (g.first (G.next c))).1]
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h1, h2, h3⟩ := heq
  have ht' : t' = 0 := h2.trans (by simp [hb, rectangles])
  subst ht'
  have htail : D.toFolding.tailImage (G.next c, 0) = (d', 0) := by
    exact Prod.ext h1.symm h3.symm
  refine D.toFolding.isPeak_of_tailImage htail (by simp [hmarked]) ?_
  refine he.isPeak ?_ (Contour.not_isLocalMax_of_height_eq_zero D.isLength_w.1 hz)
  rw [hf, face_next, ← sameFace_iff_face_eq.1 hcd, h]

include hπ horb in
/-- **One monogon makes every cycle a monogon.** -/
theorem forall_isMonogonFace (hmarked : G.marked = ∅) {e : G.Dart} (he : D.IsMonogonFace e)
    (d : G.Dart) : D.IsMonogonFace d := by
  obtain ⟨i, hi⟩ := exists_pow_eq hπ horb (G.face d) (G.face e)
  induction i generalizing d with
  | zero =>
    have hde : G.face d = G.face e := hi
    exact ⟨fun c hc c' hc' h₁ h₂ => he.eq_of_cusps hc hc'
        (hde.symm.trans (sameFace_iff_face_eq.1 h₁)) (hde.symm.trans (sameFace_iff_face_eq.1 h₂)),
      fun c hc hcc => he.2 c (sameFace_iff_face_eq.2
        (hde.symm.trans (sameFace_iff_face_eq.1 hc))) hcc⟩
  | succ i ih =>
    obtain ⟨d', hd'⟩ := Quotient.exists_rep (π (G.face d))
    refine isMonogonFace_of_image hπ hmarked (ih d' ?_) hd'.symm
    rw [show G.face d' = _ from hd', ← Equiv.Perm.mul_apply, ← pow_succ]
    exact hi

variable (D) in
include horb in
/-- **A periodic point off the punctures.**  When the stretched map permutes the punctures
transitively, one is a monogon and the map of chains is onto the cycles of a connected graph of
rank three or more with its boundary cycles filled, then some point off the punctures has period
at most that rank. -/
theorem exists_periodic (hG : G.IsConnected) {e : G.Dart} (he : D.IsMonogonFace e)
    (hsurj : ∀ f ∈ G.cycles, ∃ f' ∈ G.cycles, g.chainMap f' = f)
    (hrank : 3 ≤ Module.finrank ℚ G.ClosedCycles) :
    ∃ k ∈ Finset.Icc 1 (Module.finrank ℚ G.ClosedCycles),
      ∃ x : D.toFolding.panels.Space,
        x ∉ D.toFolding.punctures ∧ D.toFolding.stretch^[k] x = x := by
  obtain ⟨π, hπ⟩ := D.exists_facePerm
  have hmarked := marked_eq_empty hπ horb e
  have hall := forall_isMonogonFace hπ horb hmarked he
  refine D.toFolding.exists_periodic (fun d hd => hd.1 ((hall d).isPeak rfl hd.2))
    (fun d d' hd hd' hf => ?_) π (fun d t ht h0 => D.exists_image_zero hπ ht h0) hG hmarked
    (D.permutesFaces hπ) ?_ hrank
  · obtain ⟨c, hc, rfl⟩ := (along_isPeak_iff (D := D)).1 hd
    obtain ⟨c', hc', rfl⟩ := (along_isPeak_iff (D := D)).1 hd'
    rw [face_next, face_next] at hf
    rw [(hall c).eq_of_cusps hc hc' rfl hf]
  · refine LinearMap.injective_iff_surjective.2 fun q => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f', hf', he'⟩ := hsurj f.1 f.2
    exact ⟨Submodule.Quotient.mk ⟨f', hf'⟩, congrArg Submodule.Quotient.mk (Subtype.ext he')⟩

end FatMap.GluingData

end FatGraph

end Surface

end
