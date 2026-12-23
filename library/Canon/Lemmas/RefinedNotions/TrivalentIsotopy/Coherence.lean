/-
Numbered pictures with one Gauss diagram are isotopic.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DiagramOf
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussPicture
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadPlanar
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.WordPicture

/-!
# Numbered pictures with one Gauss diagram are isotopic

Two words of simple tangles may draw one Gauss diagram in very different ways. Each of them presents
the planar picture of the diagram, and words that present one planar picture are isotopic.

## Main results

* `RefinedNotions.TrivalentIsotopy.IsNumbered.exists_isPictureOf`: a numbered picture presents the
  picture of its Gauss diagram.
* `RefinedNotions.TrivalentIsotopy.IsNumbered.isotopic_of_isRewritten`: numbered pictures with one
  Gauss diagram are isotopic, whatever the numbers of the crossings.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered
open BordismPresentation.StringNets Function

variable {κ : Type*} {t : List (TangleEnd Label)} {w : Picture [] t}

/-! ### The Gauss diagram of a numbered picture -/

/-- The closed components of a numbered picture are those of its Gauss diagram. -/
theorem IsNumbered.exists_loop (hw : IsNumbered w) {a : Label × List Mark}
    (ha : a ∈ (read [] w.1).2) : ∃ k, a.1 = .loop k ∧ (gauss w).loops[k]? = some a.2 := by
  obtain ⟨k, -, e⟩ := List.mem_map.1 (hw.components.subset (List.mem_map_of_mem ha))
  exact ⟨k, e.symm, hw.getElem?_loops_iff.2 (e ▸ ha)⟩

/-- The vertices of a numbered picture are those of its Gauss diagram. -/
theorem IsNumbered.coupon_eq (hw : IsNumbered w) {v : Vertex}
    (hv : v ∈ couponsOf w.1) : coupon (gauss w) v.number = v := by
  have h1 (l : Leg) : (gauss w).isOut (End.leg v.number l) = !v.away l := by
    rw [Bool.eq_iff_iff, isOut_iff]
    exact (hw.leg_mem_iff (b := true) hv).trans (by simp)
  obtain ⟨n, b, a⟩ := v
  simp only [coupon, List.getD_eq_getElem?_getD, hw.getElem?_vertices hv, h1, Bool.not_not,
    Option.getD_some]

theorem IsNumbered.map_coupon_perm (hw : IsNumbered w) :
    ((List.range (gauss w).vertices.length).map (coupon (gauss w))).Perm
      (couponsOf w.1) := by
  have h1 := hw.vertices.map (coupon (gauss w))
  rw [List.map_map, List.map_congr_left (f := coupon (gauss w) ∘ Vertex.number) (g := id)
    fun v hv => hw.coupon_eq hv, List.map_id] at h1
  rw [length_vertices_gauss]
  exact h1.symm

/-! ### Colours and directions -/

/-- The colour runs along a piece. -/
theorem runs_colour {F : Mark → Bool → TangleEnd Label × κ} {a b : TangleEnd Label × κ}
    {u : List Mark} (hF : ∀ x ∈ u, ∃ m, ∀ i, (F x i).1 = (m, !i)) (h : Runs otherEnd F a u b)
    {x : Mark} (hx : x ∈ u) (i : Bool) : (F x i).1 = (a.1.1, !i) := by
  induction u generalizing a with
  | nil => cases hx
  | cons y u ih =>
    obtain ⟨m, hm⟩ := hF y List.mem_cons_self
    have h1 : m = a.1.1 := by
      have := congrArg (fun a => a.1.1) h.1
      rwa [hm] at this
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hm, h1]
    · rw [ih (fun z hz => hF z (List.mem_cons_of_mem _ hz)) h.2 hx, hm, h1]

variable {F : Mark → Bool → TangleEnd Label × ℕ} {E : End → TangleEnd Label × ℕ}
  {u : List (TangleEnd Label × ℕ)} {Z : List (Label × ℕ)}

/-- The colours and directions at the ends are those of the Gauss diagram. -/
theorem IsNamed.values_eq (hw : IsNumbered w) (ht : ∀ a ∈ t, a.1 = .edge)
    (h : IsNamed w.1 t (read [] w.1) (couponsOf w.1) F E u Z) {e : End}
    (he : e ∈ (gauss w).strandEnds) : (values E u e).1 = placeEnd (gauss w) (Sum.inr e) := by
  have hs := hasSides_read w.2
  rcases List.mem_append.1 (hs.strandEnds_perm.subset he) with he | he
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have hi' : i < u.length := by simpa [← h.row] using hi
    have h1 : t[i]? = some u[i].1 := by simp [← h.row, hi']
    rw [show values E u (End.tangle i) = u[i] from List.getD_eq_getElem _ _ hi']
    refine Prod.ext (ht _ (List.mem_of_getElem? h1)) ?_
    rw [placeEnd, Bool.eq_iff_iff, isOut_iff]
    exact (hs.tangle_mem h1 true).symm
  · obtain ⟨n, hn, he⟩ := List.mem_flatMap.1 he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
    have h1 : ∀ l, (E (End.leg v.number l)).1 =
        placeEnd (gauss w) (Sum.inr (End.leg v.number l)) := fun l => by
      rw [h.leg v hv l, placeEnd, ← congrArg (fun v => v.away l) (hw.coupon_eq hv), coupon,
        Bool.not_not]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact h1 _

/-- The colours and directions at the crossings are those of the Gauss diagram. -/
theorem IsNamed.marks_eq (hw : IsNumbered w) (ht : ∀ a ∈ t, a.1 = .edge)
    (h : IsNamed w.1 t (read [] w.1) (couponsOf w.1) F E u Z) {x : Mark}
    (hx : x ∈ (gauss w).marks) (i : Bool) :
    (F x i).1 = placeEnd (gauss w) (Sum.inl (x, i)) := by
  have ho := isOpen_of_valid hw.valid hw.wen_notMem
  have hm : ∀ x ∈ (gauss w).marks, ∃ m, ∀ i, (F x i).1 = (m, !i) := fun x hx => by
    obtain ⟨c, hc, rfl | rfl⟩ := mem_allMarks (hw.marks_perm.subset hx)
    exacts [h.mark c hc true, h.mark c hc false]
  rcases mem_marks.1 hx with ⟨s, hs, hx'⟩ | ⟨c, hc, hx'⟩
  · have h1 := runs_colour (fun y hy => hm y (mem_marks.2 (.inl ⟨s, hs, hy⟩))) (h.follows.1 s hs)
      hx' i
    rw [h1, h.values_eq hw ht (List.mem_flatMap.2 ⟨s, hs, by simp⟩), placeEnd, placeEnd,
      findIdx_strands ho.marks hs hx']
    rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hw.loops_perm.subset hc)
    obtain ⟨b, hb, hr⟩ := h.loops a ha
    obtain ⟨k, hk, hk'⟩ := hw.exists_loop ha
    have h1 := runs_colour (fun y hy => hm y (mem_marks.2 (.inr ⟨_, hc, hy⟩))) hr hx' i
    rw [h1, hb, hk, placeEnd, findIdx_loops ho.marks hk' hx']
    rfl

/-- The circles are the closed components without crossings. -/
theorem IsNamed.bareLoops_perm (hw : IsNumbered w)
    (h : IsNamed w.1 t (read [] w.1) (couponsOf w.1) F E u Z)
    (hZ : (Z.map Prod.fst).Nodup) :
    ((bareLoops (gauss w)).map Label.loop).Perm (Z.map Prod.fst) := by
  have hlo : Injective Label.loop := fun a b h => by injection h
  refine (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).map hlo) hZ).2 fun c => ?_
  rw [h.bare, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(.loop k, []), List.mem_filter.2
      ⟨hw.getElem?_loops_iff.1 (mem_bareLoops.1 hk), decide_eq_true rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, ha'⟩ := List.mem_filter.1 ha
    obtain ⟨k, h3, h4⟩ := hw.exists_loop ha
    exact ⟨k, mem_bareLoops.2 (h4.trans (congrArg some (of_decide_eq_true ha'))), h3.symm⟩

/-! ### The theorem -/

/-- **A numbered picture presents the picture of its Gauss diagram.** -/
theorem IsNumbered.exists_isPictureOf (hw : IsNumbered w) (ht : ∀ a ∈ t, a.1 = .edge) :
    ∃ (g : Port → ℕ) (z : ℕ → ℕ), IsPictureOf w.1 (gauss w) g z := by
  obtain ⟨F, E, u, Z, h⟩ := exists_isNamed w.2 hw.nodup_numbers
  have hs := hasSides_read w.2
  have hf : Follows otherEnd F (values E u) (values E u) (gauss w) :=
    ⟨h.follows.1, fun c hc => h.follows_setLoops.2 c (hw.loops_perm.mem_iff.1 hc)⟩
  have hZ : (Z.map Prod.fst).Nodup := by
    rw [h.bare]
    exact hw.nodup_labels.sublist (List.filter_sublist.map _)
  obtain ⟨σ, hσ⟩ := exists_comp_eq hZ Prod.snd
  refine ⟨placeName F (values E u), fun k => σ (.loop k), fun l => placeName_eq hf, ?_⟩
  have e₁ : diagramNodes (gauss w) (placeName F (values E u)) (fun k => σ (.loop k)) =
      pictureNodes F E (read [] w.1).1.chords (couponsOf w.1) Z := by
    have h1 : ((bareLoops (gauss w)).map fun k => (Label.loop k, σ (.loop k))).Perm Z := by
      have h1 := (h.bareLoops_perm hw hZ).map fun c => (c, σ c)
      rw [List.map_map, List.map_map, List.map_congr_left (l := Z)
        (f := (fun c => (c, σ c)) ∘ Prod.fst) (g := id) fun a ha => Prod.ext rfl (hσ a ha),
        List.map_id] at h1
      exact h1
    rw [diagramNodes, pictureNodes, Multiset.coe_eq_coe.2
      (((hw.map_coupon_perm.map _).append_left _).append
        (h1.map fun a => PictureNode.circle a.1 a.2))]
    refine pictureNodes_congr (V := couponsOf w.1) (Z := Z)
      (s := (read [] w.1).1.chords) (fun c hc o => funext fun i => ?_) fun v hv l => ?_
    · refine Prod.ext (h.marks_eq hw ht (hw.marks_perm.mem_iff.2 (List.mem_flatMap.2
        ⟨c, List.mem_range.2 hc, ?_⟩)) i).symm rfl
      cases o <;> simp [pieceMark]
    · refine Prod.ext (h.values_eq hw ht (hs.strandEnds_perm.mem_iff.2 (List.mem_append_right _
        (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hv, ?_⟩)))).symm rfl
      fin_cases l <;> simp
  have e₂ : diagramLegs (gauss w) (placeName F (values E u)) = u := by
    refine Eq.trans ?_ (topRow_values E u)
    rw [diagramLegs, show (gauss w).ends = u.length by rw [← List.length_map, h.row]; exact hs.ends]
    refine List.map_congr_left fun i hi => Prod.ext (h.values_eq hw ht (hs.strandEnds_perm.mem_iff.2
      (List.mem_append_left _ (List.mem_map_of_mem ?_)))).symm rfl
    rwa [← h.row, List.length_map]
  rw [e₁, e₂]
  exact h.pictured

/-- **Numbered pictures with one Gauss diagram are isotopic**, whatever the numbers of the
crossings. -/
theorem IsNumbered.isotopic_of_isRewritten {w' : Picture [] t} {d : Diagram Bool} (ht : IsEnds t)
    (hw : IsNumbered w) (hw' : IsNumbered w') (h : IsRewritten (gauss w) d)
    (h' : IsRewritten (gauss w') d) : w.Isotopic w' := by
  have key : ∀ {w : Picture [] t} {d : Diagram Bool}, IsNumbered w → IsRewritten (gauss w) d →
      ∃ (g : Port → ℕ) (z : ℕ → ℕ), IsPictureOf w.1 d g z := fun hw h => by
    induction h with
    | refl => exact hw.exists_isPictureOf ht.2
    | tail _ h ih =>
      obtain ⟨g, z, ih⟩ := ih
      rcases h with h | h
      · exact ⟨g, z, ih.relisted h⟩
      · exact (ih.renumber h).imp fun g h => ⟨z, h⟩
  obtain ⟨g, z, h1⟩ := key hw h
  obtain ⟨g', z', h2⟩ := key hw' h'
  have hd := (h.isotopic (hw.isDiagram ht.1)).1
  exact h1.isotopic hd.1 hd.2.1 hd.2.2.1 h2

end RefinedNotions.TrivalentIsotopy
