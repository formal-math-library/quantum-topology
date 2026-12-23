/-
The code of a closed planar word is that of the sliced link diagram that it draws.
-/
import Canon.Lemmas.RefinedNotions.Satellite.SlicedLabels
import Canon.Lemmas.RefinedNotions.Satellite.WordCode

/-!
# The code of a planar word is that of its sliced diagram

The code of a closed planar word is put together from its arcs by planar composition.  It is the
code of the sliced link diagram whose rows are the pieces of the word, the crossings being numbered
from the other side.

## Main results

* `RefinedNotions.iso_wordCode`: **the code of a closed word**.
-/

open BarNatan FoamCat Diagram Diagram.Sliced
open BorderedKnot.StateSum (Reaches)

namespace RefinedNotions

variable {W : List (List Elementary)} {g : ℕ × Bool × ℕ}

/-- The arc of the code stays the same along a strand before a crossing. -/
theorem isArcAt_next {D : PD} (hW : IsSliced W 0 0) (hg : IsEnd W g)
    (hc : isCrossEnd W g = false) {e : D.Edge} (h : IsArcAt W g e) :
    IsArcAt W (Sliced.next W g) e := by
  rcases h with ⟨d, hd, rfl⟩ | ⟨hm, l, b, hl, rfl⟩
  · exact Or.inl ⟨d, (firstCross_next_iff hc).2 hd, rfl⟩
  · have hgn : Leads W g (Sliced.next W g) := ⟨1, rfl⟩
    refine Or.inr ⟨fun h => hm (hgn.meets h), l, b, ?_, rfl⟩
    cases b
    · exact hl.trans hgn
    · exact hl.trans ((hgn.cross hW hg).symm hW ((hg.next hW).cross hW))

/-- The arc of the code is the same at the two ends of a strand of a row. -/
theorem isArcAt_exit {D : PD} (hW : IsSliced W 0 0) (hD : toPD W = D) (hg : IsEnd W g)
    (hc : isCrossEnd W g = false) {e : D.Edge} (h : IsArcAt W g e) :
    IsArcAt W (Sliced.exit W g) e := by
  have h' := (isArcAt_next hW hg hc h).cross hW hD (hg.next hW)
  rwa [Sliced.next, hg.exit.cross_cross hW] at h'

variable {S : Type*} {F : ℕ → ℕ → S}

/-- Labels on the lines are the same on both sides. -/
theorem endLabel_cross (hW : IsSliced W 0 0) (hg : IsEnd W g) :
    endLabel F (Sliced.cross g) = endLabel F g := by
  rw [endLabel, linePoint_cross hW hg, endLabel]

/-- Labels that are constant along the strands of the rows are constant up to the next crossing. -/
theorem endLabel_iterate_next (hW : IsSliced W 0 0)
    (hF : ∀ g, IsEnd W g → isCrossEnd W g = false → endLabel F (Sliced.exit W g) = endLabel F g)
    (hg : IsEnd W g) : ∀ k, (∀ i < k, isCrossEnd W ((Sliced.next W)^[i] g) = false) →
      endLabel F ((Sliced.next W)^[k] g) = endLabel F g
  | 0, _ => rfl
  | k + 1, hk => by
    have h := hg.iterate_next hW k
    rw [Function.iterate_succ_apply', Sliced.next, endLabel_cross hW h.exit,
      hF _ h (hk k (by omega)), endLabel_iterate_next hW hF hg k fun i hi => hk i (by omega)]

variable {w : List PlanarPiece}

/-- The crossings of a word and those of its sliced diagram, numbered from the other side. -/
def crossingEquiv (n : ℕ) (w : List PlanarPiece) :
    Fin (wordCrossings w) ≃ Fin ((dartEnds (slicedWord n w)).length / 4) :=
  Fin.revPerm.trans (finCongr (by rw [length_dartEnds_slicedWord n w]; omega))

theorem dartEnd_crossingEquiv (n : ℕ) (c : Fin (wordCrossings w)) (i : Fin 4) :
    dartEnd (slicedWord n w) (crossingEquiv n w c, (i : ZMod 4)) =
      (dartEnds (slicedWord n w)).getD (4 * (wordCrossings w - 1 - c) + i) (0, false, 0) := by
  have e : ((crossingEquiv n w c : Fin _) : ℕ) = wordCrossings w - 1 - c := by
    show ((Fin.rev c : Fin _) : ℕ) = _
    rw [Fin.val_rev]
    omega
  rw [dartEnd, e]
  rfl

/-! ### The arcs -/

section Arcs

open Classical in
/-- The arc of the code at a point of a line. -/
noncomputable def arcAt (W : List (List Elementary)) (D : PD) (j a : ℕ) : Option D.Edge :=
  if h : ∃ e : D.Edge, IsEnd W (j, true, a) ∧ IsArcAt W (j, true, a) e then some h.choose else none

/-- The label at an end is its arc. -/
theorem endLabel_arcAt {D : PD} (hW : IsSliced W 0 0) (hD : toPD W = D) (hg : IsEnd W g)
    {e : D.Edge} (he : IsArcAt W g e) : endLabel (arcAt W D) g = some e := by
  have key : ∀ j a, IsEnd W (j, true, a) → IsArcAt W (j, true, a) e →
      arcAt W D j a = some e := fun j a h h' => by
    have hex : ∃ e : D.Edge, IsEnd W (j, true, a) ∧ IsArcAt W (j, true, a) e := ⟨e, h, h'⟩
    rw [arcAt, dif_pos hex, hex.choose_spec.2.unique hW hD h h']
  obtain ⟨j, s, a⟩ := g
  cases s
  · rw [← endLabel_cross hW hg]
    exact key _ _ (hg.cross hW) (he.cross hW hD hg)
  · exact key _ _ hg he

variable (h : Fits 0 w)

/-- The arcs of the code are labels on the lines of the word. -/
theorem isWordLabelling_arcAt {D : PD} (hW : IsSliced (slicedWord 0 w) 0 0)
    (hD : toPD (slicedWord 0 w) = D) :
    IsWordLabelling (arcAt (slicedWord 0 w) D) 0 w h fun c d =>
      endLabel (arcAt (slicedWord 0 w) D) (dartEnd (slicedWord 0 w) (crossingEquiv 0 w c, d)) :=
  (isWordLabelling_iff h _).2 ⟨fun g hg hc => by
    obtain ⟨e, he⟩ := exists_isArcAt hW hD hg
    rw [endLabel_arcAt hW hD hg.exit (isArcAt_exit hW hD hg hc he), endLabel_arcAt hW hD hg he],
    fun c d => congrArg _ (dartEnd_crossingEquiv 0 c d)⟩

/-- **The arcs of the diagram are those of the sliced diagram**, which has no more components
without crossings than the diagram has closed curves. -/
theorem edgeFun_slicedWord (hw : wordAfter 0 w = 0) (hW : IsSliced (slicedWord 0 w) 0 0) :
    (∀ c d c' d', (planarArcs 0 w h).pair (Sum.inr ⟨c, d⟩) = Sum.inr ⟨c', d'⟩ →
      edgeFun (slicedWord 0 w) (crossingEquiv 0 w c, d) = (crossingEquiv 0 w c', d')) ∧
      (freeLeaders (slicedWord 0 w)).length ≤ (planarArcs 0 w h).loops := by
  classical
  let W := slicedWord 0 w
  let D := wordPD W hW
  have hD : toPD W = D := toPD_eq_wordPD hW
  obtain ⟨hA, T, hT, hcov⟩ := (isWordLabelling_arcAt h hW hD).isConstant
  have hdart : ∀ d : D.Dart, endLabel (arcAt W D) (dartEnd W d) = some (D.edgeOf d) := fun d =>
    endLabel_arcAt hW hD (mem_dartEnds_iff.1 (dartEnd_mem (w := W) d)).1 (isArcAt_dart hW hD d)
  refine ⟨fun c d c' d' hp => ?_, ?_⟩
  · have h1 := hA (Sum.inr ⟨c, d⟩)
    rw [hp] at h1
    have h2 : some (D.edgeOf (crossingEquiv 0 w c', d')) =
        some (D.edgeOf (crossingEquiv 0 w c, d)) :=
      (hdart _).symm.trans (h1.trans (hdart _))
    have h3 : D.edgeSetoid (crossingEquiv 0 w c', d') (crossingEquiv 0 w c, d) :=
      Quotient.exact (Sum.inl_injective (Option.some_injective _ h2))
    rcases h3 with h3 | h3
    · refine absurd hp fun hp => (planarArcs 0 w h).pair_ne (Sum.inr ⟨c, d⟩) ?_
      have h4 := (crossingEquiv 0 w).injective (congrArg Prod.fst h3)
      have h5 : d = d' := congrArg Prod.snd h3
      rw [hp, h4, h5]
    · rw [h3]
      exact D.edge_edge _
  · have hl : ∀ l : Fin D.loops, some (Sum.inr l : D.Edge) ∈ T := fun l => by
      obtain ⟨⟨j, s, a⟩, hg, hs, he⟩ := exists_end_of_edge hW hD (Sum.inr l)
      obtain rfl : s = true := hs
      have hj : j < w.length := by
        rw [← length_slicedWord 0 w]
        exact lt_length_of_lt_simpleEnds hg
      have h1 : arcAt W D j a = some (Sum.inr l) := endLabel_arcAt hW hD hg he
      rcases hcov j hj.le a (by rw [← simpleEnds_slicedWord h hj]; exact hg) with h2 | ⟨z, hz⟩
      · rwa [← h1]
      · rcases z with q | ⟨c, d⟩
        · have := q.isLt
          omega
        · have h3 := (hdart _).symm.trans (hz.trans h1)
          exact absurd (Option.some_injective _ h3) Sum.inl_ne_inr
    calc (freeLeaders W).length = (Finset.univ.image fun l : Fin D.loops =>
          some (Sum.inr l : D.Edge)).card := by
          refine Eq.trans ?_ (Finset.card_image_of_injective Finset.univ fun l l' hll =>
            Sum.inr_injective (Option.some_injective _ hll)).symm
          rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.2 fun l _ => hl l)
      _ ≤ _ := hT

/-- The diagram has no more closed curves than the sliced diagram has components without
crossings. -/
theorem loops_le_freeLeaders (hW : IsSliced (slicedWord 0 w) 0 0) :
    (planarArcs 0 w h).loops ≤ (freeLeaders (slicedWord 0 w)).length := by
  classical
  let W := slicedWord 0 w
  obtain ⟨F, -, -, hF, hT⟩ := exists_isWordLabelling 0 w h (fun _ => none) (fun _ => none)
    (fun _ _ => none) (fun z => by
      have key : ∀ z, arcLabel 0 (wordAfter 0 w) (fun _ => none) (fun _ => none)
          (fun (_ : Fin (wordCrossings w)) _ => (none : Option ℕ)) z = none := by
        rintro (q | z)
        · simp [arcLabel, edgeLabel]
        · rfl
      rw [key, key]) ((Finset.range (planarArcs 0 w h).loops).image some) (by
      rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_range])
  obtain ⟨hexit, hφ⟩ := (isWordLabelling_iff h _).1 hF
  have hlead : ∀ s ∈ (Finset.range (planarArcs 0 w h).loops).image some,
      ∃ l : Fin (freeLeaders W).length, endLabel F (freeLeaders W)[l.1] = s := by
    intro s hs
    obtain ⟨j, hj, a, ha, hja⟩ := hT s hs
    have hj' : j < w.length := by
      refine lt_of_le_of_ne hj fun hj => ?_
      rw [hj, lineWidth_length] at ha
      exact absurd ha (Nat.not_lt_zero a)
    have hg : IsEnd W (j, true, a) := by
      show a < simpleEnds (layer W j) true
      rwa [simpleEnds_slicedWord h hj']
    by_cases hr : Reaches W (j, true, a)
    · obtain ⟨x, hx⟩ := exists_firstCross_of_reaches hr
      obtain ⟨d, rfl⟩ := exists_dartEnd_eq (mem_dartEnds_iff.2 ⟨hx.isEnd hW hg, hx.isCrossEnd_eq⟩)
      obtain ⟨k, hk, -, hk'⟩ := hx
      have h1 := endLabel_iterate_next hW hexit hg k hk
      obtain ⟨c, hc⟩ := (crossingEquiv 0 w).surjective d.1
      have h2 := hφ c d.2
      rw [← dartEnd_crossingEquiv 0 c d.2, hc] at h2
      rw [hk', ← h2] at h1
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hs
      exact absurd (h1.trans hja) (Option.some_ne_none m).symm
    · obtain ⟨l, e, k, hk⟩ := exists_freeLeader hW hg hr
      have hl := mem_freeLeaders hW (List.getElem_mem l.2)
      have h1 := endLabel_iterate_next hW hexit hl.1 k fun i _ =>
        Bool.eq_false_iff.2 fun hc => hl.2.2 ⟨i, hc⟩
      refine ⟨l, ?_⟩
      rw [← h1, hk, ← hja]
      cases e
      · rfl
      · exact endLabel_cross hW hg
  calc (planarArcs 0 w h).loops = ((Finset.range (planarArcs 0 w h).loops).image some).card := by
        rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_range]
    _ ≤ (Finset.univ.image fun l : Fin (freeLeaders W).length =>
          endLabel F (freeLeaders W)[l.1]).card := Finset.card_le_card fun s hs => by
        obtain ⟨l, hl⟩ := hlead s hs
        exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩
    _ ≤ (Finset.univ : Finset (Fin (freeLeaders W).length)).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_univ, Fintype.card_fin]

end Arcs

/-! ### The code -/

/-- Arcs without ends stay the same under another name of their number of ends. -/
theorem exists_pair_castArcs {N k : ℕ} (hk : k = 0) (A : ArcDiagram (Fin N) (fun _ => 4) k)
    (y : Σ _ : Fin N, Fin 4) : ∃ y', A.pair (Sum.inr y) = Sum.inr y' ∧
      (castArcs hk A).pair (Sum.inr y) = Sum.inr y' := by
  subst hk
  rcases hy : A.pair (Sum.inr y) with q | y'
  · exact q.elim0
  · exact ⟨y', rfl, hy⟩

theorem loops_castArcs {N k k' : ℕ} (hk : k = k') (A : ArcDiagram (Fin N) (fun _ => 4) k) :
    (castArcs hk A).loops = A.loops := by
  subst hk
  rfl

section Closed

variable (h : Fits 0 w) (hw : wordAfter 0 w = 0)

open OrientedTangleDiagram in
/-- The arcs of the code of a closed word. -/
theorem pair_planarArcs_inr (c : Fin (wordCrossings w)) (d : Fin 4) :
    (planarArcs 0 w h).pair (Sum.inr ⟨c, d⟩) =
      Sum.inr ⟨((wordCode w h hw).edge (c, d)).1, ((wordCode w h hw).edge (c, d)).2⟩ := by
  obtain ⟨⟨c', d'⟩, h1, h2⟩ :=
    exists_pair_castArcs ((zero_add _).trans hw) (planarArcs 0 w h) ⟨c, d⟩
  have h3 : (wordCode w h hw).edge (c, d) = (c', d') := congrArg dartOf h2
  rw [h1, h3]

/-- Labels that are constant along the arcs of the code. -/
theorem isConstant_planarArcs_iff {x y : ℕ → S} {φ : Fin (wordCrossings w) → Fin 4 → S} :
    IsConstant (planarArcs 0 w h) x y φ ↔ ∀ (c : Fin (wordCrossings w)) (d : Fin 4),
      φ ((wordCode w h hw).edge (c, d)).1 ((wordCode w h hw).edge (c, d)).2 = φ c d := by
  constructor
  · intro H c d
    have := H (Sum.inr ⟨c, d⟩)
    rw [pair_planarArcs_inr h hw] at this
    exact this
  · rintro H (q | ⟨c, d⟩)
    · have := q.isLt
      omega
    · rw [pair_planarArcs_inr h hw]
      exact H c d

end Closed

/-- **The code of a closed planar word is that of the sliced link diagram** whose rows are its
pieces, up to the numbering of the crossings. -/
theorem iso_wordCode (w : List PlanarPiece) (h : Fits 0 w) (hw : wordAfter 0 w = 0) :
    (wordCode w h hw).Iso (toPD (slicedWord 0 w)) := by
  have hW : IsSliced (slicedWord 0 w) 0 0 := by
    have := isSliced_slicedWord h
    rwa [hw] at this
  rw [toPD_eq_wordPD hW]
  obtain ⟨hpair, hloops⟩ := edgeFun_slicedWord h hw hW
  refine ⟨(loops_castArcs _ _).trans (le_antisymm (loops_le_freeLeaders h hW) hloops),
    crossingEquiv 0 w, fun _ => 0, fun c i => ?_, fun c i => ?_⟩
  · rw [add_zero, add_zero]
    exact hpair c i _ _ (pair_planarArcs_inr h hw c i)
  · rw [add_zero]
    refine congrArg (decide (i = 1 ∨ i = 3) == ·) ?_
    rw [← isNegEnd_slicedWord (n := 0) c]
    exact congrArg (isNegEnd (slicedWord 0 w)) (dartEnd_crossingEquiv 0 c 0)

end RefinedNotions
