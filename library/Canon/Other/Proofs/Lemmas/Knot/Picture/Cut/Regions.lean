import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs

/-!
# Refining the holes of a region of the picture

Some disc holes of a region are filled with pieces that have holes of their own, the other holes
are kept. The refined region is the union of the old one, the regions of the pieces and the rims
of the filled holes.
-/

noncomputable section

open Set Function

namespace Canon

lemma PictureHole.isClosed_carrier : ∀ H : PictureHole, IsClosed H.carrier
  | .disc _ _ => isClosed_le (by fun_prop) continuous_const
  | .crossing _ => isClosed_singleton

lemma PictureRegion.isOpen_interior {d : ℕ} (R : PictureRegion d) : IsOpen R.interior :=
  (isOpen_lt (by fun_prop) continuous_const).sdiff
    (isClosed_iUnion_of_finite fun i => (R.hole i).isClosed_carrier)

/-- The region whose holes are those of the fillings of the holes, numbered hole by hole. -/
def PictureRegion.refine {d : ℕ} (R : PictureRegion d) {d' : Fin d → ℕ}
    (H' : ∀ i, Fin (d' i) → PictureHole) : PictureRegion (∑ i, d' i) :=
  ⟨R.centre, R.radius, fun p => H' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2⟩

/-- The numbered ends at the holes of the refined region. -/
def refinedEnds {d : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
    (hole' : ∀ i j, Fin (k' i j) → PictureEnd) :
    ∀ p, Fin (ArcCode.compHoles k' p) → PictureEnd :=
  fun p => hole' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

namespace Link

variable (L : Link)

/-- A hole is kept: its filling has this one hole, with the same ends, and radial arcs. -/
structure IsKept {k : ℕ} (H : PictureHole) (e : Fin k → PictureEnd) {d' : ℕ} {k' : Fin d' → ℕ}
    (H' : Fin d' → PictureHole) (e' : ∀ j, Fin (k' j) → PictureEnd)
    (arc : ArcCode.Point k' k → ArcCode.Point k' k) : Prop where
  eq_one : d' = 1
  hole_eq : ∀ j, H' j = H
  card_eq : ∀ j, k' j = k
  end_eq : ∀ j x, e' j x = e (Fin.cast (card_eq j) x)
  arc_eq : ∀ j x, arc (.inl ⟨j, x⟩) = .inr (Fin.cast (card_eq j) x)

/-- A hole is either a disc filled with the piece of the link there, or kept. -/
def RefinesHole {k : ℕ} (H : PictureHole) (e : Fin k → PictureEnd) {d' : ℕ} {k' : Fin d' → ℕ}
    (H' : Fin d' → PictureHole) (e' : ∀ j, Fin (k' j) → PictureEnd) {n : ℕ}
    (circle : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (arc : ArcCode.Point k' k → ArcCode.Point k' k) : Prop :=
  (∃ c r, H = .disc c r ∧ L.IsPiece ⟨c, r, H'⟩ e' e circle arc) ∨
    IsKept H e H' e' arc ∧ n = 0

variable {L}

/-- A closed curve that sets off into an open set leaves it within a period. -/
lemma exists_exit_of_periodic {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    (hper : Periodic f 1) {U : Set X} (hU : IsOpen U) {s ε : ℝ} (hs : f s ∉ U) (hε : 0 < ε)
    (hin : ∀ u ∈ Ioo s (s + ε), f u ∈ U) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ f (s + δ) ∉ U ∧ ∀ u ∈ Ioo s (s + δ), f u ∈ U := by
  have hend : f (s + 1) ∉ U := by rwa [hper s]
  set ε' := min ε 1 with hε'
  have hpos : 0 < ε' := lt_min hε one_pos
  set S : Set ℝ := Icc (s + ε' / 2) (s + 1) ∩ f ⁻¹' Uᶜ with hS
  have hSne : S.Nonempty :=
    ⟨s + 1, ⟨by linarith [min_le_right ε (1 : ℝ)], le_rfl⟩, hend⟩
  have hSc : IsCompact S := isCompact_Icc.inter_right (hU.isClosed_compl.preimage hf)
  obtain ⟨v, hv, hmin⟩ := hSc.exists_isLeast hSne
  refine ⟨v - s, by linarith [hv.1.1], by linarith [hv.1.2], by simpa using hv.2, fun u hu => ?_⟩
  by_contra hnot
  rcases lt_or_ge u (s + ε' / 2) with h | h
  · exact hnot (hin u ⟨hu.1, by linarith [min_le_left ε (1 : ℝ)]⟩)
  · have := hmin ⟨⟨h, by linarith [hu.2, hv.1.2]⟩, hnot⟩
    linarith [hu.2]

/-- A strand that sets off into an open region leaves it within a period. -/
lemma exists_exit {U : Set (ℝ × ℝ)} (hU : IsOpen U) {i : Fin L.numComponents} {s ε : ℝ}
    (hs : L.shadow i s ∉ U) (hε : 0 < ε) (hin : ∀ u ∈ Ioo s (s + ε), L.shadow i u ∈ U) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ L.shadow i (s + δ) ∉ U ∧ ∀ u ∈ Ioo s (s + δ), L.shadow i u ∈ U :=
  exists_exit_of_periodic (L.contDiff_shadow_infty i).continuous (L.shadow_periodic i) hU hs hε hin

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd} {nA : ℕ}
  {circle : Fin nA → Set (EuclideanSpace ℝ (Fin 3))}
  {arc : ArcCode.Point k l → ArcCode.Point k l}
  {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {H' : ∀ i, Fin (d' i) → PictureHole}
  {hole' : ∀ i j, Fin (k' i j) → PictureEnd} {n' : Fin d → ℕ}
  {circle' : ∀ i, Fin (n' i) → Set (EuclideanSpace ℝ (Fin 3))}
  {arc' : ∀ i, ArcCode.Point (k' i) (k i) → ArcCode.Point (k' i) (k i)}

lemma mem_interior_iff {P : ℝ × ℝ} :
    P ∈ R.interior ↔ P ∈ openRoundDisc R.centre R.radius ∧ ∀ i, P ∉ (R.hole i).carrier := by
  simp [PictureRegion.interior]

lemma RefinesHole.carrier_subset {k : ℕ} {H : PictureHole} {e : Fin k → PictureEnd} {d' : ℕ}
    {k' : Fin d' → ℕ} {H' : Fin d' → PictureHole} {e' : ∀ j, Fin (k' j) → PictureEnd} {n : ℕ}
    {c : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    {a : ArcCode.Point k' k → ArcCode.Point k' k}
    (h : L.RefinesHole H e H' e' c a) (j : Fin d') : (H' j).carrier ⊆ H.carrier := by
  rcases h with ⟨c, r, rfl, h⟩ | ⟨h, -⟩
  · exact fun P hP => le_of_lt (show _ < r ^ 2 from h.proper.subset j hP)
  · rw [h.hole_eq j]

/-- The refined region is proper. -/
theorem isProper_refine (hR : R.IsProper)
    (hE : ∀ i, L.RefinesHole (R.hole i) (hole i) (H' i) (hole' i) (circle' i) (arc' i)) :
    (R.refine H').IsProper := by
  refine ⟨hR.radius_pos, fun p c r hp => ?_,
    fun p => (hE _).carrier_subset _ |>.trans (hR.subset _), fun p q hpq => ?_⟩
  · rcases hE (finSigmaFinEquiv.symm p).1 with ⟨c', r', -, h⟩ | ⟨h, -⟩
    · exact h.proper.hole_radius_pos _ c r hp
    · exact hR.hole_radius_pos _ c r ((h.hole_eq _).symm.trans hp)
  · have key : ∀ a b : Σ i, Fin (d' i), a ≠ b →
        Disjoint (H' a.1 a.2).carrier (H' b.1 b.2).carrier := by
      rintro ⟨i, a⟩ ⟨j, b⟩ hab
      rcases eq_or_ne i j with rfl | hij
      · have hne : a ≠ b := fun h => hab (by rw [h])
        rcases hE i with ⟨c, r, -, h⟩ | ⟨h, -⟩
        · exact h.proper.disjoint hne
        · have : Subsingleton (Fin (d' i)) := by rw [h.eq_one]; infer_instance
          exact absurd (Subsingleton.elim a b) hne
      · exact (hR.disjoint hij).mono ((hE i).carrier_subset a) ((hE j).carrier_subset b)
    exact key _ _ (finSigmaFinEquiv.symm.injective.ne hpq)

lemma refine_carrier_cases {P : ℝ × ℝ} :
    P ∈ (R.refine H').interior ↔
      P ∈ openRoundDisc R.centre R.radius ∧ ∀ i j, P ∉ (H' i j).carrier := by
  rw [mem_interior_iff]
  refine and_congr_right fun _ => ⟨fun h i j => ?_, fun h p => h _ _⟩
  have key : ∀ q : Σ i, Fin (d' i), q = ⟨i, j⟩ → P ∉ (H' q.1 q.2).carrier →
      P ∉ (H' i j).carrier := by rintro _ rfl h'; exact h'
  exact key _ (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩) (h (finSigmaFinEquiv ⟨i, j⟩))

/-- The old region lies in the refined one. -/
theorem interior_subset_refine
    (hE : ∀ i, L.RefinesHole (R.hole i) (hole i) (H' i) (hole' i) (circle' i) (arc' i)) :
    R.interior ⊆ (R.refine H').interior := fun P hP => by
  rw [mem_interior_iff] at hP
  exact refine_carrier_cases.2 ⟨hP.1, fun i j h => hP.2 i ((hE i).carrier_subset j h)⟩

/-- Outside its own holes, a filled disc lies in the refined region. -/
theorem roundDisc_diff_subset_refine (hR : R.IsProper)
    (hE : ∀ i, L.RefinesHole (R.hole i) (hole i) (H' i) (hole' i) (circle' i) (arc' i))
    {i : Fin d} {c : ℝ × ℝ} {r : ℝ} (hH : R.hole i = .disc c r) :
    roundDisc c r \ ⋃ j, (H' i j).carrier ⊆ (R.refine H').interior := fun P hP => by
  have hPi : P ∈ (R.hole i).carrier := by rw [hH]; exact hP.1
  refine refine_carrier_cases.2 ⟨hR.subset i hPi, fun a j hj => ?_⟩
  rcases eq_or_ne a i with rfl | hai
  · exact hP.2 (mem_iUnion.2 ⟨j, hj⟩)
  · exact Set.disjoint_left.1 (hR.disjoint hai) ((hE a).carrier_subset j hj) hPi

/-- A point of the refined region is in the old one or in a filled disc. -/
theorem refine_interior_cases
    (hE : ∀ i, L.RefinesHole (R.hole i) (hole i) (H' i) (hole' i) (circle' i) (arc' i))
    {P : ℝ × ℝ} (hP : P ∈ (R.refine H').interior) :
    P ∈ R.interior ∨ ∃ i c r, R.hole i = .disc c r ∧
      L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (arc' i) ∧
      (P ∈ (show PictureRegion (d' i) from ⟨c, r, H' i⟩).interior ∨
        (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 = r ^ 2) := by
  obtain ⟨hout, hholes⟩ := refine_carrier_cases.1 hP
  by_cases hA : ∀ i, P ∉ (R.hole i).carrier
  · exact .inl (mem_interior_iff.2 ⟨hout, hA⟩)
  push Not at hA
  obtain ⟨i, hi⟩ := hA
  rcases hE i with ⟨c, r, hH, h⟩ | ⟨h, -⟩
  · refine .inr ⟨i, c, r, hH, h, ?_⟩
    rw [hH] at hi
    rcases (show _ ≤ r ^ 2 from hi).lt_or_eq with hlt | heq
    · exact .inl (mem_interior_iff.2 ⟨hlt, hholes i⟩)
    · exact .inr heq
  · have hj : 0 < d' i := by rw [h.eq_one]; exact one_pos
    refine absurd ?_ (hholes i ⟨0, hj⟩)
    rwa [h.hole_eq]

/-- The numbered ends of the refined region are ends at its holes. -/
theorem isHoleList_refinedEnds (hh : ∀ i, L.IsHoleList (R.hole i) (hole i))
    (hE : ∀ i, L.RefinesHole (R.hole i) (hole i) (H' i) (hole' i) (circle' i) (arc' i)) :
    ∀ p, L.IsHoleList ((R.refine H').hole p) (refinedEnds hole' p) := by
  intro p
  show L.IsHoleList (H' _ _) (hole' _ _)
  generalize finSigmaFinEquiv.symm p = q
  obtain ⟨i, j⟩ := q
  rcases hE i with ⟨c, r, -, h⟩ | ⟨h, -⟩
  · exact h.isHoleList j
  · have hjk := h.card_eq j
    have he : hole' i j = fun x => hole i (Fin.cast hjk x) := funext (h.end_eq j)
    rw [h.hole_eq j, he]
    have key : ∀ m (hm : m = k i),
        L.IsHoleList (R.hole i) fun x => hole i (Fin.cast hm x) := by rintro _ rfl; exact hh i
    exact key _ hjk

end Link

end Canon
