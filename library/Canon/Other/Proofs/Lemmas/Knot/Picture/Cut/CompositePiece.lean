import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Composite
import Canon.Other.Proofs.Lemmas.Knot.Tangle.GluedClasses

/-!
# The circles of a refined region

A circle of the link inside a refined region stays inside one of the parts or passes the rims of
filled discs, and then it is one loop of the glued pairing.

## Main results

* `Link.IsRefinedPiece.isPiece_comp`: the composite code is the piece of the refined region.
-/

noncomputable section

open Set Function Sum

namespace Canon.Link.IsRefinedPiece

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {L : Link} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {H' : ∀ i, Fin (d' i) → PictureHole} {E : ∀ i, ArcCode (k' i) (k i)}
  {hole' : ∀ i j, Fin (k' i j) → PictureEnd}
  {circle' : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  (h : L.IsRefinedPiece R A hole rim circle H' E hole' circle')

include h

omit h in
lemma remainingIncl_notMem_loop {S} (hS : S ∈ A.loops fun i => (E i).arc)
    (a : ArcCode.Remaining l fun i => Σ j, Fin (k' i j)) : ArcCode.remainingIncl k a ∉ S := by
  simp only [ArcCode.loops, Finset.mem_filter] at hS
  exact hS.2 a

/-- A place of a loop lies in the refined region and moves. -/
theorem mem_interior_of_mem_loop {S} (hS : S ∈ A.loops fun i => (E i).arc) {z} (hz : z ∈ S) :
    h.IsMoving z ∧ ((glueEnd hole' hole rim z).1 0, (glueEnd hole' hole rim z).1 1) ∈
      (R.refine H').interior := by
  have hrem : ∀ a, ¬ A.glueSetoid (fun i => (E i).arc) z (ArcCode.remainingIncl k a) :=
    fun a hza => remainingIncl_notMem_loop hS a ((A.mem_loop_iff (fun i => (E i).arc_arc) hS hz).2 hza)
  by_cases hm : h.IsMoving z
  · refine ⟨hm, by_contra fun hout => ?_⟩
    obtain ⟨b, -, hb⟩ := h.exists_remaining_end hm hout
    exact hrem b hb
  · exfalso
    rcases z with ⟨i, p⟩ | x
    · rcases h.refines i with hp | ⟨hk, -⟩
      · exact hm fun i' p' hi => by
          obtain ⟨rfl, -⟩ : i = i' ∧ HEq p p' := by simpa using hi
          exact hp
      · rcases p with a | o
        · exact hrem (inl ⟨i, a⟩) (.refl _)
        · have hd : 0 < d' i := by rw [hk.eq_one]; exact one_pos
          refine hrem (inl ⟨i, ⟨⟨0, hd⟩, Fin.cast (hk.card_eq _).symm o⟩⟩)
            (.symm _ _ (.rel _ _ (.inl ?_)))
          simp [ArcCode.glueArc, ArcCode.remainingIncl, hk.arc_eq]
    · exact hm fun i p hi => by simp at hi

/-- A loop passes a place at which a strand sets off. -/
theorem exists_true_of_mem_loop {S} (hS : S ∈ A.loops fun i => (E i).arc) {z} (hz : z ∈ S) :
    ∃ z' ∈ S, (glueEnd hole' hole rim z').1 = (glueEnd hole' hole rim z).1 ∧
      (glueEnd hole' hole rim z').2 = true := by
  by_cases hflag : (glueEnd hole' hole rim z).2 = true
  · exact ⟨z, hz, rfl, hflag⟩
  · obtain ⟨i, c, r, j, -, -, hcase⟩ := h.place_of_mem (h.mem_interior_of_mem_loop hS hz).2
    have hne : ArcCode.glueSwap z ≠ z := by
      rcases hcase with h' | h' <;> simp [h', ArcCode.glueSwap]
    refine ⟨_, (A.mem_loop_iff (fun i => (E i).arc_arc) hS hz).2 (.rel _ _ (.inr rfl)), ?_⟩
    rw [glueEnd_glueSwap _ _ _ _ hne]
    simpa using hflag

/-- The circle of a loop is the component through any of its places. -/
theorem loopCircle_eq {S} (hS : S ∈ A.loops fun i => (E i).arc) {z} (hz : z ∈ S)
    {i : Fin L.numComponents} (hi : (glueEnd hole' hole rim z).1 ∈ range (L.curve i)) :
    L.loopCircle hole' hole rim S = range (L.curve i) := by
  refine subset_antisymm ?_ fun x hx => mem_iUnion₂.2 ⟨i, ⟨z, hz, hi⟩, hx⟩
  refine iUnion₂_subset fun j hj => ?_
  obtain ⟨z', hz', hj⟩ := hj
  obtain ⟨t, ht⟩ := (h.mem_range_of_glueSetoid
    ((A.mem_loop_iff (fun i => (E i).arc_arc) hS hz).1 hz') i).1 hi
  obtain ⟨s, hs⟩ := hj
  rw [(L.eq_imp j i s t (hs.trans ht.symm)).1]

theorem exists_loop_component {S} (hS : S ∈ A.loops fun i => (E i).arc) :
    ∃ z ∈ S, ∃ i s, glueEnd hole' hole rim z = (L.curve i s, true) := by
  obtain ⟨z, hz⟩ := A.loops_nonempty (fun i => (E i).arc_arc) hS
  obtain ⟨z', hz', -, hflag⟩ := h.exists_true_of_mem_loop hS hz
  obtain ⟨i, ⟨s, hs⟩, -⟩ := h.exists_mem_range_step z'
  exact ⟨z', hz', i, s, Prod.ext hs.symm hflag⟩

/-- The component of a loop stays in the refined region. -/
theorem loop_inside {S} (hS : S ∈ A.loops fun i => (E i).arc) {z} (hz : z ∈ S)
    {i : Fin L.numComponents} {u : ℝ} (he : glueEnd hole' hole rim z = (L.curve i u, true))
    (t : ℝ) : L.shadow i t ∈ (R.refine H').interior := by
  classical
  by_contra hout
  have hcont : Continuous (L.shadow i) := (L.contDiff_shadow_infty i).continuous
  have hu : L.shadow i u ∈ (R.refine H').interior := by
    have := (h.mem_interior_of_mem_loop hS hz).2
    rwa [he] at this
  set B : Set ℝ := Icc u (u + 1) ∩ L.shadow i ⁻¹' (R.refine H').interiorᶜ with hB
  have hne : B.Nonempty := by
    refine ⟨t + (-⌊t - u⌋ : ℤ), ?_, ?_⟩
    · have h₁ := Int.floor_le (t - u)
      have h₂ := Int.lt_floor_add_one (t - u)
      push_cast
      constructor <;> linarith
    · show L.shadow i _ ∈ (R.refine H').interiorᶜ
      rwa [L.shadow_add_int]
  obtain ⟨v, hv, hmin⟩ := (isCompact_Icc.inter_right
    ((R.refine H').isOpen_interior.isClosed_compl.preimage hcont)).exists_isLeast hne
  have huv : u < v := hv.1.1.lt_of_ne fun huv => hv.2 (huv ▸ hu)
  obtain ⟨w, hw, hwe, hrel⟩ := h.exists_landing (h.mem_interior_of_mem_loop hS hz).1 he huv hv.1.2
    (.inl hv.2) fun s hs => by_contra fun hns =>
      not_le.2 hs.2 (hmin ⟨⟨hs.1.le, hs.2.le.trans hv.1.2⟩, hns⟩)
  obtain ⟨b, -, hb⟩ := h.exists_remaining_end hw (by rw [hwe]; exact hv.2)
  exact remainingIncl_notMem_loop hS b
    ((A.mem_loop_iff (fun i => (E i).arc_arc) hS hz).2 (.trans _ _ _ hrel hb))

/-- Loops on one component are one loop. -/
theorem loop_unique {S S'} (hS : S ∈ A.loops fun i => (E i).arc)
    (hS' : S' ∈ A.loops fun i => (E i).arc) {z z'} (hz : z ∈ S) (hz' : z' ∈ S')
    {i : Fin L.numComponents} {u u' : ℝ} (he : glueEnd hole' hole rim z = (L.curve i u, true))
    (he' : glueEnd hole' hole rim z' = (L.curve i u', true)) : S = S' := by
  have hclass : ∀ {T : Finset _} (hT : T ∈ A.loops fun i => (E i).arc) {x}, x ∈ T →
      ∀ y, y ∈ T ↔ A.glueSetoid (fun i => (E i).arc) x y :=
    fun hT _ hx _ => A.mem_loop_iff (fun i => (E i).arc_arc) hT hx
  suffices hrel : A.glueSetoid (fun i => (E i).arc) z z' from
    Finset.ext fun y => by
      rw [hclass hS hz, hclass hS' hz']
      exact ⟨fun hy => .trans _ _ _ (.symm _ _ hrel) hy, fun hy => .trans _ _ _ hrel hy⟩
  have hm' := h.mem_interior_of_mem_loop hS' hz'
  set v : ℝ := u + Int.fract (u' - u) with hv
  have hcurve : L.curve i v = L.curve i u' := by
    rw [hv, show u + Int.fract (u' - u) = u' + (-⌊u' - u⌋ : ℤ) by
      rw [Int.fract]; push_cast; ring, L.curve_add_int]
  rcases (Int.fract_nonneg (u' - u)).eq_or_lt with h0 | hpos
  · have : z = z' := h.place_unique (h.mem_interior_of_mem_loop hS hz).2 (by
      rw [he, he', ← hcurve, hv, ← h0, add_zero])
    exact this ▸ .refl _
  · obtain ⟨j, c, r, a, hH, hp, hcase⟩ := h.place_of_mem hm'.2
    have hne : ArcCode.glueSwap z' ≠ z' := by
      rcases hcase with h' | h' <;> simp [h', ArcCode.glueSwap]
    have hpt : (L.curve i u') = (hole j a).1 := by
      rcases hcase with h' | h' <;> rw [h'] at he' <;>
        simpa [glueEnd, setsOff] using (congrArg Prod.fst he').symm
    have hin : ∀ t ∈ Ioo u v, L.shadow i t ∈ (R.refine H').interior := fun t _ =>
      h.loop_inside hS hz he t
    obtain ⟨w, -, hwe, hrel⟩ := h.exists_landing (h.mem_interior_of_mem_loop hS hz).1 he
      (lt_add_of_pos_right u hpos) (by linarith [Int.fract_lt_one (u' - u)])
      (.inr ⟨j, c, r, hH, by
        have hsh : L.shadow i v = ((hole j a).1 0, (hole j a).1 1) := by
          rw [← hpt, ← hcurve]; rfl
        rw [hsh]; exact hp.isRimList.sq_add_sq a⟩) hin
    have hw : w = ArcCode.glueSwap z' := by
      refine h.place_unique ?_ ?_
      · rw [hwe]
        exact h.loop_inside hS hz he _
      · rw [glueEnd_glueSwap _ _ _ _ hne, hwe, he', hcurve]; rfl
    exact .trans _ _ _ hrel (hw ▸ .symm _ _ (.rel _ _ (.inr rfl)))

/-- A component in the refined region through the rim of a filled disc makes a loop. -/
theorem exists_loop_of_rim {m : Fin L.numComponents}
    (hm : ∀ t, L.shadow m t ∈ (R.refine H').interior) {i : Fin d} {j : Fin (k i)}
    (hj : (hole i j).1 ∈ range (L.curve m)) :
    ∃ S : {S // S ∈ A.loops fun i => (E i).arc},
      L.loopCircle hole' hole rim S.1 = range (L.curve m) := by
  rcases A.exists_glueSetoid_or_mem_loops (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
      (inr (inl ⟨i, j⟩)) with ⟨a, ha⟩ | hS
  · obtain ⟨t, ht⟩ := (h.mem_range_of_glueSetoid ha m).1
      (by simpa [glueEnd, setsOff] using hj)
    refine absurd ?_ (h.remaining_notMem a)
    rw [← ht]; exact hm t
  · refine ⟨⟨_, hS⟩, h.loopCircle_eq hS ((A.mem_glueClass_iff fun i => (E i).arc_arc).2 (.refl _))
      (by simpa [glueEnd, setsOff] using hj)⟩

/-- A component in the refined region that meets no rim of a filled disc is a circle of a part. -/
theorem exists_part_of_inside {m : Fin L.numComponents}
    (hm : ∀ t, L.shadow m t ∈ (R.refine H').interior)
    (hrim : ∀ i c r, R.hole i = .disc c r →
      L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc →
      ∀ t, ((L.shadow m t).1 - c.1) ^ 2 + ((L.shadow m t).2 - c.2) ^ 2 ≠ r ^ 2) :
    (∃ a, circle a = range (L.curve m)) ∨ ∃ i a, circle' i a = range (L.curve m) := by
  have hcont : Continuous (L.shadow m) := (L.contDiff_shadow_infty m).continuous
  have hdisc : ∀ t i c r, R.hole i = .disc c r →
      L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc →
      L.shadow m t ∈ roundDisc c r → L.shadow m t ∈ openRoundDisc c r := fun t i c r hH hp ht =>
    lt_of_le_of_ne (show _ ≤ r ^ 2 from ht) (hrim i c r hH hp t)
  -- the parameters over one filled disc, or over none, are an open and closed set
  have hclopen : ∀ i c r, R.hole i = .disc c r →
      L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc →
      IsClopen (L.shadow m ⁻¹' openRoundDisc c r) := fun i c r hH hp => by
    refine ⟨?_, (isOpen_lt (by fun_prop) continuous_const).preimage hcont⟩
    have : L.shadow m ⁻¹' openRoundDisc c r = L.shadow m ⁻¹' roundDisc c r :=
      subset_antisymm (fun t ht => le_of_lt (show _ < r ^ 2 from ht))
        fun t ht => hdisc t i c r hH hp ht
    rw [this]
    exact (isClosed_le (by fun_prop) continuous_const).preimage hcont
  by_cases h0 : L.shadow m 0 ∈ R.interior
  · refine .inl ((Set.ext_iff.1 h.isPiece.range_circle (range (L.curve m))).2 ⟨m, rfl, fun t => ?_⟩)
    rcases refine_interior_cases h.refines (hm t) with hA | ⟨i, c, r, hH, hp, hin | hon⟩
    · exact hA
    · exfalso
      have h0' : (0 : ℝ) ∈ L.shadow m ⁻¹' openRoundDisc c r := by
        rw [(hclopen i c r hH hp).eq_univ ⟨t, hin.1⟩]; trivial
      refine (mem_interior_iff.1 h0).2 i ?_
      rw [hH]; exact le_of_lt (show _ < r ^ 2 from h0')
    · exact absurd hon (hrim i c r hH hp t)
  · rcases refine_interior_cases h.refines (hm 0) with hA | ⟨i, c, r, hH, hp, hin | hon⟩
    · exact absurd hA h0
    · refine .inr ⟨i, (Set.ext_iff.1 hp.range_circle (range (L.curve m))).2 ⟨m, rfl, fun t => ?_⟩⟩
      have ht : t ∈ L.shadow m ⁻¹' openRoundDisc c r := by
        rw [(hclopen i c r hH hp).eq_univ ⟨0, hin.1⟩]; trivial
      exact mem_interior_iff.2 ⟨ht, fun j => (refine_carrier_cases.1 (hm t)).2 i j⟩
    · exact absurd hon (hrim i c r hH hp 0)

theorem range_refinedCircle :
    range (L.refinedCircle hole' hole rim circle circle') =
      {X | ∃ i, X = range (L.curve i) ∧ ∀ s, L.shadow i s ∈ (R.refine H').interior} := by
  ext X
  refine ⟨?_, ?_⟩
  · rintro ⟨a | ⟨i, a⟩ | ⟨S, hS⟩, rfl⟩
    · obtain ⟨m, hm, hin⟩ := (Set.ext_iff.1 h.isPiece.range_circle _).1 ⟨a, rfl⟩
      exact ⟨m, hm, fun s => interior_subset_refine h.refines (hin s)⟩
    · rcases h.refines i with ⟨c, r, hH, hp⟩ | ⟨-, h0⟩
      · obtain ⟨m, hm, hin⟩ := (Set.ext_iff.1 hp.range_circle _).1 ⟨a, rfl⟩
        exact ⟨m, hm, fun s => roundDisc_diff_subset_refine h.isPiece.proper h.refines hH
          ⟨le_of_lt (show _ < r ^ 2 from (hin s).1), (hin s).2⟩⟩
      · exact absurd a.isLt (by omega)
    · obtain ⟨z, hz, i, u, he⟩ := h.exists_loop_component hS
      exact ⟨i, h.loopCircle_eq hS hz ⟨u, (congrArg Prod.fst he).symm⟩, h.loop_inside hS hz he⟩
  · rintro ⟨m, rfl, hm⟩
    by_cases hrim : ∀ i c r, R.hole i = .disc c r →
        L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc →
        ∀ t, ((L.shadow m t).1 - c.1) ^ 2 + ((L.shadow m t).2 - c.2) ^ 2 ≠ r ^ 2
    · rcases h.exists_part_of_inside hm hrim with ⟨a, ha⟩ | ⟨i, a, ha⟩
      exacts [⟨inl a, ha⟩, ⟨inr (inl ⟨i, a⟩), ha⟩]
    · push Not at hrim
      obtain ⟨i, c, r, hH, hp, t, ht⟩ := hrim
      obtain ⟨j, hj⟩ := hp.isRimList.2.1 m t ht
      obtain ⟨S, hS⟩ := h.exists_loop_of_rim hm (j := j) ⟨t, hj.symm⟩
      exact ⟨inr (inr S), hS⟩

theorem refinedCircle_injective :
    Injective (L.refinedCircle hole' hole rim circle circle') := by
  have hA : ∀ a, ∃ m, circle a = range (L.curve m) ∧ ∀ s, L.shadow m s ∈ R.interior :=
    fun a => (Set.ext_iff.1 h.isPiece.range_circle _).1 ⟨a, rfl⟩
  have hP : ∀ i a, ∃ c r m, R.hole i = .disc c r ∧
      L.IsPiece ⟨c, r, H' i⟩ (hole' i) (hole i) (circle' i) (E i).arc ∧
      circle' i a = range (L.curve m) ∧ ∀ s, L.shadow m s ∈ openRoundDisc c r := fun i a => by
    rcases h.refines i with ⟨c, r, hH, hp⟩ | ⟨-, h0⟩
    · obtain ⟨m, hm, hin⟩ := (Set.ext_iff.1 hp.range_circle _).1 ⟨a, rfl⟩
      exact ⟨c, r, m, hH, hp, hm, fun s => (hin s).1⟩
    · exact absurd a.isLt (by omega)
  have hS : ∀ S : {S // S ∈ A.loops fun i => (E i).arc}, ∃ m t i c r,
      L.loopCircle hole' hole rim S.1 = range (L.curve m) ∧ R.hole i = .disc c r ∧
      ((L.shadow m t).1 - c.1) ^ 2 + ((L.shadow m t).2 - c.2) ^ 2 = r ^ 2 := fun ⟨S, hS⟩ => by
    obtain ⟨z, hz, m, u, he⟩ := h.exists_loop_component hS
    obtain ⟨i, c, r, j, hH, hp, hcase⟩ :=
      h.place_of_mem (h.mem_interior_of_mem_loop hS hz).2
    refine ⟨m, u, i, c, r, h.loopCircle_eq hS hz ⟨u, (congrArg Prod.fst he).symm⟩, hH, ?_⟩
    have hpt : L.curve m u = (hole i j).1 := by
      rcases hcase with h' | h' <;> rw [h'] at he <;>
        simpa [glueEnd, setsOff] using (congrArg Prod.fst he).symm
    rw [show L.shadow m u = ((hole i j).1 0, (hole i j).1 1) by rw [← hpt]; rfl]
    exact hp.isRimList.sq_add_sq j
  have huniq : ∀ {m m' : Fin L.numComponents},
      range (L.curve m) = range (L.curve m') → m = m' := fun {m m'} hmm => by
    obtain ⟨t, ht⟩ : L.curve m 0 ∈ range (L.curve m') := hmm ▸ ⟨0, rfl⟩
    exact (L.eq_imp m' m t 0 ht).1.symm
  have hnot : ∀ i c r, R.hole i = .disc c r → ∀ P ∈ roundDisc c r, P ∉ R.interior :=
    fun i c r hH P hP hin => (mem_interior_iff.1 hin).2 i (by rw [hH]; exact hP)
  have hdiff : ∀ i i' c c' r r', R.hole i = .disc c r → R.hole i' = .disc c' r' → ∀ P,
      P ∈ roundDisc c r → P ∈ roundDisc c' r' → i = i' := fun i i' c c' r r' hH hH' P hP hP' =>
    by_contra fun hne => Set.disjoint_left.1 (h.isPiece.proper.disjoint hne)
      (by rw [hH]; exact hP) (by rw [hH']; exact hP')
  have hopen : ∀ (c : ℝ × ℝ) (r : ℝ), openRoundDisc c r ⊆ roundDisc c r :=
    fun c r P hP => le_of_lt (show _ < r ^ 2 from hP)
  rintro (a | ⟨i, a⟩ | S) (a' | ⟨i', a'⟩ | S') he <;> simp only [refinedCircle, Sum.elim_inl,
    Sum.elim_inr] at he
  · rw [h.isPiece.circle_injective he]
  · obtain ⟨m, hm, hin⟩ := hA a
    obtain ⟨c, r, m', hH, -, hm', hin'⟩ := hP i' a'
    obtain rfl := huniq (hm.symm.trans (he.trans hm'))
    exact absurd (hin 0) (hnot i' c r hH _ (hopen _ _ (hin' 0)))
  · obtain ⟨m, hm, hin⟩ := hA a
    obtain ⟨m', t, i', c, r, hm', hH, hon⟩ := hS S'
    obtain rfl := huniq (hm.symm.trans (he.trans hm'))
    exact absurd (hin t) (hnot i' c r hH _ hon.le)
  · obtain ⟨m, hm, hin⟩ := hA a'
    obtain ⟨c, r, m', hH, -, hm', hin'⟩ := hP i a
    obtain rfl := huniq (hm.symm.trans (he.symm.trans hm'))
    exact absurd (hin 0) (hnot i c r hH _ (hopen _ _ (hin' 0)))
  · obtain ⟨c, r, m, hH, hp, hm, hin⟩ := hP i a
    obtain ⟨c', r', m', hH', -, hm', hin'⟩ := hP i' a'
    obtain rfl := huniq (hm.symm.trans (he.trans hm'))
    obtain rfl := hdiff i i' c c' r r' hH hH' _ (hopen _ _ (hin 0)) (hopen _ _ (hin' 0))
    rw [hp.circle_injective he]
  · obtain ⟨c, r, m, hH, -, hm, hin⟩ := hP i a
    obtain ⟨m', t, i', c', r', hm', hH', hon⟩ := hS S'
    obtain rfl := huniq (hm.symm.trans (he.trans hm'))
    obtain rfl := hdiff i i' c c' r r' hH hH' _ (hopen _ _ (hin t)) hon.le
    obtain ⟨rfl, rfl⟩ : c = c' ∧ r = r' := by simpa using hH.symm.trans hH'
    exact absurd hon (show _ < r ^ 2 from hin t).ne
  · obtain ⟨m, hm, hin⟩ := hA a'
    obtain ⟨m', t, i, c, r, hm', hH, hon⟩ := hS S
    obtain rfl := huniq (hm.symm.trans (he.symm.trans hm'))
    exact absurd (hin t) (hnot i c r hH _ hon.le)
  · obtain ⟨c, r, m, hH, -, hm, hin⟩ := hP i' a'
    obtain ⟨m', t, i, c', r', hm', hH', hon⟩ := hS S
    obtain rfl := huniq (hm.symm.trans (he.symm.trans hm'))
    obtain rfl := hdiff i' i c c' r r' hH hH' _ (hopen _ _ (hin t)) hon.le
    obtain ⟨rfl, rfl⟩ : c = c' ∧ r = r' := by simpa using hH.symm.trans hH'
    exact absurd hon (show _ < r ^ 2 from hin t).ne
  · obtain ⟨z, hz, m, u, hez⟩ := h.exists_loop_component S.2
    obtain ⟨z', hz', m', u', hez'⟩ := h.exists_loop_component S'.2
    obtain rfl := huniq ((h.loopCircle_eq S.2 hz ⟨u, (congrArg Prod.fst hez).symm⟩).symm.trans
      (he.trans (h.loopCircle_eq S'.2 hz' ⟨u', (congrArg Prod.fst hez').symm⟩)))
    exact congrArg (fun x => inr (inr x)) (Subtype.ext (h.loop_unique S.2 S'.2 hz hz' hez hez'))

/-- The composite code is the piece of the refined region, its circles listed through any
numbering of those of the parts and the loops. -/
theorem isPiece_comp (σ : Fin (A.comp E).numFreeCircles ≃
    Fin A.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
      {S // S ∈ A.loops fun i => (E i).arc}) :
    L.IsPiece (R.refine H') (refinedEnds hole') rim
      (L.refinedCircle hole' hole rim circle circle' ∘ σ) (A.comp E).arc where
  proper := isProper_refine h.isPiece.proper h.refines
  isHoleList := isHoleList_refinedEnds h.isPiece.isHoleList h.refines
  isRimList := h.isPiece.isRimList
  simple i j s t hs hst := by
    rcases refine_interior_cases h.refines hs with hA | ⟨a, c, r, -, hp, hin | hon⟩
    · exact h.isPiece.simple i j s t hA hst
    · exact hp.simple i j s t hin hst
    · obtain ⟨x, hx⟩ := hp.isRimList.2.1 i s hon
      obtain ⟨y, hy⟩ := hp.isRimList.2.1 j t (by rw [← hst]; exact hon)
      have hxy : x = y := hp.isRimList.injective_shadow hp.proper.radius_pos (by
        simp only [hx, hy]
        exact hst)
      rw [← hx, ← hy, hxy]
  arc_arc := (A.comp E).arc_arc
  arc_flag x := by
    obtain ⟨a, rfl⟩ := (ArcCode.compPointEquiv k' l).surjective x
    rw [show (A.comp E).arc _ = _ from A.compArc_apply E a, setsOff_compPointEquiv _ hole,
      setsOff_compPointEquiv _ hole]
    exact h.flag_pathPartner a
  runsThrough x hx := by
    obtain ⟨a, rfl⟩ := (ArcCode.compPointEquiv k' l).surjective x
    rw [setsOff_compPointEquiv _ hole] at hx
    rw [show (A.comp E).arc _ = _ from A.compArc_apply E a, setsOff_compPointEquiv _ hole,
      setsOff_compPointEquiv _ hole]
    exact h.runsThrough_pathPartner a hx
  circle_injective := h.refinedCircle_injective.comp σ.injective
  range_circle := by rw [σ.surjective.range_comp, h.range_refinedCircle]

omit h in
/-- The circles of a refined piece can be numbered. -/
theorem nonempty_circleNumbering : Nonempty (Fin (A.comp E).numFreeCircles ≃
    Fin A.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
      {S // S ∈ A.loops fun i => (E i).arc}) :=
  ⟨(Fintype.equivFinOfCardEq (by simp [ArcCode.comp, add_assoc])).symm⟩

end Canon.Link.IsRefinedPiece
