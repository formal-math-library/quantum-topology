/-
A family of disjoint arcs between cusps of the universal cover of a surface is a tree of walls.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Sides
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.WallTree

/-!
# Families of walls

Disjoint arcs between cusps, with strips around them, cut an open connected part of the universal
cover of a surface into regions. Two points lie in one region if and only if no arc separates them,
and the arcs form a tree of walls.

## Main definitions

* `StatementNotions.OpenModuli.IsWallFamily`: families of disjoint arcs with strips around them.

## Main results

* `StatementNotions.OpenModuli.IsWallFamily.exists_isWallTree`.
-/

open Filter Topology Set FareySet

noncomputable section

namespace StatementNotions.OpenModuli

variable {S E G C ι Λ : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E]

/-- The strips `ψ l` around disjoint arcs from the cusps `a l` to the cusps `b l` in a connected
part `D` of the universal cover. -/
structure IsWallFamily (cusp : C → Filter E) (D : Set E) (ψ : Λ → ℝ × ℝ → E) (a b : Λ → C) :
    Prop where
  isPreconnected : IsPreconnected D
  isOpen_diff : IsOpen (D \ ⋃ l, midLine (ψ l))
  continuousOn : ∀ l, ContinuousOn (ψ l) stripSquare
  injOn : ∀ l, InjOn (ψ l) stripSquare
  mapsTo : ∀ l, MapsTo (ψ l) stripSquare D
  /-- A strip meets no arc but its own. -/
  eq_of_mem : ∀ l m, ∀ q ∈ stripSquare, ψ l q ∈ midLine (ψ m) → l = m
  tendsto_left : ∀ l, Tendsto (fun t => ψ l (0, t)) (𝓝[>] 0) (cusp (a l))
  tendsto_right : ∀ l, Tendsto (fun t => ψ l (0, t)) (𝓝[<] 1) (cusp (b l))

/-- The points next to an arc on its two sides. -/
def nextTo (ψ : ℝ × ℝ → E) (ε : Bool) : E := ψ (bif ε then -1 / 2 else 1 / 2, 1 / 2)

/-- The strip of an arc is open. -/
theorem isOpen_image_stripSquare [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
    (T : IdealTriangulation G p cusp ι) {ψ : ℝ × ℝ → E} (hψ : ContinuousOn ψ stripSquare)
    (hinj : InjOn ψ stripSquare) : IsOpen (ψ '' stripSquare) := by
  obtain ⟨h, -, hc, hi, -⟩ := T.exists_disc
  have h1 : IsOpen ((h ∘ ψ) '' stripSquare) := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by rw [Module.finrank_prod, Complex.finrank_real_complex]; simp) isOpen_stripSquare
    (hc.comp_continuousOn hψ) (hi.injOn.comp hinj (mapsTo_univ _ _))
  rw [image_comp] at h1
  simpa only [preimage_image_eq _ hi] using h1.preimage hc

namespace IsWallFamily

variable {cusp : C → Filter E} {D : Set E} {ψ : Λ → ℝ × ℝ → E} {a b : Λ → C}
  (h : IsWallFamily cusp D ψ a b)

include h

omit [CircularOrder C] in
/-- The points of a strip off its arc are in the region of the point next to the arc. -/
theorem mem_component (l : Λ) {q : ℝ × ℝ} (hq : q ∈ stripSquare) (h0 : q.1 ≠ 0) :
    ψ l q ∈ connectedComponentIn (D \ ⋃ m, midLine (ψ m)) (nextTo (ψ l) (decide (q.1 < 0))) := by
  have key : ∀ H ⊆ stripSquare, IsPreconnected H → (∀ r ∈ H, r.1 ≠ 0) → ∀ r ∈ H, ∀ r' ∈ H,
      ψ l r ∈ connectedComponentIn (D \ ⋃ m, midLine (ψ m)) (ψ l r') := by
    intro H hH hHc hH0 r hr r' hr'
    refine (hHc.image _ ((h.continuousOn l).mono hH)).subset_connectedComponentIn
      (mem_image_of_mem _ hr') ?_ (mem_image_of_mem _ hr)
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨h.mapsTo l (hH hu), fun hm => ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 hm
    obtain rfl := h.eq_of_mem l m u (hH hu) hm
    obtain ⟨u', ⟨hu', h0'⟩, e⟩ := hm
    exact hH0 u hu (h.injOn l hu' (hH hu) e ▸ h0')
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · refine key {q ∈ stripSquare | q.1 < 0} (fun q h => h.1) isPreconnected_stripSquare_left
      (fun r hr => hr.2.ne) q ⟨hq, h1⟩ _ ?_
    simp only [h1, decide_true, cond_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine key {q ∈ stripSquare | 0 < q.1} (fun q h => h.1) isPreconnected_stripSquare_right
      (fun r hr => hr.2.ne') q ⟨hq, h1⟩ _ ?_
    simp only [h1.not_gt, decide_false, cond_false]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num

omit [CircularOrder C] in
theorem nextTo_mem (l : Λ) (ε : Bool) : nextTo (ψ l) ε ∈ D \ ⋃ m, midLine (ψ m) := by
  have h1 : ((bif ε then -1 / 2 else 1 / 2, 1 / 2) : ℝ × ℝ) ∈ stripSquare := by
    cases ε <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  have h2 : ((bif ε then -1 / 2 else 1 / 2, 1 / 2) : ℝ × ℝ).1 ≠ 0 := by cases ε <;> norm_num
  have h3 := h.mem_component l h1 h2
  exact connectedComponentIn_subset _ _ h3

/-- A property that passes within the regions and across the arcs holds everywhere. -/
theorem induction [LocallyConnectedSpace E] [SimplyConnectedSpace E] {p : E → S}
    (T : IdealTriangulation G p cusp ι) {P : E → Prop} {v : E} (hv : v ∈ D \ ⋃ l, midLine (ψ l))
    (hPv : P v) (hcomp : ∀ u, ∀ w ∈ connectedComponentIn (D \ ⋃ l, midLine (ψ l)) u, P u → P w)
    (hcross : ∀ l ε, P (nextTo (ψ l) ε) → P (nextTo (ψ l) (!ε))) :
    ∀ w ∈ D \ ⋃ l, midLine (ψ l), P w := by
  set O := D \ ⋃ l, midLine (ψ l) with hO
  have hsymm : ∀ {u w}, w ∈ connectedComponentIn O u → u ∈ connectedComponentIn O w := by
    intro u w hw
    rw [← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
  have hstrip : ∀ l, IsOpen (ψ l '' stripSquare) := fun l =>
    isOpen_image_stripSquare T (h.continuousOn l) (h.injOn l)
  -- the points of a strip off its arc have the property together with the points next to it
  have hiff : ∀ l, ∀ e ∈ ψ l '' stripSquare, e ∈ O → (P e ↔ P (nextTo (ψ l) true)) := by
    rintro l _ ⟨q, hq, rfl⟩ he
    have h0 : q.1 ≠ 0 := fun h0 => he.2 (mem_iUnion.2 ⟨l, q, ⟨hq, h0⟩, rfl⟩)
    have h1 := h.mem_component l hq h0
    have h2 : P (ψ l q) ↔ P (nextTo (ψ l) (decide (q.1 < 0))) :=
      ⟨hcomp _ _ (hsymm h1), hcomp _ _ h1⟩
    rw [h2]
    rcases decide (q.1 < 0) with _ | _
    · exact ⟨hcross l false, hcross l true⟩
    · rfl
  have hopen : ∀ Q : E → Prop, (∀ u, ∀ w ∈ connectedComponentIn O u, Q u → Q w) →
      IsOpen {e | e ∈ O ∧ Q e} := by
    intro Q hQ
    refine isOpen_iff_mem_nhds.2 fun e he => mem_of_superset
      (h.isOpen_diff.connectedComponentIn.mem_nhds (mem_connectedComponentIn he.1)) fun f hf =>
        ⟨connectedComponentIn_subset _ _ hf, hQ e f hf he.2⟩
  let X : Set E := {e | e ∈ O ∧ P e} ∪ ⋃ (l) (_ : P (nextTo (ψ l) true)), ψ l '' stripSquare
  let Y : Set E := {e | e ∈ O ∧ ¬ P e} ∪ ⋃ (l) (_ : ¬ P (nextTo (ψ l) true)), ψ l '' stripSquare
  have hX : IsOpen X := (hopen P hcomp).union
    (isOpen_iUnion fun l => isOpen_iUnion fun _ => hstrip l)
  have hY : IsOpen Y := (hopen (fun e => ¬ P e) fun u w hw hu hPw =>
    hu (hcomp w u (hsymm hw) hPw)).union (isOpen_iUnion fun l => isOpen_iUnion fun _ => hstrip l)
  have hcover : D ⊆ X ∪ Y := by
    intro e he
    by_cases heO : e ∈ O
    · by_cases hP : P e
      · exact Or.inl (Or.inl ⟨heO, hP⟩)
      · exact Or.inr (Or.inl ⟨heO, hP⟩)
    · have h1 : e ∈ ⋃ l, midLine (ψ l) := by_contra fun hc => heO ⟨he, hc⟩
      obtain ⟨l, q, ⟨hq, -⟩, rfl⟩ := mem_iUnion.1 h1
      by_cases hP : P (nextTo (ψ l) true)
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨l, hP, q, hq, rfl⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨l, hP, q, hq, rfl⟩))
  have hdisj : Disjoint X Y := by
    rw [disjoint_left]
    rintro e (⟨he, hP⟩ | he) (⟨he', hP'⟩ | he')
    · exact hP' hP
    · obtain ⟨l, hl, hel⟩ := mem_iUnion₂.1 he'
      exact hl ((hiff l e hel he).1 hP)
    · obtain ⟨l, hl, hel⟩ := mem_iUnion₂.1 he
      exact hP' ((hiff l e hel he').2 hl)
    · obtain ⟨l, hl, hel⟩ := mem_iUnion₂.1 he
      obtain ⟨m, hm, hem⟩ := mem_iUnion₂.1 he'
      by_cases heO : e ∈ O
      · exact hm ((hiff m e hem heO).1 ((hiff l e hel heO).2 hl))
      · obtain ⟨q, hq, rfl⟩ := hel
        have h1 : ψ l q ∈ ⋃ l, midLine (ψ l) := by_contra fun hc => heO ⟨h.mapsTo l hq, hc⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 h1
        obtain rfl := h.eq_of_mem l k q hq hk
        obtain ⟨r, hr, e⟩ := hem
        obtain rfl := h.eq_of_mem m l r hr (e ▸ hk)
        exact hm hl
  intro w hw
  have h1 := h.isPreconnected.subset_left_of_subset_union hX hY hdisj hcover
    ⟨v, hv.1, Or.inl ⟨hv, hPv⟩⟩ hw.1
  by_contra hP
  exact hdisj.le_bot ⟨h1, Or.inl ⟨hw, hP⟩⟩

/-- **Families of disjoint arcs are trees of walls**, and two points that no arc separates lie in
one region. -/
theorem exists_isWallTree [LocallyConnectedSpace E] [SimplyConnectedSpace E] {p : E → S}
    (T : IdealTriangulation G p cusp ι) {O : Set E} (hO : D \ ⋃ l, midLine (ψ l) = O)
    {A : C → E → Prop} (hA : ∀ x v, A x v → ∀ N ∈ cusp x, (connectedComponentIn O v ∩ N).Nonempty)
    (hleft : ∀ l ε, A (a l) (nextTo (ψ l) ε)) (hright : ∀ l ε, A (b l) (nextTo (ψ l) ε))
    (hex : ∀ x, ∃ v, A x v) :
    ∃ (τ : Λ → O → Bool) (c : Λ → C → Bool) (n : Λ → Bool → O),
      IsWallTree a b τ c n (fun x v => A x v) ∧ (∀ l ε, (n l ε : E) = nextTo (ψ l) ε) ∧
      ∀ v w, (∀ l, τ l v = τ l w) ↔ (w : E) ∈ connectedComponentIn O v := by
  classical
  subst hO
  set O := D \ ⋃ l, midLine (ψ l) with hO
  have hsymm : ∀ {u w}, w ∈ connectedComponentIn O u → u ∈ connectedComponentIn O w := by
    intro u w hw
    rw [← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
  choose s s' hs hs' hss hun hl hr hcusp hcr using fun l =>
    exists_cusp_sides T (h.continuousOn l) (h.injOn l) (h.tendsto_left l) (h.tendsto_right l)
  -- connected sets lie on one side of the arcs that they avoid
  have hone : ∀ l (X : Set E), IsPreconnected X → Disjoint X (midLine (ψ l)) → ∀ u ∈ X, ∀ w ∈ X,
      (u ∈ s l ↔ w ∈ s l) := by
    intro l X hX hd u hu w hw
    rcases hX.subset_or_subset (hs l) (hs' l) (hss l) (by
      rw [hun l]
      exact hd.subset_compl_right) with h1 | h1
    · exact ⟨fun _ => h1 hw, fun _ => h1 hu⟩
    · exact ⟨fun h2 => ((hss l).le_bot ⟨h2, h1 hu⟩).elim,
        fun h2 => ((hss l).le_bot ⟨h2, h1 hw⟩).elim⟩
  have hcomp : ∀ l u, ∀ w ∈ connectedComponentIn O u, (u ∈ s l ↔ w ∈ s l) := by
    intro l u w hw
    refine hone l _ isPreconnected_connectedComponentIn (disjoint_left.2 fun e he he' =>
      (connectedComponentIn_subset _ _ he).2 (mem_iUnion.2 ⟨l, he'⟩)) u
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)) w hw
  have hnext : ∀ l ε, (nextTo (ψ l) ε ∈ s l ↔ ε = true) := by
    intro l ε
    cases ε
    · have h1 : nextTo (ψ l) false ∈ s' l := hr l ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num,
        by norm_num⟩, by norm_num⟩, rfl⟩
      simpa using fun h2 => (hss l).le_bot ⟨h2, h1⟩
    · have h1 : nextTo (ψ l) true ∈ s l := hl l ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num,
        by norm_num⟩, by norm_num⟩, rfl⟩
      simpa using h1
  have hstrip : ∀ l m, l ≠ m → ∀ e ∈ ψ l '' stripSquare, ∀ f ∈ ψ l '' stripSquare,
      (e ∈ s m ↔ f ∈ s m) := by
    intro l m hlm
    refine hone m _ ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (h.continuousOn l)) ?_
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hm
    exact hlm (h.eq_of_mem l m q hq hm)
  have hnmem : ∀ l ε, nextTo (ψ l) ε ∈ ψ l '' stripSquare := fun l ε => ⟨_, by
    cases ε <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num, rfl⟩
  -- each side of an arc is connected
  have hD : IsOpen D := by
    have h1 : D = O ∪ ⋃ l, ψ l '' stripSquare := by
      refine Subset.antisymm (fun e he => ?_) (union_subset sdiff_subset
        (iUnion_subset fun l => (h.mapsTo l).image_subset))
      by_cases heO : e ∈ O
      · exact Or.inl heO
      · have h2 : e ∈ ⋃ l, midLine (ψ l) := by_contra fun hc => heO ⟨he, hc⟩
        obtain ⟨l, q, ⟨hq, -⟩, rfl⟩ := mem_iUnion.1 h2
        exact Or.inr (mem_iUnion.2 ⟨l, q, hq, rfl⟩)
    rw [h1]
    exact h.isOpen_diff.union (isOpen_iUnion fun l =>
      isOpen_image_stripSquare T (h.continuousOn l) (h.injOn l))
  have hsingle : ∀ m, ∀ v ∈ D \ midLine (ψ m), v ∈ connectedComponentIn (D \ midLine (ψ m))
      (nextTo (ψ m) (decide (v ∈ s m))) := by
    intro m
    have hm : IsWallFamily cusp D (fun _ : Unit => ψ m) (fun _ => a m) (fun _ => b m) :=
      { isPreconnected := h.isPreconnected
        isOpen_diff := by
          rw [iUnion_const, sdiff_eq, ← hun m]
          exact hD.inter ((hs m).union (hs' m))
        continuousOn := fun _ => h.continuousOn m
        injOn := fun _ => h.injOn m
        mapsTo := fun _ => h.mapsTo m
        eq_of_mem := fun _ _ _ _ _ => rfl
        tendsto_left := fun _ => h.tendsto_left m
        tendsto_right := fun _ => h.tendsto_right m }
    have hU : D \ ⋃ _ : Unit, midLine (ψ m) = D \ midLine (ψ m) := by rw [iUnion_const]
    have hn := fun ε => hU ▸ hm.nextTo_mem () ε
    have hind := hm.induction T (P := fun v => ∃ ε, v ∈ connectedComponentIn (D \ midLine (ψ m))
      (nextTo (ψ m) ε)) (v := nextTo (ψ m) true) (hm.nextTo_mem () true)
      ⟨true, mem_connectedComponentIn (hn true)⟩ (by
        rw [hU]
        rintro u w hw ⟨ε, hu⟩
        exact ⟨ε, by rwa [connectedComponentIn_eq hu]⟩)
      fun _ ε _ => ⟨!ε, mem_connectedComponentIn (hn _)⟩
    rw [hU] at hind
    intro v hv
    obtain ⟨ε, hε⟩ := hind v hv
    have h1 := hone m _ isPreconnected_connectedComponentIn (disjoint_left.2 fun e he he' =>
      (connectedComponentIn_subset _ _ he).2 he') _ (mem_connectedComponentIn (hn ε)) v hε
    rw [hnext] at h1
    rwa [show decide (v ∈ s m) = ε by cases ε <;> simpa using h1]
  have hcross : ∀ l m, l ≠ m → ∀ ε, (nextTo (ψ l) ε ∈ s m ↔ nextTo (ψ l) true ∈ s m) :=
    fun l m hlm ε => hstrip l m hlm _ (hnmem l ε) _ (hnmem l true)
  refine ⟨fun l v => decide (v.1 ∈ s l), fun l x => decide (s l ∈ cusp x),
    fun l ε => ⟨nextTo (ψ l) ε, h.nextTo_mem l ε⟩, ?_, fun _ _ => rfl, fun v w =>
    ⟨fun hvw => ?_, fun hw l => decide_eq_decide.2 (hcomp l v w hw)⟩⟩
  · refine ⟨fun v w => ?_, fun l ε => ?_, fun l m hlm ε => ?_, fun l m hlm v w hvw hne => ?_,
      fun l x y hxa hxb hya hyb => ?_, fun l x v hv hxa hxb => ?_, hleft, hright, fun x => ?_⟩
    · -- finitely many arcs separate two points
      simp only [ne_eq, decide_eq_decide]
      refine h.induction T (P := fun w => {l | ¬ (v.1 ∈ s l ↔ w ∈ s l)}.Finite) v.2 (by simp)
        (fun u w hw hu => hu.subset fun l hl => ?_) (fun m ε hm => ?_) w w.2
      · simpa only [mem_ofPred_eq, hcomp l u w hw] using hl
      · refine (hm.insert m).subset fun l hl => or_iff_not_imp_left.2 fun hlm => ?_
        simpa only [mem_ofPred_eq, hcross m l (Ne.symm hlm)] using hl
    · have := hnext l ε
      cases ε <;> simpa using this
    · simpa only [decide_eq_decide] using hcross l m hlm ε
    · simp only [ne_eq, decide_eq_decide] at hvw hne ⊢
      have hv := hsingle m v ⟨v.2.1, fun hc => v.2.2 (mem_iUnion.2 ⟨m, hc⟩)⟩
      have hw := hsingle m w ⟨w.2.1, fun hc => w.2.2 (mem_iUnion.2 ⟨m, hc⟩)⟩
      rw [← decide_eq_decide.2 hvw] at hw
      refine hone l _ isPreconnected_connectedComponentIn (disjoint_left.2 fun e he hel => ?_)
        _ hv _ hw
      refine hne ?_
      rw [← hone m _ isPreconnected_connectedComponentIn (disjoint_left.2 fun e he he' =>
        (connectedComponentIn_subset _ _ he).2 he') e he v hv]
      obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hel
      exact hstrip l m hlm _ ⟨q, hq, rfl⟩ _ (hnmem l true)
    · rw [hcr l x y hxa hxb hya hyb, ne_eq, decide_eq_decide]
    · rw [decide_eq_decide]
      have hd : s l ∈ cusp x → s' l ∉ cusp x := fun h1 h2 => by
        have := ((T.cusp_neBot x).nonempty_of_mem (inter_mem h1 h2)).ne_empty
        exact this (hss l).inter_eq
      rcases hcusp l x hxa hxb with h1 | h1
      · obtain ⟨e, he, he'⟩ := hA x v hv _ h1
        exact ⟨fun _ => h1, fun _ => (hcomp l v e he).2 he'⟩
      · obtain ⟨e, he, he'⟩ := hA x v hv _ h1
        exact ⟨fun h2 => ((hss l).le_bot ⟨(hcomp l v e he).1 h2, he'⟩).elim,
          fun h2 => (hd h2 h1).elim⟩
    · obtain ⟨v, hv⟩ := hex x
      have hvO : v ∈ O := connectedComponentIn_nonempty_iff.1 ((hA x v hv univ univ_mem).mono
        inter_subset_left)
      exact ⟨⟨v, hvO⟩, hv⟩
  · -- points that no arc separates are in one region
    simp only [decide_eq_decide] at hvw
    have hP := h.induction T (P := fun w => w ∈ connectedComponentIn O v.1 ∨
      ∃ l, ¬ (v.1 ∈ s l ↔ w ∈ s l) ∧ nextTo (ψ l) (decide (v.1 ∈ s l)) ∈ connectedComponentIn O v.1)
      v.2 (Or.inl (mem_connectedComponentIn v.2)) (fun u w hw hu => ?_) (fun m ε hm => ?_) w w.2
    · exact hP.resolve_right fun ⟨l, hl, _⟩ => hl (hvw l)
    · rcases hu with hu | ⟨l, hl, hl'⟩
      · exact Or.inl (by rwa [connectedComponentIn_eq hu])
      · exact Or.inr ⟨l, by rwa [← hcomp l u w hw], hl'⟩
    · rcases hm with hm | ⟨l, hl, hl'⟩
      · have h1 : decide (v.1 ∈ s m) = ε := by
          have := (hcomp m v _ hm).trans (hnext m ε)
          cases ε <;> simpa using this
        exact Or.inr ⟨m, by rw [hnext, ← h1]; simp, by rwa [h1]⟩
      · by_cases hlm : l = m
        · subst hlm
          have h1 : decide (v.1 ∈ s l) = !ε := by
            rw [hnext] at hl
            cases ε <;> simpa using hl
          exact Or.inl (by rwa [h1] at hl')
        · exact Or.inr ⟨l, by rwa [hcross m l (Ne.symm hlm), ← hcross m l (Ne.symm hlm) ε], hl'⟩

end IsWallFamily

end StatementNotions.OpenModuli
