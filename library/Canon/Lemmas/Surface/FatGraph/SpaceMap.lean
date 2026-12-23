/-
The maps of spaces given by maps of fat graphs.
-/
import Canon.Lemmas.Surface.FatGraph.PathEquiv
import Canon.Lemmas.Surface.FatGraph.Space
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic

/-!
# Spaces and maps of fat graphs

* `Surface.FatGraph.continuous_pathPoint`, `Surface.FatGraph.IsWalk.pathPoint_append_of_le`,
  `Surface.FatGraph.IsWalk.pathPoint_append_of_ge`, `Surface.FatGraph.IsWalk.pathPoint_revWalk`: the
  points of edge paths.
* `Surface.FatGraph.WalkMap.exists_isSpaceMap`: every map of graphs has a map of spaces.
* `Surface.FatGraph.homotopic_of_darts`: homotopies of maps of a graph are made dart by dart.
* `Surface.FatGraph.IsWalk.homotopicRel_of_pathEquiv`: backtracks do not change the class of the
  path in the space.
* `Surface.FatGraph.exists_retraction`: the thickening retracts onto the graph.
-/

noncomputable section

open unitInterval

namespace Surface

namespace FatGraph

variable {G H : FatGraph} {u v w a : G.Dart} {l l' : List G.Dart}

/-! ### Points -/

/-- A dart backwards is the reversed dart. -/
theorem mk_τ (d : G.Dart) (t : I) : Space.mk (G.τ d) (σ t) = Space.mk d t :=
  (Quot.sound (Glue.rev d t)).symm

/-- The head of a dart is the tail of its reverse. -/
theorem mk_one (d : G.Dart) : Space.mk d 1 = Space.mk (G.τ d) 0 := by
  rw [← mk_τ d 1, symm_one]

/-- The darts of one vertex have one tail. -/
theorem SameVertex.mk_zero_eq (h : G.SameVertex u v) : Space.mk u 0 = Space.mk v 0 := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (Quot.sound (Glue.vertex _))

/-! ### Points of edge paths -/

/-- The empty path stays at its vertex. -/
theorem pathPoint_nil (u : G.Dart) (s : ℝ) : G.pathPoint u [] s = Space.mk u 0 :=
  if_pos rfl

/-- Up to the first corner an edge path runs along its first dart. -/
theorem IsWalk.pathPoint_cons_of_le (h : G.IsWalk u (a :: l) v) {s : ℝ} (hs : s ≤ 1) :
    G.pathPoint u (a :: l) s = Space.mk a (Set.projIcc 0 1 zero_le_one s) := by
  rw [pathPoint, if_neg (List.cons_ne_nil a l)]
  rcases hs.lt_or_eq with hs | rfl
  · simp [Nat.floor_eq_zero.2 hs]
  · cases l with
    | nil => simp
    | cons b l =>
      have e : min ⌊(1 : ℝ)⌋₊ ((a :: b :: l).length - 1) = 1 := by simp
      simp only [e, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_one, sub_self,
        Set.projIcc_right]
      rw [Set.projIcc_left, Set.Icc.mk_zero, Set.Icc.mk_one, mk_one]
      exact h.2.1.mk_zero_eq.symm

/-- After the first corner an edge path runs along the rest. -/
theorem IsWalk.pathPoint_cons_of_ge (h : G.IsWalk u (a :: l) v) {s : ℝ} (hs : 1 ≤ s) :
    G.pathPoint u (a :: l) s = G.pathPoint (G.τ a) l (s - 1) := by
  cases l with
  | nil =>
    rw [pathPoint_nil, pathPoint, if_neg (List.cons_ne_nil a _)]
    simp [Set.projIcc_of_right_le zero_le_one hs, mk_one]
  | cons b l =>
    simp only [pathPoint, if_neg (List.cons_ne_nil _ _), List.length_cons]
    have hf : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by simpa using hs)
    set i := min ⌊s - 1⌋₊ (l.length + 1 - 1) with hi
    have e : min ⌊s⌋₊ (l.length + 1 + 1 - 1) = i + 1 := by
      rw [hi, Nat.floor_sub_one]
      omega
    rw [e, List.getD_cons_succ, List.getD_eq_getElem _ u (show i < (b :: l).length by simp [hi]),
      List.getD_eq_getElem _ (G.τ a) (show i < (b :: l).length by simp [hi])]
    congr 2
    push_cast
    ring

/-- An edge path starts at its vertex. -/
theorem IsWalk.pathPoint_of_le (h : G.IsWalk u l v) {s : ℝ} (hs : s ≤ 0) :
    G.pathPoint u l s = Space.mk u 0 := by
  cases l with
  | nil => exact pathPoint_nil u s
  | cons a l =>
    rw [h.pathPoint_cons_of_le (hs.trans zero_le_one), Set.projIcc_of_le_left zero_le_one hs]
    exact h.1.mk_zero_eq.symm

/-- An edge path ends at its last vertex. -/
theorem IsWalk.pathPoint_of_ge (h : G.IsWalk u l v) {s : ℝ} (hs : (l.length : ℝ) ≤ s) :
    G.pathPoint u l s = Space.mk v 0 := by
  induction l generalizing u s with
  | nil => exact (pathPoint_nil u s).trans (SameVertex.mk_zero_eq h)
  | cons a l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs
    have := Nat.cast_nonneg (α := ℝ) l.length
    rw [h.pathPoint_cons_of_ge (by linarith)]
    exact ih h.2 (by linarith)

/-- The first part of a composed path. -/
theorem IsWalk.pathPoint_append_of_le (h : G.IsWalk u l v) (h' : G.IsWalk v l' w) {s : ℝ}
    (hs : s ≤ l.length) : G.pathPoint u (l ++ l') s = G.pathPoint u l s := by
  induction l generalizing u s with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at hs
    rw [List.nil_append, (h'.congr_start h).pathPoint_of_le hs, pathPoint_nil]
  | cons a l ih =>
    have hw : G.IsWalk u (a :: (l ++ l')) w := h.append h'
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs
    rw [List.cons_append]
    rcases le_total s 1 with h1 | h1
    · rw [hw.pathPoint_cons_of_le h1, h.pathPoint_cons_of_le h1]
    · rw [hw.pathPoint_cons_of_ge h1, h.pathPoint_cons_of_ge h1, ih h.2 (by linarith)]

/-- The second part of a composed path. -/
theorem IsWalk.pathPoint_append_of_ge (h : G.IsWalk u l v) (h' : G.IsWalk v l' w) {s : ℝ}
    (hs : (l.length : ℝ) ≤ s) :
    G.pathPoint u (l ++ l') s = G.pathPoint v l' (s - l.length) := by
  induction l generalizing u s with
  | nil =>
    cases l' with
    | nil => simp [pathPoint_nil, SameVertex.mk_zero_eq h]
    | cons b l' =>
      simp only [List.nil_append, List.length_nil, Nat.cast_zero, sub_zero]
      rcases le_total s 1 with h1 | h1
      · rw [(h'.congr_start h).pathPoint_cons_of_le h1, h'.pathPoint_cons_of_le h1]
      · rw [(h'.congr_start h).pathPoint_cons_of_ge h1, h'.pathPoint_cons_of_ge h1]
  | cons a l ih =>
    have hw : G.IsWalk u (a :: (l ++ l')) w := h.append h'
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs ⊢
    have := Nat.cast_nonneg (α := ℝ) l.length
    rw [List.cons_append, hw.pathPoint_cons_of_ge (by linarith), ih h.2 (by linarith)]
    congr 1
    ring

/-- The reversed path runs backwards. -/
theorem IsWalk.pathPoint_revWalk (h : G.IsWalk u l v) (s : ℝ) :
    G.pathPoint v (G.revWalk l) (l.length - s) = G.pathPoint u l s := by
  induction l generalizing u s with
  | nil => simp [pathPoint_nil, SameVertex.mk_zero_eq h]
  | cons a l ih =>
    have hr := h.2.revWalk
    have hone : G.IsWalk (G.τ a) [G.τ a] u := by
      refine (isWalk_singleton (G.τ a)).congr_end ?_
      rw [G.τ_τ]
      exact h.1.symm
    rw [revWalk_cons]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases le_total s 1 with h1 | h1
    · rw [hr.pathPoint_append_of_ge hone (by rw [length_revWalk]; linarith), length_revWalk,
        h.pathPoint_cons_of_le h1, show (l.length : ℝ) + 1 - s - l.length = 1 - s by ring]
      rcases le_total 0 s with h0 | h0
      · rw [hone.pathPoint_cons_of_le (by linarith), ← mk_τ a]
        refine congrArg (Space.mk (G.τ a)) (Subtype.ext ?_)
        rw [coe_symm_eq, Set.projIcc_of_mem zero_le_one (⟨by linarith, by linarith⟩),
          Set.projIcc_of_mem zero_le_one (⟨h0, h1⟩)]
      · rw [hone.pathPoint_of_ge (by simpa using h0), Set.projIcc_of_le_left zero_le_one h0]
        exact h.1.mk_zero_eq
    · rw [hr.pathPoint_append_of_le hone (by rw [length_revWalk]; linarith),
        h.pathPoint_cons_of_ge h1, ← ih h.2 (s - 1)]
      congr 1
      ring

/-- Two edge paths with the same darts from the same vertex have the same points. -/
theorem IsWalk.pathPoint_congr (h : G.IsWalk u l v) {u' : G.Dart} (hu : G.SameVertex u' u) (s : ℝ) :
    G.pathPoint u' l s = G.pathPoint u l s := by
  cases l with
  | nil => rw [pathPoint_nil, pathPoint_nil, hu.mk_zero_eq]
  | cons b l =>
    rcases le_total s 1 with h1 | h1
    · rw [(h.congr_start hu).pathPoint_cons_of_le h1, h.pathPoint_cons_of_le h1]
    · rw [(h.congr_start hu).pathPoint_cons_of_ge h1, h.pathPoint_cons_of_ge h1]

/-- An edge path is continuous. -/
theorem continuous_pathPoint (h : G.IsWalk u l v) : Continuous (G.pathPoint u l) := by
  induction l generalizing u with
  | nil =>
    rw [funext (pathPoint_nil u)]
    exact continuous_const
  | cons a l ih =>
    have hfun : G.pathPoint u (a :: l) = fun s : ℝ => if s ≤ 1
        then Space.mk a (Set.projIcc 0 1 zero_le_one s) else G.pathPoint (G.τ a) l (s - 1) := by
      funext s
      split_ifs with hs
      · exact h.pathPoint_cons_of_le hs
      · exact h.pathPoint_cons_of_ge (le_of_not_ge hs)
    rw [hfun]
    refine Continuous.if_le ?_ ((ih h.2).comp (by fun_prop)) continuous_id continuous_const
      fun s hs => ?_
    · exact continuous_quot_mk.comp (continuous_const.prodMk continuous_projIcc)
    · change s = 1 at hs
      rw [← h.pathPoint_cons_of_le hs.le, ← h.pathPoint_cons_of_ge hs.ge]

/-- An edge path as a map of the unit interval, at constant speed. -/
def IsWalk.toMap (h : G.IsWalk u l v) : C(I, G.Space) :=
  ⟨fun t => G.pathPoint u l (l.length * (t : ℝ)), (continuous_pathPoint h).comp (by fun_prop)⟩

/-- The value of the map of an edge path. -/
theorem IsWalk.toMap_apply (h : G.IsWalk u l v) (t : I) :
    h.toMap t = G.pathPoint u l (l.length * (t : ℝ)) := rfl

/-- One backtrack does not change the class of the path. -/
theorem IsWalk.homotopicRel_of_cancels (h : G.IsWalk u l v) (hc : G.Cancels l l')
    (h' : G.IsWalk u l' v) : h.toMap.HomotopicRel h'.toMap {0, 1} := by
  obtain ⟨p, q, a⟩ := hc
  obtain ⟨x, hp, hrest⟩ := isWalk_append.1 h
  have hq : G.IsWalk x q v := by
    have := hrest.2.2
    rw [G.τ_τ] at this
    exact this.congr_start hrest.1
  have hn : ((p ++ a :: G.τ a :: q).length : ℝ) = (p ++ q).length + 2 := by
    simp only [List.length_append, List.length_cons]
    push_cast
    ring
  set n : ℝ := ((p ++ q).length : ℝ) with hn'
  have hpn : (p.length : ℝ) ≤ n := by simp [hn']
  -- beyond the backtrack the long path is the short one, two steps later
  have hlate : ∀ y : ℝ, (p.length : ℝ) ≤ y →
      G.pathPoint u (p ++ a :: G.τ a :: q) (y + 2) = G.pathPoint u (p ++ q) y := by
    intro y hy
    rw [hp.pathPoint_append_of_ge hrest (by linarith), hp.pathPoint_append_of_ge hq hy,
      hrest.pathPoint_cons_of_ge (by linarith), hrest.2.pathPoint_cons_of_ge (by linarith), G.τ_τ,
      hq.pathPoint_congr hrest.1.symm]
    congr 1
    ring
  have hearly : ∀ y : ℝ, y ≤ p.length →
      G.pathPoint u (p ++ a :: G.τ a :: q) y = G.pathPoint u (p ++ q) y := fun y hy => by
    rw [hp.pathPoint_append_of_le hrest hy, hp.pathPoint_append_of_le hq hy]
  have hcont := continuous_pathPoint h
  refine ⟨{ toFun := fun st => if (n + 2 - 2 * (st.1 : ℝ)) * st.2 ≤ p.length + (1 - st.1)
      then G.pathPoint u (p ++ a :: G.τ a :: q) ((n + 2 - 2 * (st.1 : ℝ)) * st.2)
      else G.pathPoint u (p ++ a :: G.τ a :: q) ((n + 2 - 2 * (st.1 : ℝ)) * st.2 + 2 * st.1)
            continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · refine Continuous.if_le (hcont.comp (by fun_prop)) (hcont.comp (by fun_prop)) (by fun_prop)
      (by fun_prop) fun st hst => ?_
    have h0 := st.1.2.1
    have h1 := st.1.2.2
    rw [hst, hp.pathPoint_append_of_ge hrest (by linarith),
      hp.pathPoint_append_of_ge hrest (by linarith), add_sub_cancel_left,
      hrest.pathPoint_cons_of_le (by linarith),
      show (p.length : ℝ) + (1 - (st.1 : ℝ)) + 2 * st.1 - p.length = 1 + (st.1 : ℝ) by ring,
      hrest.pathPoint_cons_of_ge (by linarith), add_sub_cancel_left,
      hrest.2.pathPoint_cons_of_le h1, ← mk_τ a]
    refine congrArg (Space.mk (G.τ a)) (Subtype.ext ?_)
    rw [coe_symm_eq, Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩,
      Set.projIcc_of_mem zero_le_one st.1.2]
    ring
  · intro t
    simp only [IsWalk.toMap_apply, hn, Set.Icc.coe_zero, mul_zero, sub_zero, add_zero, ite_self]
  · intro t
    simp only [IsWalk.toMap_apply, Set.Icc.coe_one, mul_one, sub_self, add_zero,
      show n + 2 - 2 = n by ring]
    split_ifs with hy
    · exact hearly _ hy
    · exact hlate _ (le_of_not_ge hy)
  · intro s t ht
    have h0 := s.2.1
    have h1 := s.2.2
    have hpos : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
    simp only [IsWalk.toMap_apply, ContinuousMap.coe_mk]
    rcases ht with rfl | rfl
    · simp only [Set.Icc.coe_zero, mul_zero]
      rw [if_pos (by linarith)]
    · simp only [Set.Icc.coe_one, mul_one]
      rw [show G.pathPoint u (p ++ a :: G.τ a :: q) ((p ++ a :: G.τ a :: q).length : ℝ) =
        Space.mk v 0 from h.pathPoint_of_ge le_rfl]
      split_ifs with hy
      · -- then the short path has no steps after the backtrack
        have h3 : (s : ℝ) = 1 := by linarith
        rw [hearly _ (by linarith)]
        exact h'.pathPoint_of_ge (by linarith)
      · exact h.pathPoint_of_ge (by linarith)

/-- Backtracks can be removed one at a time. -/
theorem reflTransGen_cancels_reduce (l : List G.Dart) :
    Relation.ReflTransGen G.Cancels l (G.reduce l) := by
  induction l with
  | nil => exact .refl
  | cons a l ih =>
    rw [reduce_cons]
    refine ((Relation.ReflTransGen.lift (a :: ·) (fun x y h => ?_) _ _ ih)).trans ?_
    · exact h.append_left [a]
    · cases G.reduce l with
      | nil => exact .refl
      | cons b m =>
        rw [push]
        split_ifs with hb
        · subst hb
          exact .single (Cancels.intro [] m a)
        · exact .refl

/-- A path is in the class of the path without backtracks. -/
theorem IsWalk.homotopicRel_reduce (h : G.IsWalk u l v) :
    h.toMap.HomotopicRel h.reduce.toMap {0, 1} := by
  suffices ∀ m, Relation.ReflTransGen G.Cancels l m →
      ∃ hm : G.IsWalk u m v, h.toMap.HomotopicRel hm.toMap {0, 1} from
    (this _ (reflTransGen_cancels_reduce l)).2
  intro m hm
  induction hm with
  | refl => exact ⟨h, .refl _⟩
  | tail _ hc ih =>
    obtain ⟨hm, hh⟩ := ih
    exact ⟨hm.of_cancels hc, hh.trans (hm.homotopicRel_of_cancels hc _)⟩

/-- Paths that differ by backtracks are homotopic relative to their ends. -/
theorem IsWalk.homotopicRel_of_pathEquiv (h : G.IsWalk u l v) (h' : G.IsWalk u l' v)
    (he : G.PathEquiv l l') : h.toMap.HomotopicRel h'.toMap {0, 1} := by
  have hm : h.reduce.toMap = h'.reduce.toMap :=
    ContinuousMap.ext fun t => by simp only [IsWalk.toMap_apply, pathEquiv_iff.1 he]
  exact h.homotopicRel_reduce.trans (hm ▸ h'.homotopicRel_reduce.symm)

/-! ### Maps of a graph -/

/-- A map on the intervals which respects the gluing gives a map of the graph. -/
theorem exists_spaceLift {Z : Type*} [TopologicalSpace Z] (f : G.Dart → C(I, Z))
    (hrev : ∀ d t, f (G.τ d) (σ t) = f d t) (hvert : ∀ d, f (G.σ d) 0 = f d 0) :
    ∃ F : C(G.Space, Z), ∀ d t, F (Space.mk d t) = f d t := by
  refine ⟨⟨Quot.lift (fun p => f p.1 p.2) ?_, ?_⟩, fun d t => rfl⟩
  · rintro _ _ (⟨d, t⟩ | ⟨d⟩)
    · exact (hrev d t).symm
    · exact (hvert d).symm
  · exact continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun d => (f d).continuous)

/-- Every map of graphs has a map of spaces. -/
theorem WalkMap.exists_isSpaceMap (g : WalkMap G H) :
    ∃ F : C(G.Space, H.Space), g.IsSpaceMap F := by
  refine (exists_spaceLift (fun d => (g.isWalk d).toMap) (fun d t => ?_) fun d => ?_).imp
    fun F hF d t => hF d t
  · simp only [IsWalk.toMap_apply, g.word_τ, length_revWalk, coe_symm_eq]
    rw [mul_sub, mul_one]
    exact (g.isWalk d).pathPoint_revWalk _
  · simp only [IsWalk.toMap_apply, Set.Icc.coe_zero, mul_zero]
    rw [(g.isWalk _).pathPoint_of_le le_rfl, (g.isWalk _).pathPoint_of_le le_rfl]
    exact (g.base_σ d).mk_zero_eq.symm

/-- Homotopies of maps of a graph are made dart by dart, from the paths of the vertices. -/
theorem homotopic_of_darts {Z : Type*} [TopologicalSpace Z] {F F' : C(G.Space, Z)}
    (c : G.Dart → C(I, Z)) (hc : ∀ d, c (G.σ d) = c d)
    (h : ∀ d, ∃ K : C(I × I, Z), (∀ t, K (0, t) = F (Space.mk d t)) ∧
      (∀ t, K (1, t) = F' (Space.mk d t)) ∧ (∀ s, K (s, 0) = c d s) ∧
      ∀ s, K (s, 1) = c (G.τ d) s) :
    F.Homotopic F' := by
  classical
  choose K h0 h1 hl hr using h
  -- one of the two darts of every edge
  let r : G.Dart ≃ Fin (Fintype.card G.Dart) := Fintype.equivFin _
  let K' : G.Dart → C(I × I, Z) := fun d => if r d < r (G.τ d) then K d else
    (K (G.τ d)).comp ⟨fun p => (p.1, σ p.2), by fun_prop⟩
  have hrev : ∀ d s t, K' (G.τ d) (s, σ t) = K' d (s, t) := fun d s t => by
    have hne : r d ≠ r (G.τ d) := fun e => G.τ_ne d (r.injective e).symm
    rcases hne.lt_or_gt with hlt | hlt
    · simp [K', G.τ_τ, hlt, hlt.not_gt]
    · simp [K', G.τ_τ, hlt, hlt.not_gt]
  have hleft : ∀ d s, K' d (s, 0) = c d s := fun d s => by
    by_cases hd : r d < r (G.τ d)
    · simp [K', hd, hl]
    · simp [K', hd, hr, G.τ_τ]
  have hfirst : ∀ d t, K' d (0, t) = F (Space.mk d t) := fun d t => by
    by_cases hd : r d < r (G.τ d)
    · simp [K', hd, h0]
    · simp [K', hd, h0, mk_τ]
  have hlast : ∀ d t, K' d (1, t) = F' (Space.mk d t) := fun d t => by
    by_cases hd : r d < r (G.τ d)
    · simp [K', hd, h1]
    · simp [K', hd, h1, mk_τ]
  let f : G.Dart → C(I, C(I, Z)) := fun d =>
    ((K' d).comp ⟨fun p => (p.2, p.1), by fun_prop⟩).curry
  obtain ⟨Φ, hΦ⟩ := exists_spaceLift f (fun d t => ContinuousMap.ext fun s => hrev d s t)
    fun d => ContinuousMap.ext fun s => by
      show K' (G.σ d) (s, 0) = K' d (s, 0)
      rw [hleft, hleft, hc]
  refine ⟨{ toFun := fun p => Φ p.2 p.1
            continuous_toFun := Φ.uncurry.continuous.comp continuous_swap
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  all_goals
    induction z using Quot.ind with
    | mk p => ?_
  · show Φ (Space.mk p.1 p.2) 0 = _
    rw [hΦ]
    exact hfirst p.1 p.2
  · show Φ (Space.mk p.1 p.2) 1 = _
    rw [hΦ]
    exact hlast p.1 p.2

/-! ### The retraction -/

/-- The thickening retracts onto the graph. -/
theorem exists_retraction (G : FatGraph) : ∃ r : C(G.Thickening, G.Space),
    r.comp G.toThickening = ContinuousMap.id _ ∧
    (G.toThickening.comp r).Homotopic (ContinuousMap.id _) := by
  let r : C(G.Thickening, G.Space) := ⟨Quot.lift (fun p => Space.mk p.1 p.2.1) <| by
      rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
      · exact (mk_τ d t).symm
      · exact (mk_one d).trans (Quot.sound (Glue.vertex _)),
    continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))⟩
  refine ⟨r, ContinuousMap.ext fun z => ?_, ?_⟩
  · induction z using Quot.ind with
    | mk p => rfl
  -- the strips are squeezed to their bottoms
  let f : C(G.Dart × I × NNReal, C(I, G.Thickening)) := ContinuousMap.curry
    ⟨fun p => Thickening.mk p.1.1 p.1.2.1 (Real.toNNReal p.2 * p.1.2.2),
      continuous_quot_mk.comp (by fun_prop)⟩
  let Φ : C(G.Thickening, C(I, G.Thickening)) := ⟨Quot.lift f <| by
      rintro _ _ (⟨d, t⟩ | ⟨d, y⟩) <;> refine ContinuousMap.ext fun s => ?_
      · show Thickening.mk d t (_ * 0) = Thickening.mk _ _ (_ * 0)
        rw [mul_zero]
        exact Quot.sound (StripGlue.bottom d t)
      · exact Quot.sound (StripGlue.side d _),
    continuous_quot_lift _ f.continuous⟩
  have hΦ : ∀ d t y (s : I), Φ (Thickening.mk d t y) s =
      Thickening.mk d t (Real.toNNReal (s : ℝ) * y) := fun _ _ _ _ => rfl
  refine ⟨{ toFun := fun p => Φ p.2 p.1
            continuous_toFun := ?_
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · -- the unit interval is compact, so evaluation is continuous
    exact continuous_eval.comp ((Φ.continuous.comp continuous_snd).prodMk continuous_fst)
  all_goals
    induction z using Quot.ind with
    | mk p => ?_
  · show Φ (Thickening.mk p.1 p.2.1 p.2.2) 0 = _
    rw [hΦ, Set.Icc.coe_zero, Real.toNNReal_zero, zero_mul]
    rfl
  · show Φ (Thickening.mk p.1 p.2.1 p.2.2) 1 = _
    rw [hΦ, Set.Icc.coe_one, Real.toNNReal_one, one_mul]
    rfl

end FatGraph

end Surface

end
