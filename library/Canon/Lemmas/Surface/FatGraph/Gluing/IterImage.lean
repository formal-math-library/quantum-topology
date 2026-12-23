/-
The rectangles of the iterates of a fat map.
-/
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.Gluing.Data

/-!
# Iterates of stretched maps

The rectangles of a fat map serve its iterates, with the power of the stretch factor, and the
stretched map of an iterate is the iterate of the stretched map.

* `Surface.FatGraph.FatMap.Rectangles.iterate`: the rectangles of an iterate.
* `Surface.FatGraph.FatMap.Rectangles.isImage_iterate_succ_iff`: their images.
* `Surface.FatGraph.FatMap.Rectangles.tailImage_iterate`: the images of the short sides.
-/

noncomputable section

open Classical Finset

namespace Surface

namespace FatGraph

namespace FatMap

variable {G : FatGraph} (g f : FatMap G G)

/-- The length before a strand of a composite. -/
theorem before_comp (w : G.Dart → ℝ) (s : g.CompStrand f) :
    (g.comp f).before w s = f.before (g.stretch w) (g.outer f s) + g.before w (g.inner f s) := by
  have key : ∀ (a : f.Strands) (j : ℕ), j ≤ (g.word a.over).length →
      ((((g.comp f).word a.1).take (g.offset f a.1 a.2 + j)).map w).sum =
        f.before (g.stretch w) a + (((g.word a.over).take j).map w).sum := by
    intro a j hj
    have hsum : ∀ l : List G.Dart, ((g.wordImage l).map w).sum = (l.map (g.stretch w)).sum := by
      intro l
      induction l with
      | nil => simp [WalkMap.wordImage]
      | cons x l ih => simp [WalkMap.wordImage_cons, ih, stretch]
    have h1 : g.wordImage (f.word a.1) = g.wordImage ((f.word a.1).take a.2) ++
        (g.word a.over ++ g.wordImage ((f.word a.1).drop (a.2 + 1))) := by
      rw [← g.toWalkMap.wordImage_cons, ← g.toWalkMap.wordImage_append]
      congr 1
      simp only [Strand.over, Fin.getElem_fin]
      rw [← List.drop_eq_getElem_cons a.2.isLt, List.take_append_drop]
    change (((g.wordImage (f.word a.1)).take _).map w).sum = _
    rw [h1, offset, List.take_length_add_append, List.take_append_of_le_length hj,
      List.map_append, List.sum_append, hsum]
    rfl
  have h := key (g.outer f s) (g.inner f s).2 (by
    rw [← g.inner_fst f s]; exact (g.inner f s).2.isLt.le)
  change (((((g.comp f).word s.1).take (s.2 : ℕ)).map w).sum) = _
  rw [g.val_eq f s, ← g.outer_fst f s]
  refine h.trans ?_
  rw [before, before]
  simp only [g.inner_fst f s]

/-- The sum over the strands of a composite, by their two parts. -/
theorem sum_comp (φ : g.Strands → f.Strands → ℝ) :
    ∑ t : (g.comp f).Strands, φ (g.inner f t) (g.outer f t) =
      ∑ b : g.Strands, ∑ a ∈ univ.filter (fun a : f.Strands => a.over = b.1), φ b a := by
  rw [sum_sigma' univ (fun b : g.Strands => univ.filter fun a : f.Strands => a.over = b.1)]
  refine sum_bij' (fun t _ => ⟨g.inner f t, g.outer f t⟩)
    (fun p hp => (g.exists_of_split f p.2 p.1 (by
      simpa [eq_comm] using (mem_filter.1 (mem_sigma.1 hp).2).2)).choose)
    (fun t _ => by simp [g.inner_fst f t]) (fun p _ => mem_univ _) (fun t _ => ?_)
    (fun p hp => ?_) fun t _ => rfl
  · have h := (g.exists_of_split f (g.outer f t) (g.inner f t) (g.inner_fst f t)).choose_spec
    exact g.split_ext f h.1 h.2
  · obtain ⟨h₁, h₂⟩ := (g.exists_of_split f p.2 p.1 (by
      simpa [eq_comm] using (mem_filter.1 (mem_sigma.1 hp).2).2)).choose_spec
    exact Sigma.ext h₂ (heq_of_eq h₁)

variable {g f} {v : G.Dart → ℝ} {r' : ℝ}

/-- The width before a strand of a composite. -/
theorem widthBefore_comp
    (hsum : ∀ e, ∑ s ∈ univ.filter (fun s : f.Strands => s.over = e), v s.1 = r' * v e)
    (r : ℝ) (hr' : r' ≠ 0) (s : g.CompStrand f) :
    (g.comp f).widthBefore v (r * r') s =
      g.widthBefore v r (g.inner f s) + f.widthBefore v r' (g.outer f s) / r := by
  set β := g.inner f s
  set α := g.outer f s
  let φ : g.Strands → f.Strands → ℝ := fun b a =>
    if g.lt b β ∨ (b = β ∧ f.lt a α) then v a.1 else 0
  have hL : ∑ t ∈ univ.filter (fun t => (g.comp f).lt t s), v t.1 =
      ∑ t : (g.comp f).Strands, φ (g.inner f t) (g.outer f t) := by
    rw [sum_filter]
    exact sum_congr rfl fun t _ => if_congr (comp_lt_iff t s) (by rw [g.outer_fst f t]) rfl
  have hb : ∀ b : g.Strands, ∑ a ∈ univ.filter (fun a : f.Strands => a.over = b.1), φ b a =
      (if g.lt b β then r' * v b.1 else 0) +
        if b = β then ∑ a ∈ univ.filter (fun a => f.lt a α), v a.1 else 0 := by
    intro b
    by_cases hlt : g.lt b β
    · have hne : b ≠ β := fun e => g.lt_irrefl _ (e ▸ hlt)
      simp only [φ, hlt, true_or, if_true, if_neg hne, add_zero, hsum]
    by_cases e : b = β
    · subst e
      simp only [φ, hlt, false_or, true_and, if_false, if_true, zero_add]
      rw [← sum_filter, filter_filter]
      refine sum_congr (filter_congr fun a _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩) fun _ _ => rfl
      exact (f.lt_over _ _ h).trans (g.inner_fst f s).symm
    · simp [φ, hlt, e]
  change (∑ t ∈ univ.filter (fun t => (g.comp f).lt t s), v t.1) / (r * r') = _
  rw [hL, sum_comp g f φ, sum_congr rfl fun b _ => hb b, sum_add_distrib,
    sum_ite_eq' univ β, if_pos (mem_univ _), ← sum_filter, ← mul_sum, widthBefore, widthBefore]
  field_simp

/-- The strands of a composite fill the rectangles. -/
theorem sum_over_comp
    (hsum : ∀ e, ∑ s ∈ univ.filter (fun s : f.Strands => s.over = e), v s.1 = r' * v e)
    {r : ℝ} (hg : ∀ e, ∑ s ∈ univ.filter (fun s : g.Strands => s.over = e), v s.1 = r * v e)
    (e : G.Dart) :
    ∑ s ∈ univ.filter (fun s : (g.comp f).Strands => s.over = e), v s.1 = r * r' * v e := by
  have hL : ∑ t ∈ univ.filter (fun t : (g.comp f).Strands => t.over = e), v t.1 =
      ∑ t : (g.comp f).Strands, (fun (b : g.Strands) (a : f.Strands) =>
        if b.over = e then v a.1 else 0) (g.inner f t) (g.outer f t) := by
    rw [sum_filter]
    exact sum_congr rfl fun t _ => if_congr (Iff.of_eq (congrArg (· = e) (g.over_inner f t)))
      (by rw [g.outer_fst f t]) rfl
  have hb : ∀ b : g.Strands,
      ∑ a ∈ univ.filter (fun a : f.Strands => a.over = b.1), (if b.over = e then v a.1 else 0) =
        if b.over = e then r' * v b.1 else 0 := fun b => by
    split_ifs
    exacts [hsum _, sum_const_zero]
  rw [hL, sum_comp g f (fun b a => if b.over = e then v a.1 else 0),
    sum_congr rfl fun b _ => hb b, ← sum_filter, ← mul_sum, hg]
  ring

namespace Rectangles

variable {g : FatMap G G} (R : g.Rectangles)

theorem r_pos : 0 < R.r :=
  zero_lt_one.trans R.one_lt

/-- The lengths are stretched by the powers of the factor. -/
theorem stretch_iter : ∀ k, (g.iter k).stretch R.len = fun d => R.r ^ k * R.len d
  | 0 => funext fun d => by simp [stretch]
  | k + 1 => funext fun d => by
    rw [iter_succ, stretch_comp, show g.stretch R.len = fun e => R.r * R.len e from
      funext R.stretch_len, stretch, List.sum_map_mul_left,
      show (((g.iter k).word d).map R.len).sum = R.r ^ k * R.len d from
        congrFun (stretch_iter k) d]
    ring

/-- The strands of every iterate fill the rectangles. -/
theorem sum_over_iter : ∀ k e,
    ∑ s ∈ univ.filter (fun s : (g.iter k).Strands => s.over = e), R.wid s.1 =
      R.r ^ k * R.wid e
  | 0, e => by
    rw [pow_zero, one_mul]
    refine (sum_eq_single (s := univ.filter fun s : (g.iter 0).Strands => s.over = e)
      ((FatMap.id G).first e) ?_ ?_).trans rfl
    · intro s hs hne
      refine absurd (strand_ext ?_ ?_) hne
      · simpa [Strand.over, first] using (mem_filter.1 hs).2
      · have := s.2.isLt
        simp only [iter_zero, id_word, List.length_singleton] at this
        simp [first]
    · exact fun h => absurd (mem_filter.2 ⟨mem_univ ((FatMap.id G).first e), by
        simp [Strand.over, first]⟩) h
  | k + 1, e => by
    rw [pow_succ']
    exact sum_over_comp (sum_over_iter k) R.sum_over e

/-- The rectangles serve the iterates, with the powers of the factor. -/
@[simps]
def iterate {k : ℕ} (hk : k ≠ 0) : (g.iter k).Rectangles where
  r := R.r ^ k
  one_lt := one_lt_pow₀ R.one_lt hk
  len := R.len
  wid := R.wid
  isLength_len := R.isLength_len
  isLength_wid := R.isLength_wid
  stretch_len d := congrFun (R.stretch_iter k) d
  sum_over := R.sum_over_iter k
  cross := R.cross
  along := R.along

/-! ### The place of a strand -/

/-- Later strands of a dart start after the ends of the earlier ones. -/
theorem before_add_len_le {s t : g.Strands} (h : s.1 = t.1) (hlt : (s.2 : ℕ) < t.2) :
    g.before R.len s + R.len s.over ≤ g.before R.len t := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  obtain rfl : d = d' := h
  have e : (g.word d).take (i + 1) = (g.word d).take i ++ [(g.word d)[(i : ℕ)]] :=
    List.take_succ_eq_append_getElem i.isLt
  calc g.before R.len ⟨d, i⟩ + R.len (Strand.over ⟨d, i⟩)
      = (((g.word d).take (i + 1)).map R.len).sum := by
        rw [e, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rfl
    _ ≤ g.before R.len ⟨d, j⟩ := List.Sublist.sum_le_sum
        ((List.take_sublist_take_left (show (i : ℕ) + 1 ≤ j from hlt)).map R.len)
        fun x hx => by
          obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
          exact (R.isLength_len.1 e).le

theorem before_nonneg (s : g.Strands) : 0 ≤ g.before R.len s :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact (R.isLength_len.1 e).le

theorem before_first (d : G.Dart) : g.before R.len (g.first d) = 0 := by
  simp [before, first]

/-- A reversed strand lies after the rest of the image. -/
theorem before_rev {s t : g.Strands} (h : s.IsRev t) :
    g.before R.len s + R.len s.over + g.before R.len t = R.r * R.len s.1 := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  obtain ⟨h₁, h₂⟩ := h
  obtain rfl : d' = G.τ d := h₁
  have ht : (g.word (G.τ d)).take j = G.revWalk ((g.word d).drop (i + 1)) := by
    simp only at h₂
    generalize (j : ℕ) = n at h₂
    rw [g.word_τ, revWalk, revWalk, ← List.map_take, List.take_reverse]
    congr 3
    omega
  rw [← R.stretch_len d]
  simp only [before, stretch, ht, revWalk, List.map_map, List.map_reverse, List.sum_reverse,
    Function.comp_def, R.isLength_len.2, Strand.over, Fin.getElem_fin]
  conv_rhs => rw [← List.take_append_drop (i : ℕ) (g.word d), List.drop_eq_getElem_cons i.isLt]
  simp

/-- The image of a dart ends after each of its strands. -/
theorem before_add_len_le_mul (s : g.Strands) :
    g.before R.len s + R.len s.over ≤ R.r * R.len s.1 := by
  obtain ⟨t, ht⟩ := g.toWalkMap.exists_isRev s
  linarith [R.before_rev ht, R.before_nonneg t]

theorem widthBefore_nonneg (s : g.Strands) : 0 ≤ g.widthBefore R.wid R.r s :=
  div_nonneg (sum_nonneg fun _ _ => (R.isLength_wid.1 _).le) R.r_pos.le

/-- The strands below and above a strand fill its rectangle with it. -/
theorem widthBefore_rev {s t : g.Strands} (h : s.IsRev t) :
    g.widthBefore R.wid R.r s + g.widthBefore R.wid R.r t + R.wid s.1 / R.r = R.wid s.over := by
  have hup : ∑ u ∈ univ.filter (fun u => g.lt u t), R.wid u.1 =
      ∑ u ∈ univ.filter (fun u => g.lt s u), R.wid u.1 := by
    refine sum_bij' (fun u _ => (g.toWalkMap.exists_isRev u).choose)
      (fun u _ => (g.toWalkMap.exists_isRev u).choose) (fun u hu => ?_) (fun u hu => ?_)
      (fun u hu => ?_) (fun u hu => ?_) fun u hu => ?_
    · exact mem_filter.2 ⟨mem_univ _, g.lt_rev _ _ _ _ (g.toWalkMap.exists_isRev u).choose_spec
        (g.toWalkMap.isRev_symm h) (mem_filter.1 hu).2⟩
    · exact mem_filter.2 ⟨mem_univ _, g.lt_rev _ _ _ _ h
        (g.toWalkMap.exists_isRev u).choose_spec (mem_filter.1 hu).2⟩
    · exact g.toWalkMap.isRev_unique (g.toWalkMap.exists_isRev _).choose_spec
        (g.toWalkMap.isRev_symm (g.toWalkMap.exists_isRev u).choose_spec)
    · exact g.toWalkMap.isRev_unique (g.toWalkMap.exists_isRev _).choose_spec
        (g.toWalkMap.isRev_symm (g.toWalkMap.exists_isRev u).choose_spec)
    · rw [(g.toWalkMap.exists_isRev u).choose_spec.1, R.isLength_wid.2]
  have hall : univ.filter (fun u : g.Strands => u.over = s.over) =
      insert s (univ.filter (fun u => g.lt u s) ∪ univ.filter (fun u => g.lt s u)) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
    refine ⟨fun hu => ?_, ?_⟩
    · rcases eq_or_ne u s with e | e
      exacts [Or.inl e, Or.inr (g.lt_total u s hu e)]
    · rintro (rfl | h | h)
      exacts [rfl, g.lt_over _ _ h, (g.lt_over _ _ h).symm]
  have hsum := R.sum_over s.over
  rw [hall, sum_insert (by simp [g.lt_irrefl]), sum_union (disjoint_filter.2 fun u _ h₁ h₂ =>
    g.lt_irrefl _ (g.lt_trans _ _ _ h₁ h₂))] at hsum
  have := R.r_pos
  rw [widthBefore, widthBefore, hup]
  field_simp
  linarith

/-- A shrunk strand lies in the rectangle under it. -/
theorem widthBefore_add_le (s : g.Strands) :
    g.widthBefore R.wid R.r s + R.wid s.1 / R.r ≤ R.wid s.over := by
  obtain ⟨t, ht⟩ := g.toWalkMap.exists_isRev s
  linarith [R.widthBefore_rev ht, R.widthBefore_nonneg t]

/-- Shrunk sides land in the rectangles under their first strands. -/
theorem tailImage_mem {p : G.Dart × ℝ} (h : p.2 ∈ Set.Icc 0 (R.wid p.1)) :
    (R.tailImage p).2 ∈ Set.Icc 0 (R.wid (R.tailImage p).1) :=
  ⟨add_nonneg (R.widthBefore_nonneg _) (div_nonneg h.1 R.r_pos.le),
    le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right h.2 R.r_pos.le))
      (R.widthBefore_add_le _)⟩

/-! ### Images under iterates -/

/-- A strand of the next iterate by a strand of the iterate and one of the map under it. -/
theorem iter_succ_strand (k : ℕ) (s : (g.iter (k + 1)).Strands) :
    ∃ (a : (g.iter k).Strands) (b : g.Strands), b.1 = a.over ∧ a.1 = s.1 ∧
      g.outer (g.iter k) s = a ∧ g.inner (g.iter k) s = b ∧ s.over = b.over ∧
      (g.iter (k + 1)).before R.len s = R.r * (g.iter k).before R.len a + g.before R.len b ∧
      (g.iter (k + 1)).widthBefore R.wid (R.r ^ (k + 1)) s =
        g.widthBefore R.wid R.r b + (g.iter k).widthBefore R.wid (R.r ^ k) a / R.r := by
  refine ⟨_, _, g.inner_fst _ s, g.outer_fst _ s, rfl, rfl, g.over_inner _ s, ?_, ?_⟩
  · refine (g.before_comp _ R.len s).trans ?_
    rw [show g.stretch R.len = fun e => R.r * R.len e from funext R.stretch_len]
    simp only [before, List.sum_map_mul_left]
  · rw [pow_succ']
    exact widthBefore_comp (R.sum_over_iter k) _ (pow_pos R.r_pos k).ne' s

/-- **The image under the next iterate is the image of the image.** -/
theorem isImage_iterate_succ_iff {k : ℕ} (hk : k ≠ 0) {p q : RectPoint G} :
    (R.iterate k.add_one_ne_zero).IsImage p q ↔
      ∃ m, (R.iterate hk).IsImage p m ∧ R.IsImage m q := by
  have hr := R.r_pos
  constructor
  · rintro ⟨s, hs, hmem, rfl⟩
    obtain ⟨a, b, hb', ha, -, -, ho, hX, hY⟩ := R.iter_succ_strand k s
    change R.r ^ (k + 1) * p.2.1 - (g.iter (k + 1)).before R.len s ∈
      Set.Icc 0 (R.len s.over) at hmem
    change ∃ m, (R.iterate hk).IsImage p m ∧ R.IsImage m
      (s.over, R.r ^ (k + 1) * p.2.1 - (g.iter (k + 1)).before R.len s,
        (g.iter (k + 1)).widthBefore R.wid (R.r ^ (k + 1)) s + p.2.2 / R.r ^ (k + 1))
    rw [ho, hX] at hmem
    rw [ho, hX, hY]
    rw [pow_succ'] at hmem ⊢
    have hin := R.before_add_len_le_mul b
    rw [hb'] at hin
    have hm : R.r ^ k * p.2.1 - (g.iter k).before R.len a ∈ Set.Icc 0 (R.len a.over) := by
      constructor <;> nlinarith [hmem.1, hmem.2, R.before_nonneg b]
    refine ⟨(a.over, R.r ^ k * p.2.1 - (g.iter k).before R.len a,
      (g.iter k).widthBefore R.wid (R.r ^ k) a + p.2.2 / R.r ^ k), ⟨a, ha.trans hs, hm, rfl⟩,
      b, hb', ?_, ?_⟩
    · constructor <;> linarith [hmem.1, hmem.2]
    · simp only [Prod.mk.injEq, true_and]
      constructor <;> (field_simp; ring)
  · rintro ⟨_, ⟨a, ha, -, rfl⟩, b, hb', hmem, rfl⟩
    change R.r * (R.r ^ k * p.2.1 - (g.iter k).before R.len a) - g.before R.len b ∈
      Set.Icc 0 (R.len b.over) at hmem
    obtain ⟨s, hs₁, hs₂⟩ : ∃ s : (g.iter (k + 1)).Strands,
        g.outer (g.iter k) s = a ∧ g.inner (g.iter k) s = b :=
      g.exists_of_split (g.iter k) a b hb'
    obtain ⟨a', b', -, has, rfl, rfl, ho, hX, hY⟩ := R.iter_succ_strand k s
    refine ⟨s, has.symm.trans (by rw [hs₁]; exact ha), ?_, ?_⟩
    · change R.r ^ (k + 1) * p.2.1 - (g.iter (k + 1)).before R.len s ∈ Set.Icc 0 (R.len s.over)
      rw [ho, hX, hs₁, hs₂, pow_succ']
      constructor <;> linarith [hmem.1, hmem.2]
    · change (b.over, R.r * (R.r ^ k * p.2.1 - (g.iter k).before R.len a) - g.before R.len b,
          g.widthBefore R.wid R.r b +
            ((g.iter k).widthBefore R.wid (R.r ^ k) a + p.2.2 / R.r ^ k) / R.r) =
        (Strand.over s, R.r ^ (k + 1) * p.2.1 - (g.iter (k + 1)).before R.len s,
        (g.iter (k + 1)).widthBefore R.wid (R.r ^ (k + 1)) s + p.2.2 / R.r ^ (k + 1))
      rw [ho, hX, hY, hs₁, hs₂]
      simp only [Prod.mk.injEq, true_and, pow_succ]
      constructor <;> (field_simp; ring)

/-- The image under the first iterate is the image. -/
theorem isImage_iterate_one_iff {p q : RectPoint G} :
    (R.iterate one_ne_zero).IsImage p q ↔ R.IsImage p q := by
  suffices ∀ (g' : FatMap G G) (R' : g'.Rectangles), g' = g → R'.r = R.r → R'.len = R.len →
      R'.wid = R.wid → (R'.IsImage p q ↔ R.IsImage p q) from
    this _ _ g.iter_one (by simp) rfl rfl
  rintro g' R' rfl hr hl hw
  simp only [IsImage, hr, hl, hw]

/-- **The images of the short sides under an iterate.** -/
theorem tailImage_iterate {k : ℕ} (hk : k ≠ 0) (p : G.Dart × ℝ) :
    (R.iterate hk).tailImage p = R.tailImage^[k] p := by
  suffices ∀ k, (Strand.over ((g.iter k).first p.1),
      (g.iter k).widthBefore R.wid (R.r ^ k) ((g.iter k).first p.1) + p.2 / R.r ^ k) =
        R.tailImage^[k] p from this k
  intro k
  induction k with
  | zero =>
    have h0 : (FatMap.id G).widthBefore R.wid 1 ((FatMap.id G).first p.1) = 0 := by
      refine div_eq_zero_iff.2 (Or.inl (sum_eq_zero fun t ht => ?_))
      exact ((mem_filter.1 ht).2 : False).elim
    simp only [iter_zero, pow_zero, h0, zero_add, div_one, Function.iterate_zero, id_eq]
    rfl
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := g.outer_inner_eq (g.iter k) (s := (g.iter (k + 1)).first p.1)
      (a := (g.iter k).first p.1) (b := g.first ((g.iter k).first p.1).over) rfl rfl rfl
    obtain ⟨a, b, -, -, rfl, rfl, ho, -, hY⟩ := R.iter_succ_strand k ((g.iter (k + 1)).first p.1)
    rw [Function.iterate_succ_apply', ← ih, ho, hY, h₁, h₂]
    have := R.r_pos
    simp only [tailImage, pow_succ]
    refine Prod.ext rfl ?_
    simp only
    field_simp
    ring

end Rectangles

end FatMap

end FatGraph

end Surface

end
