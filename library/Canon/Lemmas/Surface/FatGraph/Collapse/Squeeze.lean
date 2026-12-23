/-
The squeeze of the strips of a collapsed edge.
-/
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Squeezing the strips of a collapsed edge

When a map of graphs collapses one edge which is no loop, the strips of that edge are squeezed
into the ends of the strips before them, to width zero on the graph.  The resulting map of the
thickenings restricts to the map of graphs, and maps constant on the edge factor through it.

* `Surface.FatGraph.WalkMap.IsEdgeCollapse`: a map of graphs which collapses an edge.
* `Surface.FatGraph.WalkMap.IsEdgeCollapse.exists_squeeze`: the squeeze.
-/

noncomputable section

open Set unitInterval Topology Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace WalkMap

/-- The map of graphs collapses the edge `e`, which has two different ends and is not a whole
component: the two darts of `e` have empty images, the other darts go bijectively to darts, and
two darts with only darts of the edge between them along a boundary cycle go to consecutive
darts. -/
structure IsEdgeCollapse (w : WalkMap G H) (e : G.Dart) : Prop where
  /-- The edge is no loop. -/
  not_loop : ¬ G.SameVertex e (G.τ e)
  /-- The edge is not a whole component. -/
  not_isolated : G.σ e ≠ e ∨ G.σ (G.τ e) ≠ G.τ e
  /-- The darts of the edge are those with empty images. -/
  word_eq_nil : ∀ d, w.word d = [] ↔ d = e ∨ d = G.τ e
  /-- The other images are single darts. -/
  length_le : ∀ d, (w.word d).length ≤ 1
  /-- Every dart is an image. -/
  surjective : ∀ a', ∃ a, w.word a = [a']
  /-- Different darts have different images. -/
  injective : ∀ a b a', w.word a = [a'] → w.word b = [a'] → a = b
  /-- The boundary cycles are kept. -/
  next_eq : ∀ a a' n, w.word a = [a'] → 0 < n →
    (∀ i, 0 < i → i < n → w.word (G.next^[i] a) = []) →
    ∀ b', w.word (G.next^[n] a) = [b'] → H.next a' = b'

namespace IsEdgeCollapse

variable {w : WalkMap G H} {e d a : G.Dart} (hw : w.IsEdgeCollapse e)

/-- The dart before a dart along the boundary. -/
def prev (d : G.Dart) : G.Dart :=
  G.τ (G.σ⁻¹ d)

theorem next_prev (d : G.Dart) : G.next (prev d) = d := by
  simp [prev, next, G.τ_τ]

theorem prev_next (d : G.Dart) : prev (G.next d) = d := by
  simp [prev, next, G.τ_τ]

/-- How many darts of the edge, up to two, lie before a dart of it, itself included. -/
def pos (w : WalkMap G H) (d : G.Dart) : ℕ :=
  if w.word d ≠ [] then 0 else if w.word (prev d) ≠ [] then 1 else 2

/-- The last dart not on the edge up to a dart. -/
def owner (w : WalkMap G H) (d : G.Dart) : G.Dart :=
  prev^[pos w d] d

/-- How many darts of the edge follow a dart. -/
def span (w : WalkMap G H) (a : G.Dart) : ℕ :=
  if w.word (G.next a) ≠ [] then 0 else if w.word (G.next (G.next a)) ≠ [] then 1 else 2

theorem span_le_two (w : WalkMap G H) (a : G.Dart) : span w a ≤ 2 := by
  rw [span]; split_ifs <;> omega

include hw

/-- Two darts of the edge in a row are reverse to each other and are not followed by another. -/
theorem next_of_nil (h : w.word d = []) (h' : w.word (G.next d) = []) :
    G.next d = G.τ d ∧ w.word (G.next (G.next d)) ≠ [] := by
  have hd := (hw.word_eq_nil d).1 h
  have hl : ¬ G.SameVertex d (G.τ d) := by
    rcases hd with rfl | rfl
    · exact hw.not_loop
    · rw [G.τ_τ]; exact fun h => hw.not_loop h.symm
  have hσ : G.next d ≠ d := fun h => hl (by
    have := sameVertex_σ (G.τ d)
    rw [show G.σ (G.τ d) = d from h] at this
    exact this.symm)
  have hn : G.next d = G.τ d := by
    rcases (hw.word_eq_nil _).1 h' with h₁ | h₁ <;> rcases hd with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hσ
    · rw [h₁, h₂, G.τ_τ]
    · rw [h₁, h₂]
    · exact absurd (h₁.trans h₂.symm) hσ
  refine ⟨hn, fun h'' => ?_⟩
  have h₂ : G.σ d = G.next (G.next d) := by rw [hn, next, G.τ_τ]
  have h₁ : G.σ (G.τ d) = G.τ d := hn
  rcases hd with rfl | rfl <;> rcases (hw.word_eq_nil _).1 h'' with h₃ | h₃
  · exact hw.not_isolated.elim (fun hc => hc (h₂.trans h₃)) fun hc => hc h₁
  · refine hl ?_
    have := sameVertex_σ d
    rwa [h₂.trans h₃] at this
  · refine hw.not_loop ?_
    have := (sameVertex_σ (G.τ e)).symm
    rwa [h₂.trans h₃] at this
  · rw [G.τ_τ] at h₁
    exact hw.not_isolated.elim (fun hc => hc h₁) fun hc => hc (h₂.trans h₃)

theorem word_owner_ne_nil (d : G.Dart) : w.word (owner w d) ≠ [] := by
  rw [owner, pos]
  split_ifs with h₁ h₂
  · simpa using h₁
  · simpa using h₂
  · push Not at h₁ h₂
    intro h
    have h' : w.word (G.next (prev (prev d))) = [] := by rw [next_prev]; exact h₂
    have := (hw.next_of_nil h h').2
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
      next_prev] at this
    exact this h₁

omit hw in
theorem next_iterate_pos (w : WalkMap G H) (d : G.Dart) : G.next^[pos w d] (owner w d) = d :=
  Function.LeftInverse.iterate (f := prev) (g := G.next) next_prev (pos w d) d

omit hw in
/-- The darts following a dart off the edge. -/
theorem pos_next_iterate (ha : w.word a ≠ []) {j : ℕ} (hj : j ≤ span w a) :
    pos w (G.next^[j] a) = j ∧ owner w (G.next^[j] a) = a := by
  have key : pos w (G.next^[j] a) = j := by
    rw [span] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by split_ifs at hj <;> omega) with rfl | rfl | rfl <;>
      split_ifs at hj with h₁ h₂ <;> try omega
    all_goals simp only [Function.iterate_zero, id, Function.iterate_succ, Function.comp_apply, pos,
      prev_next]
    all_goals simp_all
  refine ⟨key, ?_⟩
  rw [owner, key]
  exact Function.LeftInverse.iterate (f := G.next) (g := prev) prev_next j a

omit hw in
/-- Along the edge the position grows. -/
theorem pos_le_span (w : WalkMap G H) (d : G.Dart) : pos w d ≤ span w (owner w d) := by
  have hd := next_iterate_pos w d
  rw [span]
  by_cases h : w.word d = []
  · rw [pos, if_neg (not_not.2 h)] at hd ⊢
    by_cases h' : w.word (prev d) = []
    · rw [if_neg (not_not.2 h'), owner, pos, if_neg (not_not.2 h), if_neg (not_not.2 h')]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, next_prev,
        h, h', ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    · rw [if_pos h', owner, pos, if_neg (not_not.2 h), if_pos h']
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, next_prev,
        h, ne_eq, not_true_eq_false, ↓reduceIte]
      split_ifs <;> omega
  · rw [pos, if_pos h]
    exact Nat.zero_le _

/-- One step along the boundary. -/
theorem pos_next (d : G.Dart) :
    (w.word (G.next d) = [] ∧ pos w (G.next d) = pos w d + 1 ∧
      owner w (G.next d) = owner w d) ∨
    (w.word (G.next d) ≠ [] ∧ pos w d = span w (owner w d)) := by
  have hle := pos_le_span w d
  have ho := hw.word_owner_ne_nil d
  have hd := next_iterate_pos w d
  rcases hle.eq_or_lt with he | hlt
  · refine .inr ⟨fun hn => ?_, he⟩
    obtain ⟨hp, -⟩ := pos_next_iterate ho le_rfl
    rw [← he, hd] at hp
    rw [span] at he
    split_ifs at he with h₁ h₂ <;> rw [he] at hd <;>
      simp only [Function.iterate_zero, id, Function.iterate_succ, Function.comp_apply] at hd
    · rw [hd] at h₁; exact h₁ hn
    · rw [hd] at h₂; exact h₂ hn
    · push Not at h₁ h₂
      have := (hw.next_of_nil h₁ h₂).2
      rw [hd] at this
      exact this hn
  · obtain ⟨hp, hown⟩ := pos_next_iterate ho (Nat.succ_le_of_lt hlt)
    rw [Function.iterate_succ_apply', hd] at hp hown
    refine .inl ⟨?_, hp, hown⟩
    by_contra hne
    have : pos w (G.next d) = 0 := by rw [pos, if_pos hne]
    omega

/-- The image of a dart, for a dart off the edge. -/
def image (w : WalkMap G H) (a : G.Dart) : H.Dart :=
  (w.word a).headD (w.base a)

theorem word_eq_image (ha : w.word a ≠ []) : w.word a = [image w a] := by
  have := hw.length_le a
  match hl : w.word a, this, ha with
  | [x], _, _ => simp [image, hl]
  | [], _, h => exact absurd rfl h

theorem image_injective {b : G.Dart} (ha : w.word a ≠ []) (hb : w.word b ≠ [])
    (h : image w a = image w b) : a = b :=
  hw.injective a b _ (hw.word_eq_image ha) (h ▸ hw.word_eq_image hb)

theorem image_τ (ha : w.word a ≠ []) : image w (G.τ a) = H.τ (image w a) := by
  have h := w.word_τ a
  rw [hw.word_eq_image ha] at h
  simp [image, h, revWalk]

/-- The end of a run along the boundary goes to the next dart. -/
theorem image_next (h : w.word (G.next d) ≠ []) :
    H.next (image w (owner w d)) = image w (G.next d) := by
  have ho := hw.word_owner_ne_nil d
  rcases hw.pos_next d with ⟨h', -, -⟩ | ⟨-, hp⟩
  · exact absurd h' h
  have hd := next_iterate_pos w d
  refine hw.next_eq _ _ (pos w d + 1) (hw.word_eq_image ho) (Nat.succ_pos _) (fun i hi hi' => ?_) _
    (by rw [Function.iterate_succ_apply', hd]; exact hw.word_eq_image h)
  obtain ⟨hi'', -⟩ := pos_next_iterate ho (show i ≤ span w (owner w d) by omega)
  by_contra hne
  rw [pos, if_pos hne] at hi''
  omega

omit hw

/-- The width to which a strip of the edge is squeezed. -/
def width (y : NNReal) : ℝ :=
  min (y : ℝ) (1 / 4)

theorem width_mem (y : NNReal) : width y ∈ Icc (0 : ℝ) (1 / 4) :=
  ⟨le_min y.2 (by norm_num), min_le_right _ _⟩

/-- The squeeze of the strips. -/
def squeezePoint (w : WalkMap G H) (z : G.Dart × I × NNReal) : H.Dart × I × NNReal :=
  (image w (owner w z.1),
    projIcc 0 1 zero_le_one (if pos w z.1 = 0 then (z.2.1 : ℝ) * (1 - span w z.1 * width z.2.2)
      else 1 - ((span w (owner w z.1) : ℝ) - pos w z.1 + 1 - z.2.1) * width z.2.2),
    z.2.2)

theorem continuous_squeezePoint (w : WalkMap G H) : Continuous (squeezePoint w) := by
  refine continuous_prod_of_discrete_left.2 fun d => ?_
  show Continuous fun p : I × NNReal => ((image w (owner w d),
    projIcc 0 1 zero_le_one (if pos w d = 0 then (p.1 : ℝ) * (1 - span w d * width p.2)
      else 1 - ((span w (owner w d) : ℝ) - pos w d + 1 - p.1) * width p.2),
    p.2) : H.Dart × I × NNReal)
  refine continuous_const.prodMk (Continuous.prodMk (continuous_projIcc.comp ?_) continuous_snd)
  unfold width
  split <;> fun_prop

include hw

omit hw in
/-- The squeezed parameters stay in the strip. -/
theorem squeeze_mem (w : WalkMap G H) (d : G.Dart) (x : I) (y : NNReal) :
    (pos w d = 0 → (x : ℝ) * (1 - span w d * width y) ∈ Icc (0 : ℝ) 1) ∧
    (pos w d ≠ 0 →
      1 - ((span w (owner w d) : ℝ) - pos w d + 1 - x) * width y ∈ Icc (0 : ℝ) 1) := by
  obtain ⟨h₁, h₂⟩ := width_mem y
  have hs : (span w d : ℝ) ≤ 2 := mod_cast span_le_two w d
  have hs' : (span w (owner w d) : ℝ) ≤ 2 := mod_cast span_le_two w _
  have hp : (pos w d : ℝ) ≤ span w (owner w d) := mod_cast pos_le_span w d
  have hs0 : (0 : ℝ) ≤ span w d := Nat.cast_nonneg _
  refine ⟨fun _ => ⟨mul_nonneg x.2.1 (by nlinarith), ?_⟩, fun h => ?_⟩
  · exact mul_le_one₀ x.2.2 (by nlinarith) (by nlinarith)
  · have h1 : (1 : ℝ) ≤ pos w d := mod_cast Nat.one_le_iff_ne_zero.2 h
    constructor <;> nlinarith [x.2.1, x.2.2]

/-- The squeeze is onto. -/
theorem surjective_squeezePoint : Function.Surjective (squeezePoint w) := by
  rintro ⟨a', x', y⟩
  obtain ⟨a, ha⟩ := hw.surjective a'
  have hne : w.word a ≠ [] := by simp [ha]
  have him : image w a = a' := by simp [image, ha]
  obtain ⟨h₁, h₂⟩ := width_mem y
  have hm : (span w a : ℝ) ≤ 2 := mod_cast span_le_two w a
  rcases le_or_gt (x' : ℝ) (1 - span w a * width y) with hx | hx
  · have hpos : (0 : ℝ) < 1 - span w a * width y := by nlinarith
    refine ⟨(a, ⟨x' / (1 - span w a * width y), div_nonneg x'.2.1 hpos.le,
      (div_le_one hpos).2 hx⟩, y), ?_⟩
    obtain ⟨hp, ho⟩ := pos_next_iterate hne (Nat.zero_le (span w a))
    simp only [Function.iterate_zero, id] at hp ho
    simp only [squeezePoint, hp, ho, him, ↓reduceIte, div_mul_cancel₀ _ hpos.ne', projIcc_val]
  · have hwd : 0 < width y := by
      rcases h₁.eq_or_lt with h | h
      · rw [← h] at hx; linarith [x'.2.2]
      · exact h
    have hrun : ∀ {j : ℕ}, 1 ≤ j → j ≤ span w a → ∀ x : I,
        1 - ((span w a : ℝ) - j + 1 - x) * width y = x' →
        squeezePoint w (G.next^[j] a, x, y) = (a', x', y) := fun {j} hj hj' x hx => by
      obtain ⟨hp, ho⟩ := pos_next_iterate hne hj'
      simp only [squeezePoint, hp, ho, him, show j ≠ 0 by omega, ↓reduceIte, hx, projIcc_val]
    obtain ⟨u, hu₀, hu, hux⟩ : ∃ u : ℝ, 0 ≤ u ∧ u < span w a ∧ 1 - u * width y = x' :=
      ⟨(1 - x') / width y, div_nonneg (by linarith [x'.2.2]) hwd.le,
        (div_lt_iff₀ hwd).2 (by linarith), by rw [div_mul_cancel₀ _ hwd.ne']; ring⟩
    rcases lt_or_ge u 1 with h | h
    · refine ⟨_, hrun (j := span w a) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_) le_rfl
        ⟨1 - u, by linarith, by linarith⟩ (by rw [← hux]; ring)⟩
      rw [h0, Nat.cast_zero] at hu; linarith
    · have h2 : span w a = 2 := by
        have h1 : 1 < span w a := by exact_mod_cast h.trans_lt hu
        have := span_le_two w a
        omega
      refine ⟨_, hrun (j := 1) le_rfl (by omega) ⟨2 - u, by
        have : (span w a : ℝ) = 2 := mod_cast h2
        linarith, by linarith⟩ ?_⟩
      have h2' : (span w a : ℝ) = 2 := mod_cast h2
      simp only [h2', Nat.cast_one]
      linarith [hux]

omit hw in
theorem isClosedMap_squeezePoint (w : WalkMap G H) : IsClosedMap (squeezePoint w) :=
  (isProperMap_iff_isCompact_preimage.2 ⟨continuous_squeezePoint w, fun K hK =>
    (isCompact_univ.prod (isCompact_univ.prod
        (hK.image (f := fun z => z.2.2) (by fun_prop)))).of_isClosed_subset
      (hK.isClosed.preimage (continuous_squeezePoint w))
      fun z hz => ⟨mem_univ _, mem_univ _, squeezePoint w z, hz, rfl⟩⟩).isClosedMap

/-- A dart of the edge lies on it. -/
theorem mk_eq_of_nil {Z : Type} {p : G.Thickening → Z}
    (hp : ∀ x, p (Thickening.mk e x 0) = p (Thickening.mk e 0 0)) (h : w.word d = []) (x : I) :
    p (Thickening.mk d x 0) = p (Thickening.mk e 0 0) := by
  rcases (hw.word_eq_nil d).1 h with rfl | rfl
  · exact hp x
  · rw [show Thickening.mk (G.τ e) x 0 = Thickening.mk e (σ x) 0 by
      have := Quot.sound (StripGlue.bottom (G.τ e) x)
      rw [G.τ_τ] at this
      exact this, hp]

/-- Points with one squeezed image are joined in the thickening up to collapsing the edge. -/
theorem eq_of_squeezePoint_eq {Z : Type} {p : G.Thickening → Z}
    (hp : ∀ x, p (Thickening.mk e x 0) = p (Thickening.mk e 0 0))
    {z z' : G.Dart × I × NNReal} (h : squeezePoint w z = squeezePoint w z') :
    p (Thickening.mk z.1 z.2.1 z.2.2) = p (Thickening.mk z'.1 z'.2.1 z'.2.2) := by
  obtain ⟨d, x, y⟩ := z
  obtain ⟨d', x', y'⟩ := z'
  wlog hle : pos w d ≤ pos w d' generalizing d x y d' x' y'
  · exact (this _ _ _ _ _ _ h.symm (le_of_not_ge hle)).symm
  simp only [squeezePoint, Prod.mk.injEq] at h
  obtain ⟨hi, hx, rfl⟩ := h
  have ho : owner w d = owner w d' :=
    hw.image_injective (hw.word_owner_ne_nil d) (hw.word_owner_ne_nil d') hi
  have hd := next_iterate_pos w d
  have hd' := next_iterate_pos w d'
  have hms := pos_le_span w d'
  rw [← ho] at hd' hms hx
  set a := owner w d with hadef
  set m := span w a with hmdef
  have hwd := width_mem y
  have hxmem := squeeze_mem w d x y
  have hxmem' := squeeze_mem w d' x' y
  rw [← ho, ← hmdef] at hxmem'
  rw [← hadef, ← hmdef] at hxmem
  have hval : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → ((projIcc 0 1 zero_le_one r : I) : ℝ) = r :=
    fun hr => by rw [projIcc_of_mem _ hr]
  have hnil : ∀ {b : G.Dart}, pos w b ≠ 0 → w.word b = [] := fun {b} hb => by
    by_contra hne; exact hb (by rw [pos, if_pos hne])
  have ha0 : pos w d = 0 → d = a := fun h0 => by rw [h0] at hd; exact hd.symm
  rcases hle.eq_or_lt with hpe | hpl
  · obtain rfl : d = d' := by rw [← hd, ← hd', hpe]
    have hx0 := x.2
    by_cases h0 : pos w d = 0
    · rw [if_pos h0, if_pos h0] at hx
      have hxx := congrArg Subtype.val hx
      rw [hval (hxmem.1 h0), hval (hxmem'.1 h0)] at hxx
      have hs : (span w d : ℝ) ≤ 2 := mod_cast span_le_two w d
      obtain rfl : x = x' := Subtype.ext (mul_right_cancel₀ (by nlinarith [hwd.1, hwd.2]) hxx)
      rfl
    · rw [if_neg h0, if_neg h0] at hx
      have hxx := congrArg Subtype.val hx
      rw [hval (hxmem.2 h0), hval (hxmem'.2 h0)] at hxx
      rcases hwd.1.eq_or_lt with hz | hz
      · obtain rfl : y = 0 := NNReal.coe_eq_zero.1 (by
          rcases min_choice (y : ℝ) (1 / 4) with e' | e' <;> rw [width, e'] at hz <;> linarith)
        rw [hw.mk_eq_of_nil hp (hnil h0), hw.mk_eq_of_nil hp (hnil h0)]
      · obtain rfl : x = x' := Subtype.ext (by
          have := mul_right_cancel₀ hz.ne' (sub_right_injective hxx)
          linarith)
        rfl
  · have h0' : pos w d' ≠ 0 := by omega
    rw [if_neg h0'] at hx
    have hxx := congrArg Subtype.val hx
    rw [hval (hxmem'.2 h0')] at hxx
    have hp1 : (pos w d : ℝ) + 1 ≤ pos w d' := mod_cast hpl
    have hm' : (pos w d' : ℝ) ≤ m := mod_cast hms
    rcases hwd.1.eq_or_lt with hz | hz
    · obtain rfl : y = 0 := NNReal.coe_eq_zero.1 (by
        rcases min_choice (y : ℝ) (1 / 4) with e' | e' <;> rw [width, e'] at hz <;> linarith)
      rw [hw.mk_eq_of_nil hp (hnil h0')]
      by_cases h0 : pos w d = 0
      · rw [if_pos h0, hval (hxmem.1 h0), ← hz] at hxx
        obtain rfl : x = 1 := Subtype.ext (by simpa using hxx)
        have hnext : w.word (G.next d) = [] := by
          rcases hw.pos_next d with ⟨h', -, -⟩ | ⟨-, hm⟩
          · exact h'
          · rw [← hadef, ← hmdef] at hm; omega
        rw [show Thickening.mk d 1 (0 : NNReal) = Thickening.mk (G.next d) 0 0 from
          Quot.sound (StripGlue.side d 0), hw.mk_eq_of_nil hp hnext]
      · rw [hw.mk_eq_of_nil hp (hnil h0)]
    · have hxx' : (x : ℝ) = 1 ∧ (x' : ℝ) = 0 ∧ pos w d' = pos w d + 1 := by
        have hsum : ((pos w d' : ℝ) - pos w d - 1) + (1 - x) + x' ≤ 0 := by
          by_cases h0 : pos w d = 0
          · rw [if_pos h0, hval (hxmem.1 h0), ha0 h0, ← hmdef] at hxx
            rw [h0, Nat.cast_zero]
            have hs : (m : ℝ) ≤ 2 := mod_cast span_le_two w a
            have hx1 : (x : ℝ) * (1 - (m : ℝ) * width y) ≤ (1 - (m : ℝ) * width y) :=
              mul_le_of_le_one_left (by nlinarith [hwd.2]) x.2.2
            have : ((pos w d' : ℝ) - 1 + x') * width y ≤ 0 := by nlinarith [hxx]
            have h3 : (pos w d' : ℝ) - 1 + x' ≤ 0 := nonpos_of_mul_nonpos_left this hz
            have h4 : (x' : ℝ) = 0 := by linarith [x'.2.1, show (1 : ℝ) ≤ pos w d' by linarith]
            have h5 : (pos w d' : ℝ) = 1 := by linarith
            rw [h4, h5] at hxx
            have h6 : (x : ℝ) = 1 := mul_right_cancel₀
              (show (1 : ℝ) - m * width y ≠ 0 by nlinarith [hwd.2]) (hxx.trans (by ring))
            linarith
          · rw [if_neg h0, hval (hxmem.2 h0)] at hxx
            have := mul_right_cancel₀ hz.ne' (sub_right_injective hxx)
            linarith
        have := x.2.2; have := x'.2.1
        refine ⟨by linarith, by linarith, ?_⟩
        have h1 : (pos w d' : ℝ) = pos w d + 1 := by linarith
        exact_mod_cast h1
      obtain ⟨hx1, hx0, hpp⟩ := hxx'
      obtain rfl : x = 1 := Subtype.ext hx1
      obtain rfl : x' = 0 := Subtype.ext hx0
      have hdd : d' = G.next d := by rw [← hd', hpp, Function.iterate_succ_apply', hd]
      subst hdd
      exact congrArg p (Quot.sound (StripGlue.side d y))

/-- The squeeze of the thickenings: it restricts to the map of graphs, and maps which are
constant on the edge factor through it. -/
theorem exists_squeeze {F : C(G.Space, H.Space)} (hF : w.IsSpaceMap F) :
    ∃ q : C(G.Thickening, H.Thickening), Function.Surjective q ∧
      (∀ x, q (Thickening.mk e x 0) = q (Thickening.mk e 0 0)) ∧
      H.toThickening.comp F = q.comp G.toThickening ∧
      ∀ {Z : Type} [TopologicalSpace Z] (p : C(G.Thickening, Z)),
        (∀ x, p (Thickening.mk e x 0) = p (Thickening.mk e 0 0)) →
          ∃ f : C(H.Thickening, Z), f.comp q = p := by
  let Q : G.Dart × I × NNReal → H.Thickening := fun z => Quot.mk _ (squeezePoint w z)
  have hvert : ∀ d, w.word d = [] →
      Thickening.mk (image w (owner w d)) 1 (0 : NNReal) = Thickening.mk (w.base d) 0 0 := by
    intro d hd
    have ho := hw.word_owner_ne_nil d
    set a := owner w d with ha
    have hwalk := w.isWalk a
    rw [hw.word_eq_image ho, isWalk_cons, isWalk_nil] at hwalk
    have hbot := Quot.sound (StripGlue.bottom (image w a) 1)
    rw [symm_one] at hbot
    refine hbot.trans (congrArg H.toThickening (hwalk.2.trans ?_).mk_zero_eq :)
    have hnext : w.word (G.next a) = [] := by
      rcases hw.pos_next a with ⟨h', -, -⟩ | ⟨h', hspan⟩
      · exact h'
      · have h1 := pos_le_span w d
        obtain ⟨hp, hoo⟩ := pos_next_iterate ho (Nat.zero_le (span w a))
        simp only [Function.iterate_zero, id] at hp hoo
        rw [hoo, hp] at hspan
        rw [← ha, ← hspan] at h1
        rw [pos, if_neg (not_not.2 hd)] at h1
        split_ifs at h1 <;> omega
    refine (w.base_σ (G.τ a)).trans ?_
    change H.SameVertex (w.base (G.next a)) (w.base d)
    have hsame : ∀ b, w.word b = [] → H.SameVertex (w.base e) (w.base b) := fun b hb => by
      rcases (hw.word_eq_nil b).1 hb with rfl | rfl
      · exact SameVertex.refl H _
      · have := w.isWalk e
        rw [(hw.word_eq_nil e).2 (.inl rfl), isWalk_nil] at this
        exact this
    exact (hsame _ hnext).symm.trans (hsame _ hd)
  have hbot : ∀ d (x : I), Q (d, x, 0) = if w.word d = [] then Thickening.mk (w.base d) 0 0
      else Thickening.mk (image w d) x 0 := by
    intro d x
    split_ifs with h
    · have hp : pos w d ≠ 0 := by rw [pos, if_neg (not_not.2 h)]; split_ifs <;> omega
      refine Eq.trans ?_ (hvert d h)
      show Quot.mk _ (_, _, _) = _
      simp only [if_neg hp, width, NNReal.coe_zero, min_eq_left (show (0 : ℝ) ≤ 1 / 4 by
        norm_num), mul_zero, sub_zero, projIcc_right, Set.Icc.mk_one]
      rfl
    · have hp : pos w d = 0 := by rw [pos, if_pos h]
      have ho : owner w d = d := by rw [owner, hp]; rfl
      show Quot.mk _ (_, _, _) = _
      simp only [hp, ho, ↓reduceIte, width, NNReal.coe_zero,
        min_eq_left (show (0 : ℝ) ≤ 1 / 4 by norm_num), mul_zero, sub_zero, mul_one, projIcc_val]
      rfl
  have hone : ∀ d (y : NNReal), Q (d, 1, y) = Q (G.next d, 0, y) := by
    intro d y
    rcases hw.pos_next d with ⟨-, hp, ho⟩ | ⟨hn, hp⟩
    · show Quot.mk _ _ = Quot.mk _ _
      refine congrArg _ ?_
      simp only [squeezePoint, hp, ho, show pos w d + 1 ≠ 0 by omega, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext (congrArg _ ?_) rfl)
      split_ifs with h0
      · have : owner w d = d := by rw [owner, h0]; rfl
        rw [h0, this]
        simp
      · simp only [Icc.coe_one, Icc.coe_zero]; push_cast; ring_nf
    · have hp' : pos w (G.next d) = 0 := by rw [pos, if_pos hn]
      have ho' : owner w (G.next d) = G.next d := by rw [owner, hp']; rfl
      have h1 : squeezePoint w (d, 1, y) = (image w (owner w d), 1, y) := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        simp only [squeezePoint]
        split_ifs with h0
        · have : owner w d = d := by rw [owner, h0]; rfl
          rw [this, h0] at hp
          simp [← hp]
        · simp [← hp]
      have h2 : squeezePoint w (G.next d, 0, y) = (image w (G.next d), 0, y) := by
        simp [squeezePoint, hp', ho']
      show Quot.mk _ _ = Quot.mk _ _
      rw [h1, h2, ← hw.image_next hn]
      exact Quot.sound (StripGlue.side _ y)
  have hQc : Continuous Q := continuous_quot_mk.comp (continuous_squeezePoint w)
  let q : C(G.Thickening, H.Thickening) := ⟨Quot.lift Q <| by
      rintro _ _ (⟨d, x⟩ | ⟨d, y⟩)
      · rw [hbot, hbot]
        by_cases h : w.word d = []
        · have h' : w.word (G.τ d) = [] := by simp [w.word_τ, h, revWalk]
          rw [if_pos h, if_pos h']
          have := w.isWalk d
          rw [h, isWalk_nil] at this
          exact congrArg H.toThickening this.mk_zero_eq
        · have h' : w.word (G.τ d) ≠ [] := by simp [w.word_τ, h, revWalk]
          rw [if_neg h, if_neg h', hw.image_τ h]
          exact Quot.sound (StripGlue.bottom _ x)
      · exact hone d y,
    continuous_quot_lift _ hQc⟩
  have hedge : ∀ x, q (Thickening.mk e x 0) = q (Thickening.mk e 0 0) := fun x => by
    have h : w.word e = [] := (hw.word_eq_nil e).2 (.inl rfl)
    show Q (e, x, 0) = Q (e, 0, 0)
    rw [hbot, hbot, if_pos h, if_pos h]
  refine ⟨q, fun z => ?_, hedge, ContinuousMap.ext fun z => ?_, fun {Z} _ p hp => ?_⟩
  · induction z using Quot.ind with
    | mk z => ?_
    obtain ⟨z₀, hz₀⟩ := hw.surjective_squeezePoint z
    exact ⟨Quot.mk _ z₀, by show Q z₀ = _; show Quot.mk _ _ = _; rw [hz₀]⟩
  · induction z using Quot.ind with
    | mk z => ?_
    obtain ⟨d, x⟩ := z
    show H.toThickening (F (Space.mk d x)) = Q (d, x, 0)
    rw [hF d x, hbot, WalkMap.spaceFun]
    split_ifs with h
    · simp only [h, pathPoint_nil]
      rfl
    · have hwk := w.isWalk d
      simp only [hw.word_eq_image h] at hwk ⊢
      simp only [List.length_singleton, Nat.cast_one, one_mul,
        IsWalk.pathPoint_cons_of_le hwk x.2.2, projIcc_val]
      rfl
  · let Qc : C(G.Dart × I × NNReal, H.Dart × I × NNReal) :=
      ⟨squeezePoint w, continuous_squeezePoint w⟩
    have hQ : IsQuotientMap Qc :=
      (isClosedMap_squeezePoint w).isQuotientMap Qc.continuous hw.surjective_squeezePoint
    let pm : C(G.Dart × I × NNReal, Z) :=
      ⟨fun z => p (Thickening.mk z.1 z.2.1 z.2.2), p.continuous.comp continuous_quot_mk⟩
    have hpm : Function.FactorsThrough pm Qc := fun a b h => hw.eq_of_squeezePoint_eq hp h
    let f₀ := hQ.lift pm hpm
    have hf₀ : ∀ z, f₀ (squeezePoint w z) = pm z := fun z =>
      congrFun (congrArg DFunLike.coe (hQ.lift_comp pm hpm)) z
    have hkept : ∀ a x, w.word a ≠ [] →
        squeezePoint w (a, x, 0) = (image w a, x, 0) := fun a x h => by
      have hp' : pos w a = 0 := by rw [pos, if_pos h]
      have ho : owner w a = a := by rw [owner, hp']; rfl
      simp [squeezePoint, hp', ho, width]
    refine ⟨⟨Quot.lift f₀ ?_, continuous_quot_lift _ f₀.continuous⟩, ContinuousMap.ext fun z => ?_⟩
    · rintro _ _ (⟨a', x⟩ | ⟨a', y⟩)
      · obtain ⟨a, ha⟩ := hw.surjective a'
        have hne : w.word a ≠ [] := by simp [ha]
        have him : image w a = a' := by simp [image, ha]
        have hne' : w.word (G.τ a) ≠ [] := by simp [w.word_τ, ha, revWalk]
        rw [← him, ← hkept a x hne, ← hw.image_τ hne, ← hkept (G.τ a) (σ x) hne', hf₀, hf₀]
        exact congrArg p (Quot.sound (StripGlue.bottom a x))
      · obtain ⟨a, ha⟩ := hw.surjective a'
        have hne : w.word a ≠ [] := by simp [ha]
        obtain ⟨hp', ho'⟩ := pos_next_iterate hne (le_refl (span w a))
        set d := G.next^[span w a] a with hd
        rcases hw.pos_next d with ⟨-, hp₁, ho₁⟩ | ⟨hn, -⟩
        · have h1 := pos_le_span w (G.next d)
          rw [hp₁, hp', ho₁, ho'] at h1
          omega
        have him : image w a = a' := by simp [image, ha]
        have h1 : squeezePoint w (d, 1, y) = (a', 1, y) := by
          refine Prod.ext (by simp [squeezePoint, ho', him]) (Prod.ext ?_ rfl)
          simp only [squeezePoint, hp', ho']
          split_ifs with h0
          · have hda : d = a := by rw [hd, h0]; rfl
            rw [hda, h0]
            simp
          · simp
        have h2 : squeezePoint w (G.next d, 0, y) = (H.next a', 0, y) := by
          have hp0 : pos w (G.next d) = 0 := by rw [pos, if_pos hn]
          have ho0 : owner w (G.next d) = G.next d := by rw [owner, hp0]; rfl
          have := hw.image_next hn
          rw [ho', him] at this
          simp [squeezePoint, hp0, ho0, this]
        rw [← h1, ← h2, hf₀, hf₀]
        exact congrArg p (Quot.sound (StripGlue.side d y))
    · induction z using Quot.ind with
      | mk z => exact hf₀ z

end IsEdgeCollapse

end WalkMap

end FatGraph

end Surface

end
