/-
A collar of kept rectangles of a union of blocks.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Strip

/-!
# Collars of rectangles of blocks

When the ends of some of the arcs are marked, strips beside these arcs in their discs, taken
thin enough to be disjoint and to run into the marked part of the rim, make up an open two-sided
collar of their rectangles in the manifold, one side in each of the two blocks.

## Main definitions

* `SkeinStructure.Guts.Blocks.CollarWidth`: a width at which the strips are thin enough.

## Main results

* `SkeinStructure.Guts.Blocks.exists_collarWidth`: such a width exists.
* `SkeinStructure.Guts.Blocks.exists_collar`: the collar, and what it removes from the blocks.
* `SkeinStructure.Guts.Blocks.exists_collar_rectangle`: the collar of a single rectangle.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (B : Blocks P W b k)

/-- The directions of the strip of width `δ` beside an arc. -/
def spread (j : Fin k × Bool) (δ : ℝ) (s : I) : closedBall (0 : ℂ) 1 :=
  anglePoint ((B.first j + B.last j) / 2 +
    (2 * (s : ℝ) - 1) * halfWidth (B.first j) (B.last j) δ 2)

/-- The strip of width `δ` beside an arc. -/
def strip (j : Fin k × Bool) (δ : ℝ) (p : I × ℝ) : closedBall (0 : ℂ) 1 :=
  arcStrip (B.first j) (B.last j) δ p

/-- The open cap of depth `V` beside an arc. -/
def cap (j : Fin k × Bool) (δ V : ℝ) : Set (closedBall (0 : ℂ) 1) :=
  arcCap (B.first j) (B.last j) δ V

/-- A width at which the strips beside the arcs of `keep` are disjoint, meet no other arc and run
into the marked part. -/
structure CollarWidth (keep : Finset (Fin k)) (δ : ℝ) : Prop where
  pos : 0 < δ
  fit (j : Fin k × Bool) : j.1 ∈ keep → |B.last j - B.first j| / 2 + 2 * δ < π
  spread_ne_arc (j i : Fin k × Bool) : j.1 ∈ keep → i ≠ j → B.owner i = B.owner j →
    ∀ s t, B.spread j δ s ≠ B.arc i t
  spread_ne_spread (j i : Fin k × Bool) : j.1 ∈ keep → i.1 ∈ keep → i ≠ j →
    B.owner i = B.owner j → ∀ s t, B.spread j δ s ≠ B.spread i δ t
  spread_marked (j : Fin k × Bool) : j.1 ∈ keep →
    ∀ s, (∀ t, B.spread j δ s ≠ B.arc j t) → B.spread j δ s ∈ B.marked (B.owner j)

/-- The directions depend continuously on the width and the parameter. -/
theorem continuous_spread (j : Fin k × Bool) :
    Continuous fun p : ℝ × I => B.spread j p.1 p.2 :=
  continuous_anglePoint.comp (by unfold halfWidth; fun_prop)

/-- At width zero the directions are those of the arc. -/
theorem spread_zero (j : Fin k × Bool) (s : I) : B.spread j 0 s = B.arc j s := by
  rw [spread, arc, rimArc, halfWidth]
  congr 1
  ring

/-- Ends of kept arcs being marked, all small widths are collar widths. -/
theorem exists_collarWidth {keep : Finset (Fin k)}
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o))) :
    ∃ δ, B.CollarWidth keep δ := by
  have hne : ∀ {f g : ℝ × (I × I) → closedBall (0 : ℂ) 1}, Continuous f → Continuous g →
      (∀ q, f (0, q) ≠ g (0, q)) → ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q, f (δ, q) ≠ g (δ, q) := by
    intro f g hf hg h0
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun δ q => f (δ, q) ≠ g (δ, q)) fun q _ => (isOpen_ne_fun hf hg).mem_nhds (h0 q)
    exact this.mono fun δ h q => h q (mem_univ q)
  have hdis : ∀ {j i : Fin k × Bool}, i ≠ j → B.owner i = B.owner j →
      ∀ s t, B.arc j s ≠ B.arc i t := fun hij ho s t h => hij (B.arc_eq_arc ho.symm h).1.symm
  have hfit : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j : Fin k × Bool,
      |B.last j - B.first j| / 2 + 2 * δ < π := by
    refine eventually_all.2 fun j => ?_
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    linarith [B.abs_sub_lt j]
  have hsa : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j i : Fin k × Bool, i ≠ j → B.owner i = B.owner j →
      ∀ s t, B.spread j δ s ≠ B.arc i t := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
    by_cases h : i ≠ j ∧ B.owner i = B.owner j
    · have := hne (f := fun q => B.spread j q.1 q.2.1) (g := fun q => B.arc i q.2.2)
        ((B.continuous_spread j).comp (f := fun q : ℝ × (I × I) => ((q.1, q.2.1) : ℝ × I))
          (by fun_prop))
        ((B.continuous_arc i).comp (by fun_prop))
        (fun q => by simpa [spread_zero] using hdis h.1 h.2 q.1 q.2)
      exact this.mono fun δ hδ _ _ s t => hδ (s, t)
    · exact Eventually.of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ h
  have hss : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j i : Fin k × Bool, i ≠ j → B.owner i = B.owner j →
      ∀ s t, B.spread j δ s ≠ B.spread i δ t := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
    by_cases h : i ≠ j ∧ B.owner i = B.owner j
    · have := hne (f := fun q => B.spread j q.1 q.2.1) (g := fun q => B.spread i q.1 q.2.2)
        ((B.continuous_spread j).comp (f := fun q : ℝ × (I × I) => ((q.1, q.2.1) : ℝ × I))
          (by fun_prop))
        ((B.continuous_spread i).comp (f := fun q : ℝ × (I × I) => ((q.1, q.2.2) : ℝ × I))
          (by fun_prop))
        (fun q => by simpa [spread_zero] using hdis h.1 h.2 q.1 q.2)
      exact this.mono fun δ hδ _ _ s t => hδ (s, t)
    · exact Eventually.of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ h
  have hmark : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j : Fin k × Bool, j.1 ∈ keep →
      ∀ s, (∀ t, B.spread j δ s ≠ B.arc j t) → B.spread j δ s ∈ B.marked (B.owner j) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j.1 ∈ keep
    · have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun δ (s : I) => (∀ t, B.spread j δ s ≠ B.arc j t) →
          B.spread j δ s ∈ B.marked (B.owner j)) fun s _ => ?_
      · exact this.mono fun δ hδ _ s hs => hδ s (mem_univ s) hs
      by_cases hs : s = 0 ∨ s = 1
      · have hz : B.arc j s ∈ B.marked (B.owner j) := hend j.1 hj j.2 s hs
        have htend : Tendsto (fun p : ℝ × I => B.spread j p.1 p.2) (𝓝 (0, s))
            (𝓝 (B.arc j s)) := by
          rw [← B.spread_zero j s]
          exact (B.continuous_spread j).continuousAt
        have hoff : ∀ i, i ≠ j → B.owner i = B.owner j →
            ∀ᶠ p : ℝ × I in 𝓝 (0, s), B.spread j p.1 p.2 ∉ range (B.arc i) := fun i hi ho =>
          htend.eventually ((isCompact_range (B.continuous_arc i)).isClosed.isOpen_compl.mem_nhds
            fun ⟨t, ht⟩ => hdis hi ho s t ht.symm)
        have hoff' : ∀ᶠ p : ℝ × I in 𝓝 (0, s), ∀ i, i ≠ j → B.owner i = B.owner j →
            B.spread j p.1 p.2 ∉ range (B.arc i) := by
          refine eventually_all.2 fun i => ?_
          by_cases h : i ≠ j ∧ B.owner i = B.owner j
          · exact (hoff i h.1 h.2).mono fun p hp _ _ => hp
          · exact Eventually.of_forall fun p h1 h2 => absurd ⟨h1, h2⟩ h
        filter_upwards [htend.eventually (B.eventually_marked hz), hoff'] with p hp hp' hne'
        refine hp ⟨norm_anglePoint _, fun i hi t ht => ?_⟩
        rcases eq_or_ne i j with rfl | hij
        · exact absurd ht.symm (hne' t)
        · exact absurd ⟨t, ht⟩ (hp' i hij hi)
      · have hL : B.last j - B.first j ≠ 0 := sub_ne_zero.2 (B.first_ne_last j).symm
        let f : ℝ × I → ℝ := fun p => 1 / 2 +
          (2 * (p.2 : ℝ) - 1) * halfWidth (B.first j) (B.last j) p.1 2 / (B.last j - B.first j)
        have hf : Continuous f := by unfold f halfWidth; fun_prop
        have hf0 : f (0, s) = s := by
          simp only [f, halfWidth]
          field_simp
          ring
        have hsI : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨s.2.1.lt_of_ne fun e => hs (Or.inl (Subtype.ext e.symm)),
            s.2.2.lt_of_ne fun e => hs (Or.inr (Subtype.ext e))⟩
        filter_upwards [hf.continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (hsI.1.trans_eq hf0.symm) (hf0.trans_lt hsI.2))] with p hp hne'
        refine absurd ?_ (hne' ⟨f p, hp.1.le, hp.2.le⟩)
        rw [spread, arc, rimArc]
        congr 1
        simp only [f]
        field_simp
        ring
    · exact Eventually.of_forall fun δ h => absurd h hj
  obtain ⟨δ, ⟨h1, h2, h3, h4⟩, hδ⟩ :=
    ((((hfit.and (hsa.and (hss.and hmark))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists)
  exact ⟨δ, hδ, fun j _ => h1 j, fun j i _ => h2 j i, fun j i _ _ => h3 j i, h4⟩

variable {B} {keep : Finset (Fin k)} {δ : ℝ}

/-- The direction of a point of a strip. -/
theorem CollarWidth.exists_strip_eq (h : B.CollarWidth keep δ) (j : Fin k × Bool) {p : I × ℝ}
    (hp : p.2 ∈ Icc (0 : ℝ) 2) :
    ∃ (r : I) (s : I), r ≠ 0 ∧ B.strip j δ p = polarPoint r
      ((B.first j + B.last j) / 2 +
        (2 * (s : ℝ) - 1) * halfWidth (B.first j) (B.last j) δ 2) :=
  exists_arcStrip_direction (B.first_ne_last j) h.pos.le hp

/-- A strip meets only its own arc, at depth zero. -/
theorem CollarWidth.eq_of_strip_eq_arc (h : B.CollarWidth keep δ) {j i : Fin k × Bool}
    (hj : j.1 ∈ keep) (ho : B.owner i = B.owner j) {p : I × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 2) {t : I}
    (he : B.strip j δ p = B.arc i t) : i = j ∧ p = (t, 0) := by
  obtain ⟨r, s, hr, hrs⟩ := h.exists_strip_eq j hp
  have hij : i = j := by
    by_contra hij
    refine h.spread_ne_arc j i hj hij ho s t ?_
    rw [hrs, arc, rimArc, ← polarPoint_one] at he
    exact (polarPoint_eq hr he).2
  subst hij
  refine ⟨rfl, injOn_arcStrip (B.first_ne_last i) h.pos (h.fit i hj) ⟨trivial, hp⟩
    ⟨trivial, le_rfl, zero_le_two⟩ ?_⟩
  rw [arcStrip_zero]
  exact he

/-- The strips in one disc are disjoint. -/
theorem CollarWidth.eq_of_strip_eq (h : B.CollarWidth keep δ) {j i : Fin k × Bool}
    (hj : j.1 ∈ keep) (hi : i.1 ∈ keep) (ho : B.owner i = B.owner j) {p q : I × ℝ}
    (hp : p.2 ∈ Icc (0 : ℝ) 2) (hq : q.2 ∈ Icc (0 : ℝ) 2)
    (he : B.strip j δ p = B.strip i δ q) : i = j ∧ p = q := by
  obtain ⟨r, s, hr, hrs⟩ := h.exists_strip_eq j hp
  obtain ⟨r', s', -, hrs'⟩ := h.exists_strip_eq i hq
  have hij : i = j := by
    by_contra hij
    refine h.spread_ne_spread j i hj hi hij ho s s' ?_
    rw [hrs, hrs'] at he
    exact (polarPoint_eq hr he).2
  subst hij
  exact ⟨rfl, injOn_arcStrip (B.first_ne_last i) h.pos (h.fit i hj) ⟨trivial, hp⟩ ⟨trivial, hq⟩ he⟩

/-- The cap of depth `V` is the part of the strip of depth less than `V`. -/
theorem CollarWidth.cap_eq (h : B.CollarWidth keep δ) {j : Fin k × Bool} (hj : j.1 ∈ keep) {V : ℝ}
    (hV : 0 < V) (hV2 : V ≤ 2) : B.strip j δ '' (univ ×ˢ Ico 0 V) = B.cap j δ V :=
  arcStrip_image_eq_arcCap (B.first_ne_last j) h.pos (h.fit j hj) hV hV2

/-- A point of a cap that is on an arc of the disc is on the arc of the cap. -/
theorem CollarWidth.eq_of_arc_mem_cap (h : B.CollarWidth keep δ) {j i : Fin k × Bool}
    (hj : j.1 ∈ keep) (ho : B.owner i = B.owner j) {V : ℝ} (hV : 0 < V) (hV2 : V ≤ 2) {t : I}
    (he : B.arc i t ∈ B.cap j δ V) : i = j := by
  rw [← h.cap_eq hj hV hV2] at he
  obtain ⟨p, ⟨-, hp⟩, hp'⟩ := he
  exact (h.eq_of_strip_eq_arc hj ho ⟨hp.1, hp.2.le.trans hV2⟩ hp').1

/-- An arc is in its own cap. -/
theorem CollarWidth.arc_mem_cap (h : B.CollarWidth keep δ) {j : Fin k × Bool} (hj : j.1 ∈ keep)
    {V : ℝ} (hV : 0 < V) (hV2 : V ≤ 2) (t : I) : B.arc j t ∈ B.cap j δ V := by
  rw [← h.cap_eq hj hV hV2]
  exact ⟨(t, 0), ⟨trivial, le_rfl, hV⟩, arcStrip_zero t⟩

/-- The lines over the points of a strip are in the interior of the union. -/
theorem CollarWidth.strip_mem_interior (h : B.CollarWidth keep δ) {j : Fin k × Bool}
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o)))
    (hj : j.1 ∈ keep) {p : I × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 2) (s : I) :
    B.block (B.owner j) (B.strip j δ p, s) ∈ interior W := by
  rcases (mem_closedBall_zero_iff.1 (B.strip j δ p).2).lt_or_eq with hlt | hone
  · exact B.mem_interior _ _ _ (Or.inl hlt)
  by_cases harc : ∃ t, B.strip j δ p = B.arc j t
  · obtain ⟨t, ht⟩ := harc
    rw [ht]
    by_cases ht' : t = 0 ∨ t = 1
    · exact (B.marked_mem _ _ (hend j.1 hj j.2 t ht') s).1
    · exact B.mem_interior _ _ _ (Or.inr ⟨j, t, rfl, fun e => ht' (Or.inl e),
        fun e => ht' (Or.inr e), rfl⟩)
  · obtain ⟨r, s', -, hrs⟩ := h.exists_strip_eq j hp
    have hr1 : r = 1 := by
      rw [hrs, norm_polarPoint] at hone
      exact Subtype.ext hone
    rw [hr1, polarPoint_one] at hrs
    rw [hrs]
    exact (B.marked_mem _ _ (h.spread_marked j hj s' fun t ht => harc ⟨t, hrs.trans ht⟩) s).1

/-- The depth in a strip of a collar parameter. -/
def collarDepth (τ : ℝ) : ℝ :=
  2 * |τ| / (1 + |τ|)

/-- The collar parameter of a depth on a side. -/
def collarLevel (o : Bool) (v : ℝ) : ℝ :=
  (if o then -1 else 1) * (v / (2 - v))

/-- The depth is continuous. -/
theorem continuous_collarDepth : Continuous collarDepth :=
  (continuous_const.mul continuous_abs).div (continuous_const.add continuous_abs) fun τ =>
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg τ)).ne'

/-- The depths are those less than two. -/
theorem collarDepth_mem (τ : ℝ) : collarDepth τ ∈ Ico (0 : ℝ) 2 := by
  have h := abs_nonneg τ
  refine ⟨by unfold collarDepth; positivity, ?_⟩
  rw [collarDepth, div_lt_iff₀ (by linarith)]
  linarith

/-- The depths less than one are those of the parameters less than one in size. -/
theorem collarDepth_lt_one {τ : ℝ} : collarDepth τ < 1 ↔ τ ∈ Ioo (-1 : ℝ) 1 := by
  rw [collarDepth, div_lt_one (add_pos_of_pos_of_nonneg one_pos (abs_nonneg τ)), mem_Ioo, ← abs_lt]
  constructor <;> intro h <;> linarith

/-- The depth of the parameter of a depth. -/
theorem collarDepth_collarLevel (o : Bool) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 2) :
    collarDepth (collarLevel o v) = v := by
  have h2 : 0 < 2 - v := by linarith [hv.2]
  have : |collarLevel o v| = v / (2 - v) := by
    rw [collarLevel, abs_mul, abs_of_nonneg (div_nonneg hv.1 h2.le)]
    cases o <;> simp
  rw [collarDepth, this]
  field_simp
  ring

/-- The parameter of the depth, on the side of the parameter. -/
theorem collarLevel_collarDepth (τ : ℝ) :
    collarLevel (if 0 ≤ τ then false else true) (collarDepth τ) = τ := by
  have h1 : 0 < 1 + |τ| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg τ)
  have : collarDepth τ / (2 - collarDepth τ) = |τ| := by
    rw [collarDepth]
    field_simp
    ring
  rw [collarLevel, this]
  split_ifs with h hb hb
  all_goals simp_all [abs_of_nonneg, abs_of_neg]

/-- A collar parameter is zero at depth zero. -/
theorem collarDepth_eq_zero {τ : ℝ} : collarDepth τ = 0 ↔ τ = 0 := by
  rw [collarDepth, div_eq_zero_iff, or_iff_left
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg τ)).ne']
  simp

variable (B δ)

/-- The side `o` of the collar of the pair `e`. -/
def collarSide (e : Fin k) (o : Bool) (q : (I × I) × ℝ) : X :=
  B.block (B.owner (e, o)) (B.strip (e, o) δ (q.1.1, q.2), turnHeight (o && B.flip e) q.1.2)

/-- The collar in coordinates. -/
def collarMap (q : (↥keep × (I × I)) × ℝ) : X :=
  B.collarSide δ q.1.1 (if 0 ≤ q.2 then false else true) (q.1.2, collarDepth q.2)

variable {B δ}

/-- The two sides agree at depth zero. -/
theorem collarSide_zero (e : Fin k) (o o' : Bool) (p : I × I) :
    B.collarSide δ e o (p, 0) = B.collarSide δ e o' (p, 0) := by
  have key : B.collarSide δ e false (p, 0) = B.collarSide δ e true (p, 0) := by
    simp only [collarSide, strip, arcStrip_zero, Bool.false_and, Bool.true_and]
    exact B.block_arc (e, false) p.1 p.2
  cases o <;> cases o' <;> first | rfl | exact key | exact key.symm

/-- Two points of the collar sides are equal only where they should be. -/
theorem CollarWidth.eq_of_collarSide_eq (h : B.CollarWidth keep δ) {e e' : Fin k} (he : e ∈ keep)
    (he' : e' ∈ keep) {o o' : Bool} {p p' : I × I} {v v' : ℝ} (hv : v ∈ Icc (0 : ℝ) 2)
    (hv' : v' ∈ Icc (0 : ℝ) 2)
    (heq : B.collarSide δ e o (p, v) = B.collarSide δ e' o' (p', v')) :
    e = e' ∧ p = p' ∧ v = v' ∧ (o = o' ∨ v = 0) := by
  rcases B.eq_of_block_eq _ _ _ _ heq with ⟨ho, hp⟩ | ⟨i, t, ho, hp, ho', hp', hs⟩
  · obtain ⟨hij, hpq⟩ := h.eq_of_strip_eq (j := (e, o)) (i := (e', o')) he he' ho.symm
      (p := (p.1, v)) (q := (p'.1, v')) hv hv' (congrArg Prod.fst hp)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hij
    refine ⟨rfl, Prod.ext (congrArg Prod.fst hpq :) ?_, (congrArg Prod.snd hpq :), Or.inl rfl⟩
    have := congrArg Prod.snd hp
    simpa using congrArg (turnHeight (o' && B.flip e')) this
  · obtain ⟨rfl, hpt⟩ := h.eq_of_strip_eq_arc (j := (e, o)) he ho.symm (p := (p.1, v)) hv hp
    obtain ⟨hij, hpt'⟩ := h.eq_of_strip_eq_arc (j := (e', o')) he' ho'.symm (p := (p'.1, v'))
      hv' hp'
    simp only [otherArc, Prod.ext_iff] at hij hpt hpt'
    obtain ⟨rfl, rfl⟩ := hij
    refine ⟨rfl, Prod.ext (hpt.1.trans hpt'.1.symm) ?_, hpt.2.trans hpt'.2.symm, Or.inr hpt.2⟩
    have hinv : ∀ (f : Bool) (x y : I), turnHeight f x = turnHeight f y → x = y :=
      fun f x y hxy => by simpa using congrArg (turnHeight f) hxy
    simp only at hs
    cases o <;> cases hf : B.flip e <;> simp_all [turnHeight]

/-- The collar in coordinates is continuous. -/
theorem continuous_collarMap : Continuous (B.collarMap (keep := keep) δ) := by
  have hside : ∀ o, Continuous fun q : (↥keep × (I × I)) × ℝ =>
      B.collarSide δ q.1.1 o (q.1.2, collarDepth q.2) := by
    intro o
    have : Continuous fun q : ↥keep × ((I × I) × ℝ) =>
        B.collarSide δ q.1 o (q.2.1, collarDepth q.2.2) := by
      refine continuous_prod_of_discrete_left.2 fun e => ?_
      have h1 : Continuous fun q : (I × I) × ℝ =>
          B.strip ((e : Fin k), o) δ (q.1.1, collarDepth q.2) :=
        (continuous_arcStrip _ _ _).comp
          ((continuous_fst.comp continuous_fst).prodMk (continuous_collarDepth.comp continuous_snd))
      have h2 : Continuous fun q : (I × I) × ℝ => turnHeight (o && B.flip e) q.1.2 :=
        (continuous_turnHeight _).comp (continuous_snd.comp continuous_fst)
      exact (B.block (B.owner ((e : Fin k), o))).continuous.comp (h1.prodMk h2)
    exact this.comp (f := fun q : (↥keep × (I × I)) × ℝ =>
      ((q.1.1, (q.1.2, q.2)) : ↥keep × ((I × I) × ℝ))) (by fun_prop)
  have hif : Continuous fun q : (↥keep × (I × I)) × ℝ =>
      if (0 : ℝ) ≤ q.2 then B.collarSide δ q.1.1 false (q.1.2, collarDepth q.2)
      else B.collarSide δ q.1.1 true (q.1.2, collarDepth q.2) := by
    refine continuous_if_le continuous_const continuous_snd (hside false).continuousOn
      (hside true).continuousOn fun q hq => ?_
    rw [collarDepth_eq_zero.2 hq.symm]
    exact collarSide_zero _ _ _ _
  refine hif.congr fun q => ?_
  unfold collarMap
  split_ifs <;> rfl

/-- The collar in coordinates is injective. -/
theorem CollarWidth.injective_collarMap (h : B.CollarWidth keep δ) :
    Function.Injective (B.collarMap (keep := keep) δ) := by
  rintro ⟨⟨e, p⟩, τ⟩ ⟨⟨e', p'⟩, τ'⟩ heq
  obtain ⟨he, hp, hv, ho⟩ := h.eq_of_collarSide_eq e.2 e'.2
    (Ico_subset_Icc_self (collarDepth_mem τ)) (Ico_subset_Icc_self (collarDepth_mem τ')) heq
  refine Prod.ext (Prod.ext (Subtype.ext he) hp) ?_
  rcases ho with ho | ho
  · have h1 := collarLevel_collarDepth τ
    rw [show (if (0 : ℝ) ≤ τ then false else true) = if (0 : ℝ) ≤ τ' then false else true from ho,
      hv, collarLevel_collarDepth] at h1
    exact h1.symm
  · exact (collarDepth_eq_zero.1 ho).trans (collarDepth_eq_zero.1 (hv ▸ ho)).symm

/-- A collar point of a side and a depth. -/
theorem collarMap_collarLevel (e : ↥keep) (o : Bool) (p : I × I) {v : ℝ}
    (hv : v ∈ Ico (0 : ℝ) 2) :
    B.collarMap δ ((e, p), collarLevel o v) = B.collarSide δ e o (p, v) := by
  rw [collarMap, collarDepth_collarLevel o hv]
  rcases eq_or_lt_of_le hv.1 with h0 | h0
  · rw [← h0]
    exact collarSide_zero _ _ _ _
  · have hpos : 0 < v / (2 - v) := div_pos h0 (by linarith [hv.2])
    cases o
    · rw [if_pos (by simpa [collarLevel] using hpos.le)]
    · rw [if_neg (by simpa [collarLevel] using hpos)]

/-- A map injective on a compact strip embeds the strip without its far side. -/
theorem isEmbedding_of_injOn_strip {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : I × ℝ → Y}
    (hg : Continuous g) (hgi : InjOn g (univ ×ˢ Icc (0 : ℝ) 2)) :
    IsEmbedding fun p : I × Ico (0 : ℝ) 2 => g (p.1, p.2) := by
  have hemb : IsEmbedding fun p : I × Icc (0 : ℝ) 2 => g (p.1, p.2) := by
    refine (Continuous.isClosedEmbedding (hg.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) fun p q hpq => ?_).isEmbedding
    have := hgi ⟨trivial, p.2.2⟩ ⟨trivial, q.2.2⟩ hpq
    exact Prod.ext (congrArg Prod.fst this :) (Subtype.ext (congrArg Prod.snd this :))
  have hincl : IsEmbedding fun v : Ico (0 : ℝ) 2 =>
      (⟨v, Ico_subset_Icc_self v.2⟩ : Icc (0 : ℝ) 2) :=
    IsEmbedding.inclusion Ico_subset_Icc_self
  exact hemb.comp (IsEmbedding.id.prodMap hincl)

/-- The part of the strip of depth less than two is embedded onto an open set. -/
theorem CollarWidth.isOpenEmbedding_strip (h : B.CollarWidth keep δ) {j : Fin k × Bool}
    (hj : j.1 ∈ keep) :
    IsOpenEmbedding fun p : I × Ico (0 : ℝ) 2 => B.strip j δ (p.1, p.2) := by
  refine ⟨isEmbedding_of_injOn_strip (g := B.strip j δ) (continuous_arcStrip _ _ _)
    (injOn_arcStrip (B.first_ne_last j) h.pos (h.fit j hj)), ?_⟩
  have : range (fun p : I × Ico (0 : ℝ) 2 => B.strip j δ (p.1, p.2)) = B.cap j δ 2 := by
    rw [← h.cap_eq hj two_pos le_rfl]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, (p.2 : ℝ)), ⟨trivial, p.2.2⟩, rfl⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  rw [this]
  exact isOpen_arcCap _ _ _ _

/-- The collar in coordinates is open. -/
theorem CollarWidth.isOpenMap_collarMap [T2Space X] (h : B.CollarWidth keep δ)
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o))) :
    IsOpenMap (B.collarMap (keep := keep) δ) := by
  intro O hO
  let U : Fin b → Set (closedBall (0 : ℂ) 1 × I) := fun r =>
    {z | ∃ (e : ↥keep) (o : Bool) (t : I) (v : ℝ), v ∈ Ico (0 : ℝ) 2 ∧ B.owner (e, o) = r ∧
      B.strip (e, o) δ (t, v) = z.1 ∧
      ((e, (t, turnHeight (o && B.flip e) z.2)), collarLevel o v) ∈ O}
  have hU : ∀ r, IsOpen (U r) := by
    intro r
    have hpiece : ∀ (e : ↥keep) (o : Bool), IsOpen
        ((fun q : (I × Ico (0 : ℝ) 2) × I => ((B.strip (e, o) δ (q.1.1, q.1.2), q.2) :
          closedBall (0 : ℂ) 1 × I)) '' {q | B.owner (e, o) = r ∧
            ((e, (q.1.1, turnHeight (o && B.flip e) q.2)), collarLevel o q.1.2) ∈ O}) := by
      intro e o
      refine ((h.isOpenEmbedding_strip (j := ((e : Fin k), o)) e.2).prodMap
        IsOpenEmbedding.id).isOpenMap _ ?_
      by_cases hr : B.owner ((e : Fin k), o) = r
      · simp only [hr, true_and]
        refine hO.preimage (Continuous.prodMk (continuous_const.prodMk
          ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_turnHeight _).comp continuous_snd))) ?_)
        exact continuous_const.mul
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).div
            (continuous_const.sub
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
            fun q => (sub_pos.2 q.1.2.2.2).ne')
      · simp [hr]
    convert isOpen_iUnion fun e : ↥keep => isOpen_iUnion (hpiece e) using 1
    ext z
    simp only [U, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨e, o, t, v, hv, hr, hz, hmem⟩
      exact ⟨e, o, ((t, ⟨v, hv⟩), z.2), ⟨hr, hmem⟩, Prod.ext hz rfl⟩
    · rintro ⟨e, o, q, ⟨hr, hmem⟩, rfl⟩
      exact ⟨e, o, q.1.1, q.1.2, q.1.2.2, hr, rfl, hmem⟩
  have himage : ∀ (e : ↥keep) (o : Bool) (t : I) (v : ℝ) (s : I), v ∈ Ico (0 : ℝ) 2 →
      B.collarMap δ ((e, (t, turnHeight (o && B.flip e) s)), collarLevel o v) =
        B.block (B.owner (e, o)) (B.strip (e, o) δ (t, v), s) := by
    intro e o t v s hv
    rw [collarMap_collarLevel _ _ _ hv]
    simp [collarSide]
  suffices heq : B.collarMap δ '' O = ⋃ r, B.block r '' U r by
    rw [heq]
    refine B.isOpen_iUnion_image hU ?_ ?_
    · rintro j t' s ⟨e, o, t, v, hv, hr, hz, hmem⟩
      obtain ⟨hje, hpt⟩ := h.eq_of_strip_eq_arc (j := ((e : Fin k), o)) e.2 hr.symm (p := (t, v))
        (Ico_subset_Icc_self hv) hz
      simp only [Prod.mk.injEq] at hpt
      obtain ⟨rfl, rfl⟩ := hpt
      subst hje
      refine ⟨e, !o, t, 0, hv, rfl, arcStrip_zero t, ?_⟩
      have e1 : ((((e, (t, turnHeight (o && B.flip e) s)), collarLevel o 0)) :
          (↥keep × (I × I)) × ℝ) =
          ((e, (t, turnHeight (!o && B.flip e) (turnHeight (B.flip e) s))),
            collarLevel (!o) 0) := by
        simp only [collarLevel, zero_div, mul_zero, Prod.mk.injEq, true_and, and_true]
        cases o <;> cases B.flip e <;> simp [turnHeight]
      rw [← e1]
      exact hmem
    · rintro r _ ⟨z, ⟨e, o, t, v, hv, rfl, hz, -⟩, rfl⟩
      rw [show z = (B.strip (e, o) δ (t, v), z.2) from Prod.ext hz.symm rfl]
      exact h.strip_mem_interior hend (j := ((e : Fin k), o)) e.2 (Ico_subset_Icc_self hv) _
  ext x
  constructor
  · rintro ⟨⟨⟨e, p⟩, τ⟩, hq, rfl⟩
    set o := (if 0 ≤ τ then false else true : Bool) with ho
    refine mem_iUnion_of_mem (B.owner ((e : Fin k), o))
      ⟨(B.strip (e, o) δ (p.1, collarDepth τ), turnHeight (o && B.flip e) p.2),
        ⟨e, o, p.1, collarDepth τ, collarDepth_mem τ, rfl, rfl, ?_⟩, rfl⟩
    rw [turnHeight_turnHeight, ho, collarLevel_collarDepth]
    exact hq
  · intro hx
    obtain ⟨r, z, ⟨e, o, t, v, hv, rfl, hz, hmem⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨_, hmem, ?_⟩
    rw [himage e o t v z.2 hv, hz]

/-- What the collar of parameters less than one in size removes from a block. -/
theorem CollarWidth.block_mem_collarMap_iff (h : B.CollarWidth keep δ) (r : Fin b)
    (z : closedBall (0 : ℂ) 1) (s : I) :
    B.block r (z, s) ∈ B.collarMap δ '' {q : (↥keep × (I × I)) × ℝ | q.2 ∈ Ioo (-1 : ℝ) 1} ↔
      ∃ j : Fin k × Bool, j.1 ∈ keep ∧ B.owner j = r ∧ z ∈ B.cap j δ 1 := by
  constructor
  · rintro ⟨⟨⟨e, p⟩, τ⟩, hτ, hq⟩
    set o := (if 0 ≤ τ then false else true : Bool)
    have hv : collarDepth τ < 1 := collarDepth_lt_one.2 hτ
    rcases B.eq_of_block_eq _ _ _ _ hq with ⟨hr, hp⟩ | ⟨i, t, hr, hp, hr', hp', -⟩
    · refine ⟨(e, o), e.2, hr, ?_⟩
      have hz : B.strip (e, o) δ (p.1, collarDepth τ) = z := congrArg Prod.fst hp
      rw [← h.cap_eq (j := ((e : Fin k), o)) e.2 one_pos one_le_two, ← hz]
      exact ⟨(p.1, collarDepth τ), ⟨trivial, (collarDepth_mem τ).1, hv⟩, rfl⟩
    · obtain ⟨rfl, -⟩ := h.eq_of_strip_eq_arc (j := ((e : Fin k), o)) e.2 hr.symm
        (p := (p.1, collarDepth τ)) (Ico_subset_Icc_self (collarDepth_mem τ)) hp
      refine ⟨otherArc (e, o), e.2, hr'.symm, ?_⟩
      rw [show z = _ from hp']
      exact h.arc_mem_cap (j := otherArc ((e : Fin k), o)) e.2 one_pos one_le_two t
  · rintro ⟨⟨e, o⟩, he, rfl, hz⟩
    rw [← h.cap_eq he one_pos one_le_two] at hz
    obtain ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩ := hz
    refine ⟨((⟨e, he⟩, (t, turnHeight (o && B.flip e) s)), collarLevel o v), ?_, ?_⟩
    · rw [mem_ofPred_eq, ← collarDepth_lt_one,
        collarDepth_collarLevel o (Ico_subset_Ico_right one_le_two hv)]
      exact hv.2
    · rw [collarMap_collarLevel _ _ _ (Ico_subset_Ico_right one_le_two hv)]
      simp [collarSide]

/-- **The collar.**  Ends of kept arcs being marked, the kept rectangles have an open two-sided
collar in the union which keeps `P`; its middle part removes the caps of depth one. -/
theorem exists_collar [T2Space X] (B : Blocks P W b k) {keep : Finset (Fin k)}
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o))) {U : Set X}
    (hU : U = ⋃ e ∈ keep, B.rectangle e) :
    ∃ δ, B.CollarWidth keep δ ∧ ∃ c : ↥U × ℝ → X, IsOpenEmbedding c ∧ range c ⊆ W ∧
      (∀ x, c (x, 0) = x) ∧ (∀ x τ, c (x, τ) ∈ P ↔ (x : X) ∈ P) ∧
      ∀ r z s, B.block r (z, s) ∈ c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1} ↔
        ∃ j : Fin k × Bool, j.1 ∈ keep ∧ B.owner j = r ∧ z ∈ B.cap j δ 1 := by
  obtain ⟨δ, h⟩ := B.exists_collarWidth hend
  refine ⟨δ, h, ?_⟩
  let χ : ↥keep × (I × I) → ↥U := fun q =>
    ⟨B.block (B.owner ((q.1 : Fin k), false)) (B.arc ((q.1 : Fin k), false) q.2.1, q.2.2),
      hU.superset (mem_iUnion₂_of_mem q.1.2 ⟨q.2, rfl⟩)⟩
  have hχC : ∀ q, (χ q : X) = B.collarMap δ (q, 0) := by
    intro q
    simp only [collarMap, le_refl, if_true, collarDepth_eq_zero.2 rfl]
    simp [χ, collarSide, strip, arcStrip_zero, turnHeight, arc]
  have hχc : Continuous χ := by
    refine Continuous.subtype_mk ?_ _
    refine ((continuous_collarMap (B := B) (keep := keep) (δ := δ)).comp
      (continuous_id.prodMk continuous_const)).congr fun q => (hχC q).symm
  have hχb : Function.Bijective χ := by
    refine ⟨fun q q' hq => ?_, ?_⟩
    · have := congrArg Subtype.val hq
      rw [hχC, hχC] at this
      exact congrArg Prod.fst (h.injective_collarMap this)
    · rintro ⟨x, hx⟩
      rw [hU] at hx
      obtain ⟨e, he, p, rfl⟩ := mem_iUnion₂.1 hx
      exact ⟨(⟨e, he⟩, p), rfl⟩
  let Φ : ↥keep × (I × I) ≃ₜ ↥U :=
    hχc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective χ hχb)
  let c : ↥U × ℝ → X := B.collarMap δ ∘ fun q => (Φ.symm q.1, q.2)
  have hc : IsOpenEmbedding c :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_collarMap h.injective_collarMap
      (h.isOpenMap_collarMap hend)).comp (Φ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  have hval : ∀ x : ↥U, B.collarMap δ (Φ.symm x, 0) = (x : X) := fun x => by
    rw [← hχC]
    exact congrArg Subtype.val (Φ.apply_symm_apply x)
  have hP : ∀ (q : ↥keep × (I × I)) τ, B.collarMap δ (q, τ) ∈ P ↔ q.2.2 = 0 ∨ q.2.2 = 1 :=
    fun q τ => by rw [collarMap, collarSide, B.mem_iff, turnHeight_end_iff]
  refine ⟨c, hc, ?_, hval, fun x τ => ?_, fun r z s => ?_⟩
  · rintro _ ⟨⟨x, τ⟩, rfl⟩
    exact B.block_mem _ _
  · show B.collarMap δ (Φ.symm x, τ) ∈ P ↔ _
    rw [hP]
    conv_rhs => rw [← hval x, hP]
  · rw [← h.block_mem_collarMap_iff]
    show _ ∈ (B.collarMap δ ∘ _) '' _ ↔ _
    constructor
    · rintro ⟨q, hq, he⟩
      exact ⟨(Φ.symm q.1, q.2), hq, he⟩
    · rintro ⟨q, hq, he⟩
      exact ⟨(Φ q.1, q.2), hq, by simpa using he⟩

/-- The collar of one rectangle, each side in the block of that side and off its arcs. -/
theorem exists_collar_rectangle [T2Space X] (B : Blocks P W b k) (e : Fin k)
    (hend : ∀ o, ∀ t : I, (t = 0 ∨ t = 1) → B.arc (e, o) t ∈ B.marked (B.owner (e, o))) :
    ∃ c : (I × I) × ℝ → X, IsOpenEmbedding c ∧ range c ⊆ W ∧
      (∀ p, c (p, 0) = B.block (B.owner (e, false)) (B.arc (e, false) p.1, p.2)) ∧
      (∀ p t, c (p, t) ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      ∀ (o : Bool) p (t : ℝ), 0 < (if o then -t else t) →
        c (p, t) ∈ B.block (B.owner (e, o)) ''
          ({z | ∀ j, B.owner j = B.owner (e, o) → ∀ u, B.arc j u ≠ z} ×ˢ univ) := by
  have hend' : ∀ i ∈ ({e} : Finset (Fin k)), ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (i, o) t ∈ B.marked (B.owner (i, o)) := fun i hi => by
    rw [Finset.mem_singleton.1 hi]
    exact hend
  obtain ⟨δ, h⟩ := B.exists_collarWidth hend'
  let ee : ↥({e} : Finset (Fin k)) := ⟨e, Finset.mem_singleton_self e⟩
  let ψ : (I × I) × ℝ ≃ₜ (↥({e} : Finset (Fin k)) × (I × I)) × ℝ :=
    { toFun := fun q => ((ee, q.1), q.2)
      invFun := fun q => (q.1.2, q.2)
      left_inv := fun _ => rfl
      right_inv := fun q => Prod.ext
        (Prod.ext (Subtype.ext (Finset.mem_singleton.1 q.1.1.2).symm) rfl) rfl
      continuous_toFun := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
      continuous_invFun := (continuous_snd.comp continuous_fst).prodMk continuous_snd }
  refine ⟨B.collarMap δ ∘ ψ, (IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_collarMap h.injective_collarMap (h.isOpenMap_collarMap hend')).comp
      ψ.isOpenEmbedding, ?_,
    fun p => ?_, fun p t => ?_, fun o p t ht => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact B.block_mem _ _
  · simp [ψ, ee, collarMap, collarDepth_eq_zero.2 rfl, collarSide, strip, arcStrip_zero,
      turnHeight, arc]
  · show B.collarMap δ ((ee, p), t) ∈ P ↔ _
    rw [collarMap, collarSide, B.mem_iff, turnHeight_end_iff]
  · have ho : (if (0 : ℝ) ≤ t then false else true) = o := by
      cases o
      · exact if_pos ht.le
      · exact if_neg (by simp only [if_true] at ht; linarith)
    refine ⟨(B.strip (e, o) δ (p.1, collarDepth t), turnHeight (o && B.flip e) p.2),
      ⟨fun j hj u hu => ?_, trivial⟩, ?_⟩
    · obtain ⟨-, hpu⟩ := h.eq_of_strip_eq_arc (j := (e, o)) (Finset.mem_singleton_self e) hj
        (p := (p.1, collarDepth t)) (Ico_subset_Icc_self (collarDepth_mem t)) hu.symm
      have h0 : t = 0 := collarDepth_eq_zero.1 (congrArg Prod.snd hpu)
      cases o <;> simp [h0] at ht
    · show _ = B.collarMap δ ((ee, p), t)
      rw [collarMap, ho]
      rfl

end Blocks

end SkeinStructure.Guts

end
