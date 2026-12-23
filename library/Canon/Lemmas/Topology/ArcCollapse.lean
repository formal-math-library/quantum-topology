/-
Collapsing arcs in tubes to their base points.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# Collapsing arcs

A tube is the image of the square `[-1, 1] × [0, 2]` with the bottom side pinched to one point,
its base, and its arc is the image of the middle segment from the bottom up to half height.  When
finitely many tubes meet only in their bases, there is a homotopy of the space which slides every
arc down the tube, fixes the points outside, is injective before its end, and at its end
collapses every arc to its base and nothing else.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `ArcCollapse.IsTubes`: tubes which meet only in their bases.
* `ArcCollapse.slide`: the homotopy.

## Main results

* `ArcCollapse.IsTubes.continuous_slide`, `ArcCollapse.IsTubes.slide_one_eq_iff`,
  `ArcCollapse.IsTubes.slide_inj`, `ArcCollapse.IsTubes.surjective_slide`.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace ArcCollapse

/-- The square of a tube. -/
def box : Set (ℝ × ℝ) :=
  Icc (-1) 1 ×ˢ Icc 0 2

/-- Its interior. -/
def inner : Set (ℝ × ℝ) :=
  Ioo (-1) 1 ×ˢ Ioo 0 2

/-- The height to which the slide at time `t` brings the point at height `p.2` on the vertical
line `p.1`: the lower half of the line is pressed by the factor `(1 - t) + t * |p.1|`. -/
def depth (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - t + t * |p.1|) * min p.2 1 + (2 - (1 - t + t * |p.1|)) * max (p.2 - 1) 0

theorem inner_subset_box : inner ⊆ box :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem isCompact_box : IsCompact box :=
  isCompact_Icc.prod isCompact_Icc

theorem depth_zero (p : ℝ × ℝ) : depth 0 p = p.2 := by
  rcases le_total p.2 1 with h | h
  · simp [depth, h]
  · rw [depth, min_eq_right h, max_eq_left (by linarith)]; ring

theorem depth_of_abs_eq_one {p : ℝ × ℝ} (h : |p.1| = 1) (t : ℝ) : depth t p = p.2 := by
  rw [← depth_zero p]
  simp [depth, h]

theorem depth_bottom (t z : ℝ) : depth t (z, 0) = 0 := by
  simp [depth]

theorem depth_top (t z : ℝ) : depth t (z, 2) = 2 := by
  rw [depth, min_eq_right (by norm_num), max_eq_left (by norm_num)]; ring

theorem depth_factor_mem {t : ℝ} (ht : t ∈ I) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    1 - t + t * |z| ∈ I := by
  have h1 := abs_le.2 hz
  have := mul_le_mul_of_nonneg_left h1 ht.1
  exact ⟨by linarith [mul_nonneg ht.1 (abs_nonneg z), ht.2], by linarith⟩

theorem depth_mem {t : ℝ} (ht : t ∈ I) {p : ℝ × ℝ} (hp : p ∈ box) : depth t p ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨hk0, hk1⟩ := depth_factor_mem ht hp.1
  obtain ⟨h0, h2⟩ := hp.2
  rcases le_total p.2 1 with h | h
  · rw [depth, min_eq_left h, max_eq_right (by linarith), mul_zero, add_zero]
    exact ⟨mul_nonneg hk0 h0, by linarith [mul_le_of_le_one_left h0 hk1]⟩
  · rw [depth, min_eq_right h, max_eq_left (by linarith), mul_one]
    have := mul_le_mul_of_nonneg_left (show p.2 - 1 ≤ 1 by linarith)
      (show 0 ≤ 2 - (1 - t + t * |p.1|) by linarith)
    exact ⟨add_nonneg hk0 (mul_nonneg (by linarith) (by linarith)), by linarith⟩

/-- The point where the slide brings a point of the square. -/
def sink (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, depth t p)

theorem continuous_sink : Continuous fun q : ℝ × (ℝ × ℝ) => sink q.1 q.2 := by
  unfold sink depth
  fun_prop

theorem sink_mem {t : ℝ} (ht : t ∈ I) {p : ℝ × ℝ} (hp : p ∈ box) : sink t p ∈ box :=
  ⟨hp.1, depth_mem ht hp⟩

/-- Two points of the square sink to one exactly when they are one or, at the end of the slide,
both on the arc. -/
theorem depth_eq_iff {t : ℝ} (ht : t ∈ I) {z a b : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 2) (hb : b ∈ Icc (0 : ℝ) 2) :
    depth t (z, a) = depth t (z, b) ↔ a = b ∨ t = 1 ∧ z = 0 ∧ a ≤ 1 ∧ b ≤ 1 := by
  have hk := depth_factor_mem ht hz
  have hk' : 1 - t + t * |z| = 0 → t = 1 ∧ z = 0 := fun e => by
    have : t = 1 := by linarith [mul_nonneg ht.1 (abs_nonneg z), ht.2]
    subst this
    exact ⟨rfl, by simpa using e⟩
  refine ⟨fun h => ?_, ?_⟩
  · wlog hab : a ≤ b generalizing a b
    · exact (this hb ha h.symm (le_of_not_ge hab)).imp Eq.symm
        fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩
    rcases hab.eq_or_lt with hab | hab
    · exact .inl hab
    simp only [depth] at h
    set k := 1 - t + t * |z|
    have hmin : min a 1 ≤ min b 1 := min_le_min hab.le le_rfl
    have hmax : max (a - 1) 0 ≤ max (b - 1) 0 := max_le_max (by linarith) le_rfl
    have p1 := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 2 - k by linarith [hk.2])
    have p2 := mul_le_mul_of_nonneg_left hmin hk.1
    have e1 : (2 - k) * max (a - 1) 0 = (2 - k) * max (b - 1) 0 := by linarith
    have e2 : k * min a 1 = k * min b 1 := by linarith
    have hmm := mul_left_cancel₀ (show (2 : ℝ) - k ≠ 0 by linarith [hk.2]) e1
    rcases le_or_gt b 1 with hb1 | hb1
    · rcases mul_eq_mul_left_iff.1 e2 with e | e
      · rw [min_eq_left hb1, min_eq_left (hab.le.trans hb1)] at e
        exact absurd e hab.ne
      · obtain ⟨h1, h2⟩ := hk' e
        exact .inr ⟨h1, h2, hab.le.trans hb1, hb1⟩
    · rw [max_eq_left (by linarith : 0 ≤ b - 1)] at hmm
      rcases max_choice (a - 1) 0 with e | e <;> rw [e] at hmm <;> linarith
  · rintro (rfl | ⟨rfl, rfl, h1, h2⟩)
    · rfl
    · simp [depth, h1, h2]

/-- Every height of a vertical line is reached. -/
theorem exists_depth_eq {t : ℝ} (z : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 2) :
    ∃ a ∈ Icc (0 : ℝ) 2, depth t (z, a) = c :=
  intermediate_value_Icc (f := fun a => depth t (z, a)) (by norm_num)
    (by unfold depth; fun_prop) (show c ∈ Icc _ _ by simpa [depth_bottom, depth_top] using hc)

variable {Z ι : Type*} [TopologicalSpace Z] {e : ι → ℝ × ℝ → Z}

/-- Tubes which meet only in their bases and whose interiors are open. -/
structure IsTubes (e : ι → ℝ × ℝ → Z) : Prop where
  /-- The tubes are continuous. -/
  continuousOn : ∀ i, ContinuousOn (e i) box
  /-- The bottom side goes to the base. -/
  bottom : ∀ i, ∀ z ∈ Icc (-1 : ℝ) 1, e i (z, 0) = e i (0, 0)
  /-- Apart from the bases all points are different. -/
  eq : ∀ i j, ∀ p ∈ box, ∀ q ∈ box, e i p = e j q → (i = j ∧ p = q) ∨ (p.2 = 0 ∧ q.2 = 0)
  /-- The interiors are open. -/
  isOpen_inner : ∀ i, IsOpen (e i '' inner)

open Classical in
/-- The slide of the arcs down the tubes. -/
def slide (e : ι → ℝ × ℝ → Z) (t : ℝ) (x : Z) : Z :=
  if h : ∃ a : ι × (ℝ × ℝ), a.2 ∈ inner ∧ e a.1 a.2 = x then
    e h.choose.1 (sink t h.choose.2)
  else x

omit [TopologicalSpace Z] in
theorem slide_of_notMem {x : Z} (hx : ∀ i, x ∉ e i '' inner) (t : ℝ) : slide e t x = x := by
  rw [slide, dif_neg]
  rintro ⟨⟨i, p⟩, hp, rfl⟩
  exact hx i (mem_image_of_mem _ hp)

private theorem continuousOn_image_of_comp {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] [T2Space Y] {A : Set X} {g : X → Y} {f : Y → W}
    (hA : IsCompact A) (hg : ContinuousOn g A) (hf : ContinuousOn (f ∘ g) A) :
    ContinuousOn f (g '' A) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  obtain ⟨u, hu, hCu⟩ := continuousOn_iff_isClosed.1 hf C hC
  refine ⟨g '' (A ∩ u), ((hA.inter_right hu).image_of_continuousOn
    (hg.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, a, ha, rfl⟩
    have : a ∈ u ∩ A := hCu ▸ ⟨hy, ha⟩
    exact ⟨⟨a, ⟨ha, this.1⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ⟨ha, hau⟩, rfl⟩, hy⟩
    have : a ∈ (f ∘ g) ⁻¹' C ∩ A := hCu.symm ▸ ⟨hau, ha⟩
    exact ⟨this.1, hy⟩

namespace IsTubes

theorem slide_apply (h : IsTubes e) {t : ℝ} (i : ι) {p : ℝ × ℝ} (hp : p ∈ box) :
    slide e t (e i p) = e i (sink t p) := by
  by_cases hin : ∃ a : ι × (ℝ × ℝ), a.2 ∈ inner ∧ e a.1 a.2 = e i p
  · rw [slide, dif_pos hin]
    obtain ⟨hm, he⟩ := hin.choose_spec
    rcases h.eq _ _ _ (inner_subset_box hm) p hp he with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [h1, h2]
    · exact absurd h1 hm.2.1.ne'
  · rw [slide, dif_neg hin]
    have hp' : p ∉ inner := fun hi => hin ⟨(i, p), hi, rfl⟩
    obtain ⟨z, τ⟩ := p
    obtain ⟨⟨hz0, hz1⟩, hτ0, hτ2⟩ := hp
    simp only at hz0 hz1 hτ0 hτ2
    simp only [inner, mem_prod, mem_Ioo, not_and_or, not_lt] at hp'
    have : depth t (z, τ) = τ := by
      rcases hp' with (h1 | h1) | h1 | h1
      · exact depth_of_abs_eq_one (p := (z, τ)) (by simp [le_antisymm h1 hz0]) t
      · exact depth_of_abs_eq_one (p := (z, τ)) (by simp [le_antisymm hz1 h1]) t
      · rw [le_antisymm h1 hτ0, depth_bottom]
      · rw [le_antisymm hτ2 h1, depth_top]
    rw [sink, this]

theorem slide_zero (h : IsTubes e) (x : Z) : slide e 0 x = x := by
  by_cases hx : ∃ i, x ∈ e i '' inner
  · obtain ⟨i, p, hp, rfl⟩ := hx
    rw [h.slide_apply i (inner_subset_box hp), sink, depth_zero]
  · exact slide_of_notMem (not_exists.1 hx) 0

theorem continuous_slide [T2Space Z] [Finite ι] (h : IsTubes e) :
    Continuous fun q : I × Z => slide e q.1 q.2 := by
  let S : Option ι → Set (I × Z) := fun o => o.elim (univ ×ˢ (⋃ i, e i '' inner)ᶜ)
    fun i => (fun q : I × (ℝ × ℝ) => (q.1, e i q.2)) '' (univ ×ˢ box)
  have hmap : ∀ i, ContinuousOn (fun q : I × (ℝ × ℝ) => (q.1, e i q.2)) (univ ×ˢ box) := fun i =>
    continuous_fst.continuousOn.prodMk
      ((h.continuousOn i).comp continuous_snd.continuousOn fun q hq => hq.2)
  refine (locallyFinite_of_finite S).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun ⟨t, x⟩ => mem_iUnion.2 ?_
    by_cases hx : ∃ i, x ∈ e i '' inner
    · obtain ⟨i, p, hp, rfl⟩ := hx
      exact ⟨some i, (t, p), ⟨trivial, inner_subset_box hp⟩, rfl⟩
    · exact ⟨none, trivial, by simpa using hx⟩
  · rintro (_ | i)
    · exact isClosed_univ.prod (isOpen_iUnion h.isOpen_inner).isClosed_compl
    · exact ((isCompact_univ.prod isCompact_box).image_of_continuousOn (hmap i)).isClosed
  · rintro (_ | i)
    · exact continuous_snd.continuousOn.congr fun q hq =>
        slide_of_notMem (fun i hi => hq.2 (mem_iUnion.2 ⟨i, hi⟩)) _
    · refine continuousOn_image_of_comp (isCompact_univ.prod isCompact_box) (hmap i) ?_
      refine ((h.continuousOn i).comp (f := fun q : I × (ℝ × ℝ) => sink q.1 q.2)
        (continuous_sink.comp (continuous_subtype_val.prodMap continuous_id)).continuousOn
        fun q hq => sink_mem q.1.2 hq.2).congr fun q hq => h.slide_apply i hq.2

/-- The arc of a tube. -/
theorem slide_arc (h : IsTubes e) (i : ι) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    slide e 1 (e i (0, τ)) = e i (0, 0) := by
  rw [h.slide_apply i ⟨⟨by norm_num, by norm_num⟩, hτ.1, hτ.2.trans one_le_two⟩]
  simp [sink, depth, hτ.2]

/-- At one time only equal points slide to one point, or points on arcs with one base. -/
theorem eq_or_of_slide_eq (h : IsTubes e) {t : ℝ} (ht : t ∈ I) {x y : Z}
    (he : slide e t x = slide e t y) :
    x = y ∨ t = 1 ∧ ∃ i j, ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1,
      x = e i (0, a) ∧ y = e j (0, b) ∧ e i (0, 0) = e j (0, 0) := by
  have key : ∀ i, ∀ p ∈ inner, ∀ y : Z, slide e t (e i p) = slide e t y →
      e i p = y ∨ t = 1 ∧ ∃ j, ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1,
        e i p = e i (0, a) ∧ y = e j (0, b) ∧ e i (0, 0) = e j (0, 0) := by
    intro i p hp y he
    have hpb := inner_subset_box hp
    rw [h.slide_apply i hpb] at he
    -- a point sinks to the bottom only at the end and only from the arc
    have bot : ∀ q ∈ box, depth t q = 0 → q.2 = 0 ∨ t = 1 ∧ q.1 = 0 ∧ q.2 ≤ 1 := fun q hq e0 =>
      ((depth_eq_iff ht hq.1 hq.2 ⟨le_rfl, zero_le_two⟩).1
        (by rw [e0, depth_bottom])).imp id fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩
    have arc : depth t p = 0 → t = 1 ∧ p.1 = 0 ∧ p.2 ≤ 1 := fun e0 =>
      (bot p hpb e0).resolve_left hp.2.1.ne'
    by_cases hy : ∃ j, y ∈ e j '' inner
    · obtain ⟨j, q, hq, rfl⟩ := hy
      have hqb := inner_subset_box hq
      rw [h.slide_apply j hqb] at he
      rcases h.eq _ _ _ (sink_mem ht hpb) _ (sink_mem ht hqb) he with ⟨rfl, e1⟩ | ⟨e1, e2⟩
      · simp only [sink, Prod.mk.injEq] at e1
        obtain ⟨e1, e2⟩ := e1
        have e2' : depth t (p.1, p.2) = depth t (p.1, q.2) := by rw [e2]; congr 1; rw [e1]
        rcases (depth_eq_iff ht hpb.1 hpb.2 hqb.2).1 e2' with e3 | ⟨h1, h2, h3, h4⟩
        · exact .inl (congrArg _ (Prod.ext e1 e3))
        · exact .inr ⟨h1, i, p.2, ⟨hp.2.1.le, h3⟩, q.2, ⟨hq.2.1.le, h4⟩,
            congrArg _ (Prod.ext h2 rfl), congrArg _ (Prod.ext (e1 ▸ h2) rfl), rfl⟩
      · obtain ⟨h1, h2, h3⟩ := arc e1
        obtain ⟨-, g2, g3⟩ := (bot q hqb e2).resolve_left hq.2.1.ne'
        refine .inr ⟨h1, j, p.2, ⟨hp.2.1.le, h3⟩, q.2, ⟨hq.2.1.le, g3⟩,
          congrArg _ (Prod.ext h2 rfl), congrArg _ (Prod.ext g2 rfl), ?_⟩
        rwa [show sink t p = (0, 0) from Prod.ext h2 e1,
          show sink t q = (0, 0) from Prod.ext g2 e2] at he
    · rw [slide_of_notMem (not_exists.1 hy)] at he
      by_cases e1 : depth t p = 0
      · obtain ⟨h1, h2, h3⟩ := arc e1
        rw [sink, e1, h2] at he
        exact .inr ⟨h1, i, p.2, ⟨hp.2.1.le, h3⟩, 0, ⟨le_rfl, zero_le_one⟩,
          congrArg _ (Prod.ext h2 rfl), he.symm, rfl⟩
      · refine absurd ⟨sink t p, ⟨hp.1, lt_of_le_of_ne (depth_mem ht hpb).1 (Ne.symm e1), ?_⟩, he⟩
          (fun hm => hy ⟨i, hm⟩)
        refine lt_of_le_of_ne (depth_mem ht hpb).2 fun e2 => ?_
        rcases (depth_eq_iff ht hpb.1 hpb.2 ⟨zero_le_two, le_rfl⟩).1
          (show depth t (p.1, p.2) = depth t (p.1, 2) by rw [depth_top]; exact e2) with
          e3 | ⟨-, -, -, h4⟩
        · exact hp.2.2.ne e3
        · norm_num at h4
  by_cases hx : ∃ i, x ∈ e i '' inner
  · obtain ⟨i, p, hp, rfl⟩ := hx
    exact (key i p hp y he).imp id fun ⟨h1, j, a, ha, b, hb, h2⟩ => ⟨h1, i, j, a, ha, b, hb, h2⟩
  · by_cases hy : ∃ j, y ∈ e j '' inner
    · obtain ⟨j, q, hq, rfl⟩ := hy
      exact (key j q hq x he.symm).imp Eq.symm fun ⟨h1, i, a, ha, b, hb, e1, e2, e3⟩ =>
        ⟨h1, i, j, b, hb, a, ha, e2, e1, e3.symm⟩
    · rw [slide_of_notMem (not_exists.1 hx), slide_of_notMem (not_exists.1 hy)] at he
      exact .inl he

/-- At the end exactly the arcs with one base are collapsed. -/
theorem slide_one_eq_iff (h : IsTubes e) {x y : Z} :
    slide e 1 x = slide e 1 y ↔ x = y ∨ ∃ i j, ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1,
      x = e i (0, a) ∧ y = e j (0, b) ∧ e i (0, 0) = e j (0, 0) := by
  refine ⟨fun he => (h.eq_or_of_slide_eq ⟨zero_le_one, le_rfl⟩ he).imp id And.right, ?_⟩
  rintro (rfl | ⟨i, j, a, ha, b, hb, rfl, rfl, e0⟩)
  · rfl
  · rw [h.slide_arc i ha, h.slide_arc j hb, e0]

/-- Before the end the slide is injective. -/
theorem slide_inj (h : IsTubes e) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {x y : Z}
    (he : slide e t x = slide e t y) : x = y :=
  (h.eq_or_of_slide_eq ⟨ht.1, ht.2.le⟩ he).resolve_right fun h1 => ht.2.ne h1.1

theorem surjective_slide (h : IsTubes e) {t : ℝ} : Surjective (slide e t) := fun x => by
  by_cases hx : ∃ i, x ∈ e i '' inner
  · obtain ⟨i, p, hp, rfl⟩ := hx
    have hpb := inner_subset_box hp
    obtain ⟨a, ha, e'⟩ := exists_depth_eq (t := t) p.1 hpb.2
    refine ⟨e i (p.1, a), ?_⟩
    rw [h.slide_apply i (p := (p.1, a)) ⟨hpb.1, ha⟩, sink, e']
  · exact ⟨x, slide_of_notMem (not_exists.1 hx) t⟩

end IsTubes

end ArcCollapse

end
