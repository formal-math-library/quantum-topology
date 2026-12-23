/-
Two paths of segments across a triangle whose ends alternate on the rim meet.
-/
import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Planar
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Algebra.BigOperators.Fin

/-!
# Paths with alternating ends in a triangle

Points of a triangle are given by three barycentric coordinates, and its rim is run through by
`rimPoint`, the side from corner `i` to corner `i + 1` taking the parameters from `i` to `i + 1`.
Two polygonal paths in the triangle whose ends alternate on the rim meet.  For a graph drawn with
straight edges that meet at common ends alone this says that two such walks share a vertex: the
classes of rim points of a subgraph in a face are non-crossing.

## Main results

* `NormalSurfaces.exists_mem_segments_of_alternate`: two polygonal paths with alternating ends
  meet.
* `NormalSurfaces.exists_mem_support_of_alternate`: two walks of a straight-line graph with
  alternating ends share a vertex.
-/

namespace NormalSurfaces

open Canon.DiscPattern Set Finset

/-- The rim of the triangle in barycentric coordinates: the side from corner `i` to corner `i + 1`
has the parameters from `i` to `i + 1`. -/
noncomputable def rimPoint (t : ℝ) : Fin 3 → ℝ :=
  if t ≤ 1 then ![1 - t, t, 0] else if t ≤ 2 then ![0, 2 - t, t - 1] else ![t - 2, 0, 3 - t]

/-- The coordinates in which the side from corner `0` to corner `1` is the bottom side. -/
private noncomputable def chartMap : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
  ((2 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 + LinearMap.proj 2).prod
    (LinearMap.proj 2)

/-- The chart in coordinates. -/
private theorem chartMap_apply (x : Fin 3 → ℝ) : chartMap x = (2 * x 1 + x 2, x 2) := rfl

/-- The chart carries the triangle into the model. -/
private theorem chartMap_mem_model {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    chartMap x ∈ model := by
  obtain ⟨h0, h1⟩ := hx
  rw [Fin.sum_univ_three] at h1
  simp only [model, chartMap_apply, Set.mem_ofPred_eq]
  exact ⟨h0 2, by linarith [h0 1], by linarith [h0 0, h0 1]⟩

/-- The chart is injective on the triangle. -/
private theorem chartMap_injOn : InjOn chartMap (stdSimplex ℝ (Fin 3)) := by
  intro x hx y hy e
  simp only [chartMap_apply, Prod.mk.injEq] at e
  obtain ⟨h1, h2⟩ := And.intro hx.2 hy.2
  rw [Fin.sum_univ_three] at h1 h2
  funext i
  fin_cases i <;> simp <;> linarith [e.1, e.2]

/-- Rim points lie in the triangle. -/
private theorem rimPoint_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 3) :
    rimPoint t ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨h0, h3⟩ := ht
  unfold rimPoint
  split_ifs <;>
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_three] <;> ring⟩ <;>
    fin_cases i <;> simp <;> linarith

/-- A rim point has a coordinate zero. -/
private theorem exists_rimPoint_eq_zero (t : ℝ) : ∃ i, rimPoint t i = 0 := by
  unfold rimPoint
  split_ifs
  exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The rim in the chart. -/
private theorem chartMap_rimPoint {t : ℝ} :
    (t ≤ 1 → chartMap (rimPoint t) = (2 * t, 0)) ∧
      (1 < t → t < 3 → (chartMap (rimPoint t)).1 = 3 - t ∧ (chartMap (rimPoint t)).2 ≠ 0 ∧
        ((chartMap (rimPoint t)).2 = (chartMap (rimPoint t)).1 ∨
          (chartMap (rimPoint t)).1 + (chartMap (rimPoint t)).2 = 2)) := by
  refine ⟨fun h => by simp [chartMap_apply, rimPoint, h], fun h h3 => ?_⟩
  by_cases h2 : t ≤ 2
  · simp only [chartMap_apply, rimPoint, h.not_ge, h2, if_false, if_true, Matrix.cons_val]
    exact ⟨by ring, by linarith, .inr (by ring)⟩
  · simp only [chartMap_apply, rimPoint, h.not_ge, h2, if_false, Matrix.cons_val]
    exact ⟨by ring, by linarith, .inl (by ring)⟩

/-- The parameter of a rim point is unique. -/
theorem rimPoint_injOn : InjOn rimPoint (Ioo (0 : ℝ) 3) := by
  intro s hs t ht e
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  unfold rimPoint at h0 h1
  split_ifs at h0 h1 <;> simp at h0 h1 <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- The centre of the triangle. -/
private noncomputable def centre : Fin 3 → ℝ := fun _ => 1 / 3

/-- The triangle shrunk by a half towards its centre. -/
private noncomputable def shrink (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • centre

/-- The centre lies in the triangle. -/
private theorem centre_mem : centre ∈ stdSimplex ℝ (Fin 3) :=
  ⟨fun _ => by simp [centre], by simp [centre]⟩

/-- The shrunk triangle lies in the triangle. -/
private theorem shrink_mem {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    shrink x ∈ stdSimplex ℝ (Fin 3) :=
  convex_stdSimplex ℝ _ hx centre_mem (by norm_num) (by norm_num) (by norm_num)

/-- Shrinking is injective. -/
private theorem shrink_injective : Function.Injective shrink := by
  intro x y e
  funext i
  have := congrFun e i
  simp [shrink] at this
  linarith

/-- A segment between shrunk points is a shrunk segment. -/
private theorem segment_shrink {x y z : Fin 3 → ℝ} (hz : z ∈ segment ℝ (shrink x) (shrink y)) :
    ∃ w ∈ segment ℝ x y, shrink w = z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a • x + b • y, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
  funext i
  simp only [shrink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(1 / 2) * centre i) * hab

/-- A point of the segment from a rim point to its image in the shrunk triangle that lies in the
shrunk triangle is that image. -/
private theorem eq_shrink_of_mem {a w z : Fin 3 → ℝ} (ha : ∃ i, a i = 0)
    (hw : w ∈ stdSimplex ℝ (Fin 3)) (hz : z ∈ segment ℝ (shrink a) a) (hzw : shrink w = z) :
    w = a := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  obtain ⟨i, hi⟩ := ha
  have h := congrFun hzw i
  simp only [shrink, centre, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi] at h
  have := hw.1 i
  have ht0 : t = 0 := by linarith
  subst ht0
  obtain rfl : s = 1 := by linarith
  exact shrink_injective (by simpa using hzw)

/-- The segments from two rim points to their images in the shrunk triangle meet only if the
points are equal. -/
private theorem eq_of_mem_radial {a b z : Fin 3 → ℝ} (ha : ∃ i, a i = 0) (hb : ∃ i, b i = 0)
    (ha' : a ∈ stdSimplex ℝ (Fin 3)) (hb' : b ∈ stdSimplex ℝ (Fin 3))
    (hza : z ∈ segment ℝ (shrink a) a) (hzb : z ∈ segment ℝ (shrink b) b) : a = b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hza
  obtain ⟨s', t', hs', ht', hst', e⟩ := hzb
  have key : ∀ i, s' * (1 / 2 * b i + 1 / 2 * (1 / 3)) + t' * b i =
      s * (1 / 2 * a i + 1 / 2 * (1 / 3)) + t * a i := fun i => by
    linear_combination (norm := (simp [shrink, centre]; ring)) congrFun e i
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := hb
  have h1 := key i
  have h2 := key k
  rw [hi] at h1
  rw [hk] at h2
  have hss : s = s' := by nlinarith [hb'.1 i, ha'.1 k]
  subst hss
  obtain rfl : t = t' := by linarith
  funext j
  have h3 := key j
  have : (s / 2 + t) * (a j - b j) = 0 := by linear_combination -h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))

/-- On the way out to a point its positive coordinates stay positive. -/
private theorem eq_of_pos_segment {a z : Fin 3 → ℝ} (hz : z ∈ segment ℝ (shrink a) a) {i : Fin 3}
    (h : 0 < a i) : 0 < z i := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  simp only [shrink, centre, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst
    simp [hst, h]
  · positivity

/-- The path of shrunk segments extended to the rim at both ends, as one list of segments. -/
private noncomputable def extend (p : ℕ → Fin 3 → ℝ) (n : ℕ) (i : ℕ) : Fin 3 → ℝ :=
  if i = 0 then p 0 else if i ≤ n + 1 then shrink (p (i - 1)) else p n

/-- Each segment of the extended path is an end segment or a shrunk one. -/
private theorem extend_segment {p : ℕ → Fin 3 → ℝ} {n i : ℕ} (hi : i < n + 2) {z : Fin 3 → ℝ}
    (hz : z ∈ segment ℝ (extend p n i) (extend p n (i + 1))) :
    z ∈ segment ℝ (shrink (p 0)) (p 0) ∨ z ∈ segment ℝ (shrink (p n)) (p n) ∨
      ∃ k < n, z ∈ segment ℝ (shrink (p k)) (shrink (p (k + 1))) := by
  rcases i with - | k
  · left
    rw [segment_symm]
    simpa [extend] using hz
  · by_cases hk : k = n
    · subst hk
      exact .inr (.inl (by simpa [extend] using hz))
    · have h1 : k + 1 ≤ n := by omega
      have h2 : k ≤ n := by omega
      exact .inr (.inr ⟨k, h1, by simpa [extend, h1, h2] using hz⟩)

/-- A polygonal path is connected and reaches its last point. -/
private theorem isPreconnected_segments (f : ℕ → ℝ × ℝ) (n : ℕ) :
    IsPreconnected (⋃ i ∈ Finset.range n, segment ℝ (f i) (f (i + 1))) ∧
      (0 < n → f n ∈ ⋃ i ∈ Finset.range n, segment ℝ (f i) (f (i + 1))) := by
  induction n with
  | zero => simp [isPreconnected_empty]
  | succ n ih =>
    have e : (⋃ i ∈ Finset.range (n + 1), segment ℝ (f i) (f (i + 1))) =
        segment ℝ (f n) (f (n + 1)) ∪ ⋃ i ∈ Finset.range n, segment ℝ (f i) (f (i + 1)) := by
      rw [Finset.range_add_one, Finset.set_biUnion_insert]
    rw [e]
    refine ⟨?_, fun _ => .inl (right_mem_segment ℝ _ _)⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using (convex_segment (f 0) (f 1)).isPreconnected
    · exact (convex_segment _ _).isPreconnected.union (f n) (left_mem_segment ℝ _ _) (ih.2 hn)
        ih.1

/-- Two extended paths meet nowhere when the paths meet nowhere and their ends differ. -/
private theorem not_mem_extend_segment {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p q : ℕ → Fin 3 → ℝ} (hp : ∀ i ≤ n, p i ∈ stdSimplex ℝ (Fin 3))
    (hq : ∀ i ≤ m, q i ∈ stdSimplex ℝ (Fin 3)) (za : ∃ l, p 0 l = 0) (zc : ∃ l, p n l = 0)
    (zb : ∃ l, q 0 l = 0) (zd : ∃ l, q m l = 0) (hab : q 0 ≠ p 0) (had : q m ≠ p 0)
    (hcb : q 0 ≠ p n) (hcd : q m ≠ p n)
    (hdisj : ∀ i < n, ∀ j < m, ∀ z, z ∈ segment ℝ (p i) (p (i + 1)) →
      z ∉ segment ℝ (q j) (q (j + 1)))
    {i j : ℕ} (hi : i < n + 2) (hj : j < m + 2) {w : Fin 3 → ℝ}
    (hw' : w ∈ segment ℝ (extend p n i) (extend p n (i + 1)))
    (hw : w ∈ segment ℝ (extend q m j) (extend q m (j + 1))) : False := by
  have ma := hp 0 n.zero_le
  have mc := hp n le_rfl
  have mb := hq 0 m.zero_le
  have md := hq m le_rfl
  have hmid : ∀ k < n, ∀ u ∈ segment ℝ (p k) (p (k + 1)), u ∈ stdSimplex ℝ (Fin 3) :=
    fun k hk u hu => (convex_stdSimplex ℝ _).segment_subset (hp k hk.le) (hp (k + 1) hk) hu
  have hmid' : ∀ k < m, ∀ u ∈ segment ℝ (q k) (q (k + 1)), u ∈ stdSimplex ℝ (Fin 3) :=
    fun k hk u hu => (convex_stdSimplex ℝ _).segment_subset (hq k hk.le) (hq (k + 1) hk) hu
  have last : ∀ {N : ℕ} {r : ℕ → Fin 3 → ℝ}, 0 < N →
      r N ∈ segment ℝ (r (N - 1)) (r (N - 1 + 1)) := fun {N r} hN => by
    rw [show N - 1 + 1 = N by omega]
    exact right_mem_segment ℝ _ _
  rcases extend_segment hi hw' with h | h | ⟨k, hk, h⟩ <;>
    rcases extend_segment hj hw with h' | h' | ⟨l, hl, h'⟩
  · exact hab (eq_of_mem_radial za zb ma mb h h').symm
  · exact had (eq_of_mem_radial za zd ma md h h').symm
  · obtain ⟨u, hu, e'⟩ := segment_shrink h'
    obtain rfl := eq_shrink_of_mem za (hmid' l hl u hu) h e'
    exact hdisj 0 hn l hl _ (left_mem_segment ℝ _ _) hu
  · exact hcb (eq_of_mem_radial zc zb mc mb h h').symm
  · exact hcd (eq_of_mem_radial zc zd mc md h h').symm
  · obtain ⟨u, hu, e'⟩ := segment_shrink h'
    obtain rfl := eq_shrink_of_mem zc (hmid' l hl u hu) h e'
    exact hdisj (n - 1) (by omega) l hl _ (last hn) hu
  · obtain ⟨u, hu, e'⟩ := segment_shrink h
    obtain rfl := eq_shrink_of_mem zb (hmid k hk u hu) h' e'
    exact hdisj k hk 0 hm _ hu (left_mem_segment ℝ _ _)
  · obtain ⟨u, hu, e'⟩ := segment_shrink h
    obtain rfl := eq_shrink_of_mem zd (hmid k hk u hu) h' e'
    exact hdisj k hk (m - 1) (by omega) _ hu (last hm)
  · obtain ⟨u, hu, e'⟩ := segment_shrink h
    obtain ⟨u', hu', e''⟩ := segment_shrink h'
    obtain rfl := shrink_injective (e'.trans e''.symm)
    exact hdisj k hk l hl _ hu hu'

/-- A path has odd degree at its two ends alone. -/
private theorem sum_ind_path (P : ℕ → ℝ × ℝ) (v : ℝ × ℝ) (k : ℕ) :
    ∑ i : Fin k, (ind (P i = v) + ind (P (i + 1) = v)) = ind (v = P 0) + ind (v = P k) := by
  classical
  induction k with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show (P k = v) = (v = P k) from propext eq_comm,
      show (P (k + 1) = v) = (v = P (k + 1)) from propext eq_comm]
    generalize ind (v = P 0) = x
    generalize ind (v = P k) = y
    generalize ind (v = P (k + 1)) = w
    revert x y w
    decide

open scoped Classical in
/-- A rim point counts the ends above it of a path between two rim points off the bottom side. -/
private theorem rimCount_rimPoint {ta tc t : ℝ} (hta : ta ∈ Ioo (1 : ℝ) 3)
    (htc : tc ∈ Ioo (1 : ℝ) 3) (hac : ta < tc) (ht : t ∈ Ioo (0 : ℝ) 3)
    (htc' : t ≠ tc) :
    rimCount (chartMap (rimPoint ta)) (chartMap (rimPoint tc)) (chartMap (rimPoint t)) =
      if t ∈ Ioo ta tc then 1 else 0 := by
  rcases le_or_gt t 1 with h | h
  · rw [rimCount, chartMap_rimPoint.1 h, if_pos rfl, if_neg fun h' => by linarith [h'.1, hta.1]]
  · obtain ⟨ht1, ht2, -⟩ := chartMap_rimPoint.2 h ht.2
    rw [rimCount, if_neg ht2, ht1, (chartMap_rimPoint.2 hta.1 hta.2).1,
      (chartMap_rimPoint.2 htc.1 htc.2).1]
    simp only [ind, sub_lt_sub_iff_left, Set.mem_Ioo]
    by_cases h1 : ta < t <;> by_cases h2 : tc < t
    · simp [h1, h2, h2.not_gt, CharTwo.add_self_eq_zero]
    · simp [h1, h2, lt_of_le_of_ne (not_lt.1 h2) htc']
    · exact absurd (hac.trans h2) h1
    · simp [h1, h2]

/-- Two polygonal paths in the triangle whose ends alternate on the rim meet: the ends of the
first lie off the side from corner `0` to corner `1`, and exactly one end of the second has its
parameter between theirs. -/
private theorem exists_mem_segments_of_free_side {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p q : ℕ → Fin 3 → ℝ} (hp : ∀ i ≤ n, p i ∈ stdSimplex ℝ (Fin 3))
    (hq : ∀ i ≤ m, q i ∈ stdSimplex ℝ (Fin 3)) {ta tc tb td : ℝ} (hta : ta ∈ Ioo (1 : ℝ) 3)
    (htc : tc ∈ Ioo (1 : ℝ) 3) (htb : tb ∈ Ioo (0 : ℝ) 3) (htd : td ∈ Ioo (0 : ℝ) 3)
    (hac : ta < tc) (hba : tb ≠ ta) (hbc : tb ≠ tc) (hda : td ≠ ta) (hdc : td ≠ tc)
    (halt : ¬(tb ∈ Ioo ta tc ↔ td ∈ Ioo ta tc))
    (hpa : p 0 = rimPoint ta) (hpc : p n = rimPoint tc) (hqb : q 0 = rimPoint tb)
    (hqd : q m = rimPoint td) :
    ∃ i < n, ∃ j < m, ∃ z, z ∈ segment ℝ (p i) (p (i + 1)) ∧
      z ∈ segment ℝ (q j) (q (j + 1)) := by
  classical
  by_contra! hdisj
  -- rim points with different parameters differ
  have hne : ∀ {t u : ℝ}, t ∈ Ioo (1 : ℝ) 3 → u ∈ Ioo (0 : ℝ) 3 → u ≠ t →
      rimPoint u ≠ rimPoint t :=
    fun ht hu hut e => hut (rimPoint_injOn hu ⟨by linarith [ht.1], ht.2⟩ e)
  have hsegm : ∀ u v, segment ℝ (chartMap u) (chartMap v) = chartMap '' segment ℝ u v :=
    fun u v => (image_segment ℝ chartMap.toAffineMap u v).symm
  let P := fun i => chartMap (extend p n i)
  let Q := fun i => chartMap (extend q m i)
  have hmemP : ∀ i, extend p n i ∈ stdSimplex ℝ (Fin 3) := fun i => by
    unfold extend
    split_ifs with h1 h2
    exacts [hp 0 n.zero_le, shrink_mem (hp _ (by omega)), hp n le_rfl]
  have hmemQ : ∀ i, extend q m i ∈ stdSimplex ℝ (Fin 3) := fun i => by
    unfold extend
    split_ifs with h1 h2
    exacts [hq 0 m.zero_le, shrink_mem (hq _ (by omega)), hq m le_rfl]
  obtain ⟨-, hPa2, hPup⟩ := chartMap_rimPoint.2 hta.1 hta.2
  obtain ⟨-, hPc2, hPup'⟩ := chartMap_rimPoint.2 htc.1 htc.2
  have hP0 : P 0 = chartMap (rimPoint ta) := by simp [P, extend, hpa]
  have hPn : P (n + 2) = chartMap (rimPoint tc) := by simp [P, extend, hpc]
  have hQ0 : Q 0 = chartMap (rimPoint tb) := by simp [Q, extend, hqb]
  have hQm : Q (m + 2) = chartMap (rimPoint td) := by simp [Q, extend, hqd]
  -- no extended segment of the first path meets the bottom side
  have hbot : ∀ i : Fin (n + 2), ∀ z ∈ segment ℝ (P i) (P (i + 1)), z.2 ≠ 0 := by
    intro i z hz
    rw [hsegm] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    suffices 0 < w 2 from this.ne'
    rcases extend_segment i.2 hw with h | h | ⟨k, hk, h⟩
    · refine eq_of_pos_segment h (lt_of_le_of_ne ((hp 0 n.zero_le).1 2) ?_)
      rw [hpa]
      exact Ne.symm hPa2
    · refine eq_of_pos_segment h (lt_of_le_of_ne ((hp n le_rfl).1 2) ?_)
      rw [hpc]
      exact Ne.symm hPc2
    · obtain ⟨u, hu, rfl⟩ := segment_shrink h
      have := ((convex_stdSimplex ℝ _).segment_subset (hp k hk.le) (hp (k + 1) hk) hu).1 2
      simp only [shrink, centre, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  set S := ⋃ i ∈ Finset.range (m + 2), segment ℝ (Q i) (Q (i + 1))
  have hSm : ∀ z ∈ S, ∃ j < m + 2, ∃ w ∈ segment ℝ (extend q m j) (extend q m (j + 1)),
      chartMap w = z := by
    intro z hz
    simp only [S, mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨j, hj, hz⟩ := hz
    rw [hsegm] at hz
    exact ⟨j, hj, hz⟩
  have hsub : S ⊆ model := fun z hz => by
    obtain ⟨j, -, w, hw, rfl⟩ := hSm z hz
    exact chartMap_mem_model ((convex_stdSimplex ℝ _).segment_subset (hmemQ _) (hmemQ _) hw)
  have hSf : ∀ z ∈ S, ∀ i : Fin (n + 2), z ∉ segment ℝ (P i) (P (i + 1)) := by
    intro z hz i hzi
    obtain ⟨j, hj, w, hw, rfl⟩ := hSm z hz
    rw [hsegm] at hzi
    obtain ⟨w', hw', e⟩ := hzi
    obtain rfl := chartMap_injOn ((convex_stdSimplex ℝ _).segment_subset (hmemP _) (hmemP _) hw')
      ((convex_stdSimplex ℝ _).segment_subset (hmemQ _) (hmemQ _) hw) e
    exact not_mem_extend_segment hn hm hp hq (hpa ▸ exists_rimPoint_eq_zero ta)
      (hpc ▸ exists_rimPoint_eq_zero tc) (hqb ▸ exists_rimPoint_eq_zero tb)
      (hqd ▸ exists_rimPoint_eq_zero td) (hqb ▸ hpa ▸ hne hta htb hba)
      (hqd ▸ hpa ▸ hne hta htd hda) (hqb ▸ hpc ▸ hne htc htb hbc) (hqd ▸ hpc ▸ hne htc htd hdc)
      hdisj i.2 hj hw' hw
  have hrim : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 3 → (chartMap (rimPoint t)).2 = 0 ∨
      (chartMap (rimPoint t)).2 = (chartMap (rimPoint t)).1 ∨
        (chartMap (rimPoint t)).1 + (chartMap (rimPoint t)).2 = 2 := by
    intro t ht
    rcases le_or_gt t 1 with h | h
    · exact .inl (by rw [chartMap_rimPoint.1 h])
    · exact .inr (chartMap_rimPoint.2 h ht.2).2.2
  have h := rimCount_eq (f := fun i : Fin (n + 2) => P i) (g := fun i => P (i + 1))
    (fun i => ⟨chartMap_mem_model (hmemP _), chartMap_mem_model (hmemP _)⟩)
    (fun v => sum_ind_path P v (n + 2)) (by rw [hP0]; exact hPup) (by rw [hPn]; exact hPup')
    (fun e => hne htc ⟨by linarith [hta.1], hta.2⟩ hac.ne
      (chartMap_injOn (rimPoint_mem ⟨by linarith [hta.1], hta.2⟩)
        (rimPoint_mem ⟨by linarith [htc.1], htc.2⟩) (hP0 ▸ hPn ▸ e)))
    hbot (isPreconnected_segments Q (m + 2)).1 hsub hSf
    (z := Q 0) (z' := Q (m + 2))
    (mem_biUnion (Finset.mem_range.2 (by omega : (0 : ℕ) < m + 2)) (left_mem_segment ℝ _ _))
    ((isPreconnected_segments Q (m + 2)).2 (by omega))
    (hQ0 ▸ hrim htb) (hQm ▸ hrim htd)
  rw [hQ0, hQm, hP0, hPn, rimCount_rimPoint hta htc hac htb hbc,
    rimCount_rimPoint hta htc hac htd hdc] at h
  exact halt (by split_ifs at h <;> simp_all)

/-- The coordinates turned so that corner `j` becomes corner `0`. -/
private def turn (j : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.funLeft ℝ ℝ (· + j)

/-- The parameter of a rim point in the turned coordinates. -/
private noncomputable def turnParam (j : Fin 3) (t : ℝ) : ℝ :=
  if t < (j : ℕ) then t + 3 - (j : ℕ) else t - (j : ℕ)

/-- Turning keeps the triangle. -/
private theorem turn_mem (j : Fin 3) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    turn j x ∈ stdSimplex ℝ (Fin 3) :=
  ⟨fun i => hx.1 (i + j), by
    rw [← hx.2]
    exact Fintype.sum_equiv (Equiv.addRight j) _ _ fun i => rfl⟩

/-- Turning shifts the parameters of rim points. -/
private theorem turn_rimPoint (j : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 3) (h1 : t ≠ 1)
    (h2 : t ≠ 2) : turn j (rimPoint t) = rimPoint (turnParam j t) ∧
      turnParam j t ∈ Ioo (0 : ℝ) 3 := by
  obtain ⟨h0, h3⟩ := ht
  have hcase : t < 1 ∨ 1 < t ∧ t < 2 ∨ 2 < t := by
    rcases h1.lt_or_gt with h | h
    · exact .inl h
    · exact .inr (h2.lt_or_gt.imp (⟨h, ·⟩) id)
  unfold turn turnParam rimPoint
  rcases hcase with h | ⟨h, h'⟩ | h <;> fin_cases j <;> simp only [Nat.cast_ofNat] <;>
    norm_num <;> repeat' split_ifs <;>
    first
      | (exfalso; linarith)
      | refine ⟨?_, by constructor <;> linarith⟩
  all_goals funext i; fin_cases i <;> simp [LinearMap.funLeft_apply] <;> linarith

/-- **Alternating ends force a meeting point.**  Two polygonal paths in the triangle with ends on
the rim, none at a corner, whose ends alternate round the rim have segments with a common point. -/
theorem exists_mem_segments_of_alternate {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p q : ℕ → Fin 3 → ℝ} (hp : ∀ i ≤ n, p i ∈ stdSimplex ℝ (Fin 3))
    (hq : ∀ i ≤ m, q i ∈ stdSimplex ℝ (Fin 3)) {ta tc tb td : ℝ}
    (h : ∀ t ∈ ({ta, tb, tc, td} : Set ℝ), t ∈ Ioo (0 : ℝ) 3 ∧ t ≠ 1 ∧ t ≠ 2)
    (hab : ta < tb) (hbc : tb < tc) (hcd : tc < td)
    (hpa : p 0 = rimPoint ta) (hpc : p n = rimPoint tc) (hqb : q 0 = rimPoint tb)
    (hqd : q m = rimPoint td) :
    ∃ i < n, ∃ j < m, ∃ z, z ∈ segment ℝ (p i) (p (i + 1)) ∧
      z ∈ segment ℝ (q j) (q (j + 1)) := by
  obtain ⟨⟨ha, ha1, ha2⟩, ⟨hb, hb1, hb2⟩, ⟨hc, hc1, hc2⟩, hd, hd1, hd2⟩ :
      (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _) ∧ _ ∧ _ ∧ _ :=
    ⟨h ta (by simp), h tb (by simp), h tc (by simp), h td (by simp)⟩
  -- a side with no end of the first path
  obtain ⟨j, hja, hjc⟩ : ∃ j : Fin 3, (ta < (j : ℕ) ∨ ((j : ℕ) : ℝ) + 1 < ta) ∧
      (tc < (j : ℕ) ∨ ((j : ℕ) : ℝ) + 1 < tc) := by
    rcases lt_or_gt_of_ne ha1 with h1 | h1
    · rcases lt_or_gt_of_ne hc2 with h2 | h2
      · exact ⟨2, .inl (by norm_num; linarith), .inl (by norm_num; linarith)⟩
      · exact ⟨1, .inl (by norm_num; linarith), .inr (by norm_num; linarith)⟩
    · exact ⟨0, .inr (by norm_num; linarith), .inr (by norm_num; linarith)⟩
  obtain ⟨ea, ma⟩ := turn_rimPoint j ha ha1 ha2
  obtain ⟨eb, mb⟩ := turn_rimPoint j hb hb1 hb2
  obtain ⟨ec, mc⟩ := turn_rimPoint j hc hc1 hc2
  obtain ⟨ed, md⟩ := turn_rimPoint j hd hd1 hd2
  have hup : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 3 → (t < (j : ℕ) ∨ ((j : ℕ) : ℝ) + 1 < t) →
      turnParam j t ∈ Ioo (1 : ℝ) 3 := by
    intro t ht htj
    have : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
    unfold turnParam
    split_ifs with hlt
    · exact ⟨by linarith [ht.1], by linarith⟩
    · exact ⟨by linarith [htj.resolve_left hlt], by linarith [ht.2, (j : ℕ).cast_nonneg (α := ℝ)]⟩
  have hinj : ∀ {t u : ℝ}, t ∈ Ioo (0 : ℝ) 3 → u ∈ Ioo (0 : ℝ) 3 → t ≠ u →
      turnParam j t ≠ turnParam j u := by
    intro t u ht hu hne e
    unfold turnParam at e
    split_ifs at e with h1 h2 h2
    all_goals first
      | exact hne (by linarith)
      | linarith [ht.1, ht.2, hu.1, hu.2]
  have hac : ta < tc := hab.trans hbc
  -- the meeting point found in the turned coordinates comes from one in the given ones
  have back : ∀ {i k : ℕ}, i < n → k < m → ∀ z, z ∈ segment ℝ (turn j (p i)) (turn j (p (i + 1))) →
      z ∈ segment ℝ (turn j (q k)) (turn j (q (k + 1))) →
      ∃ i < n, ∃ k < m, ∃ z, z ∈ segment ℝ (p i) (p (i + 1)) ∧
        z ∈ segment ℝ (q k) (q (k + 1)) := by
    intro i k hi hk z hz hz'
    obtain ⟨w, hw, rfl⟩ : z ∈ turn j '' segment ℝ (p i) (p (i + 1)) :=
      (image_segment ℝ (turn j).toAffineMap (p i) (p (i + 1))).ge hz
    obtain ⟨w', hw', e⟩ : turn j w ∈ turn j '' segment ℝ (q k) (q (k + 1)) :=
      (image_segment ℝ (turn j).toAffineMap (q k) (q (k + 1))).ge hz'
    obtain rfl := LinearMap.funLeft_injective_of_surjective ℝ ℝ (· + j)
      (fun x => ⟨x - j, sub_add_cancel x j⟩) e
    exact ⟨i, hi, k, hk, w', hw, hw'⟩
  by_cases hlt : ta < (j : ℕ) ∧ ¬tc < (j : ℕ)
  · obtain ⟨i, hi, k, hk, z, hz, hz'⟩ := exists_mem_segments_of_free_side hn hm
      (p := fun i => turn j (p (n - i))) (q := fun i => turn j (q i))
      (fun i _ => turn_mem j (hp _ (n.sub_le i))) (fun i hi => turn_mem j (hq i hi))
      (hup hc hjc) (hup ha hja) mb md (by
        rw [turnParam, turnParam, if_neg hlt.2, if_pos hlt.1]; linarith [ha.1, hc.2])
      (hinj hb hc hbc.ne) (hinj hb ha hab.ne') (hinj hd hc hcd.ne')
      (hinj hd ha (hac.trans hcd).ne') (by
        unfold turnParam
        simp only [hlt.1, hlt.2, if_true, if_false, Set.mem_Ioo]
        split_ifs <;> intro e <;> grind)
      (by simpa using congrArg (turn j) hpc |>.trans ec)
      (by simpa using congrArg (turn j) hpa |>.trans ea)
      (congrArg (turn j) hqb |>.trans eb) (congrArg (turn j) hqd |>.trans ed)
    refine back (i := n - (i + 1)) (by omega) hk z ?_ hz'
    rw [segment_symm, show n - (i + 1) + 1 = n - i by omega]
    exact hz
  · have hsame : tc < (j : ℕ) ∨ ¬ta < (j : ℕ) := by
      by_cases h1 : ta < (j : ℕ)
      · exact .inl (not_not.1 fun h2 => hlt ⟨h1, h2⟩)
      · exact .inr h1
    obtain ⟨i, hi, k, hk, z, hz, hz'⟩ := exists_mem_segments_of_free_side hn hm
      (p := fun i => turn j (p i)) (q := fun i => turn j (q i))
      (fun i hi => turn_mem j (hp i hi)) (fun i hi => turn_mem j (hq i hi))
      (hup ha hja) (hup hc hjc) mb md (by
        unfold turnParam; split_ifs <;> first | linarith | (rcases hsame with h | h <;> linarith))
      (hinj hb ha hab.ne') (hinj hb hc hbc.ne) (hinj hd ha (hac.trans hcd).ne')
      (hinj hd hc hcd.ne') (by
        unfold turnParam
        simp only [Set.mem_Ioo]
        split_ifs <;> intro e <;> grind)
      (congrArg (turn j) hpa |>.trans ea) (congrArg (turn j) hpc |>.trans ec)
      (congrArg (turn j) hqb |>.trans eb) (congrArg (turn j) hqd |>.trans ed)
    exact back hi hk z hz hz'

/-- A graph drawn with straight edges in the triangle, two edges meeting at common ends alone, has
no two walks with alternating ends on the rim and no common vertex. -/
theorem exists_mem_support_of_alternate {V : Type*} {G : SimpleGraph V} {pos : V → Fin 3 → ℝ}
    (hpos : ∀ v, pos v ∈ stdSimplex ℝ (Fin 3))
    (hmeet : ∀ u v u' v', G.Adj u v → G.Adj u' v' →
      ¬Disjoint (segment ℝ (pos u) (pos v)) (segment ℝ (pos u') (pos v')) →
      u = u' ∨ u = v' ∨ v = u' ∨ v = v')
    {a b c d : V} {ta tb tc td : ℝ}
    (h : ∀ t ∈ ({ta, tb, tc, td} : Set ℝ), t ∈ Ioo (0 : ℝ) 3 ∧ t ≠ 1 ∧ t ≠ 2)
    (hab : ta < tb) (hbc : tb < tc) (hcd : tc < td)
    (ha : pos a = rimPoint ta) (hb : pos b = rimPoint tb) (hc : pos c = rimPoint tc)
    (hd : pos d = rimPoint td) (P : G.Walk a c) (Q : G.Walk b d) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  have hlen : ∀ {x y : V} {s t : ℝ} (W : G.Walk x y), pos x = rimPoint s → pos y = rimPoint t →
      s ∈ Ioo (0 : ℝ) 3 → t ∈ Ioo (0 : ℝ) 3 → s ≠ t → 0 < W.length := by
    intro x y s t W hx hy hs ht hne
    refine Nat.pos_of_ne_zero fun h0 => hne ?_
    obtain rfl := SimpleGraph.Walk.eq_of_length_eq_zero h0
    exact rimPoint_injOn hs ht (hx.symm.trans hy)
  obtain ⟨i, hi, k, hk, z, hz, hz'⟩ := exists_mem_segments_of_alternate
    (hlen P ha hc (h ta (by simp)).1 (h tc (by simp)).1 (hab.trans hbc).ne)
    (hlen Q hb hd (h tb (by simp)).1 (h td (by simp)).1 (hbc.trans hcd).ne)
    (p := fun i => pos (P.getVert i)) (q := fun i => pos (Q.getVert i))
    (fun _ _ => hpos _) (fun _ _ => hpos _) h hab hbc hcd
    (by simp [ha]) (by simp [hc]) (by simp [hb]) (by simp [hd])
  rcases hmeet _ _ _ _ (P.adj_getVert_succ hi) (Q.adj_getVert_succ hk)
    (Set.not_disjoint_iff.2 ⟨z, hz, hz'⟩) with e | e | e | e
  all_goals exact ⟨_, P.getVert_mem_support _, e ▸ Q.getVert_mem_support _⟩

end NormalSurfaces
