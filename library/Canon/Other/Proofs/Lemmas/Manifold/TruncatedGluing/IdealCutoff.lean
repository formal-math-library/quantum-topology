import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Handles
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.VertexBall

/-!
# The space cut off at ideal vertices

Let `I` be a set of vertices of which no two are adjacent. Cutting off at each of them the corner
where its coordinate exceeds `2/3` gives the same space as cutting off the open cell of the chain
mail: each segment from such a vertex meets the boundary of either just once.

## Main results

* `Canon.ChainMail.mem_interior_vertexCell_iff`: the open cell of a vertex on each segment;
* `Canon.ChainMail.exists_cutoffHomeomorph`: the homeomorphism, radial from each vertex of `I`,
  carrying the cuts at `2/3` onto the boundaries of the cells.
-/

open Set Filter Topology

noncomputable section

namespace Canon.ChainMail

open PLSmoothing

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)}

/-- The link coordinates at a vertex are continuous off the vertex. -/
theorem continuousOn_linkPoint (v : Fin n) :
    ContinuousOn (fun x : Space T => linkPoint v x.1) {x | x.1 v < 1} := by
  refine continuousOn_pi.2 fun u => ?_
  simp only [linkPoint]
  split_ifs
  · exact continuousOn_const
  · exact (continuous_coord u).continuousOn.div
      (continuous_const.sub (continuous_coord v)).continuousOn fun x hx =>
        (sub_pos.2 (show x.1 v < 1 from hx)).ne'

/-- The open cell of a vertex is cut out by the strict bound. -/
theorem mem_interior_vertexCell_iff {v : Fin n} (hv : ∃ w, w ≠ v) (x : Space T) :
    x ∈ interior (vertexCell T v) ↔
      0 < x.1 v ∧ (x.1 v = 1 ∨ (1 - x.1 v) * cellBound v (linkPoint v x.1) < 1) := by
  have hle : ∀ y : Space T, y.1 v ≤ 1 := fun y => sum_coord y ▸
    Finset.single_le_sum (fun u _ => coord_nonneg y u) (Finset.mem_univ v)
  constructor
  · intro hx
    obtain ⟨h0, hb⟩ := (mem_vertexCell_iff hv x).1 (interior_subset hx)
    refine ⟨h0, (hle x).eq_or_lt.imp id fun h1 => hb.lt_of_ne fun he => ?_⟩
    -- push the point away from the vertex along its segment
    let p : ℝ → Fin n → ℝ := fun a u => if u = v then a else x.1 u * (1 - a) / (1 - x.1 v)
    have hm : ∀ a ∈ Ioo (0 : ℝ) 1, p a ∈ geometricRealization T.toAbstractSimplicialComplex := by
      intro a ha
      refine mem_geometricRealization_of_zero x (fun u => ?_) ?_ fun u hu => ?_
      · simp only [p]
        split_ifs
        · exact ha.1.le
        · exact div_nonneg (mul_nonneg (coord_nonneg x u) (by linarith [ha.2])) (by linarith)
      · simp only [p]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
          Finset.sum_congr rfl fun u hu => if_neg (Finset.ne_of_mem_erase hu),
          ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ v),
          sum_coord, if_pos rfl]
        field_simp
        ring
      · have : u ≠ v := fun e => h0.ne' (e ▸ hu)
        simp [p, this, hu]
    let q : Ioo (0 : ℝ) 1 → Space T := fun a => ⟨p a, hm a a.2⟩
    have hq : Continuous q := by
      refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
      simp only [p]
      split_ifs <;> fun_prop
    have hq0 : q ⟨x.1 v, h0, h1⟩ = x := Subtype.ext (funext fun u => by
      simp only [q, p]
      split_ifs with hu
      · rw [hu]
      · rw [mul_div_assoc, div_self (sub_pos.2 h1).ne', mul_one])
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hq)
      ⟨x.1 v, h0, h1⟩ (show q _ ∈ _ from hq0.symm ▸ hx)
    set d := min (ε / 2) (x.1 v / 2) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hd1 : d ≤ x.1 v / 2 := min_le_right _ _
    let a : Ioo (0 : ℝ) 1 := ⟨x.1 v - d, by linarith, by linarith⟩
    have ha : q a ∈ interior (vertexCell T v) := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |x.1 v - d - x.1 v| < ε
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd0]
      linarith [min_le_left (ε / 2) (x.1 v / 2)])
    obtain ⟨-, hb'⟩ := (mem_vertexCell_iff hv (q a)).1 (interior_subset ha)
    have hl : linkPoint v (q a).1 = linkPoint v x.1 := funext fun u => by
      simp only [linkPoint, q, p, if_pos rfl]
      split_ifs
      · rfl
      · rw [div_div, mul_div_mul_right]
        exact (sub_pos.2 a.2.2).ne'
    rw [hl] at hb'
    simp only [q, p, if_pos rfl, a] at hb'
    nlinarith [one_lt_cellBound v (linkPoint v x.1)]
  · rintro ⟨h0, hx⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    have hpos : ∀ᶠ y : Space T in 𝓝 x, 0 < y.1 v :=
      (continuous_coord v).continuousAt.eventually (lt_mem_nhds h0)
    rcases (hle x).eq_or_lt with h1 | h1
    · -- near the vertex its coordinate leads far enough
      have hnear : ∀ᶠ y : Space T in 𝓝 x, 7 / 8 < y.1 v :=
        (continuous_coord v).continuousAt.eventually
          (lt_mem_nhds (show (7 / 8 : ℝ) < x.1 v by rw [h1]; norm_num))
      filter_upwards [hnear] with y hy
      obtain ⟨w, hw⟩ := hv
      refine ⟨⟨v, w, hw.symm, fun u hu hu' => ?_⟩, fun u hu => ?_⟩
      · linarith [coord_add_le hu y, coord_nonneg y w]
      · linarith [coord_add_le hu y]
    · have hlt : (1 - x.1 v) * cellBound v (linkPoint v x.1) < 1 := hx.resolve_left h1.ne
      have hU : IsOpen {y : Space T | y.1 v < 1} :=
        isOpen_lt (continuous_coord v) continuous_const
      have hc : ContinuousAt (fun y : Space T => (1 - y.1 v) * cellBound v (linkPoint v y.1)) x :=
        ((continuous_const.sub (continuous_coord v)).continuousAt).mul
          ((continuous_cellBound v).continuousAt.comp
            ((continuousOn_linkPoint v).continuousAt (hU.mem_nhds h1)))
      filter_upwards [hpos, hc.eventually (gt_mem_nhds hlt)] with y hy hy'
      exact (mem_vertexCell_iff hv y).2 ⟨hy, hy'.le⟩

variable (T) in
/-- The coordinates in `I` multiplied by factors that depend on the link coordinates, the others
scaled along. -/
def scaleCorners (I : Set (Fin n)) [DecidablePred (· ∈ I)] (k : Fin n → (Fin n → ℝ) → ℝ)
    (x : Space T) (u : Fin n) : ℝ :=
  if u ∈ I then x.1 u * k u (linkPoint u x.1)
  else x.1 u * (1 - ∑ i ∈ Finset.univ.filter (· ∈ I), x.1 i * k i (linkPoint i x.1)) /
    (1 - ∑ i ∈ Finset.univ.filter (· ∈ I), x.1 i)

section Scale

variable {I : Set (Fin n)} [DecidablePred (· ∈ I)]
  (hI : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ({v, w} : Finset (Fin n)) ∉ T.faces)
  {k : Fin n → (Fin n → ℝ) → ℝ}

include hI in
/-- At most one coordinate in `I` is positive. -/
theorem sum_corners_eq (x : Space T) {f : Fin n → ℝ} {i : Fin n} (hi : i ∈ I) (hx : 0 < x.1 i)
    (hf : ∀ u, x.1 u = 0 → f u = 0) : ∑ u ∈ Finset.univ.filter (· ∈ I), f u = f i := by
  refine Finset.sum_eq_single i (fun u hu hne => hf u ?_) fun h => absurd hi (by simpa using h)
  obtain ⟨s, hs, hsupp⟩ := exists_support x
  by_contra h0
  refine hI u (Finset.mem_filter.1 hu).2 i hi hne
    ((T.isRelLowerSet_faces hs).2 (fun y hy => (hsupp y).2 ?_) (Finset.insert_nonempty _ _))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  exacts [(coord_nonneg x y).lt_of_ne' h0, hx]

include hI in
/-- The weight in `I` and the scaled one, in the two cases. -/
theorem corners_cases (x : Space T) :
    (∑ i ∈ Finset.univ.filter (· ∈ I), x.1 i = 0 ∧
      ∑ i ∈ Finset.univ.filter (· ∈ I), x.1 i * k i (linkPoint i x.1) = 0 ∧
        ∀ i ∈ I, x.1 i = 0) ∨
    ∃ i ∈ I, 0 < x.1 i ∧ ∑ j ∈ Finset.univ.filter (· ∈ I), x.1 j = x.1 i ∧
      ∑ j ∈ Finset.univ.filter (· ∈ I), x.1 j * k j (linkPoint j x.1) =
        x.1 i * k i (linkPoint i x.1) := by
  by_cases h : ∀ i ∈ I, x.1 i = 0
  · exact Or.inl ⟨Finset.sum_eq_zero fun i hi => h i (Finset.mem_filter.1 hi).2,
      Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_filter.1 hi).2, zero_mul], h⟩
  · push Not at h
    obtain ⟨i, hi, h0⟩ := h
    have hx := (coord_nonneg x i).lt_of_ne' h0
    exact Or.inr ⟨i, hi, hx, sum_corners_eq hI x hi hx fun _ h => h,
      sum_corners_eq hI x hi hx fun u h => by rw [h, zero_mul]⟩

include hI in
/-- The scaled coordinates are those of a point when they stay between zero and one. -/
theorem scaleCorners_mem (x : Space T) (hx : ∀ i ∈ I, x.1 i < 1)
    (hk : ∀ i ∈ I, 0 ≤ k i (linkPoint i x.1) ∧ x.1 i * k i (linkPoint i x.1) ≤ 1) :
    scaleCorners T I k x ∈ geometricRealization T.toAbstractSimplicialComplex := by
  have hlt : ∑ i ∈ Finset.univ.filter (· ∈ I), x.1 i < 1 ∧
      ∑ i ∈ Finset.univ.filter (· ∈ I), x.1 i * k i (linkPoint i x.1) ≤ 1 := by
    rcases corners_cases hI x (k := k) with ⟨h, h', -⟩ | ⟨i, hi, -, h, h'⟩ <;> rw [h, h']
    · norm_num
    · exact ⟨hx i hi, (hk i hi).2⟩
  refine mem_geometricRealization_of_zero x (fun u => ?_) ?_ fun u hu => ?_
  · simp only [scaleCorners]
    split_ifs with h
    · exact mul_nonneg (coord_nonneg x u) (hk u h).1
    · exact div_nonneg (mul_nonneg (coord_nonneg x u) (sub_nonneg.2 hlt.2)) (sub_nonneg.2 hlt.1.le)
  · simp only [scaleCorners]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I),
      Finset.sum_congr rfl fun u hu => if_pos (Finset.mem_filter.1 hu).2,
      Finset.sum_congr rfl fun u hu => if_neg (Finset.mem_filter.1 hu).2, ← Finset.sum_div,
      ← Finset.sum_mul]
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I) x.1
    rw [sum_coord, ← eq_sub_iff_add_eq'] at h
    rw [h, mul_div_cancel_left₀ _ (sub_pos.2 hlt.1).ne']
    ring
  · simp [scaleCorners, hu]

/-- The scaling is continuous where no coordinate in `I` is one. -/
theorem continuousOn_scaleCorners (hk : ∀ i, Continuous (k i))
    {s : Set (Space T)} (hs : ∀ x ∈ s, ∀ i ∈ I, x.1 i < 1)
    (hsum : ∀ x ∈ s, ∑ i ∈ Finset.univ.filter (· ∈ I), x.1 i < 1) :
    ContinuousOn (scaleCorners T I k) s := by
  have hterm : ∀ i ∈ I, ContinuousOn (fun x : Space T => x.1 i * k i (linkPoint i x.1)) s :=
    fun i hi => (continuous_coord i).continuousOn.mul ((hk i).comp_continuousOn
      ((continuousOn_linkPoint i).mono fun x hx => hs x hx i hi))
  refine continuousOn_pi.2 fun u => ?_
  simp only [scaleCorners]
  split_ifs with h
  · exact hterm u h
  · exact ((continuous_coord u).continuousOn.mul (continuousOn_const.sub
      (continuousOn_finsetSum _ fun i hi => hterm i (Finset.mem_filter.1 hi).2))).div
      (continuousOn_const.sub
        (continuousOn_finsetSum _ fun i _ => (continuous_coord i).continuousOn))
      fun x hx => (sub_pos.2 (hsum x hx)).ne'

end Scale

/-- **Cutting off ideal vertices.** If no two vertices of `I` are adjacent, the space cut off at
weight `2/3` at each of them is homeomorphic to the space without their open cells, the cut at a
vertex going onto the boundary of its cell. -/
theorem exists_cutoffHomeomorph (I : Set (Fin n))
    (hI : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ({v, w} : Finset (Fin n)) ∉ T.faces)
    (hv : ∀ v ∈ I, ∃ w, w ≠ v) :
    ∃ e : {x : Space T // ∀ i ∈ I, x.1 i ≤ 2 / 3} ≃ₜ
        {x : Space T // ∀ i ∈ I, x ∉ interior (vertexCell T i)},
      ∀ x, ∀ i ∈ I, x.1.1 i = 2 / 3 ↔ (e x).1 ∈ vertexCell T i := by
  classical
  let k : Fin n → (Fin n → ℝ) → ℝ := fun i y => 3 / 2 * (1 - (cellBound i y)⁻¹)
  let k' : Fin n → (Fin n → ℝ) → ℝ := fun i y => (k i y)⁻¹
  have hk : ∀ i y, 0 < k i y ∧ k i y < 3 / 2 := fun i y => by
    have h1 := one_lt_cellBound i y
    have h2 : (cellBound i y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    have h3 : 0 < (cellBound i y)⁻¹ := inv_pos.2 (by linarith)
    simp only [k]
    constructor <;> linarith
  have hkc : ∀ i, Continuous (k i) := fun i => continuous_const.mul
    (continuous_const.sub ((continuous_cellBound i).inv₀ fun y =>
      (lt_trans one_pos (one_lt_cellBound i y)).ne'))
  have hkc' : ∀ i, Continuous (k' i) := fun i => (hkc i).inv₀ fun y => (hk i y).1.ne'
  -- outside the open cell the coordinate is at most the level of the boundary
  have hout : ∀ (x : Space T) i, i ∈ I → x.1 i < 1 →
      (x ∉ interior (vertexCell T i) ↔ x.1 i ≤ 2 / 3 * k i (linkPoint i x.1)) ∧
      (x ∈ vertexCell T i ↔ 2 / 3 * k i (linkPoint i x.1) ≤ x.1 i) := fun x i hi h1 => by
    have hB : 0 < cellBound i (linkPoint i x.1) := one_pos.trans (one_lt_cellBound _ _)
    have e : 2 / 3 * k i (linkPoint i x.1) = 1 - (cellBound i (linkPoint i x.1))⁻¹ := by
      simp only [k]; ring
    have hpos : 0 < 1 - (cellBound i (linkPoint i x.1))⁻¹ :=
      e ▸ mul_pos (by norm_num) (hk i _).1
    rw [mem_interior_vertexCell_iff (hv i hi), mem_vertexCell_iff (hv i hi), e,
      ← lt_div_iff₀ hB, ← le_div_iff₀ hB, one_div]
    refine ⟨⟨fun h => not_lt.1 fun h' => h ⟨hpos.trans h', Or.inr (by linarith)⟩, fun h h' => ?_⟩,
      ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩⟩
    rcases h'.2 with h2 | h2
    · exact h1.ne h2
    · linarith
  have hcut : ∀ x : Space T, (∀ i ∈ I, x ∉ interior (vertexCell T i)) → ∀ i ∈ I, x.1 i < 1 :=
    fun x hx i hi => (sum_coord x ▸ Finset.single_le_sum (fun u _ => coord_nonneg x u)
      (Finset.mem_univ i) : x.1 i ≤ 1).lt_of_ne fun h => hx i hi
        ((mem_interior_vertexCell_iff (hv i hi) x).2 ⟨h ▸ one_pos, Or.inl h⟩)
  -- the link coordinates of a scaled point are those of the point
  have hlink : ∀ {k : Fin n → (Fin n → ℝ) → ℝ} (x : Space T),
      (∀ i ∈ I, x.1 i < 1 ∧ x.1 i * k i (linkPoint i x.1) < 1) →
      (∀ i ∈ I, 0 < x.1 i → linkPoint i (scaleCorners T I k x) = linkPoint i x.1) := by
    intro k x hx i hi h0
    have hsum := sum_corners_eq hI x hi h0 (f := x.1) fun _ h => h
    have hsum' := sum_corners_eq hI x hi h0 (f := fun u => x.1 u * k u (linkPoint u x.1))
      fun u h => by rw [h, zero_mul]
    funext u
    simp only [linkPoint]
    split_ifs with hu
    · rfl
    rw [show scaleCorners T I k x i = x.1 i * k i (linkPoint i x.1) from if_pos hi]
    by_cases huI : u ∈ I
    · have hu0 : x.1 u = 0 := le_antisymm (not_lt.1 fun h => hu (by
        by_contra hne
        obtain ⟨s, hs, hsupp⟩ := exists_support x
        refine hI u huI i hi hne ((T.isRelLowerSet_faces hs).2 (fun y hy => (hsupp y).2 ?_)
          (Finset.insert_nonempty _ _))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption)) (coord_nonneg x u)
      simp [scaleCorners, huI, hu0]
    · rw [show scaleCorners T I k x u = x.1 u *
        (1 - ∑ j ∈ Finset.univ.filter (· ∈ I), x.1 j * k j (linkPoint j x.1)) /
          (1 - ∑ j ∈ Finset.univ.filter (· ∈ I), x.1 j) from if_neg huI, hsum, hsum', div_div,
        mul_div_mul_right]
      exact (sub_pos.2 (hx i hi).2).ne'
  have hA : ∀ x : Space T, (∀ i ∈ I, x.1 i ≤ 2 / 3) → ∀ i ∈ I,
      x.1 i < 1 ∧ x.1 i * k i (linkPoint i x.1) < 1 := fun x hx i hi => by
    refine ⟨(hx i hi).trans_lt (by norm_num), ?_⟩
    nlinarith [hx i hi, coord_nonneg x i, hk i (linkPoint i x.1)]
  have hB : ∀ x : Space T, (∀ i ∈ I, x ∉ interior (vertexCell T i)) → ∀ i ∈ I,
      x.1 i * k' i (linkPoint i x.1) ≤ 2 / 3 := fun x hx i hi => by
    rw [← div_eq_mul_inv, div_le_iff₀ (hk i _).1]
    exact (hout x i hi (hcut x hx i hi)).1.1 (hx i hi)
  have hB' : ∀ x : Space T, (∀ i ∈ I, x ∉ interior (vertexCell T i)) → ∀ i ∈ I,
      x.1 i < 1 ∧ x.1 i * k' i (linkPoint i x.1) < 1 := fun x hx i hi =>
    ⟨hcut x hx i hi, (hB x hx i hi).trans_lt (by norm_num)⟩
  let F : {x : Space T // ∀ i ∈ I, x.1 i ≤ 2 / 3} → Space T := fun x =>
    ⟨scaleCorners T I k x.1, scaleCorners_mem hI x.1 (fun i hi => (hA x.1 x.2 i hi).1)
      fun i hi => ⟨(hk i _).1.le, (hA x.1 x.2 i hi).2.le⟩⟩
  let G : {x : Space T // ∀ i ∈ I, x ∉ interior (vertexCell T i)} → Space T := fun x =>
    ⟨scaleCorners T I k' x.1, scaleCorners_mem hI x.1 (fun i hi => hcut x.1 x.2 i hi)
      fun i hi => ⟨(inv_pos.2 (hk i _).1).le, (hB' x.1 x.2 i hi).2.le⟩⟩
  have hFv : ∀ x i, i ∈ I → (F x).1 i = x.1.1 i * k i (linkPoint i x.1.1) ∧
      (0 < x.1.1 i → linkPoint i (F x).1 = linkPoint i x.1.1) := fun x i hi =>
    ⟨if_pos hi, hlink x.1 (hA x.1 x.2) i hi⟩
  have hGv : ∀ x i, i ∈ I → (G x).1 i = x.1.1 i * k' i (linkPoint i x.1.1) ∧
      (0 < x.1.1 i → linkPoint i (G x).1 = linkPoint i x.1.1) := fun x i hi =>
    ⟨if_pos hi, hlink x.1 (hB' x.1 x.2) i hi⟩
  have hFout : ∀ x i, i ∈ I → F x ∉ interior (vertexCell T i) ∧
      (x.1.1 i = 2 / 3 ↔ F x ∈ vertexCell T i) := fun x i hi => by
    obtain ⟨e, el⟩ := hFv x i hi
    rcases (coord_nonneg x.1 i).eq_or_lt with h0 | h0
    · have he : (F x).1 i = 0 := by rw [e, ← h0, zero_mul]
      refine ⟨fun h => ?_, iff_of_false (by rw [← h0]; norm_num) fun h => ?_⟩
      · exact ((mem_interior_vertexCell_iff (hv i hi) _).1 h).1.ne' he
      · exact ((mem_vertexCell_iff (hv i hi) _).1 h).1.ne' he
    · have h := hout (F x) i hi (e ▸ (hA x.1 x.2 i hi).2)
      rw [el h0, e] at h
      refine ⟨h.1.2 (mul_le_mul_of_nonneg_right (x.2 i hi) (hk i _).1.le), ?_⟩
      rw [h.2, mul_le_mul_iff_of_pos_right (hk i _).1]
      exact ⟨ge_of_eq, fun h' => le_antisymm (x.2 i hi) h'⟩
  have hGin : ∀ x, ∀ i ∈ I, (G x).1 i ≤ 2 / 3 := fun x i hi =>
    (hGv x i hi).1.trans_le (hB x.1 x.2 i hi)
  -- the two scalings undo one another
  have hinv : ∀ {k₁ k₂ : Fin n → (Fin n → ℝ) → ℝ}, (∀ i y, k₁ i y * k₂ i y = 1) →
      ∀ (x z : Space T), (∀ i ∈ I, x.1 i < 1 ∧ x.1 i * k₁ i (linkPoint i x.1) < 1) →
        z.1 = scaleCorners T I k₁ x → scaleCorners T I k₂ z = x.1 := by
    intro k₁ k₂ hk₁₂ x z hx hz
    have hsum : ∑ j ∈ Finset.univ.filter (· ∈ I), z.1 j * k₂ j (linkPoint j z.1) =
        ∑ j ∈ Finset.univ.filter (· ∈ I), x.1 j :=
      Finset.sum_congr rfl fun j hj => by
        have hj' := (Finset.mem_filter.1 hj).2
        rw [hz, scaleCorners, if_pos hj']
        rcases (coord_nonneg x j).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · rw [hlink x hx j hj' h0, mul_assoc, hk₁₂, mul_one]
    funext u
    by_cases hu : u ∈ I
    · rw [scaleCorners, if_pos hu, hz, scaleCorners, if_pos hu]
      rcases (coord_nonneg x u).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · rw [hlink x hx u hu h0, mul_assoc, hk₁₂, mul_one]
    · have hz' : ∑ j ∈ Finset.univ.filter (· ∈ I), z.1 j =
          ∑ j ∈ Finset.univ.filter (· ∈ I), x.1 j * k₁ j (linkPoint j x.1) :=
        Finset.sum_congr rfl fun j hj => by
          rw [hz, scaleCorners, if_pos (Finset.mem_filter.1 hj).2]
      rw [scaleCorners, if_neg hu, hsum, hz', hz, scaleCorners, if_neg hu]
      rcases corners_cases hI x (k := k₁) with ⟨h, h', -⟩ | ⟨i, hi, -, h, h'⟩ <;> rw [h, h']
      · simp
      · have h1 := (sub_pos.2 (hx i hi).1).ne'
        have h2 := (sub_pos.2 (hx i hi).2).ne'
        field_simp
  have hcont : ∀ {k : Fin n → (Fin n → ℝ) → ℝ}, (∀ i, Continuous (k i)) →
      ∀ {P : Space T → Prop}, (∀ x, P x → ∀ i ∈ I, x.1 i < 1) →
        Continuous fun x : {x : Space T // P x} => scaleCorners T I k x.1 := by
    intro k hkc P hP
    refine (continuousOn_scaleCorners (s := {x | P x}) hkc hP fun x hx => ?_).comp_continuous
      continuous_subtype_val fun x => x.2
    rcases corners_cases hI x (k := k) with ⟨h, -⟩ | ⟨i, hi, -, h, -⟩ <;> rw [h]
    exacts [one_pos, hP x hx i hi]
  let e : {x : Space T // ∀ i ∈ I, x.1 i ≤ 2 / 3} ≃ₜ
      {x : Space T // ∀ i ∈ I, x ∉ interior (vertexCell T i)} :=
    { toFun := fun x => ⟨F x, fun i hi => (hFout x i hi).1⟩
      invFun := fun x => ⟨G x, hGin x⟩
      left_inv := fun x => Subtype.ext (Subtype.ext
        (hinv (fun i y => mul_inv_cancel₀ (hk i y).1.ne') x.1 _ (hA x.1 x.2) rfl))
      right_inv := fun x => Subtype.ext (Subtype.ext
        (hinv (fun i y => inv_mul_cancel₀ (hk i y).1.ne') x.1 _ (hB' x.1 x.2) rfl))
      continuous_toFun := ((hcont hkc fun x hx i hi => (hA x hx i hi).1).subtype_mk _).subtype_mk _
      continuous_invFun := ((hcont hkc' hcut).subtype_mk _).subtype_mk _ }
  exact ⟨e, fun x i hi => (hFout x i hi).2⟩

end Canon.ChainMail

end
