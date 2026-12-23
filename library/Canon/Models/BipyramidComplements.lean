/-
The complements of the two dual spines in a bipyramid.
-/
import Canon.Models.BipyramidSpines

/-!
# The two dual spines of a bipyramid have one complement

In either triangulation of the bipyramid the dual spine consists of the points whose largest
barycentric coordinate is attained twice.  So its complement falls into five pieces, one at each
corner, each starlike from its corner.  Sliding the points along the rays from the corners gives a
homeomorphism of the complement of one spine onto that of the other which fixes the boundary of
the bipyramid: the move changes nothing outside the bipyramid and nothing in what surrounds the
spine.

## Main results

* `BipyramidSpines.exists_homeomorph_complements`: the homeomorphism of the complements.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex LayerCake Filter Topology

namespace BipyramidSpines

/-- The largest weight is attained twice. -/
def IsTopTwice (w : Fin 5 → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ w i = w j ∧ ∀ k, w k ≤ w i

/-- The largest weight is attained at `i` alone. -/
def IsTop (w : Fin 5 → ℝ) (i : Fin 5) : Prop :=
  ∀ j, j ≠ i → w j < w i

/-- A largest weight is attained at one corner alone unless it is attained twice. -/
theorem exists_isTop {w : Fin 5 → ℝ} (h : ¬IsTopTwice w) : ∃ i, IsTop w i := by
  obtain ⟨i, hi⟩ := Finite.exists_max w
  exact ⟨i, fun j hj => (hi j).lt_of_ne fun e => h ⟨i, j, hj.symm, e.symm, hi⟩⟩

/-- A weight largest at one corner alone is not largest twice. -/
theorem IsTop.not_isTopTwice {w : Fin 5 → ℝ} {i : Fin 5} (h : IsTop w i) : ¬IsTopTwice w := by
  rintro ⟨a, b, hab, he, ha⟩
  rcases eq_or_ne a i with rfl | hai
  · exact (h b hab.symm).ne he.symm
  · exact (h a hai).not_ge (ha i)

/-- The corner of the largest weight is unique. -/
theorem IsTop.eq {w : Fin 5 → ℝ} {i j : Fin 5} (h : IsTop w i) (h' : IsTop w j) : i = j :=
  by_contra fun hij => (h j (Ne.symm hij)).not_gt (h' i hij)

/-- The largest of the weights is positive. -/
theorem IsTop.pos {w : Fin 5 → ℝ} {i : Fin 5} (h : IsTop w i) (hw : IsWeight w) : 0 < w i := by
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
  exact (hw.1 j).trans_lt (h j hj)

/-- On the bipyramid the first coordinates are weights of the point. -/
theorem isWeight_twoCoords {v : Fin 3 → ℝ} (hv : v ∈ model.solid) :
    InTwo (twoCoords v) ∧ combine (twoCoords v) = v := by
  rw [solid_eq, mem_ofPred_eq, gauge_le_iff] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
  · fin_cases i <;> simp [twoCoords] <;> linarith
  · simp [twoCoords, Fin.sum_univ_five]
    rcases le_total 0 (v 2) with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos] <;> ring
  · rcases le_total 0 (v 2) with h | h
    · exact Or.inr (by simp [twoCoords, h])
    · exact Or.inl (by simp [twoCoords, h])
  · rw [combine_eq]
    funext j
    fin_cases j <;> simp [twoCoords]

/-- On the bipyramid the second coordinates are weights of the point. -/
theorem isWeight_threeCoords {v : Fin 3 → ℝ} (hv : v ∈ model.solid) :
    InThree (threeCoords v) ∧ combine (threeCoords v) = v := by
  rw [solid_eq, mem_ofPred_eq, gauge] at hv
  have hd : 0 ≤ dCoord v := le_max_left _ _
  have hd0 : -v 0 ≤ dCoord v := (le_max_left _ _).trans (le_max_right _ _)
  have hd1 : -v 1 ≤ dCoord v := (le_max_right _ _).trans (le_max_right _ _)
  have := le_abs_self (v 2)
  have := neg_le_abs (v 2)
  refine ⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
  · fin_cases i <;> simp [threeCoords] <;> linarith
  · simp [threeCoords, Fin.sum_univ_five]; ring
  · have h : dCoord v = 0 ∨ dCoord v = -v 0 ∨ dCoord v = -v 1 := by
      rcases max_choice (0 : ℝ) (max (-v 0) (-v 1)) with h | h
      · exact Or.inl h
      · rcases max_choice (-v 0) (-v 1) with h' | h'
        exacts [Or.inr (Or.inl (h.trans h')), Or.inr (Or.inr (h.trans h'))]
    rcases h with h | h | h
    exacts [Or.inr (Or.inr (by simp [threeCoords, h])), Or.inl (by simp [threeCoords, h]),
      Or.inr (Or.inl (by simp [threeCoords, h]))]
  · rw [combine_eq]
    funext j
    fin_cases j <;> simp [threeCoords] <;> ring

/-- A combination with weights lies in the bipyramid. -/
theorem combine_mem_solid {w : Fin 5 → ℝ} (hw : IsWeight w) : combine w ∈ model.solid := by
  rw [Bipyramid.solid, range_pts]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
    fun i _ => subset_convexHull ℝ _ (mem_range_self i)

/-- A weight on one tetrahedron whose largest value is attained twice gives a point of its
butterfly. -/
theorem combine_mem_butterfly (e : Fin 4 → Fin 5) (he : Function.Injective e) {w : Fin 5 → ℝ}
    (hw : IsWeight w) (hs : ∀ x, (∀ i, e i ≠ x) → w x = 0) (ht : IsTopTwice w) :
    combine w ∈ butterfly (fun i => pts (e i)) := by
  obtain ⟨x, y, hxy, hxy', hmax⟩ := ht
  have hpos : 0 < w x := by
    by_contra h
    have : ∀ k, w k = 0 := fun k => le_antisymm ((hmax k).trans (not_lt.1 h)) (hw.1 k)
    simpa [this] using hw.2
  obtain ⟨i, rfl⟩ : ∃ i, e i = x := by_contra fun h => hpos.ne' (hs x (not_exists.1 h))
  obtain ⟨j, rfl⟩ : ∃ j, e j = y :=
    by_contra fun h => hpos.ne' (hxy'.trans (hs y (not_exists.1 h)))
  have hij : i ≠ j := fun h => hxy (h ▸ rfl)
  have key : ∀ i j : Fin 4, i ≠ j → ∃ k l : Fin 4, k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧
      j ≠ l ∧ ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by decide
  obtain ⟨k, l, hkl, hik, hil, hjk, hjl, huniv⟩ := key i j hij
  wlog hle : w (e l) ≤ w (e k) generalizing k l
  · exact this l k hkl.symm hil hik hjl hjk
      (by rw [← huniv]; ext a; simp [or_comm]) (le_of_not_ge hle)
  have sum4 : ∀ {M : Type} [AddCommMonoid M] (f : Fin 4 → M),
      ∑ a, f a = f i + f j + f k + f l := fun f => by
    rw [← huniv, Finset.sum_insert (by simp [hij, hik, hil]),
      Finset.sum_insert (by simp [hjk, hjl]),
      Finset.sum_pair hkl]
    simp only [add_assoc]
  have sum5 : ∀ {M : Type} [AddCommMonoid M] (f : Fin 5 → M), (∀ x, (∀ a, e a ≠ x) → f x = 0) →
      ∑ x, f x = ∑ a, f (e a) := fun f hf => by
    refine (Finset.sum_bij_ne_zero (fun a _ _ => e a) (fun _ _ _ => Finset.mem_univ _)
      (fun a _ _ b _ _ h => he h) (fun x _ hx => ?_) fun _ _ _ => rfl).symm
    obtain ⟨a, rfl⟩ := by_contra fun h => hx (hf x (not_exists.1 h))
    exact ⟨a, Finset.mem_univ a, hx, rfl⟩
  have hsum : w (e i) + w (e j) + w (e k) + w (e l) = 1 := by
    rw [← sum4 fun a => w (e a), ← sum5 w hs, hw.2]
  set T := (1 / 4 : ℝ) • (pts (e 0) + pts (e 1) + pts (e 2) + pts (e 3)) with hT
  have hT' : T = (1 / 4 : ℝ) • (pts (e i) + pts (e j) + pts (e k) + pts (e l)) := by
    rw [hT, ← sum4 fun a => pts (e a), Fin.sum_univ_four]
  have hcomb : combine w =
      w (e i) • pts (e i) + w (e j) • pts (e j) + w (e k) • pts (e k) + w (e l) • pts (e l) := by
    rw [combine, sum5 _ fun x hx => by rw [hs x hx, zero_smul], sum4 fun a => w (e a) • pts (e a)]
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨⟨hij, hik, hjk⟩, ?_⟩⟩⟩⟩
  let c : Fin 3 → ℝ := ![4 * w (e l), 3 * (w (e k) - w (e l)), 2 * (w (e i) - w (e k))]
  let z : Fin 3 → Fin 3 → ℝ := ![T, (1 / 3 : ℝ) • (pts (e i) + pts (e j) + pts (e k)),
    (1 / 2 : ℝ) • (pts (e i) + pts (e j))]
  have hmem := (convex_convexHull ℝ (range z)).sum_mem (t := Finset.univ) (w := c) (z := z)
    (fun a _ => by
      have := hw.1 (e l)
      have := hmax (e k)
      fin_cases a <;> simp [c] <;> linarith)
    (by simp [c, Fin.sum_univ_three]; linarith) fun a _ => subset_convexHull ℝ _ (mem_range_self a)
  have hr : range z = {T, (1 / 3 : ℝ) • (pts (e i) + pts (e j) + pts (e k)),
      (1 / 2 : ℝ) • (pts (e i) + pts (e j))} := by
    ext a
    simp [z, eq_comm]
    tauto
  rw [hr] at hmem
  convert hmem using 1
  rw [hcomb, Fin.sum_univ_three,
    show z 0 = T from rfl, show z 1 = (1 / 3 : ℝ) • (pts (e i) + pts (e j) + pts (e k)) from rfl,
    show z 2 = (1 / 2 : ℝ) • (pts (e i) + pts (e j)) from rfl,
    show c 0 = 4 * w (e l) from rfl, show c 1 = 3 * (w (e k) - w (e l)) from rfl,
    show c 2 = 2 * (w (e i) - w (e k)) from rfl, hT', ← hxy']
  module

/-- In a piece whose chains start at pairs, the largest layer sum is attained twice. -/
theorem isTopTwice_layerSum {Fs : Finset (Finset (Finset (Fin 5)))} {Ts : Finset (Finset (Fin 5))}
    (hFs : IsAdmissible Fs Ts) (hpair : ∀ F ∈ Fs, ∃ a b, a ≠ b ∧ ∀ S ∈ F, a ∈ S ∧ b ∈ S)
    {y : Finset (Fin 5) →₀ ℝ} (hy : y ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) :
    IsTopTwice (layerSum (weight y)) := by
  obtain ⟨F, hF, -, -, hsupp⟩ := exists_face_of_mem_space hy
  obtain ⟨a, b, hab, hmem⟩ := hpair F hF
  have h0 := (isChainWeight_weight hFs hy).nonneg
  have full : ∀ x, (∀ S ∈ F, x ∈ S) → layerSum (weight y) x = ∑ S, weight y S := fun x hx => by
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hx S (hsupp S (left_ne_zero_of_mul (Ne.symm hne))))
  refine ⟨a, b, hab, by rw [full a fun S hS => (hmem S hS).1, full b fun S hS => (hmem S hS).2],
    fun k => ?_⟩
  rw [full a fun S hS => (hmem S hS).1]
  refine Finset.sum_le_sum fun S _ => ?_
  split_ifs
  exacts [le_rfl, h0 S]

/-- The triangles of a butterfly start at an edge. -/
theorem exists_pair_butterflyFs {e : Fin 4 → Fin 5} (he : Function.Injective e)
    {F : Finset (Finset (Fin 5))} (hF : F ∈ butterflyFs e) :
    ∃ a b, a ≠ b ∧ ∀ S ∈ F, a ∈ S ∧ b ∈ S := by
  obtain ⟨i, j, k, ⟨hij, -, -⟩, rfl⟩ := mem_butterflyFs.1 hF
  refine ⟨e i, e j, he.ne hij, fun S hS => ?_⟩
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl <;> simp

/-- The triangles of the first piece start at edges. -/
theorem exists_pair_twoFs (F : Finset (Finset (Fin 5))) (hF : F ∈ twoFs) :
    ∃ a b, a ≠ b ∧ ∀ S ∈ F, a ∈ S ∧ b ∈ S := by
  obtain ⟨e, he, hF⟩ := Finset.mem_biUnion.1 hF
  refine exists_pair_butterflyFs ?_ hF
  simp only [twoLabels, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> decide

/-- The triangles of the second piece start at edges. -/
theorem exists_pair_threeFs (F : Finset (Finset (Fin 5))) (hF : F ∈ threeFs) :
    ∃ a b, a ≠ b ∧ ∀ S ∈ F, a ∈ S ∧ b ∈ S := by
  obtain ⟨e, he, hF⟩ := Finset.mem_biUnion.1 hF
  refine exists_pair_butterflyFs ?_ hF
  simp only [threeLabels, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> decide

/-- The dual spine of the two tetrahedra is where the largest coordinate is attained twice. -/
theorem mem_dualTwo_iff {v : Fin 3 → ℝ} (hv : v ∈ model.solid) :
    v ∈ model.dualTwo ↔ IsTopTwice (twoCoords v) := by
  obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_twoCoords hv
  constructor
  · classical
    rw [← space_two, two, piece, space_imageOfInjOn]
    rintro ⟨y, hy, rfl⟩
    rw [toPoint_eq, twoCoords_combine (inTwo_layerSum isAdmissible_twoFs hy)]
    exact isTopTwice_layerSum isAdmissible_twoFs exists_pair_twoFs hy
  · intro ht
    rcases hz with h | h
    · refine Or.inr ?_
      have := combine_mem_butterfly ![4, 0, 1, 2] (by decide) hw (fun x hx => ?_) ht
      · rw [hc] at this
        convert this using 2
        funext i; fin_cases i <;> rfl
      · obtain rfl : x = 3 := by revert hx; revert x; decide
        exact h
    · refine Or.inl ?_
      have := combine_mem_butterfly ![3, 0, 1, 2] (by decide) hw (fun x hx => ?_) ht
      · rw [hc] at this
        convert this using 2
        funext i; fin_cases i <;> rfl
      · obtain rfl : x = 4 := by revert hx; revert x; decide
        exact h

/-- The dual spine of the three tetrahedra is where the largest coordinate is attained twice. -/
theorem mem_dualThree_iff {v : Fin 3 → ℝ} (hv : v ∈ model.solid) :
    v ∈ model.dualThree ↔ IsTopTwice (threeCoords v) := by
  obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_threeCoords hv
  constructor
  · classical
    rw [← space_three, three, piece, space_imageOfInjOn]
    rintro ⟨y, hy, rfl⟩
    rw [toPoint_eq, threeCoords_combine (inThree_layerSum isAdmissible_threeFs hy)]
    exact isTopTwice_layerSum isAdmissible_threeFs exists_pair_threeFs hy
  · intro ht
    rcases hz with h | h | h
    · refine Or.inl (Or.inr ?_)
      have := combine_mem_butterfly ![3, 4, 1, 2] (by decide) hw (fun x hx => ?_) ht
      · rw [hc] at this
        convert this using 2
        funext i; fin_cases i <;> rfl
      · obtain rfl : x = 0 := by revert hx; revert x; decide
        exact h
    · refine Or.inr ?_
      have := combine_mem_butterfly ![3, 4, 2, 0] (by decide) hw (fun x hx => ?_) ht
      · rw [hc] at this
        convert this using 2
        funext i; fin_cases i <;> rfl
      · obtain rfl : x = 1 := by revert hx; revert x; decide
        exact h
    · refine Or.inl (Or.inl ?_)
      have := combine_mem_butterfly ![3, 4, 0, 1] (by decide) hw (fun x hx => ?_) ht
      · rw [hc] at this
        convert this using 2
        funext i; fin_cases i <;> rfl
      · obtain rfl : x = 2 := by revert hx; revert x; decide
        exact h

/-! ### Sliding along the rays from the corners -/

/-- The largest weight away from `i`. -/
def offMax (i : Fin 5) (w : Fin 5 → ℝ) : ℝ :=
  (Finset.univ.erase i).sup' ⟨i + 1, Finset.mem_erase.2 ⟨by simp, Finset.mem_univ _⟩⟩ w

/-- Another weight is at most the largest other one. -/
theorem le_offMax {i j : Fin 5} (h : j ≠ i) (w : Fin 5 → ℝ) : w j ≤ offMax i w :=
  Finset.le_sup' w (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)

/-- The largest other weight is attained. -/
theorem exists_offMax (i : Fin 5) (w : Fin 5 → ℝ) : ∃ j, j ≠ i ∧ offMax i w = w j := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup'
    ⟨i + 1, Finset.mem_erase.2 ⟨by simp, Finset.mem_univ _⟩⟩ (s := Finset.univ.erase i) w
  exact ⟨j, (Finset.mem_erase.1 hj).1, he⟩

/-- The largest other weight is nonnegative. -/
theorem offMax_nonneg {i : Fin 5} {w : Fin 5 → ℝ} (hw : IsWeight w) : 0 ≤ offMax i w := by
  obtain ⟨j, -, he⟩ := exists_offMax i w
  exact he ▸ hw.1 j

/-- The largest other weight is continuous. -/
theorem continuous_offMax (i : Fin 5) : Continuous (offMax i) :=
  Continuous.finset_sup'_apply _ fun j _ => continuous_apply j

/-- Only the corner has all other weights zero. -/
theorem eq_single_of_offMax_eq_zero {i : Fin 5} {w : Fin 5 → ℝ} (hw : IsWeight w)
    (h : offMax i w = 0) : w = Pi.single i 1 := by
  have hz : ∀ j, j ≠ i → w j = 0 := fun j hj =>
    le_antisymm ((le_offMax hj w).trans h.le) (hw.1 j)
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same, ← hw.2, Fintype.sum_eq_single j hz]
  · rw [Pi.single_eq_of_ne hj, hz j hj]

/-- Barycentric coordinates on the bipyramid in one of its triangulations. -/
structure Chart where
  /-- The coordinates. -/
  coord : (Fin 3 → ℝ) → Fin 5 → ℝ
  /-- The weights that occur. -/
  dom : (Fin 5 → ℝ) → Prop
  continuous : Continuous coord
  spec : ∀ v ∈ model.solid, dom (coord v) ∧ combine (coord v) = v
  coord_combine : ∀ w, dom w → coord (combine w) = w
  isWeight : ∀ w, dom w → IsWeight w
  of_support : ∀ w w', dom w → IsWeight w' → (∀ j, w j = 0 → w' j = 0) → dom w'

/-- The triangulation by two tetrahedra. -/
def twoChart : Chart where
  coord := twoCoords
  dom := InTwo
  continuous := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [twoCoords] <;> fun_prop
  spec _ hv := isWeight_twoCoords hv
  coord_combine _ h := twoCoords_combine h
  isWeight _ h := h.1
  of_support _ _ h hw' hz := ⟨hw', h.2.imp (hz _) (hz _)⟩

/-- The triangulation by three tetrahedra. -/
def threeChart : Chart where
  coord := threeCoords
  dom := InThree
  continuous := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [threeCoords, dCoord] <;> fun_prop
  spec _ hv := isWeight_threeCoords hv
  coord_combine _ h := threeCoords_combine h
  isWeight _ h := h.1
  of_support _ _ h hw' hz := ⟨hw', h.2.imp (hz _) (Or.imp (hz _) (hz _))⟩

/-- A corner with the largest coordinate in one chart has positive coordinate in the other. -/
theorem pos_three_of_isTop_two {v : Fin 3 → ℝ} (hv : v ∈ model.solid) {i : Fin 5}
    (h : IsTop (twoCoords v) i) : 0 < threeCoords v i := by
  obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_twoCoords hv
  have hd : dCoord v =
      twoCoords v 2 - min (twoCoords v 0) (min (twoCoords v 1) (twoCoords v 2)) := by
    rw [← dCoord_combine, hc]
  have h0 : v 0 = twoCoords v 0 - twoCoords v 2 := by simp [twoCoords]
  have h1 : v 1 = twoCoords v 1 - twoCoords v 2 := by simp [twoCoords]
  have h2 : v 2 = twoCoords v 3 - twoCoords v 4 := by
    rcases le_total 0 (v 2) with h' | h' <;> simp [twoCoords, h']
  have hs := hw.2
  simp only [Fin.sum_univ_five] at hs
  set m := min (twoCoords v 0) (min (twoCoords v 1) (twoCoords v 2))
  have := min_le_left (twoCoords v 0) (min (twoCoords v 1) (twoCoords v 2))
  have := (min_le_right (twoCoords v 0) _).trans (min_le_left (twoCoords v 1) (twoCoords v 2))
  have := (min_le_right (twoCoords v 0) _).trans (min_le_right (twoCoords v 1) (twoCoords v 2))
  have := hw.1 3
  have := hw.1 4
  have : 0 ≤ m := le_min (hw.1 0) (le_min (hw.1 1) (hw.1 2))
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at h ⊢
  · have := h 1 (by decide); simp [threeCoords]; linarith
  · have := h 0 (by decide); simp [threeCoords]; linarith
  · have := h 0 (by decide); simp [threeCoords]; linarith
  · have := h 4 (by decide)
    rcases hz with hz | hz <;> simp [threeCoords] <;> linarith
  · have := h 3 (by decide)
    rcases hz with hz | hz <;> simp [threeCoords] <;> linarith

/-- A corner with the largest coordinate in one chart has positive coordinate in the other. -/
theorem pos_two_of_isTop_three {v : Fin 3 → ℝ} (hv : v ∈ model.solid) {i : Fin 5}
    (h : IsTop (threeCoords v) i) : 0 < twoCoords v i := by
  obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_threeCoords hv
  have h0 : v 0 = threeCoords v 0 - threeCoords v 2 := by simp [threeCoords]
  have h1 : v 1 = threeCoords v 1 - threeCoords v 2 := by simp [threeCoords]
  have h2 : v 2 = threeCoords v 3 - threeCoords v 4 := by simp [threeCoords]; ring
  have hs := hw.2
  simp only [Fin.sum_univ_five] at hs
  have := hw.1 0
  have := hw.1 1
  have := hw.1 2
  have := hw.1 3
  have := hw.1 4
  have hp := h.pos hw
  rcases le_total 0 (v 2) with h' | h'
  · fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at h hp ⊢
    · simp [twoCoords, abs_of_nonneg h']; linarith
    · simp [twoCoords, abs_of_nonneg h']; linarith
    · simp [twoCoords, abs_of_nonneg h']; linarith
    · have := h 4 (by decide); simp [twoCoords]; linarith
    · have := h 3 (by decide); linarith
  · fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at h hp ⊢
    · simp [twoCoords, abs_of_nonpos h']; linarith
    · simp [twoCoords, abs_of_nonpos h']; linarith
    · simp [twoCoords, abs_of_nonpos h']; linarith
    · have := h 4 (by decide); linarith
    · have := h 3 (by decide); simp [twoCoords]; linarith

/-- What is needed of two charts to slide one complement to the other. -/
def Compatible (C D : Chart) : Prop :=
  ∀ v ∈ model.solid, ∀ i, IsTop (C.coord v) i → 0 < D.coord v i

variable (C D : Chart)

/-- The ratio of the largest other coordinate to the coordinate `i`. -/
def ratio (i : Fin 5) (v : Fin 3 → ℝ) : ℝ :=
  offMax i (C.coord v) / C.coord v i

/-- The unnormalised weights of the image of a point: `1` at the corner, elsewhere proportional to
the coordinates in the other chart, with the same ratio. -/
def slideWeight (i : Fin 5) (v : Fin 3 → ℝ) (j : Fin 5) : ℝ :=
  if j = i then 1 else ratio C i v * (D.coord v j / offMax i (D.coord v))

/-- The image of a point in the piece of the corner `i`. -/
def slide (i : Fin 5) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  combine fun j => slideWeight C D i v j / ∑ k, slideWeight C D i v k

variable {C D} {i : Fin 5} {v : Fin 3 → ℝ}

/-- The ratio is nonnegative. -/
theorem ratio_nonneg (hv : v ∈ model.solid) : 0 ≤ ratio C i v :=
  div_nonneg (offMax_nonneg (C.isWeight _ (C.spec v hv).1))
    ((C.isWeight _ (C.spec v hv).1).1 i)

/-- In the piece of a corner the ratio is below `1`. -/
theorem ratio_lt_one (hv : v ∈ model.solid) (h : IsTop (C.coord v) i) : ratio C i v < 1 := by
  obtain ⟨j, hj, he⟩ := exists_offMax i (C.coord v)
  rw [ratio, div_lt_one (h.pos (C.isWeight _ (C.spec v hv).1)), he]
  exact h j hj

/-- Away from the corner the new weights lie between `0` and the ratio. -/
theorem slideWeight_mem (hv : v ∈ model.solid) (j : Fin 5) (hj : j ≠ i) :
    0 ≤ slideWeight C D i v j ∧ slideWeight C D i v j ≤ ratio C i v := by
  have hD := D.isWeight _ (D.spec v hv).1
  rw [slideWeight, if_neg hj]
  refine ⟨mul_nonneg (ratio_nonneg hv) (div_nonneg (hD.1 j) (offMax_nonneg hD)),
    mul_le_of_le_one_right (ratio_nonneg hv) ?_⟩
  exact div_le_one_of_le₀ (le_offMax hj _) (offMax_nonneg hD)

/-- The new weights have sum at least `1`. -/
theorem one_le_sum_slideWeight (hv : v ∈ model.solid) : 1 ≤ ∑ k, slideWeight C D i v k := by
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := slideWeight C D i v)
    (fun k _ => ?_) (Finset.mem_univ i))
  · simp [slideWeight]
  · rcases eq_or_ne k i with rfl | hk
    · simp [slideWeight]
    · exact (slideWeight_mem hv k hk).1

/-- The offMax of both charts vanishes only at the corner. -/
theorem offMax_eq_zero_iff (hv : v ∈ model.solid) (h : IsTop (C.coord v) i) :
    offMax i (D.coord v) = 0 → offMax i (C.coord v) = 0 := fun h0 => by
  obtain ⟨hC, hc⟩ := C.spec v hv
  obtain ⟨hD, hd⟩ := D.spec v hv
  have hsingle : C.dom (Pi.single i 1) :=
    C.of_support _ _ hC ⟨fun j => Pi.single_apply i (1 : ℝ) j ▸ by split_ifs <;> norm_num, by simp⟩
      fun j hj => Pi.single_eq_of_ne (fun e => by subst e; exact (h.pos (C.isWeight _ hC)).ne' hj) _
  have : C.coord v = Pi.single i 1 := by
    rw [← C.coord_combine _ hsingle, ← eq_single_of_offMax_eq_zero (D.isWeight _ hD) h0, hd]
  obtain ⟨j, hj, he⟩ := exists_offMax i (C.coord v)
  rw [he, this, Pi.single_eq_of_ne hj]

/-- The image point: its coordinates in the two charts. -/
theorem slide_spec (hCD : Compatible C D) (hDC : Compatible D C) (hv : v ∈ model.solid)
    (h : IsTop (C.coord v) i) :
    slide C D i v ∈ model.solid ∧ IsTop (D.coord (slide C D i v)) i ∧
      slide D C i (slide C D i v) = v := by
  obtain ⟨hC, hc⟩ := C.spec v hv
  obtain ⟨hD, hd⟩ := D.spec v hv
  set S := ∑ k, slideWeight C D i v k with hS
  have hS1 : 1 ≤ S := one_le_sum_slideWeight hv
  set z' := fun j => slideWeight C D i v j / S with hz'
  have hz'w : IsWeight z' := by
    refine ⟨fun j => div_nonneg ?_ (zero_le_one.trans hS1), ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simp [slideWeight]
      · exact (slideWeight_mem hv j hj).1
    · rw [hz', ← Finset.sum_div, div_self (by linarith)]
  have hDpos := hCD v hv i h
  have hsupp : ∀ j, D.coord v j = 0 → z' j = 0 := fun j hj => by
    rcases eq_or_ne j i with rfl | hji
    · exact absurd hj hDpos.ne'
    · simp [hz', slideWeight, hji, hj]
  have hz'D : D.dom z' := D.of_support _ _ hD hz'w hsupp
  have hcoordD : D.coord (slide C D i v) = z' := D.coord_combine _ hz'D
  have hsolid : slide C D i v ∈ model.solid := combine_mem_solid hz'w
  have htop : IsTop z' i := fun j hj => by
    refine div_lt_div_of_pos_right ?_ (by linarith)
    rw [show slideWeight C D i v i = 1 from if_pos rfl]
    exact (slideWeight_mem hv j hj).2.trans_lt (ratio_lt_one hv h)
  refine ⟨hsolid, hcoordD ▸ htop, ?_⟩
  rcases (offMax_nonneg (i := i) (D.isWeight _ hD)).lt_or_eq with hm | hm
  swap
  · -- the corner itself
    have hm' := offMax_eq_zero_iff hv h hm.symm
    have hvc : v = combine (Pi.single i 1) := by
      rw [← eq_single_of_offMax_eq_zero (C.isWeight _ hC) hm', hc]
    have hz1 : z' = Pi.single i 1 := by
      funext j
      have hS' : S = 1 := by
        rw [hS, Fintype.sum_eq_single i fun k hk => by simp [slideWeight, hk, ratio, hm']]
        simp [slideWeight]
      rcases eq_or_ne j i with hj | hj
      · simp [hz', slideWeight, hS', hj]
      · simp [hz', slideWeight, ratio, hm', hS', hj]
    have hfix : slide C D i v = v := by
      change combine z' = v
      rw [hz1, ← hvc]
    rw [hfix]
    have hs0 : ∀ j, j ≠ i → slideWeight D C i v j = 0 := fun j hj => by
      simp [slideWeight, hj, ratio, ← hm]
    conv_rhs => rw [hvc]
    refine congrArg combine (funext fun j => ?_)
    rw [Fintype.sum_eq_single i hs0]
    rcases eq_or_ne j i with rfl | hj
    · simp [slideWeight]
    · simp [slideWeight, hj, ratio, ← hm]
  have hCi := h.pos (C.isWeight _ hC)
  have hm0 : 0 < offMax i (C.coord v) := by
    refine (offMax_nonneg (C.isWeight _ hC)).lt_of_ne fun e => hm.ne ?_
    have hsingle : D.dom (Pi.single i 1) := D.of_support _ _ hD
      ⟨fun j => Pi.single_apply i (1 : ℝ) j ▸ by split_ifs <;> norm_num, by simp⟩
      fun j hj => Pi.single_eq_of_ne (fun e' => by subst e'; exact hDpos.ne' hj) _
    obtain ⟨j, hj, hje⟩ := exists_offMax i (D.coord v)
    rw [hje, ← hc, eq_single_of_offMax_eq_zero (C.isWeight _ hC) e.symm, D.coord_combine _ hsingle,
      Pi.single_eq_of_ne hj]
  set l := ratio C i v / (offMax i (D.coord v) * S) with hl
  have hlpos : 0 < l := div_pos (div_pos hm0 hCi) (mul_pos hm (by linarith))
  have hz'eq : ∀ j, z' j = (1 - l) * (Pi.single i 1 : Fin 5 → ℝ) j + l * D.coord v j := fun j => by
    rcases eq_or_ne j i with hji | hj
    · rw [hji]
      have hsum : S = 1 + ratio C i v / offMax i (D.coord v) * (1 - D.coord v i) := by
        rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [slideWeight, if_true]
        rw [show (1 : ℝ) - D.coord v i = ∑ k ∈ Finset.univ.erase i, D.coord v k by
          rw [← (D.isWeight _ hD).2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring,
          Finset.mul_sum]
        refine congrArg (1 + ·) (Finset.sum_congr rfl fun k hk => ?_)
        rw [if_neg (Finset.mem_erase.1 hk).1]
        ring
      have hlS : l * S = ratio C i v / offMax i (D.coord v) := by rw [hl]; field_simp
      simp only [hz', slideWeight, if_true, Pi.single_eq_same, mul_one]
      rw [div_eq_iff (by linarith : S ≠ 0)]
      linear_combination (1 - D.coord v i) * hlS - hsum
    · simp only [hz', slideWeight, hj, if_false, Pi.single_eq_of_ne hj, hl]
      field_simp
      ring
  set z := fun j => (1 - l) * (Pi.single i 1 : Fin 5 → ℝ) j + l * C.coord v j with hz
  have hlin : ∀ a b : Fin 5 → ℝ, combine (fun j => (1 - l) * a j + l * b j) =
      (1 - l) • combine a + l • combine b := fun a b => by
    simp only [combine, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hcz : combine z = slide C D i v := by
    rw [show slide C D i v = combine z' from rfl, hz, hlin, hc, funext hz'eq, hlin, hd]
  have hcoordC : C.coord (slide C D i v) = z := by
    obtain ⟨hy, hy'⟩ := C.spec _ hsolid
    have hyi := hDC _ hsolid i (hcoordD ▸ htop)
    set y := C.coord (slide C D i v) with hydef
    rcases le_total l 1 with hl1 | hl1
    · have hzw : IsWeight z := by
        refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.2 hl1) ?_)
          (mul_nonneg hlpos.le ((C.isWeight _ hC).1 j)), ?_⟩
        · rw [Pi.single_apply]; split_ifs <;> norm_num
        · simp [hz, Finset.sum_add_distrib, ← Finset.mul_sum, (C.isWeight _ hC).2]
      have hzC : C.dom z := C.of_support _ _ hC hzw fun j hj => by
        have : j ≠ i := fun e => hCi.ne' (e ▸ hj)
        simp [hz, this, hj]
      rw [hydef, ← hcz, C.coord_combine _ hzC]
    · set t := fun j => (1 - l⁻¹) * (Pi.single i 1 : Fin 5 → ℝ) j + l⁻¹ * y j with ht
      have hl' : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
      have htw : IsWeight t := by
        refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.2 hl') ?_)
          (mul_nonneg (inv_nonneg.2 hlpos.le) ((C.isWeight _ hy).1 j)), ?_⟩
        · rw [Pi.single_apply]; split_ifs <;> norm_num
        · simp [ht, Finset.sum_add_distrib, ← Finset.mul_sum, (C.isWeight _ hy).2]
      have htC : C.dom t := C.of_support _ _ hy htw fun j hj => by
        have : j ≠ i := fun e => hyi.ne' (e ▸ hj)
        simp [ht, this, hj]
      have hct : combine t = v := by
        have e1 : combine t = (1 - l⁻¹) • combine (Pi.single i 1) + l⁻¹ • combine y := by
          simp only [combine, ht, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        rw [e1, hy', ← hcz, hz, hlin, hc]
        have := hlpos.ne'
        match_scalars <;> field_simp <;> ring
      have : C.coord v = t := by rw [← hct, C.coord_combine _ htC]
      funext j
      simp only [hz, this, ht]
      field_simp
      ring
  have hmz' : offMax i z' = ratio C i v / S := by
    have hle : ∀ j, j ≠ i → z' j ≤ ratio C i v / S := fun j hj =>
      div_le_div_of_nonneg_right (slideWeight_mem hv j hj).2 (by linarith)
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, he⟩ := exists_offMax i z'
      exact he ▸ hle j hj
    · obtain ⟨j, hj, he⟩ := exists_offMax i (D.coord v)
      refine le_trans (le_of_eq ?_) (le_offMax hj z')
      simp [hz', slideWeight, hj, ← he, hm.ne']
  have hmz : offMax i z = l * offMax i (C.coord v) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, he⟩ := exists_offMax i z
      rw [he]
      simpa [hz, hj] using mul_le_mul_of_nonneg_left (le_offMax hj (C.coord v)) hlpos.le
    · obtain ⟨j, hj, he⟩ := exists_offMax i (C.coord v)
      refine le_trans (le_of_eq ?_) (le_offMax hj z)
      simp [hz, hj, he]
  have hback : ∀ j, slideWeight D C i (slide C D i v) j = C.coord v j / C.coord v i := fun j => by
    rw [slideWeight]
    rcases eq_or_ne j i with rfl | hj
    · rw [if_pos rfl, div_self hCi.ne']
    · rw [if_neg hj, ratio, hcoordD, hcoordC, hmz', hmz]
      simp only [hz', hz, slideWeight, if_true, Pi.single_eq_of_ne hj, mul_zero, zero_add]
      rw [ratio]
      field_simp
  conv_rhs => rw [← hc]
  refine congrArg combine (funext fun j => ?_)
  simp only [hback, ← Finset.sum_div, (C.isWeight _ hC).2]
  field_simp

/-- On the boundary nothing slides. -/
theorem slide_of_coord_eq (hv : v ∈ model.solid) (h : IsTop (C.coord v) i)
    (he : D.coord v = C.coord v) : slide C D i v = v := by
  obtain ⟨hC, hc⟩ := C.spec v hv
  have hCi := h.pos (C.isWeight _ hC)
  have hw : ∀ j, slideWeight C D i v j = C.coord v j / C.coord v i := fun j => by
    rw [slideWeight]
    rcases eq_or_ne j i with rfl | hj
    · rw [if_pos rfl, div_self hCi.ne']
    · rw [if_neg hj, he, ratio]
      rcases eq_or_ne (offMax i (C.coord v)) 0 with h0 | h0
      · have : C.coord v j = 0 :=
          le_antisymm (h0 ▸ le_offMax hj _) ((C.isWeight _ hC).1 j)
        simp [this]
      · field_simp
  conv_rhs => rw [← hc]
  refine congrArg combine (funext fun j => ?_)
  simp only [hw, ← Finset.sum_div, (C.isWeight _ hC).2]
  field_simp

/-- The slide is continuous on the piece of a corner. -/
theorem continuousOn_slide :
    ContinuousOn (slide C D i) {v ∈ model.solid | IsTop (C.coord v) i} := by
  have hc : Continuous combine := by
    unfold combine
    fun_prop
  have hC : ∀ j, Continuous fun v => C.coord v j := fun j => (continuous_apply j).comp C.continuous
  have hD : ∀ j, Continuous fun v => D.coord v j := fun j => (continuous_apply j).comp D.continuous
  have hρ : ContinuousOn (ratio C i) {v ∈ model.solid | IsTop (C.coord v) i} :=
    (((continuous_offMax i).comp C.continuous).continuousOn).div (hC i).continuousOn
      fun v hv => (hv.2.pos (C.isWeight _ (C.spec v hv.1).1)).ne'
  have hw : ∀ j, ContinuousOn (fun v => slideWeight C D i v j)
      {v ∈ model.solid | IsTop (C.coord v) i} := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp only [slideWeight, if_true]; exact continuousOn_const
    intro v hv
    by_cases h0 : offMax i (D.coord v) = 0
    · have hr : ratio C i v = 0 := by simp [ratio, offMax_eq_zero_iff hv.1 hv.2 h0]
      have hv0 : slideWeight C D i v j = 0 := by simp [slideWeight, hj, hr]
      rw [ContinuousWithinAt, hv0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hr ▸ (hρ v hv).tendsto) ?_ ?_ <;>
        filter_upwards [self_mem_nhdsWithin] with x hx
      exacts [(slideWeight_mem hx.1 j hj).1, (slideWeight_mem hx.1 j hj).2]
    · simp only [slideWeight, if_neg hj]
      exact (hρ v hv).mul (((hD j).continuousWithinAt).div
        (((continuous_offMax i).comp D.continuous).continuousWithinAt) h0)
  refine hc.comp_continuousOn (continuousOn_pi.2 fun j => ?_)
  exact (hw j).div (continuousOn_finsetSum _ fun k _ => hw k)
    fun v hv => (zero_lt_one.trans_le (one_le_sum_slideWeight hv.1)).ne'

/-- The complement of the dual spine read in a chart. -/
def complement (C : Chart) : Set (Fin 3 → ℝ) :=
  {v ∈ model.solid | ¬IsTopTwice (C.coord v)}

/-- The corner of a point of a complement. -/
def corner (v : complement C) : Fin 5 :=
  (exists_isTop v.2.2).choose

/-- The corner of a point has the largest coordinate. -/
theorem isTop_corner (v : complement C) : IsTop (C.coord v) (corner v) :=
  (exists_isTop v.2.2).choose_spec

/-- The slide on the complement. -/
def slideMap (hCD : Compatible C D) (hDC : Compatible D C) (v : complement C) : complement D :=
  ⟨slide C D (corner v) v, (slide_spec hCD hDC v.2.1 (isTop_corner v)).1,
    (slide_spec hCD hDC v.2.1 (isTop_corner v)).2.1.not_isTopTwice⟩

/-- The slide is continuous on the complement. -/
theorem continuous_slideMap (hCD : Compatible C D) (hDC : Compatible D C) :
    Continuous (slideMap hCD hDC) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun v => ?_) _
  have hopen : IsOpen {x : complement C | IsTop (C.coord x) (corner v)} := by
    simp only [IsTop, ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt (((continuous_apply j).comp C.continuous).comp continuous_subtype_val)
      (((continuous_apply (corner v)).comp C.continuous).comp continuous_subtype_val)
  have heq : (fun x : complement C => slide C D (corner x) x) =ᶠ[𝓝 v]
      fun x : complement C => slide C D (corner v) x := by
    filter_upwards [hopen.mem_nhds (isTop_corner v)] with x hx
    rw [(isTop_corner x).eq hx]
  refine ContinuousAt.congr ?_ heq.symm
  refine ((continuousOn_slide.comp continuous_subtype_val.continuousOn fun x hx =>
    ⟨x.2.1, hx⟩).continuousAt (hopen.mem_nhds (isTop_corner v)))

/-- Sliding back undoes the slide. -/
theorem slideMap_slideMap (hCD : Compatible C D) (hDC : Compatible D C) (v : complement C) :
    slideMap hDC hCD (slideMap hCD hDC v) = v := by
  obtain ⟨-, h2, h3⟩ := slide_spec hCD hDC v.2.1 (isTop_corner v)
  refine Subtype.ext ?_
  change slide D C (corner (slideMap hCD hDC v)) _ = _
  rw [(isTop_corner (slideMap hCD hDC v)).eq h2]
  exact h3

/-- The first chart is compatible with the second. -/
theorem compatible_two_three : Compatible twoChart threeChart :=
  fun _ hv _ h => pos_three_of_isTop_two hv h

/-- The second chart is compatible with the first. -/
theorem compatible_three_two : Compatible threeChart twoChart :=
  fun _ hv _ h => pos_two_of_isTop_three hv h

/-- The complement of the first spine, read in its chart. -/
theorem solid_sdiff_dualTwo : model.solid \ model.dualTwo = complement twoChart :=
  Set.ext fun _ => and_congr_right fun h => not_congr (mem_dualTwo_iff h)

/-- The complement of the second spine, read in its chart. -/
theorem solid_sdiff_dualThree : model.solid \ model.dualThree = complement threeChart :=
  Set.ext fun _ => and_congr_right fun h => not_congr (mem_dualThree_iff h)

/-- The complements of the two dual spines in the bipyramid are homeomorphic by a homeomorphism
that fixes the boundary of the bipyramid. -/
theorem exists_homeomorph_complements :
    ∃ φ : ↥(model.solid \ model.dualTwo) ≃ₜ ↥(model.solid \ model.dualThree),
      ∀ x : ↥(model.solid \ model.dualTwo), (x : Fin 3 → ℝ) ∈ frontier model.solid →
        (φ x : Fin 3 → ℝ) = x := by
  let ψ : complement twoChart ≃ₜ complement threeChart :=
    { toFun := slideMap compatible_two_three compatible_three_two
      invFun := slideMap compatible_three_two compatible_two_three
      left_inv := slideMap_slideMap _ _
      right_inv := slideMap_slideMap _ _
      continuous_toFun := continuous_slideMap _ _
      continuous_invFun := continuous_slideMap _ _ }
  refine ⟨(Homeomorph.setCongr solid_sdiff_dualTwo).trans
    (ψ.trans (Homeomorph.setCongr solid_sdiff_dualThree.symm)), fun x hx => ?_⟩
  have hv := x.2.1
  obtain ⟨hw, hc⟩ := isWeight_twoCoords hv
  have hthree : InThree (twoCoords x) := (gauge_combine_of_inTwo hw).1
    (by rw [hc]; exact (mem_frontier_solid _).1 hx)
  have he : threeCoords x = twoCoords x := by
    conv_lhs => rw [← hc]
    exact threeCoords_combine hthree
  exact slide_of_coord_eq hv (isTop_corner (C := twoChart) ⟨x, solid_sdiff_dualTwo ▸ x.2⟩) he

end BipyramidSpines

end
