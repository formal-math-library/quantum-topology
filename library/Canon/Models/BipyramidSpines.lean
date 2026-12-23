import Canon.Lemmas.Combinatorics.LayerCake
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Topology.PiecewiseLinear.Spine

/-!
# The dual spines of the two triangulations of a bipyramid

One bipyramid is taken with middle triangle `a c d` in the plane `z = 0` and apices on the axis.
In each of its two triangulations the barycentric coordinates are given by a formula, so the
triangles of the butterflies form simplicial complexes, and the parts on the boundary of the
bipyramid can be compared.

## Main results

* `BipyramidSpines.space_two`, `BipyramidSpines.space_three`: the two dual spines are polyhedra
  of finite complexes.
* `BipyramidSpines.dualTwo_inter_frontier`, `BipyramidSpines.dualThree_inter_frontier`: both meet
  the boundary in the same graph.
* `BipyramidSpines.isSpineMoveTwoThree_model`, `BipyramidSpines.isSpineMoveThreeTwo_model`: each
  is turned into the other by a move.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex LayerCake

namespace BipyramidSpines

/-! ### Barycentric coordinates in the two triangulations -/

/-- The five points `a, c, d, p, q`. -/
def pts : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- The combination of the five points with given coefficients. -/
def combine (w : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ∑ i, w i • pts i

theorem combine_eq (w : Fin 5 → ℝ) : combine w = ![w 0 - w 2, w 1 - w 2, w 3 - w 4] := by
  funext j
  fin_cases j <;> simp [combine, pts, Fin.sum_univ_five] <;> ring

/-- Weights on the five points that are nonnegative and of total one. -/
def IsWeight (w : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Weights carried by one of the two tetrahedra on the middle triangle. -/
def InTwo (w : Fin 5 → ℝ) : Prop :=
  IsWeight w ∧ (w 3 = 0 ∨ w 4 = 0)

/-- Weights carried by one of the three tetrahedra around the segment of the apices. -/
def InThree (w : Fin 5 → ℝ) : Prop :=
  IsWeight w ∧ (w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0)

/-- The coordinates of a point in the triangulation by two tetrahedra. -/
def twoCoords (v : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![v 0 + (1 - |v 2| - v 0 - v 1) / 3, v 1 + (1 - |v 2| - v 0 - v 1) / 3,
    (1 - |v 2| - v 0 - v 1) / 3, max (v 2) 0, max (-v 2) 0]

theorem twoCoords_combine {w : Fin 5 → ℝ} (h : InTwo w) : twoCoords (combine w) = w := by
  obtain ⟨⟨hw, hs⟩, hz⟩ := h
  simp only [Fin.sum_univ_five] at hs
  rw [combine_eq]
  have h3 := hw 3
  have h4 := hw 4
  rcases hz with h | h
  · funext i
    fin_cases i <;>
      simp [twoCoords, h, abs_of_nonneg h4, max_eq_left h4, max_eq_right (neg_nonpos.2 h4)] <;>
      linarith
  · funext i
    fin_cases i <;>
      simp [twoCoords, h, abs_of_nonneg h3, max_eq_left h3, max_eq_right (neg_nonpos.2 h3)] <;>
      linarith

/-- The least coefficient at `d` of a point of the middle plane. -/
def dCoord (v : Fin 3 → ℝ) : ℝ :=
  max 0 (max (-v 0) (-v 1))

/-- The norm whose unit ball is the bipyramid. -/
def gauge (v : Fin 3 → ℝ) : ℝ :=
  |v 2| + (v 0 + v 1 + 3 * dCoord v)

/-- The coordinates of a point in the triangulation by three tetrahedra. -/
def threeCoords (v : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![v 0 + dCoord v, v 1 + dCoord v, dCoord v, (1 - (v 0 + v 1 + 3 * dCoord v) + v 2) / 2,
    (1 - (v 0 + v 1 + 3 * dCoord v) - v 2) / 2]

theorem dCoord_combine (w : Fin 5 → ℝ) :
    dCoord (combine w) = w 2 - min (w 0) (min (w 1) (w 2)) := by
  rw [combine_eq]
  simp only [dCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_total (w 0) (w 1) with h | h <;> rcases le_total (w 1) (w 2) with h' | h' <;>
    rcases le_total (w 0) (w 2) with h'' | h'' <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

theorem min_eq_zero_iff {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    min (w 0) (min (w 1) (w 2)) = 0 ↔ (w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0) := by
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  constructor
  · intro h
    simp only [min_def] at h
    split_ifs at h <;> simp [h]
  · intro h
    refine le_antisymm ?_ (le_min h0 (le_min h1 h2))
    rcases h with h | h | h <;> simp [h]

theorem threeCoords_combine {w : Fin 5 → ℝ} (h : InThree w) : threeCoords (combine w) = w := by
  obtain ⟨⟨hw, hs⟩, hz⟩ := h
  have hd : dCoord (combine w) = w 2 := by
    rw [dCoord_combine, (min_eq_zero_iff hw).2 hz, sub_zero]
  simp only [Fin.sum_univ_five] at hs
  funext i
  fin_cases i <;> simp [threeCoords, hd] <;> simp [combine_eq] <;> linarith

/-- In the triangulation by two tetrahedra the boundary is where the other triangulation has the
point as well. -/
theorem gauge_combine_of_inTwo {w : Fin 5 → ℝ} (h : InTwo w) :
    gauge (combine w) = 1 ↔ InThree w := by
  obtain ⟨⟨hw, hs⟩, hz⟩ := h
  have hg : gauge (combine w) = 1 - 3 * min (w 0) (min (w 1) (w 2)) := by
    rw [gauge, dCoord_combine, combine_eq]
    simp only [Fin.sum_univ_five] at hs
    have h3 := hw 3
    have h4 := hw 4
    rcases hz with h | h <;> simp [h, abs_of_nonneg h3, abs_of_nonneg h4] <;> linarith
  rw [hg, InThree, and_iff_right (show IsWeight w from ⟨hw, hs⟩), ← min_eq_zero_iff hw]
  constructor <;> intro h <;> linarith

/-- In the triangulation by three tetrahedra the boundary is where the other triangulation has
the point as well. -/
theorem gauge_combine_of_inThree {w : Fin 5 → ℝ} (h : InThree w) :
    gauge (combine w) = 1 ↔ InTwo w := by
  obtain ⟨⟨hw, hs⟩, hz⟩ := h
  have hd : dCoord (combine w) = w 2 := by
    rw [dCoord_combine, (min_eq_zero_iff hw).2 hz, sub_zero]
  have hg : gauge (combine w) = 1 - 2 * min (w 3) (w 4) := by
    rw [gauge, hd, combine_eq]
    simp only [Fin.sum_univ_five] at hs
    rcases le_total (w 3) (w 4) with h' | h'
    · simp [min_eq_left h', abs_of_nonpos (sub_nonpos.2 h')]; linarith
    · simp [min_eq_right h', abs_of_nonneg (sub_nonneg.2 h')]; linarith
  rw [hg, InTwo, and_iff_right (show IsWeight w from ⟨hw, hs⟩)]
  constructor
  · intro h
    rcases le_total (w 3) (w 4) with h' | h'
    · left; rw [min_eq_left h'] at h; linarith
    · right; rw [min_eq_right h'] at h; linarith
  · rintro (h | h) <;> simp [h, hw 3, hw 4]

/-! ### The bipyramid and its boundary -/

theorem gauge_le_iff (v : Fin 3 → ℝ) (r : ℝ) : gauge v ≤ r ↔
    |v 2| + v 0 + v 1 ≤ r ∧ |v 2| - 2 * v 0 + v 1 ≤ r ∧ |v 2| + v 0 - 2 * v 1 ≤ r := by
  simp only [gauge, dCoord]
  constructor
  · intro h
    have h1 := le_max_left (0 : ℝ) (max (-v 0) (-v 1))
    have h2 := (le_max_left (-v 0) (-v 1)).trans (le_max_right 0 _)
    have h3 := (le_max_right (-v 0) (-v 1)).trans (le_max_right 0 _)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    have : max 0 (max (-v 0) (-v 1)) ≤ (r - |v 2| - v 0 - v 1) / 3 :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith

theorem continuous_gauge : Continuous gauge := by
  unfold gauge dCoord
  fun_prop

theorem gauge_smul {t : ℝ} (ht : 0 ≤ t) (v : Fin 3 → ℝ) : gauge (t • v) = t * gauge v := by
  simp only [gauge, dCoord, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
    show max 0 (max (-(t * v 0)) (-(t * v 1))) = t * max 0 (max (-v 0) (-v 1)) by
      rw [mul_max_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht, mul_zero, mul_neg, mul_neg]]
  ring

/-- The bipyramid. -/
def model : Bipyramid where
  a := pts 0
  c := pts 1
  d := pts 2
  p := pts 3
  q := pts 4
  affineIndependent := by
    refine affineIndependent_iff.2 fun s w hw0 hw i hi => ?_
    classical
    set u : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0 with hu
    have hs : ∑ i, u i = 0 := by simpa [u, Finset.sum_ite_mem] using hw0
    have hv : ∑ i, u i • (![pts 3, pts 0, pts 1, pts 2] i) = 0 := by
      simpa [u, ite_smul, Finset.sum_ite_mem] using hw
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp [Fin.sum_univ_four, pts] at h0 h1 h2 hs
    have : u i = 0 := by fin_cases i <;> simp <;> linarith
    simpa [u, hi] using this
  crosses := by
    refine ⟨1 / 2, 1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_⟩
    funext j
    fin_cases j <;> simp [pts] <;> norm_num

theorem range_pts :
    ({model.a, model.c, model.d, model.p, model.q} : Set (Fin 3 → ℝ)) = range pts := by
  ext v
  simp only [mem_insert_iff, mem_singleton_iff, mem_range, model]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

/-- The bipyramid is the unit ball of the norm. -/
theorem solid_eq : model.solid = {v | gauge v ≤ 1} := by
  refine Subset.antisymm (convexHull_min ?_ ?_) fun v hv => ?_
  · rw [range_pts]
    rintro _ ⟨i, rfl⟩
    rw [mem_ofPred_eq, gauge_le_iff]
    fin_cases i <;> simp [pts] <;> norm_num
  · intro u hu v hv a b ha hb hab
    rw [mem_ofPred_eq, gauge_le_iff] at hu hv ⊢
    have h := abs_add_le (a * u 2) (b * v 2)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
  · rw [Bipyramid.solid, range_pts]
    simp only [mem_ofPred_eq, gauge] at hv
    have hd : 0 ≤ dCoord v := le_max_left _ _
    have hd0 : -v 0 ≤ dCoord v := (le_max_left _ _).trans (le_max_right _ _)
    have hd1 : -v 1 ≤ dCoord v := (le_max_right _ _).trans (le_max_right _ _)
    have hw : IsWeight (threeCoords v) := by
      refine ⟨fun i => ?_, by simp [threeCoords, Fin.sum_univ_five]; ring⟩
      have := le_abs_self (v 2)
      have := neg_le_abs (v 2)
      fin_cases i <;> simp [threeCoords] <;> linarith
    have hv' : combine (threeCoords v) = v := by
      rw [combine_eq]
      funext j
      fin_cases j <;> simp [threeCoords] <;> ring
    rw [← hv']
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
      fun i _ => subset_convexHull ℝ _ (mem_range_self i)

/-- The boundary of the bipyramid is the unit sphere of the norm. -/
theorem mem_frontier_solid (v : Fin 3 → ℝ) : v ∈ frontier model.solid ↔ gauge v = 1 := by
  have hc : IsClosed {v | gauge v ≤ 1} := isClosed_le continuous_gauge continuous_const
  rw [solid_eq, hc.frontier_eq, mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨h, h'⟩
    refine le_antisymm h (not_lt.1 fun hlt => h' ?_)
    exact interior_maximal (fun u (hu : gauge u < 1) => hu.le)
      (isOpen_lt continuous_gauge continuous_const) hlt
  · intro h
    refine ⟨h.le, fun hi => ?_⟩
    have hcont : Continuous fun t : ℝ => t • v := by fun_prop
    have ht : Filter.Tendsto (fun t : ℝ => t • v) (nhdsWithin 1 (Ioi 1)) (nhds v) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' 1 v (one_smul ℝ v))
    have hev : ∀ᶠ u in nhds v, gauge u ≤ 1 := mem_interior_iff_mem_nhds.1 hi
    obtain ⟨t, htv, ht1⟩ := ((ht.eventually hev).and eventually_mem_nhdsWithin).exists
    rw [gauge_smul (zero_le_one.trans (le_of_lt ht1)), h, mul_one] at htv
    exact absurd htv (not_le.2 ht1)

/-! ### Complexes of centres of faces -/

/-- The centre of a set of corners. -/
def centre (S : Finset (Fin 5)) : Fin 3 → ℝ :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, pts i

/-- The complex of the subsets of the members of a family. -/
def complexOf (Fs : Finset (Finset (Finset (Fin 5)))) :
    PreAbstractSimplicialComplex (Finset (Fin 5)) where
  faces := {C | C.Nonempty ∧ ∃ F ∈ Fs, C ⊆ F}
  isRelLowerSet_faces := fun _ ⟨hne, F, hF, hsub⟩ =>
    ⟨hne, fun _ hu hune => ⟨hune, F, hF, hu.trans hsub⟩⟩

/-- Coordinates on centres of faces to points. -/
def toPoint : (Finset (Fin 5) →₀ ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
  Finsupp.linearCombination ℝ centre

/-- The weight of a set in the layer decomposition. -/
def weight (y : Finset (Fin 5) →₀ ℝ) (S : Finset (Fin 5)) : ℝ :=
  y S * (S.card : ℝ)⁻¹

theorem toPoint_eq (y : Finset (Fin 5) →₀ ℝ) : toPoint y = combine (layerSum (weight y)) := by
  rw [toPoint, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ fun S => zero_smul ℝ (centre S)]
  simp only [combine, layerSum, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, centre, smul_smul, Finset.smul_sum]
  rfl

/-- A family is admissible for a set of corners of tetrahedra: each member is a chain of nonempty
sets inside one of them. -/
def IsAdmissible (Fs : Finset (Finset (Finset (Fin 5)))) (Ts : Finset (Finset (Fin 5))) : Prop :=
  ∀ F ∈ Fs, (∀ S ∈ F, S.Nonempty) ∧ (∀ S ∈ F, ∀ S' ∈ F, S ⊆ S' ∨ S' ⊆ S) ∧
    ∃ T ∈ Ts, ∀ S ∈ F, S ⊆ T

variable {Fs : Finset (Finset (Finset (Fin 5)))} {Ts : Finset (Finset (Fin 5))}

theorem exists_face_of_mem_space {y : Finset (Fin 5) →₀ ℝ}
    (hy : y ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) :
    ∃ F ∈ Fs, (∀ S, 0 ≤ y S) ∧ ∑ S, y S = 1 ∧ ∀ S, y S ≠ 0 → S ∈ F := by
  obtain ⟨h0, h1, -, F, hF, hsub⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
  refine ⟨F, hF, h0, ?_, fun S hS => hsub (Finsupp.mem_support_iff.2 hS)⟩
  rw [← h1, coordSum_eq_sum (s := Finset.univ) fun i hi => absurd (Finset.mem_univ i) hi]

theorem isChainWeight_weight (hFs : IsAdmissible Fs Ts) {y : Finset (Fin 5) →₀ ℝ}
    (hy : y ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) : IsChainWeight (weight y) := by
  obtain ⟨F, hF, h0, -, hsupp⟩ := exists_face_of_mem_space hy
  obtain ⟨hne, hch, -⟩ := hFs F hF
  have hmem : ∀ S, weight y S ≠ 0 → S ∈ F := fun S hS => hsupp S (left_ne_zero_of_mul hS)
  exact ⟨fun S => mul_nonneg (h0 S) (by positivity), fun S hS => hne S (hmem S hS),
    fun S S' hS hS' => hch S (hmem S hS) S' (hmem S' hS')⟩

theorem isWeight_layerSum (hFs : IsAdmissible Fs Ts) {y : Finset (Fin 5) →₀ ℝ}
    (hy : y ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) :
    IsWeight (layerSum (weight y)) ∧ ∃ T ∈ Ts, ∀ i, i ∉ T → layerSum (weight y) i = 0 := by
  obtain ⟨F, hF, h0, h1, hsupp⟩ := exists_face_of_mem_space hy
  obtain ⟨hne, -, T, hT, hFT⟩ := hFs F hF
  refine ⟨⟨fun i => Finset.sum_nonneg fun S _ => ?_, ?_⟩, T, hT,
    fun i hi => Finset.sum_eq_zero fun S _ => ?_⟩
  · split_ifs
    exacts [(isChainWeight_weight hFs hy).nonneg S, le_rfl]
  · simp only [layerSum]
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, weight]
    by_cases hS : y S = 0
    · simp [hS]
    · have := Finset.card_pos.2 (hne S (hsupp S hS))
      field_simp
  · split_ifs with hiS
    · by_contra h
      exact hi (hFT S (hsupp S (left_ne_zero_of_mul h)) hiS)
    · rfl

/-- The corners of the two tetrahedra. -/
def twoTets : Finset (Finset (Fin 5)) := {{3, 0, 1, 2}, {4, 0, 1, 2}}

/-- The corners of the three tetrahedra. -/
def threeTets : Finset (Finset (Fin 5)) := {{3, 4, 0, 1}, {3, 4, 1, 2}, {3, 4, 2, 0}}

theorem inTwo_layerSum (hFs : IsAdmissible Fs twoTets) {y : Finset (Fin 5) →₀ ℝ}
    (hy : y ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) : InTwo (layerSum (weight y)) := by
  obtain ⟨hw, T, hT, hz⟩ := isWeight_layerSum hFs hy
  refine ⟨hw, ?_⟩
  simp only [twoTets, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl
  exacts [Or.inr (hz 4 (by decide +kernel)), Or.inl (hz 3 (by decide +kernel))]

theorem inThree_layerSum (hFs : IsAdmissible Fs threeTets) {y : Finset (Fin 5) →₀ ℝ}
    (hy : y ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) : InThree (layerSum (weight y)) := by
  obtain ⟨hw, T, hT, hz⟩ := isWeight_layerSum hFs hy
  refine ⟨hw, ?_⟩
  simp only [threeTets, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl
  exacts [Or.inr (Or.inr (hz 2 (by decide +kernel))), Or.inl (hz 0 (by decide +kernel)),
    Or.inr (Or.inl (hz 1 (by decide +kernel)))]

/-- A left inverse of `combine` on the weights that occur makes `toPoint` injective. -/
theorem injOn_toPoint (hFs : IsAdmissible Fs Ts) (L : (Fin 3 → ℝ) → Fin 5 → ℝ)
    (hL : ∀ y ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space,
      L (combine (layerSum (weight y))) = layerSum (weight y)) :
    InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space := by
  intro y hy y' hy' h
  rw [toPoint_eq, toPoint_eq] at h
  have hsum : layerSum (weight y) = layerSum (weight y') := by rw [← hL y hy, h, hL y' hy']
  have hw := (isChainWeight_weight hFs hy).eq_of_layerSum_eq (isChainWeight_weight hFs hy') hsum
  have key : ∀ z ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space, ∀ S : Finset (Fin 5),
      z S = weight z S * S.card := fun z hz S => by
    obtain ⟨F, hF, -, -, hsupp⟩ := exists_face_of_mem_space hz
    by_cases hS : z S = 0
    · simp [weight, hS]
    · have := Finset.card_pos.2 ((hFs F hF).1 S (hsupp S hS))
      rw [weight]; field_simp
  exact Finsupp.ext fun S => by rw [key y hy, key y' hy', hw]

open scoped Classical in
/-- The complex of centres of a family on which `toPoint` is injective. -/
def piece (Fs : Finset (Finset (Finset (Fin 5))))
    (h : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) :
    Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) :=
  (onFinsupp (𝕜 := ℝ) (complexOf Fs)).imageOfInjOn toPoint h

theorem space_piece (h : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space)
    (hne : ∀ F ∈ Fs, F.Nonempty) :
    (piece Fs h).space = ⋃ F ∈ Fs, convexHull ℝ (centre '' F) := by
  classical
  rw [piece, space_imageOfInjOn]
  ext v
  simp only [mem_image, mem_space_iff, mem_iUnion₂]
  have himg : ∀ C : Finset (Finset (Fin 5)),
      toPoint '' convexHull ℝ ↑(C.image fun i => Finsupp.single i (1 : ℝ)) =
        convexHull ℝ (centre '' C) := fun C => by
    rw [toPoint.image_convexHull, Finset.coe_image, image_image]
    simp [toPoint]
  constructor
  · rintro ⟨y, ⟨u, hu, hyu⟩, rfl⟩
    obtain ⟨C, ⟨-, F, hF, hsub⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hu
    refine ⟨F, hF, convexHull_mono (image_mono (Finset.coe_subset.2 hsub)) ?_⟩
    exact himg C ▸ mem_image_of_mem toPoint hyu
  · rintro ⟨F, hF, hv⟩
    obtain ⟨y, hy, rfl⟩ := (himg F).symm ▸ hv
    exact ⟨y, ⟨_, (image_single_mem_faces_onFinsupp (complexOf Fs) F).2
      ⟨hne F hF, F, hF, subset_rfl⟩, hy⟩, rfl⟩

/-- The triangle of centres at corners `i, j, k` of the tetrahedron labelled `e`. -/
def triangle (e : Fin 4 → Fin 5) (x : Fin 4 × Fin 4 × Fin 4) : Finset (Finset (Fin 5)) :=
  {Finset.univ.image e, {e x.1, e x.2.1, e x.2.2}, {e x.1, e x.2.1}}

/-- The triangles of one butterfly. -/
def butterflyFs (e : Fin 4 → Fin 5) : Finset (Finset (Finset (Fin 5))) :=
  (Finset.univ.filter fun x : Fin 4 × Fin 4 × Fin 4 =>
    x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2).image (triangle e)

theorem iUnion_butterflyFs (e : Fin 4 → Fin 5) (he : Function.Injective e) :
    ⋃ F ∈ butterflyFs e, convexHull ℝ (centre '' F) = butterfly (fun i => pts (e i)) := by
  have hT : centre (Finset.univ.image e) =
      (1 / 4 : ℝ) • (pts (e 0) + pts (e 1) + pts (e 2) + pts (e 3)) := by
    rw [centre, Finset.card_image_of_injective _ he,
      Finset.sum_image fun a _ b _ h => he h, Fin.sum_univ_four]
    norm_num
  ext v
  simp only [butterflyFs, butterfly, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, ⟨⟨i, j, k⟩, ⟨hij, hik, hjk⟩, rfl⟩, hv⟩
    refine ⟨i, j, k, ⟨hij, hik, hjk⟩, ?_⟩
    have h3 : ({e i, e j, e k} : Finset (Fin 5)).card = 3 := by
      simp [he.eq_iff, hij, hik, hjk]
    have h2 : ({e i, e j} : Finset (Fin 5)).card = 2 := by simp [he.eq_iff, hij]
    simp only [triangle, Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
      image_singleton] at hv
    rw [hT] at hv
    simpa [centre, h3, h2, he.eq_iff, hij, hik, hjk, add_assoc] using hv
  · rintro ⟨i, j, k, ⟨hij, hik, hjk⟩, hv⟩
    refine ⟨_, ⟨(i, j, k), ⟨hij, hik, hjk⟩, rfl⟩, ?_⟩
    have h3 : ({e i, e j, e k} : Finset (Fin 5)).card = 3 := by
      simp [he.eq_iff, hij, hik, hjk]
    have h2 : ({e i, e j} : Finset (Fin 5)).card = 2 := by simp [he.eq_iff, hij]
    simp only [triangle, Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
      image_singleton]
    rw [hT]
    simpa [centre, h3, h2, he.eq_iff, hij, hik, hjk, add_assoc] using hv

/-- The labellings of the two tetrahedra. -/
def twoLabels : Finset (Fin 4 → Fin 5) := {![3, 0, 1, 2], ![4, 0, 1, 2]}

/-- The labellings of the three tetrahedra. -/
def threeLabels : Finset (Fin 4 → Fin 5) := {![3, 4, 0, 1], ![3, 4, 1, 2], ![3, 4, 2, 0]}

/-- The six faces on the boundary. -/
def outerFaces : Finset (Finset (Fin 5)) :=
  {{3, 0, 1}, {3, 1, 2}, {3, 2, 0}, {4, 0, 1}, {4, 1, 2}, {4, 2, 0}}

/-- The segments from a centre of an outer face to the midpoint of one of its edges. -/
def rimFs : Finset (Finset (Finset (Fin 5))) :=
  outerFaces.biUnion fun T => (T.powersetCard 2).image fun S => {T, S}

theorem mem_butterflyFs {e : Fin 4 → Fin 5} {F : Finset (Finset (Fin 5))} :
    F ∈ butterflyFs e ↔ ∃ i j k, (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ triangle e (i, j, k) = F := by
  simp [butterflyFs, Prod.exists]

theorem mem_rimFs {G : Finset (Finset (Fin 5))} :
    G ∈ rimFs ↔ ∃ T ∈ outerFaces, ∃ S, S ⊆ T ∧ S.card = 2 ∧ {T, S} = G := by
  simp [rimFs, and_assoc]

theorem isAdmissible_labels (Es : Finset (Fin 4 → Fin 5))
    (h : ∀ e ∈ Es, Finset.univ.image e ∈ Ts) : IsAdmissible (Es.biUnion butterflyFs) Ts := by
  intro F hF
  obtain ⟨e, he, hF⟩ := Finset.mem_biUnion.1 hF
  obtain ⟨i, j, k, -, rfl⟩ := mem_butterflyFs.1 hF
  have h32 : ({e i, e j} : Finset (Fin 5)) ⊆ {e i, e j, e k} := by simp [Finset.insert_subset_iff]
  have hT : ({e i, e j, e k} : Finset (Fin 5)) ⊆ Finset.univ.image e := by
    simp [Finset.insert_subset_iff]
  refine ⟨fun S hS => ?_, fun S hS S' hS' => ?_, _, h e he, fun S hS => ?_⟩
  · simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl <;> simp
  · simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hS hS'
    rcases hS with rfl | rfl | rfl <;> rcases hS' with rfl | rfl | rfl <;>
      first
        | exact Or.inl subset_rfl
        | exact Or.inl hT
        | exact Or.inr hT
        | exact Or.inl h32
        | exact Or.inr h32
        | exact Or.inl (h32.trans hT)
        | exact Or.inr (h32.trans hT)
  · simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    exacts [subset_rfl, hT, h32.trans hT]

theorem isAdmissible_rimFs_of (h : ∀ T ∈ outerFaces, ∃ T' ∈ Ts, T ⊆ T') :
    IsAdmissible rimFs Ts := by
  intro G hG
  obtain ⟨T, hT, S, hS, hcard, rfl⟩ := mem_rimFs.1 hG
  obtain ⟨T', hT', hsub⟩ := h T hT
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨by simp [hSne, hSne.mono hS], by simp [hS], T', hT', by simp [hsub, hS.trans hsub]⟩

/-- Off a corner opposite to an outer face, a triangle of a butterfly lies over the graph. -/
theorem exists_rim_of_filter {Es : Finset (Fin 4 → Fin 5)} {x : Fin 5}
    (h : ∀ e ∈ Es, Function.Injective e ∧
      ∃ m, e m = x ∧ (Finset.univ.erase m).image e ∈ outerFaces) :
    ∀ F ∈ Es.biUnion butterflyFs, ∃ G ∈ rimFs, F.filter (fun S => x ∉ S) ⊆ G := by
  intro F hF
  obtain ⟨e, he, hF⟩ := Finset.mem_biUnion.1 hF
  obtain ⟨hinj, m, rfl, hout⟩ := h e he
  obtain ⟨i, j, k, ⟨hij, hik, hjk⟩, rfl⟩ := mem_butterflyFs.1 hF
  have hE : ((Finset.univ.erase m).image e).card = 3 := by
    simp [Finset.card_image_of_injective _ hinj]
  have hsub : ∀ a, e m ≠ e a → e a ∈ (Finset.univ.erase m).image e := fun a ha =>
    Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨fun h' => ha (h' ▸ rfl), Finset.mem_univ a⟩)
  obtain ⟨S, hSE, hScard, hSij⟩ : ∃ S, S ⊆ (Finset.univ.erase m).image e ∧ S.card = 2 ∧
      (e m ∉ ({e i, e j} : Finset (Fin 5)) → S = {e i, e j}) := by
    by_cases hm : e m ∈ ({e i, e j} : Finset (Fin 5))
    · obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq
        (show 2 ≤ ((Finset.univ.erase m).image e).card by omega)
      exact ⟨S, hS, hc, fun h' => absurd hm h'⟩
    · refine ⟨{e i, e j}, ?_, by simp [hinj.eq_iff, hij], fun _ => rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [Finset.insert_subset_iff, -Finset.mem_image, hsub i hm.1, hsub j hm.2]
  refine ⟨_, mem_rimFs.2 ⟨_, hout, S, hSE, hScard, rfl⟩, fun A hA => ?_⟩
  obtain ⟨hA, hAm⟩ := Finset.mem_filter.1 hA
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hA ⊢
  rcases hA with rfl | rfl | rfl
  · simp at hAm
  · left
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hAm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · simp [Finset.insert_subset_iff, -Finset.mem_image, hsub i hAm.1, hsub j hAm.2.1,
        hsub k hAm.2.2]
    · rw [hE]
      simp [hinj.eq_iff, hij, hik, hjk]
  · exact Or.inr (hSij hAm).symm

/-- Every segment of the graph lies in a triangle of a butterfly. -/
theorem exists_triangle_of_rim {Es : Finset (Fin 4 → Fin 5)}
    (h : ∀ T ∈ outerFaces, ∃ e ∈ Es, ∃ m, (Finset.univ.erase m).image e = T) :
    ∀ G ∈ rimFs, ∃ F ∈ Es.biUnion butterflyFs, G ⊆ F := by
  intro G hG
  obtain ⟨T, hT, S, hS, hcard, rfl⟩ := mem_rimFs.1 hG
  obtain ⟨e, he, m, rfl⟩ := h T hT
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image,
    Finset.mem_erase] at hS
  obtain ⟨⟨i, ⟨him, -⟩, rfl⟩, j, ⟨hjm, -⟩, rfl⟩ := hS
  have key : ∀ m i j : Fin 4, i ≠ m → j ≠ m → i ≠ j →
      ∃ k, i ≠ k ∧ j ≠ k ∧ ({i, j, k} : Finset (Fin 4)) = Finset.univ.erase m := by decide
  have hij : i ≠ j := fun h' => hab (h' ▸ rfl)
  obtain ⟨k, hik, hjk, hijk⟩ := key m i j him hjm hij
  refine ⟨triangle e (i, j, k),
    Finset.mem_biUnion.2 ⟨e, he, mem_butterflyFs.2 ⟨i, j, k, ⟨hij, hik, hjk⟩, rfl⟩⟩, ?_⟩
  rw [← hijk]
  simp [triangle, Finset.image_insert]

/-- The triangles of the two butterflies. -/
def twoFs : Finset (Finset (Finset (Fin 5))) := twoLabels.biUnion butterflyFs

/-- The triangles of the three butterflies. -/
def threeFs : Finset (Finset (Finset (Fin 5))) := threeLabels.biUnion butterflyFs

theorem isAdmissible_twoFs : IsAdmissible twoFs twoTets :=
  isAdmissible_labels _ (by decide +kernel)

theorem isAdmissible_threeFs : IsAdmissible threeFs threeTets :=
  isAdmissible_labels _ (by decide +kernel)

theorem isAdmissible_rimFs : IsAdmissible rimFs twoTets ∧ IsAdmissible rimFs threeTets :=
  ⟨isAdmissible_rimFs_of (by decide +kernel), isAdmissible_rimFs_of (by decide +kernel)⟩

theorem injOn_twoFs : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf twoFs)).space :=
  injOn_toPoint isAdmissible_twoFs twoCoords fun _ hy =>
    twoCoords_combine (inTwo_layerSum isAdmissible_twoFs hy)

theorem injOn_threeFs : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf threeFs)).space :=
  injOn_toPoint isAdmissible_threeFs threeCoords fun _ hy =>
    threeCoords_combine (inThree_layerSum isAdmissible_threeFs hy)

theorem injOn_rimFs : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf rimFs)).space :=
  injOn_toPoint isAdmissible_rimFs.1 twoCoords fun _ hy =>
    twoCoords_combine (inTwo_layerSum isAdmissible_rimFs.1 hy)

/-- The complex of the two butterflies. -/
def two : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) := piece twoFs injOn_twoFs

/-- The complex of the three butterflies. -/
def three : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) := piece threeFs injOn_threeFs

/-- The graph on the boundary of the bipyramid. -/
def rimGraph : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) := piece rimFs injOn_rimFs

theorem nonempty_of_mem_labels {Es : Finset (Fin 4 → Fin 5)} :
    ∀ F ∈ Es.biUnion butterflyFs, F.Nonempty := by
  intro F hF
  obtain ⟨e, -, hF⟩ := Finset.mem_biUnion.1 hF
  obtain ⟨i, j, k, -, rfl⟩ := mem_butterflyFs.1 hF
  simp [triangle]

theorem space_two : two.space = model.dualTwo := by
  rw [two, space_piece injOn_twoFs (nonempty_of_mem_labels (Es := twoLabels)), twoFs,
    Finset.set_biUnion_biUnion, twoLabels, Finset.set_biUnion_insert, Finset.set_biUnion_singleton,
    iUnion_butterflyFs _ (by decide +kernel), iUnion_butterflyFs _ (by decide +kernel), Bipyramid.dualTwo]
  congr 2 <;> funext i <;> fin_cases i <;> rfl

theorem space_three : three.space = model.dualThree := by
  rw [three, space_piece injOn_threeFs (nonempty_of_mem_labels (Es := threeLabels)), threeFs,
    Finset.set_biUnion_biUnion, threeLabels, Finset.set_biUnion_insert, Finset.set_biUnion_insert,
    Finset.set_biUnion_singleton, iUnion_butterflyFs _ (by decide +kernel),
    iUnion_butterflyFs _ (by decide +kernel), iUnion_butterflyFs _ (by decide +kernel), Bipyramid.dualThree,
    Set.union_assoc]
  congr 2 <;> (try congr 1) <;> funext i <;> fin_cases i <;> rfl

/-- The part of a piece on the boundary is the graph. -/
theorem piece_inter_frontier (h : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space)
    (hFs : IsAdmissible Fs Ts) (hg : ∀ y ∈ (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space,
      gauge (combine (layerSum (weight y))) = 1 →
        ∃ x, layerSum (weight y) x = 0 ∧
          ∀ F ∈ Fs, ∃ G ∈ rimFs, F.filter (fun S => x ∉ S) ⊆ G)
    (hsub : ∀ G ∈ rimFs, ∃ F ∈ Fs, G ⊆ F) :
    (piece Fs h).space ∩ frontier model.solid = rimGraph.space := by
  classical
  simp only [rimGraph, piece, space_imageOfInjOn]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨y, hy, rfl⟩, hfr⟩
    rw [mem_frontier_solid, toPoint_eq] at hfr
    obtain ⟨x, hx, hcov⟩ := hg y hy hfr
    obtain ⟨h0, h1, hne, F, hF, hF'⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
    obtain ⟨G, hG, hFG⟩ := hcov F hF
    refine ⟨y, (mem_space_onFinsupp_iff_support _ y).2
      ⟨h0, h1, hne, G, hG, fun S hS => hFG (Finset.mem_filter.2 ⟨hF' hS, fun hxS => ?_⟩)⟩, rfl⟩
    have hS0 := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => by
      split_ifs
      exacts [(isChainWeight_weight hFs hy).nonneg S, le_rfl]).1 hx S (Finset.mem_univ S)
    rw [if_pos hxS, weight, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at hS0
    rcases hS0 with hS0 | hS0
    · exact Finsupp.mem_support_iff.1 hS hS0
    · rw [Finset.card_eq_zero] at hS0
      simp [hS0] at hxS
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h0, h1, hne, G, hG, hG'⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
    obtain ⟨F, hF, hGF⟩ := hsub G hG
    refine ⟨⟨y, (mem_space_onFinsupp_iff_support _ y).2 ⟨h0, h1, hne, F, hF, hG'.trans hGF⟩,
      rfl⟩, ?_⟩
    rw [mem_frontier_solid, toPoint_eq,
      gauge_combine_of_inTwo (inTwo_layerSum isAdmissible_rimFs.1 hy)]
    exact inThree_layerSum isAdmissible_rimFs.2 hy

theorem dualTwo_inter_frontier : model.dualTwo ∩ frontier model.solid = rimGraph.space := by
  rw [← space_two]
  refine piece_inter_frontier injOn_twoFs isAdmissible_twoFs (fun y hy h => ?_)
    (exists_triangle_of_rim (by decide +kernel))
  obtain ⟨-, hz⟩ := (gauge_combine_of_inTwo (inTwo_layerSum isAdmissible_twoFs hy)).1 h
  rcases hz with hz | hz | hz
  exacts [⟨0, hz, exists_rim_of_filter (by decide +kernel)⟩, ⟨1, hz, exists_rim_of_filter (by decide +kernel)⟩,
    ⟨2, hz, exists_rim_of_filter (by decide +kernel)⟩]

theorem dualThree_inter_frontier : model.dualThree ∩ frontier model.solid = rimGraph.space := by
  rw [← space_three]
  refine piece_inter_frontier injOn_threeFs isAdmissible_threeFs (fun y hy h => ?_)
    (exists_triangle_of_rim (by decide +kernel))
  obtain ⟨-, hz⟩ := (gauge_combine_of_inThree (inThree_layerSum isAdmissible_threeFs hy)).1 h
  rcases hz with hz | hz
  exacts [⟨3, hz, exists_rim_of_filter (by decide +kernel)⟩, ⟨4, hz, exists_rim_of_filter (by decide +kernel)⟩]

theorem isPLEmbeddingOn_id (h : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) :
    IsPLEmbeddingOn (piece Fs h).space id := by
  classical
  have hfin : (piece Fs h).faces.Finite :=
    finite_faces_imageOfInjOn _ _ _ (finite_faces_onFinsupp _)
  exact ⟨injOn_id _, piece Fs h, rfl, hfin, piece Fs h, hfin, rfl,
    fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩

/-- One piece is turned into another with the same part on the boundary by cutting out all of it
and gluing the other in. -/
theorem isSpineExchange_pieces {Gs : Finset (Finset (Finset (Fin 5)))}
    (hF : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space)
    (hG : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Gs)).space)
    (hFfr : (piece Fs hF).space ∩ frontier model.solid = rimGraph.space)
    (hGfr : (piece Gs hG).space ∩ frontier model.solid = rimGraph.space) :
    IsSpineExchange model.solid (piece Fs hF).space (piece Gs hG).space (piece Fs hF)
      (piece Gs hG) := by
  have hR : (piece Fs hF).space \ id '' ((piece Fs hF).space \ frontier model.solid) =
      rimGraph.space := by rw [image_id, sdiff_sdiff_right_self, ← hFfr]
  have hsub : rimGraph.space ⊆ (piece Gs hG).space := hGfr ▸ inter_subset_left
  refine ⟨id, id, id, isPLEmbeddingOn_id hF, by rw [image_id], ?_, isPLEmbeddingOn_id hG,
    hR.symm ▸ isPLEmbeddingOn_id injOn_rimFs, ?_, ?_, fun _ _ => rfl⟩
  · rw [image_id]
    convert (isClosed_frontier (s := model.solid)).isOpen_compl.preimage
      (continuous_subtype_val (p := (· ∈ (piece Fs hF).space))) using 1
    ext ⟨v, hv⟩
    simp
  · rw [hR, image_id, image_id]
    exact union_eq_self_of_subset_right hsub
  · rw [hR, image_id, image_id, image_id, hGfr]
    exact inter_eq_right.2 hsub

/-- The piece of two butterflies becomes the piece of three by a 2–3 move. -/
theorem isSpineMoveTwoThree_model : IsSpineMoveTwoThree two three := by
  refine ⟨model, ?_⟩
  rw [← space_two, ← space_three]
  exact isSpineExchange_pieces injOn_twoFs injOn_threeFs
    (by rw [← two, space_two]; exact dualTwo_inter_frontier)
    (by rw [← three, space_three]; exact dualThree_inter_frontier)

/-- The piece of three butterflies becomes the piece of two by a 3–2 move. -/
theorem isSpineMoveThreeTwo_model : IsSpineMoveThreeTwo three two := by
  refine ⟨model, ?_⟩
  rw [← space_two, ← space_three]
  exact isSpineExchange_pieces injOn_threeFs injOn_twoFs
    (by rw [← three, space_three]; exact dualThree_inter_frontier)
    (by rw [← two, space_two]; exact dualTwo_inter_frontier)

end BipyramidSpines
