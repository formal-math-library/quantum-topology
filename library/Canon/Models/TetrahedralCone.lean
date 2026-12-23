import Canon.Models.SpinePointKinds

/-!
# The cone over the edges of a tetrahedron

The unbounded cones behind the models of a triple point and of a vertex.  In the cone over the
edges of a tetrahedron the apex is the only vertex, the four rays through the corners carry the
triple points, and all other points are surface points; the three kinds exclude each other.

## Main results

* `TetrahedralCone.spineVertices_eq`, `TetrahedralCone.spineSingularSet_eq`: the strata.
* `SpinePointKinds.not_disc_of_tripleLine`, `SpinePointKinds.not_disc_of_vertexCone`,
  `SpinePointKinds.not_tripleLine_of_vertexCone`: a point has at most one kind.
-/

noncomputable section

open Set Topology Function Filter

namespace SpinePointKinds

variable {X : Type*} [TopologicalSpace X]

/-- A closed cone cut off by the unit box is a cone model. -/
theorem isConeModel_of_cone {m C : Set (Fin 3 → ℝ)} (h : m = C ∩ Metric.closedBall 0 1)
    (hC : IsClosed C) (h0 : (0 : Fin 3 → ℝ) ∈ C)
    (hs : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C) : IsConeModel m where
  isCompact := h ▸ (isCompact_closedBall _ _).inter_left hC
  zero_mem := h ▸ ⟨h0, by simp⟩
  smul_mem ε hε hε1 x hx := by
    rw [h] at hx ⊢
    refine ⟨hs ε hε x hx.1, ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_one₀ hε1 (norm_nonneg _) (mem_closedBall_zero_iff.1 hx.2)
  small_mem ε hε _ x hx hlt := by
    rw [h] at hx ⊢
    refine ⟨hs _ (inv_nonneg.2 hε.le) x hx.1, ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
      inv_mul_le_one₀ hε]
    exact hlt.le

/-- Near a point of some kind the space is an open piece of the cone behind the model. -/
theorem exists_local [T2Space X] {m C : Set (Fin 3 → ℝ)} (hm : IsConeModel m)
    (h : m = C ∩ Metric.closedBall 0 1) {x : X} (hk : IsSpinePointOfKind X m x) :
    ∃ (O : Set C) (e : O → X) (c : O), IsOpen O ∧ IsOpenEmbedding e ∧
      (c : Fin 3 → ℝ) = 0 ∧ e c = x := by
  obtain ⟨f, hf, hi, h0, hn, -⟩ := exists_small hm hk univ_mem
  have : CompactSpace m := isCompact_iff_compactSpace.1 hm.isCompact
  have hemb : IsEmbedding f := (hf.isClosedEmbedding hi).isEmbedding
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 ((isOpen_interior (s := range f)).preimage hf)
  let O : Set C := {z | (z : Fin 3 → ℝ) ∈ V ∩ Metric.ball 0 1}
  have hO : IsOpen O := (hV.inter Metric.isOpen_ball).preimage continuous_subtype_val
  have hmem : ∀ z : O, (z.1 : Fin 3 → ℝ) ∈ m := fun z =>
    h ▸ ⟨z.1.2, Metric.ball_subset_closedBall z.2.2⟩
  let e : O → X := fun z => f ⟨z.1.1, hmem z⟩
  have hc0 : (0 : Fin 3 → ℝ) ∈ V ∩ Metric.ball 0 1 := by
    refine ⟨?_, by simp⟩
    change (⟨0, hm.zero_mem⟩ : m) ∈ Subtype.val ⁻¹' V
    rw [hVeq]
    change f ⟨0, hm.zero_mem⟩ ∈ interior (range f)
    rw [h0]
    exact mem_interior_iff_mem_nhds.2 hn
  have hC0 : (0 : Fin 3 → ℝ) ∈ C := (h ▸ hm.zero_mem : (0 : Fin 3 → ℝ) ∈ C ∩ _).1
  refine ⟨O, e, ⟨⟨0, hC0⟩, hc0⟩, hO, ?_, rfl, h0⟩
  have hie : IsEmbedding fun z : O => (⟨z.1.1, hmem z⟩ : m) :=
    IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
        IsEmbedding fun z : O => (z.1.1 : Fin 3 → ℝ)))
  refine ⟨hemb.comp hie, ?_⟩
  have hr : range e = f '' (Subtype.val ⁻¹' (V ∩ Metric.ball 0 1)) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨⟨z.1, (h.subset z.2).1⟩, hz⟩, rfl⟩
  rw [hr]
  obtain ⟨W, hW, hWeq⟩ := hemb.isInducing.isOpen_iff.1
    ((hV.inter Metric.isOpen_ball).preimage continuous_subtype_val :
      IsOpen ((Subtype.val : m → Fin 3 → ℝ) ⁻¹' (V ∩ Metric.ball 0 1)))
  have : f '' (Subtype.val ⁻¹' (V ∩ Metric.ball 0 1)) = W ∩ interior (range f) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : z ∈ f ⁻¹' W := hWeq ▸ hz
      have h2 : z ∈ Subtype.val ⁻¹' V := hz.1
      rw [hVeq] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨hyW, hy⟩
      obtain ⟨z, rfl⟩ := interior_subset hy
      exact ⟨z, (hWeq ▸ hyW : z ∈ Subtype.val ⁻¹' (V ∩ Metric.ball 0 1)), rfl⟩
  rw [this]
  exact hW.inter isOpen_interior

end SpinePointKinds

namespace TetrahedralCone

open SpineModel SpinePointKinds

/-- The cone over the six edges of the tetrahedron. -/
def space : Set (Fin 3 → ℝ) :=
  {x | ∃ i j : Fin 4, i ≠ j ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    x = a • tetrahedronCorner i + b • tetrahedronCorner j}

/-- The weight of a point of the cone at a corner. -/
def weight (k : Fin 4) (x : Fin 3 → ℝ) : ℝ :=
  ((∑ l, tetrahedronCorner k l * x l) + ‖x‖) / 4

/-- The weights are continuous. -/
theorem continuous_weight (k : Fin 4) : Continuous (weight k) := by
  unfold weight
  fun_prop

/-- The norm of a point of a sheet is the sum of its two coefficients. -/
theorem norm_combination {i j : Fin 4} (hij : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖a • tetrahedronCorner i + b • tetrahedronCorner j‖ = a + b := by
  have h1 : ∀ l, ‖tetrahedronCorner l‖ ≤ 1 := fun l =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
      fin_cases l <;> fin_cases m <;> simp [tetrahedronCorner]
  refine le_antisymm ((norm_add_le _ _).trans ?_) ?_
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact add_le_add (mul_le_of_le_one_right ha (h1 i)) (mul_le_of_le_one_right hb (h1 j))
  · have key : ∀ l, |(a • tetrahedronCorner i + b • tetrahedronCorner j) l| ≤
        ‖a • tetrahedronCorner i + b • tetrahedronCorner j‖ := fun l =>
      norm_le_pi_norm (a • tetrahedronCorner i + b • tetrahedronCorner j) l
    have h0 := abs_le.1 (key 0)
    have h1 := abs_le.1 (key 1)
    have h2 := abs_le.1 (key 2)
    fin_cases i <;> fin_cases j <;> simp [tetrahedronCorner] at hij h0 h1 h2 ⊢ <;> linarith

/-- The weights of a point of a sheet are its coefficients. -/
theorem weight_combination {i j : Fin 4} (hij : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : Fin 4) : weight k (a • tetrahedronCorner i + b • tetrahedronCorner j) =
      (if k = i then a else 0) + if k = j then b else 0 := by
  rw [weight, norm_combination hij ha hb, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tetrahedronCorner] at hij ⊢ <;> ring

/-- The weight on a ray. -/
theorem weight_smul {a : ℝ} (ha : 0 ≤ a) (i k : Fin 4) :
    weight k (a • tetrahedronCorner i) = if k = i then a else 0 := by
  have h := weight_combination (j := i + 1) (b := 0)
    (show i ≠ i + 1 by fin_cases i <;> decide) ha le_rfl k
  simpa using h

/-- The rays lie in the cone. -/
theorem smul_corner_mem {a : ℝ} (ha : 0 ≤ a) (i : Fin 4) : a • tetrahedronCorner i ∈ space :=
  ⟨i, i + 1, by fin_cases i <;> decide, a, 0, ha, le_rfl, by simp⟩

/-- A point of the cone is the combination of two of the corners by its weights. -/
theorem exists_eq_weight {x : Fin 3 → ℝ} (hx : x ∈ space) :
    ∃ i j, i ≠ j ∧ 0 ≤ weight i x ∧ 0 ≤ weight j x ∧ (∀ k, k ≠ i → k ≠ j → weight k x = 0) ∧
      x = weight i x • tetrahedronCorner i + weight j x • tetrahedronCorner j := by
  obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hx
  refine ⟨i, j, hij, ?_, ?_, fun k hi hj => ?_, ?_⟩ <;>
    simp [weight_combination hij ha hb, hij.symm, *]

/-- Weights are nonnegative on the cone. -/
theorem weight_nonneg {x : Fin 3 → ℝ} (hx : x ∈ space) (k : Fin 4) : 0 ≤ weight k x := by
  obtain ⟨i, j, -, hi, hj, h0, -⟩ := exists_eq_weight hx
  by_cases h : k = i
  · exact h ▸ hi
  by_cases h' : k = j
  · exact h' ▸ hj
  exact (h0 k h h').ge

/-- A point with weights at most at two given corners is their combination. -/
theorem eq_combination {x : Fin 3 → ℝ} (hx : x ∈ space) {i j : Fin 4} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → weight k x = 0) :
    x = weight i x • tetrahedronCorner i + weight j x • tetrahedronCorner j := by
  obtain ⟨i', j', hij', -, -, h0, hx'⟩ := exists_eq_weight hx
  have hsum : ∀ a b : Fin 4, a ≠ b → (∀ k, k ≠ a → k ≠ b → weight k x = 0) →
      weight a x • tetrahedronCorner a + weight b x • tetrahedronCorner b =
        ∑ k, weight k x • tetrahedronCorner k := fun a b hab hk => by
    rw [← Finset.sum_pair (f := fun k => weight k x • tetrahedronCorner k) hab]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk' => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
    simp [hk k hk'.1 hk'.2]
  rw [hsum i j hij h, ← hsum i' j' hij' h0, ← hx']

/-- Two positive weights leave no other weight. -/
theorem weight_eq_zero {x : Fin 3 → ℝ} (hx : x ∈ space) {i j k : Fin 4} (hij : i ≠ j)
    (hi : 0 < weight i x) (hj : 0 < weight j x) (hki : k ≠ i) (hkj : k ≠ j) :
    weight k x = 0 := by
  obtain ⟨i', j', -, -, -, h0, -⟩ := exists_eq_weight hx
  have e : ∀ l, 0 < weight l x → l = i' ∨ l = j' := fun l hl => by
    by_contra h
    push Not at h
    exact hl.ne' (h0 l h.1 h.2)
  refine h0 k ?_ ?_ <;> rcases e i hi with rfl | rfl <;> rcases e j hj with rfl | rfl <;>
    first | exact absurd rfl hij | assumption

/-- The cone is closed under nonnegative scaling. -/
theorem smul_mem {c : ℝ} (hc : 0 ≤ c) {x : Fin 3 → ℝ} (hx : x ∈ space) : c • x ∈ space := by
  obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hx
  exact ⟨i, j, hij, c * a, c * b, by positivity, by positivity, by simp [smul_smul]⟩

/-- The cone is closed. -/
theorem isClosed_space : IsClosed space := by
  have : space = ⋃ (i : Fin 4) (j : Fin 4) (_ : i ≠ j),
      {x | 0 ≤ weight i x ∧ 0 ≤ weight j x ∧
        x = weight i x • tetrahedronCorner i + weight j x • tetrahedronCorner j} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨i, j, hij, hi, hj, -, h⟩ := exists_eq_weight hx
      exact ⟨i, j, hij, hi, hj, h⟩
    · rintro ⟨i, j, hij, hi, hj, h⟩
      exact ⟨i, j, hij, _, _, hi, hj, h⟩
  rw [this]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => ?_
  exact (isClosed_le continuous_const (continuous_weight i)).inter
    ((isClosed_le continuous_const (continuous_weight j)).inter
      (isClosed_eq continuous_id (((continuous_weight i).smul continuous_const).add
        ((continuous_weight j).smul continuous_const))))

/-- The model of a vertex is the cone cut off by the unit box. -/
theorem vertexCone_eq : vertexCone = space ∩ Metric.closedBall 0 1 := by
  refine Subset.antisymm ?_ ?_
  · refine iUnion_subset fun i => iUnion_subset fun j => iUnion_subset fun hij => ?_
    intro x hx
    rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, mem_convexJoin] at hx
    obtain ⟨o, rfl, y, ⟨a, b, ha, hb, hab, rfl⟩, c, d, hc, hd, hcd, rfl⟩ := hx
    rw [smul_zero, zero_add, smul_add, smul_smul, smul_smul]
    refine ⟨⟨i, j, hij, d * a, d * b, by positivity, by positivity, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff, norm_combination hij (by positivity) (by positivity)]
    nlinarith
  · rintro x ⟨hx, hn⟩
    obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hx
    rw [mem_closedBall_zero_iff, norm_combination hij ha hb] at hn
    simp only [vertexCone, mem_iUnion]
    refine ⟨i, j, hij, ?_⟩
    have := (convex_convexHull ℝ ({0, tetrahedronCorner i, tetrahedronCorner j} :
        Set (Fin 3 → ℝ))).sum_mem (t := Finset.univ (α := Fin 3)) (w := ![1 - a - b, a, b])
      (z := ![0, tetrahedronCorner i, tetrahedronCorner j])
      (fun l _ => by fin_cases l <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun l _ => subset_convexHull ℝ _ (by fin_cases l <;> simp))
    simpa [Fin.sum_univ_three] using this

/-- The model of a vertex is a cone model. -/
theorem isConeModel_vertexCone : IsConeModel vertexCone :=
  isConeModel_of_cone vertexCone_eq isClosed_space (by simpa using smul_corner_mem le_rfl 0)
    fun _ ha _ => smul_mem ha

/-- The cone over three points times a line. -/
def tripleSpace : Set (Fin 3 → ℝ) :=
  {x | ∃ t : ℝ, ∃ k : Fin 3, ∃ s : ℝ, 0 ≤ s ∧ x = t • ![1, 0, 0] + s • wingEnd k}

/-- The three wing coordinates. -/
def wingCoord : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun y => max (y 1) 0, fun y => max (y 2) 0, fun y => max (-y 1) 0]

/-- The wing coordinates are continuous. -/
theorem continuous_wingCoord (k : Fin 3) : Continuous (wingCoord k) := by
  fin_cases k <;> simp [wingCoord] <;> fun_prop

/-- The wing coordinates on a wing. -/
theorem wingCoord_wing (t : ℝ) {s : ℝ} (hs : 0 ≤ s) (k l : Fin 3) :
    wingCoord l (t • ![1, 0, 0] + s • wingEnd k) = if l = k then s else 0 := by
  fin_cases k <;> fin_cases l <;> simp [wingCoord, wingEnd, hs]

/-- The first coordinate on a wing. -/
theorem apply_zero_wing (t s : ℝ) (k : Fin 3) :
    (t • (![1, 0, 0] : Fin 3 → ℝ) + s • wingEnd k) 0 = t := by
  fin_cases k <;> simp [wingEnd]

/-- The norm on a wing. -/
theorem norm_wing (t : ℝ) {s : ℝ} (hs : 0 ≤ s) (k : Fin 3) :
    ‖t • ![1, 0, 0] + s • wingEnd k‖ = max |t| s := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg t))).2
    fun l => ?_) (max_le ?_ ?_)
  · rw [Real.norm_eq_abs]
    fin_cases k <;> fin_cases l <;> simp [wingEnd, abs_of_nonneg hs, hs]
  · have := norm_le_pi_norm (t • ![1, 0, 0] + s • wingEnd k) 0
    rwa [Real.norm_eq_abs, apply_zero_wing] at this
  · fin_cases k
    · have := norm_le_pi_norm (t • ![1, 0, 0] + s • wingEnd 0) 1
      simpa [wingEnd, abs_of_nonneg hs] using this
    · have := norm_le_pi_norm (t • ![1, 0, 0] + s • wingEnd 1) 2
      simpa [wingEnd, abs_of_nonneg hs] using this
    · have := norm_le_pi_norm (t • ![1, 0, 0] + s • wingEnd 2) 1
      simpa [wingEnd, abs_of_nonneg hs] using this

/-- The cone over three points times a line is closed. -/
theorem isClosed_tripleSpace : IsClosed tripleSpace := by
  have : tripleSpace = ⋃ k : Fin 3,
      {x | 0 ≤ wingCoord k x ∧ x = x 0 • ![1, 0, 0] + wingCoord k x • wingEnd k} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t, k, s, hs, rfl⟩
      refine ⟨k, ?_, ?_⟩
      · rw [wingCoord_wing t hs, if_pos rfl]; exact hs
      · rw [wingCoord_wing t hs, apply_zero_wing, if_pos rfl]
    · rintro ⟨k, hk, h⟩
      exact ⟨x 0, k, _, hk, h⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun k =>
    (isClosed_le continuous_const (continuous_wingCoord k)).inter
      (isClosed_eq continuous_id (((continuous_apply 0).smul continuous_const).add
        ((continuous_wingCoord k).smul continuous_const)))

/-- The model of a triple point is the cone cut off by the unit box. -/
theorem tripleLine_eq : tripleLine = tripleSpace ∩ Metric.closedBall 0 1 := by
  ext x
  constructor
  · rintro ⟨t, k, s, ht, hs, hs1, rfl⟩
    exact ⟨⟨t, k, s, hs, rfl⟩,
      mem_closedBall_zero_iff.2 (by rw [norm_wing t hs]; exact max_le ht hs1)⟩
  · rintro ⟨⟨t, k, s, hs, rfl⟩, hn⟩
    rw [mem_closedBall_zero_iff, norm_wing t hs] at hn
    exact ⟨t, k, s, (le_max_left _ _).trans hn, hs, (le_max_right _ _).trans hn, rfl⟩

/-- The model of a triple point is a cone model. -/
theorem isConeModel_tripleLine : IsConeModel tripleLine :=
  isConeModel_of_cone tripleLine_eq isClosed_tripleSpace
    ⟨0, 0, 0, le_rfl, by simp⟩
    fun c hc _ ⟨t, k, s, hs, h⟩ => ⟨c * t, k, c * s, by positivity,
      by rw [h, smul_add, smul_smul, smul_smul]⟩

/-- An interior point of a sheet is a point of the disc kind. -/
theorem disc_of_pos (x : space) {i j : Fin 4} (hij : i ≠ j) (hi : 0 < weight i x.1)
    (hj : 0 < weight j x.1) : IsSpinePointOfKind space disc x := by
  set a := weight i x.1
  set b := weight j x.1
  set δ := min a b / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min hi hj)
  have hbd : ∀ y : disc, δ ≤ a + δ * y.1 0 ∧ δ ≤ b + δ * y.1 1 := fun y => by
    have h0 := mul_le_mul_of_nonneg_left (abs_le.1 y.2.2.1).1 hδ.le
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 y.2.2.2).1 hδ.le
    constructor <;> linarith [min_le_left a b, min_le_right a b]
  let f : disc → space := fun y =>
    ⟨(a + δ * y.1 0) • tetrahedronCorner i + (b + δ * y.1 1) • tetrahedronCorner j,
      i, j, hij, _, _, hδ.le.trans (hbd y).1, hδ.le.trans (hbd y).2, rfl⟩
  have hw : ∀ (y : disc) (k : Fin 4), weight k (f y).1 =
      (if k = i then a + δ * y.1 0 else 0) + if k = j then b + δ * y.1 1 else 0 := fun y k =>
    weight_combination hij (hδ.le.trans (hbd y).1) (hδ.le.trans (hbd y).2) k
  refine kind_of_map isConeModel_disc f (Continuous.subtype_mk (by
      have hp : ∀ l, Continuous fun y : disc => y.1 l := fun l =>
        (continuous_apply l).comp continuous_subtype_val
      exact ((continuous_const.add (continuous_const.mul (hp 0))).smul continuous_const).add
        ((continuous_const.add (continuous_const.mul (hp 1))).smul continuous_const)) _) (fun y y' h => ?_) (Subtype.ext ?_) ?_
  · have h0 := congrArg (fun z : space => weight i z.1) h
    have h1 := congrArg (fun z : space => weight j z.1) h
    simp only [hw, hij, hij.symm, if_true, if_false, add_zero, zero_add] at h0 h1
    refine Subtype.ext (funext fun l => ?_)
    fin_cases l
    · exact mul_left_cancel₀ hδ.ne' (add_left_cancel h0)
    · exact mul_left_cancel₀ hδ.ne' (add_left_cancel h1)
    · exact y.2.1.trans y'.2.1.symm
  · refine Eq.trans ?_ (eq_combination x.2 hij fun k hki hkj =>
      weight_eq_zero x.2 hij hi hj hki hkj).symm
    simp [f, a, b]
  · refine mem_of_superset (IsOpen.mem_nhds (s := {z : space | |weight i z.1 - a| < δ ∧
      |weight j z.1 - b| < δ}) ?_ (by simp [a, b, hδ])) ?_
    · have hc : ∀ k, Continuous fun z : space => weight k z.1 := fun k =>
        (continuous_weight k).comp continuous_subtype_val
      exact (isOpen_lt ((hc i).sub continuous_const).abs continuous_const).inter
        (isOpen_lt ((hc j).sub continuous_const).abs continuous_const)
    · rintro z ⟨h0, h1⟩
      refine ⟨⟨![(weight i z.1 - a) / δ, (weight j z.1 - b) / δ, 0], rfl, ?_, ?_⟩,
        Subtype.ext ?_⟩
      · simp [abs_div, abs_of_pos hδ, div_le_one hδ, h0.le]
      · simp [abs_div, abs_of_pos hδ, div_le_one hδ, h1.le]
      · rw [abs_lt] at h0 h1
        refine Eq.trans ?_ (eq_combination z.2 hij fun k hki hkj => weight_eq_zero z.2 hij
          (by linarith [min_le_left a b]) (by linarith [min_le_right a b]) hki hkj).symm
        simp [f, mul_div_cancel₀ _ hδ.ne']

/-- The point of the cone at distance `a` on the ray through a corner. -/
def onRay {a : ℝ} (ha : 0 ≤ a) (i : Fin 4) : space := ⟨_, smul_corner_mem ha i⟩

/-- A point of a ray other than the apex is a triple point. -/
theorem tripleLine_onRay {a : ℝ} (ha : 0 < a) (i : Fin 4) :
    IsSpinePointOfKind space tripleLine (onRay ha.le i) := by
  let g : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => (a * (1 + y 0 / 2)) • tetrahedronCorner i +
    ∑ k : Fin 3, (a / 2 * wingCoord k y) • tetrahedronCorner (i.succAbove k)
  have hwing : ∀ y ∈ tripleLine, ∃ k : Fin 3, ∃ s, 0 ≤ s ∧ |y 0| ≤ 1 ∧
      y = y 0 • ![1, 0, 0] + s • wingEnd k ∧
      g y = (a * (1 + y 0 / 2)) • tetrahedronCorner i +
        (a / 2 * s) • tetrahedronCorner (i.succAbove k) := by
    rintro _ ⟨t, k, s, ht, hs, hs1, rfl⟩
    refine ⟨k, s, hs, ?_, ?_, ?_⟩
    · rwa [apply_zero_wing]
    · rw [apply_zero_wing]
    · simp only [g, apply_zero_wing, wingCoord_wing t hs, mul_ite, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hpos : ∀ y ∈ tripleLine, 0 ≤ a * (1 + y 0 / 2) := fun y hy => by
    obtain ⟨k, s, -, ht, -⟩ := hwing y hy
    exact mul_nonneg ha.le (by linarith [(abs_le.1 ht).1])
  let f : tripleLine → space := fun y => ⟨g y, by
    obtain ⟨k, s, hs, -, -, hg⟩ := hwing y y.2
    exact ⟨i, i.succAbove k, (Fin.succAbove_ne i k).symm, _, _, hpos y y.2, by positivity, hg⟩⟩
  have hw : ∀ y : tripleLine, weight i (f y).1 = a * (1 + y.1 0 / 2) ∧
      ∀ l, weight (i.succAbove l) (f y).1 = a / 2 * wingCoord l y.1 := fun y => by
    obtain ⟨k, s, hs, -, hy, hg⟩ := hwing y y.2
    change weight i (g y) = _ ∧ ∀ l, weight (i.succAbove l) (g y) = _
    have hne := (Fin.succAbove_ne i k).symm
    rw [hg]
    refine ⟨?_, fun l => ?_⟩
    · rw [weight_combination hne (hpos y y.2) (by positivity), if_pos rfl, if_neg hne, add_zero]
    · rw [weight_combination hne (hpos y y.2) (by positivity),
        if_neg (Fin.succAbove_ne i l), zero_add]
      conv_rhs => rw [hy, wingCoord_wing _ hs]
      simp
  refine kind_of_map isConeModel_tripleLine f ?_ (fun y y' h => ?_) (Subtype.ext ?_) ?_
  · refine Continuous.subtype_mk ?_ _
    have := fun k => continuous_wingCoord k
    fun_prop
  · have h0 := congrArg (fun z : space => weight i z.1) h
    simp only [(hw _).1] at h0
    have hl : ∀ l, wingCoord l y.1 = wingCoord l y'.1 := fun l => by
      have := congrArg (fun z : space => weight (i.succAbove l) z.1) h
      simp only [(hw _).2] at this
      exact mul_left_cancel₀ (by positivity) this
    have ht : y.1 0 = y'.1 0 := by linarith [mul_left_cancel₀ ha.ne' h0]
    obtain ⟨t, k, s, -, hs, -, hy⟩ := y.2
    obtain ⟨t', k', s', -, hs', -, hy'⟩ := y'.2
    have tot : ∀ (t : ℝ) {s : ℝ}, 0 ≤ s → ∀ k, ∑ l, wingCoord l (t • ![1, 0, 0] + s • wingEnd k) •
        wingEnd l = s • wingEnd k := fun t s hs k => by
      rw [Finset.sum_eq_single k (fun l _ hl => by rw [wingCoord_wing t hs, if_neg hl, zero_smul])
        (by simp), wingCoord_wing t hs, if_pos rfl]
    refine Subtype.ext ?_
    rw [hy, hy'] at ht
    simp only [apply_zero_wing] at ht
    rw [hy, hy', ← tot t hs k, ← tot t' hs' k', ← hy, ← hy', ht]
    simp only [hl]
  · simp [f, g, onRay, wingCoord, Fin.sum_univ_three]
  · refine mem_of_superset (IsOpen.mem_nhds (s := {z : space | |weight i z.1 - a| < a / 2 ∧
      ∀ l, weight (i.succAbove l) z.1 < a / 2}) ?_ ?_) ?_
    · have hc : ∀ k, Continuous fun z : space => weight k z.1 := fun k =>
        (continuous_weight k).comp continuous_subtype_val
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_lt ((hc i).sub continuous_const).abs continuous_const).inter
        (isOpen_iInter_of_finite fun l => isOpen_lt (hc _) continuous_const)
    · simp [onRay, weight_smul ha.le, ha, Fin.succAbove_ne]
    · rintro z ⟨h0, h1⟩
      obtain ⟨l, hl⟩ : ∃ l, ∀ k, k ≠ i → k ≠ i.succAbove l → weight k z.1 = 0 := by
        rw [abs_lt] at h0
        by_cases h : ∃ l, 0 < weight (i.succAbove l) z.1
        · obtain ⟨l, hl⟩ := h
          exact ⟨l, fun k => weight_eq_zero z.2 (Fin.succAbove_ne i l).symm (by linarith) hl⟩
        · refine ⟨0, fun k hk _ => ?_⟩
          obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
          exact le_antisymm (not_lt.1 fun h' => h ⟨l, h'⟩) (weight_nonneg z.2 _)
      have hb : |2 * (weight i z.1 / a - 1)| ≤ 1 := by
        rw [abs_le]; rw [abs_lt] at h0
        have e : weight i z.1 / a * a = weight i z.1 := div_mul_cancel₀ _ ha.ne'
        constructor <;> nlinarith
      have hs : 0 ≤ 2 * weight (i.succAbove l) z.1 / a :=
        div_nonneg (by linarith [weight_nonneg z.2 (i.succAbove l)]) ha.le
      refine ⟨⟨_, _, l, _, hb, hs, ?_, rfl⟩, Subtype.ext ?_⟩
      · rw [div_le_one ha]; linarith [h1 l]
      · refine Eq.trans ?_ (eq_combination z.2 (Fin.succAbove_ne i l).symm hl).symm
        simp only [f, g, apply_zero_wing, wingCoord_wing _ hs, mul_ite, mul_zero, ite_smul,
          zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        congr 2
        · field_simp; ring
        · field_simp

/-- The apex is a vertex. -/
theorem vertexCone_apex : IsSpinePointOfKind space vertexCone (onRay le_rfl 0) := by
  refine kind_of_map isConeModel_vertexCone
    (fun y => ⟨y.1, ((vertexCone_eq.subset) y.2).1⟩) (by fun_prop)
    (fun y y' h => Subtype.ext (congrArg (fun z : space => z.1) h)) (Subtype.ext (by simp [onRay])) ?_
  refine mem_of_superset (Metric.isOpen_ball.preimage continuous_subtype_val |>.mem_nhds
    (x := onRay le_rfl 0) (show _ ∈ Metric.ball (0 : Fin 3 → ℝ) 1 by simp [onRay]))
    fun z hz => ⟨⟨z.1, ?_⟩, rfl⟩
  rw [vertexCone_eq]
  exact ⟨z.2, Metric.ball_subset_closedBall hz⟩

/-- A plane through the four rays, missing the two sheets over a pair of opposite edges. -/
def plane (u : Fin 2 → ℝ) : Fin 3 → ℝ := ![u 0, (|u 0 + u 1| - |u 0 - u 1|) / 2, u 1]

/-- The plane lies in the cone. -/
theorem plane_mem (u : Fin 2 → ℝ) : plane u ∈ space := by
  rcases le_total |u 1| |u 0| with h | h <;> [rcases le_total 0 (u 0) with h' | h';
    rcases le_total 0 (u 1) with h' | h'] <;> rw [abs_le] at *
  · refine ⟨0, 1, by decide, (u 0 + u 1) / 2, (u 0 - u 1) / 2, ?_, ?_, funext fun l => ?_⟩
    all_goals rw [abs_of_nonneg h'] at h
    · linarith [h.1]
    · linarith [h.2]
    · fin_cases l <;> simp [plane, tetrahedronCorner,
        abs_of_nonneg (show 0 ≤ u 0 + u 1 by linarith [h.1]),
        abs_of_nonneg (show 0 ≤ u 0 - u 1 by linarith [h.2])] <;> ring
  · refine ⟨2, 3, by decide, (-u 0 - u 1) / 2, (u 1 - u 0) / 2, ?_, ?_, funext fun l => ?_⟩
    all_goals rw [abs_of_nonpos h'] at h
    · linarith [h.2]
    · linarith [h.1]
    · fin_cases l <;> simp [plane, tetrahedronCorner,
        abs_of_nonpos (show u 0 + u 1 ≤ 0 by linarith [h.2]),
        abs_of_nonpos (show u 0 - u 1 ≤ 0 by linarith [h.1])] <;> ring
  · refine ⟨0, 3, by decide, (u 1 + u 0) / 2, (u 1 - u 0) / 2, ?_, ?_, funext fun l => ?_⟩
    all_goals rw [abs_of_nonneg h'] at h
    · linarith [h.1]
    · linarith [h.2]
    · fin_cases l <;> simp [plane, tetrahedronCorner,
        abs_of_nonneg (show 0 ≤ u 0 + u 1 by linarith [h.1]),
        abs_of_nonpos (show u 0 - u 1 ≤ 0 by linarith [h.2])] <;> ring
  · refine ⟨1, 2, by decide, (u 0 - u 1) / 2, (-u 0 - u 1) / 2, ?_, ?_, funext fun l => ?_⟩
    all_goals rw [abs_of_nonpos h'] at h
    · linarith [h.1]
    · linarith [h.2]
    · fin_cases l <;> simp [plane, tetrahedronCorner,
        abs_of_nonpos (show u 0 + u 1 ≤ 0 by linarith [h.2]),
        abs_of_nonneg (show 0 ≤ u 0 - u 1 by linarith [h.1])] <;> ring

/-- No point of a ray, the apex included, is a point of the disc kind. -/
theorem not_disc_onRay {a : ℝ} (ha : 0 ≤ a) (i : Fin 4) :
    ¬IsSpinePointOfKind space disc (onRay ha i) := by
  set u : Fin 2 → ℝ := ![a * tetrahedronCorner i 0, a * tetrahedronCorner i 2]
  have hu : (⟨plane u, plane_mem u⟩ : space) = onRay ha i := by
    refine Subtype.ext (funext fun l => ?_)
    fin_cases i <;> fin_cases l <;>
      simp [onRay, plane, u, tetrahedronCorner] <;> ring_nf <;>
      simp only [abs_neg, abs_mul, abs_two, abs_of_nonneg ha] <;> ring
  rw [← hu]
  refine not_disc_of_plane isOpen_univ (p := fun v => (⟨plane v, plane_mem v⟩ : space))
    (Continuous.continuousOn (by unfold plane; fun_prop)) (fun v _ w _ h => funext fun l => ?_)
    (mem_univ u) ?_
  · have h' : plane v = plane w := congrArg Subtype.val h
    fin_cases l
    · exact congrFun h' 0
    · exact congrFun h' 2
  rw [hu, Metric.mem_nhds_iff]
  rintro ⟨ε, hε, hsub⟩
  have hne : i ≠ i + 2 := by fin_cases i <;> decide
  have hp : (0 : ℝ) ≤ a + ε / 4 := by linarith
  let z : space := ⟨_, i, i + 2, hne, a + ε / 4, ε / 4, hp, by linarith, rfl⟩
  have hz : z ∈ Metric.ball (onRay ha i) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    change ‖(a + ε / 4) • tetrahedronCorner i + (ε / 4) • tetrahedronCorner (i + 2) -
      a • tetrahedronCorner i‖ < ε
    rw [show (a + ε / 4) • tetrahedronCorner i + (ε / 4) • tetrahedronCorner (i + 2) -
      a • tetrahedronCorner i = (ε / 4) • tetrahedronCorner i +
        (ε / 4) • tetrahedronCorner (i + 2) by module,
      norm_combination hne (by linarith) (by linarith)]
    linarith
  obtain ⟨v, -, hv⟩ := hsub hz
  have hv' : plane v = z.1 := congrArg Subtype.val hv
  have h0 := congrFun hv' 0
  have h1 := congrFun hv' 1
  have h2 := congrFun hv' 2
  fin_cases i <;> simp [plane, z, tetrahedronCorner] at h0 h1 h2 <;> rw [h0, h2] at h1 <;>
    ring_nf at h1 <;> grind

/-- Every point of the cone is on a ray or inside a sheet. -/
theorem ray_or_sheet (x : space) :
    (∃ a, ∃ ha : 0 ≤ a, ∃ i, x = onRay ha i) ∨
      ∃ i j, i ≠ j ∧ 0 < weight i x.1 ∧ 0 < weight j x.1 := by
  obtain ⟨i, j, hij, hi, hj, -, hx⟩ := exists_eq_weight x.2
  rcases hi.eq_or_lt' with h | h
  · exact Or.inl ⟨_, hj, j, Subtype.ext (hx.trans (by simp [onRay, h]))⟩
  rcases hj.eq_or_lt' with h' | h'
  · exact Or.inl ⟨_, hi, i, Subtype.ext (hx.trans (by simp [onRay, h']))⟩
  exact Or.inr ⟨i, j, hij, h, h'⟩

end TetrahedralCone

namespace SpinePointKinds

open SpineModel TetrahedralCone

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A point of the vertex kind is not of the disc kind. -/
theorem not_disc_of_vertexCone {x : X} (h : IsSpinePointOfKind X vertexCone x) :
    ¬IsSpinePointOfKind X disc x := by
  obtain ⟨O, e, c, hO, he, hc, rfl⟩ := exists_local isConeModel_vertexCone vertexCone_eq h
  rw [kind_openEmbedding_iff he isConeModel_disc,
    ← kind_openEmbedding_iff hO.isOpenEmbedding_subtypeVal isConeModel_disc,
    show c.1 = onRay le_rfl 0 from Subtype.ext (by simpa [onRay] using hc)]
  exact not_disc_onRay _ _

/-- The centre of the triple space is not of the disc kind. -/
theorem not_disc_centre {c : tripleSpace} (hc : (c : Fin 3 → ℝ) = 0) :
    ¬IsSpinePointOfKind tripleSpace disc c := by
  obtain ⟨O, e, d, hO, he, hd, hed⟩ :=
    exists_local isConeModel_tripleLine tripleLine_eq (tripleLine_onRay zero_lt_one 0)
  rw [show c = d.1 from Subtype.ext (hc.trans hd.symm),
    kind_openEmbedding_iff hO.isOpenEmbedding_subtypeVal isConeModel_disc,
    ← kind_openEmbedding_iff he isConeModel_disc, hed]
  exact not_disc_onRay _ _

/-- A point of the triple kind is not of the disc kind. -/
theorem not_disc_of_tripleLine {x : X} (h : IsSpinePointOfKind X tripleLine x) :
    ¬IsSpinePointOfKind X disc x := by
  obtain ⟨O, e, c, hO, he, hc, rfl⟩ := exists_local isConeModel_tripleLine tripleLine_eq h
  rw [kind_openEmbedding_iff he isConeModel_disc,
    ← kind_openEmbedding_iff hO.isOpenEmbedding_subtypeVal isConeModel_disc]
  exact not_disc_centre hc

/-- Off the axis the triple space consists of disc points. -/
theorem disc_off_axis (x : tripleSpace) {t s : ℝ} {k : Fin 3} (hs : 0 < s)
    (hx : (x : Fin 3 → ℝ) = t • ![1, 0, 0] + s • wingEnd k) :
    IsSpinePointOfKind tripleSpace disc x := by
  have hb : ∀ y : disc, 0 ≤ s + s / 2 * y.1 1 := fun y => by
    nlinarith [(abs_le.1 y.2.2.2).1]
  let f : disc → tripleSpace := fun y =>
    ⟨(t + y.1 0) • ![1, 0, 0] + (s + s / 2 * y.1 1) • wingEnd k, _, k, _, hb y, rfl⟩
  have h0 : ∀ y, (f y).1 0 = t + y.1 0 := fun y => apply_zero_wing _ _ k
  have h1 : ∀ y, wingCoord k (f y).1 = s + s / 2 * y.1 1 := fun y => by
    change wingCoord k (_ + _) = _
    rw [wingCoord_wing _ (hb y), if_pos rfl]
  refine kind_of_map isConeModel_disc f (Continuous.subtype_mk (by
      have hp : ∀ l, Continuous fun y : disc => y.1 l := fun l =>
        (continuous_apply l).comp continuous_subtype_val
      exact ((continuous_const.add (hp 0)).smul continuous_const).add
        ((continuous_const.add (continuous_const.mul (hp 1))).smul continuous_const)) _)
    (fun y y' h => ?_) (Subtype.ext (by simp [f, hx])) ?_
  · have e0 := congrArg (fun z : tripleSpace => z.1 0) h
    have e1 := congrArg (fun z : tripleSpace => wingCoord k z.1) h
    simp only [h0] at e0
    simp only [h1] at e1
    refine Subtype.ext (funext fun l => ?_)
    fin_cases l
    · exact add_left_cancel e0
    · exact mul_left_cancel₀ (half_pos hs).ne' (add_left_cancel e1)
    · exact y.2.1.trans y'.2.1.symm
  · refine mem_of_superset (IsOpen.mem_nhds (s := {z : tripleSpace | |z.1 0 - t| < 1 ∧
      |wingCoord k z.1 - s| < s / 2}) ?_ ?_) ?_
    · exact (isOpen_lt (((continuous_apply 0).comp continuous_subtype_val).sub
        continuous_const).abs continuous_const).inter
        (isOpen_lt (((continuous_wingCoord k).comp continuous_subtype_val).sub
          continuous_const).abs continuous_const)
    · refine ⟨?_, ?_⟩
      · rw [hx, apply_zero_wing, sub_self, abs_zero]; exact one_pos
      · rw [hx, wingCoord_wing _ hs.le, if_pos rfl, sub_self, abs_zero]; exact half_pos hs
    · rintro ⟨z, t', k', s', hs', rfl⟩ ⟨hz0, hz1⟩
      simp only [apply_zero_wing, wingCoord_wing _ hs'] at hz0 hz1
      have hk : k = k' := by
        by_contra hk
        rw [if_neg hk, zero_sub, abs_neg, abs_of_pos hs] at hz1
        linarith
      subst hk
      rw [if_pos rfl] at hz1
      refine ⟨⟨![t' - t, (s' - s) / (s / 2), 0], rfl, hz0.le, ?_⟩, Subtype.ext ?_⟩
      · simpa [abs_div, abs_of_pos (half_pos hs), div_le_one (half_pos hs)] using hz1.le
      · simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ (half_pos hs).ne']
        simp

/-- A point of the vertex kind is not of the triple kind. -/
theorem not_tripleLine_of_vertexCone {x : X} (h : IsSpinePointOfKind X vertexCone x) :
    ¬IsSpinePointOfKind X tripleLine x := by
  intro h'
  obtain ⟨O, e, c, hO, he, hc, hec⟩ := exists_local isConeModel_vertexCone vertexCone_eq h
  obtain ⟨O', e', c', hO', he', hc', hec'⟩ := exists_local isConeModel_tripleLine tripleLine_eq h'
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 ((hO.isOpenEmbedding_subtypeVal.isOpenMap _
    (he'.isOpen_range.preimage he.continuous)).mem_nhds
      ⟨c, (hec.trans hec'.symm ▸ mem_range_self c' : e c ∈ range e'), rfl⟩)
  let I := Icc (0 : ℝ) (ρ / 2)
  have hin : ∀ (i : Fin 4) (a : I), ∃ z : O, e z ∈ range e' ∧ z.1 = onRay a.2.1 i := fun i a => by
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, hc, dist_zero_right]
    have hn := norm_combination (b := 0) (show i ≠ i + 1 by fin_cases i <;> decide) a.2.1 le_rfl
    simp only [zero_smul, add_zero] at hn
    change ‖a.1 • tetrahedronCorner i‖ < ρ
    rw [hn]
    linarith [a.2.2]
  choose z hz hzv using hin
  choose w hw using hz
  have hwc : ∀ i, Continuous (w i) := fun i => by
    refine he'.isInducing.continuous_iff.2 ?_
    rw [show e' ∘ w i = e ∘ z i from funext (hw i)]
    refine he.continuous.comp (IsEmbedding.subtypeVal.isInducing.continuous_iff.2 ?_)
    rw [show Subtype.val ∘ z i = fun a : I => onRay a.2.1 i from funext (hzv i)]
    exact Continuous.subtype_mk (continuous_subtype_val.smul continuous_const) _
  let G : Fin 4 → I → ℝ := fun i a => (w i a).1.1 0
  have hGc : ∀ i, Continuous (G i) := fun i =>
    (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_subtype_val.comp (hwc i)))
  have hweq : ∀ i a, (w i a).1.1 = G i a • ![1, 0, 0] := fun i a => by
    have hnd : ¬IsSpinePointOfKind tripleSpace disc (w i a).1 := by
      rw [kind_openEmbedding_iff hO'.isOpenEmbedding_subtypeVal isConeModel_disc,
        ← kind_openEmbedding_iff he' isConeModel_disc, hw, kind_openEmbedding_iff he
          isConeModel_disc, ← kind_openEmbedding_iff hO.isOpenEmbedding_subtypeVal
          isConeModel_disc, hzv]
      exact not_disc_onRay _ _
    obtain ⟨t, k, s, hs, hy⟩ := (w i a).1.2
    rcases hs.eq_or_lt' with rfl | hpos
    · simp only [G, hy, apply_zero_wing]
      simp
    · exact absurd (disc_off_axis _ hpos hy) hnd
  have hinj : ∀ i j (a b : I), G i a = G j b → a.1 = b.1 ∧ (a.1 = 0 ∨ i = j) := by
    intro i j a b hab
    have hwe : w i a = w j b := Subtype.ext (Subtype.ext (by rw [hweq, hweq, hab]))
    have hze : onRay a.2.1 i = onRay b.2.1 j := by
      rw [← hzv, ← hzv, he.injective (a₁ := z i a) (a₂ := z j b) (by rw [← hw, ← hw, hwe])]
    have hi := congrArg (fun y : space => weight i y.1) hze
    have hj := congrArg (fun y : space => weight j y.1) hze
    simp only [onRay, weight_smul a.2.1, weight_smul b.2.1, if_pos] at hi hj
    by_cases hij : i = j
    · subst hij; simpa using hi
    · rw [if_neg hij] at hi
      rw [if_neg (Ne.symm hij)] at hj
      exact ⟨hi.trans hj, Or.inl hi⟩
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, by linarith⟩
  let top : I := ⟨ρ / 2, by linarith, le_rfl⟩
  have hzero : ∀ i, G i ⟨0, h0I⟩ = 0 := fun i => by
    have : w i ⟨0, h0I⟩ = c' := he'.injective (by
      rw [hw, hec', ← hec]
      exact congrArg e (Subtype.ext ((hzv _ _).trans (Subtype.ext (by simp [onRay, hc])))))
    simp only [G, this, hc', Pi.zero_apply]
  have hne : ∀ i, G i top ≠ 0 := fun i h => by
    have := (hinj i i top ⟨0, h0I⟩ (h.trans (hzero i).symm)).1
    simp only [top] at this
    linarith
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  have hclash : ∀ i j, i ≠ j → G i top ∈ uIcc (G j ⟨0, h0I⟩) (G j top) → False := by
    intro i j hij hm
    obtain ⟨b, hb⟩ : G i top ∈ range (G j) :=
      (isPreconnected_range (hGc j)).ordConnected.uIcc_subset (mem_range_self _)
        (mem_range_self _) hm
    refine hij ((hinj i j top b hb.symm).2.resolve_left fun h => ?_)
    simp only [top] at h
    linarith
  obtain ⟨i, j, hij, hsgn⟩ : ∃ i j : Fin 4, i ≠ j ∧ (0 < G i top ↔ 0 < G j top) := by
    by_cases h1 : 0 < G 0 top ↔ 0 < G 1 top
    · exact ⟨0, 1, by decide, h1⟩
    by_cases h2 : 0 < G 0 top ↔ 0 < G 2 top
    · exact ⟨0, 2, by decide, h2⟩
    exact ⟨1, 2, by decide, by tauto⟩
  rcases le_total |G i top| |G j top| with h | h
  · refine hclash i j hij ?_
    rw [hzero, mem_uIcc]
    rcases (hne i).lt_or_gt with hi | hi
    · rw [abs_of_neg hi, abs_of_nonpos (not_lt.1 (mt hsgn.2 hi.not_gt))] at h
      exact Or.inr ⟨by linarith, hi.le⟩
    · rw [abs_of_pos hi, abs_of_pos (hsgn.1 hi)] at h
      exact Or.inl ⟨hi.le, h⟩
  · refine hclash j i hij.symm ?_
    rw [hzero, mem_uIcc]
    rcases (hne j).lt_or_gt with hi | hi
    · rw [abs_of_neg hi, abs_of_nonpos (not_lt.1 (mt hsgn.1 hi.not_gt))] at h
      exact Or.inr ⟨by linarith, hi.le⟩
    · rw [abs_of_pos hi, abs_of_pos (hsgn.2 hi)] at h
      exact Or.inl ⟨hi.le, h⟩

end SpinePointKinds

namespace TetrahedralCone

open SpineModel SpinePointKinds

/-- Every point of the cone has one of the three kinds. -/
theorem exists_kind (x : space) : IsSpinePointOfKind space disc x ∨
    IsSpinePointOfKind space tripleLine x ∨ IsSpinePointOfKind space vertexCone x := by
  rcases ray_or_sheet x with ⟨a, ha, i, rfl⟩ | ⟨i, j, hij, hi, hj⟩
  · rcases ha.eq_or_lt with rfl | ha'
    · refine Or.inr (Or.inr ?_)
      convert vertexCone_apex using 1
      simp [onRay]
    · exact Or.inr (Or.inl (tripleLine_onRay ha' i))
  · exact Or.inl (disc_of_pos x hij hi hj)

/-- The apex is the only vertex of the cone. -/
theorem mem_spineVertices_iff (x : space) : x ∈ spineVertices space ↔ (x : Fin 3 → ℝ) = 0 := by
  constructor
  · intro h
    rcases ray_or_sheet x with ⟨a, ha, i, rfl⟩ | ⟨i, j, hij, hi, hj⟩
    · rcases ha.eq_or_lt with rfl | ha'
      · simp [onRay]
      · exact absurd (tripleLine_onRay ha' i) (not_tripleLine_of_vertexCone h)
    · exact absurd (disc_of_pos x hij hi hj) (not_disc_of_vertexCone h)
  · intro h
    rw [show x = onRay le_rfl 0 from Subtype.ext (by simpa [onRay] using h)]
    exact vertexCone_apex

/-- The singular set of the cone is the union of the four rays. -/
theorem mem_spineSingularSet_iff (x : space) :
    x ∈ spineSingularSet space ↔ ∃ a, ∃ ha : 0 ≤ a, ∃ i, x = onRay ha i := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases ray_or_sheet x with h' | ⟨i, j, hij, hi, hj⟩
    · exact h'
    · rcases h with h | h
      · exact absurd (disc_of_pos x hij hi hj) (not_disc_of_tripleLine h)
      · exact absurd (disc_of_pos x hij hi hj) (not_disc_of_vertexCone h)
  · rintro ⟨a, ha, i, rfl⟩
    rcases exists_kind (onRay ha i) with h | h
    · exact absurd h (not_disc_onRay ha i)
    · exact h

end TetrahedralCone
