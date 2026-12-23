/-
Coning a map of the boundary of a simplex, with a count of affine pieces.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The cone over a map of the boundary of a simplex

A point of a simplex is `c + s • (x - c)` for the centroid `c`, one `s` of `[0, 1]`, and a point
`x` of the boundary, one if `s` is not zero.  A map of the boundary extends by
`c' + s • (g x - c')`.  Where `g` is one of `K` affine maps the extension is one of `n * K`,
`n` the number of vertices: on the cone over a facet the level `s` is affine.

## Main definitions

* `LowDimensionalTopology.Tower.coneLevel`: the level of a point.
* `LowDimensionalTopology.Tower.coneExtend`: the extension.

## Main results

* `LowDimensionalTopology.Tower.exists_coneExtend_pieces`: the count of pieces.
* `LowDimensionalTopology.Tower.bijOn_coneExtend`: bijections of boundaries give bijections of simplices.
* `LowDimensionalTopology.Tower.continuousOn_coneExtend`: continuity.
-/

open Set Filter Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι ι' E F : Type*} [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The centre of a simplex. -/
def coneCentre (b : AffineBasis ι ℝ E) : E :=
  Finset.univ.centroid ℝ b

/-- The barycentric coordinates of the centre. -/
theorem coord_coneCentre (b : AffineBasis ι ℝ E) (i : ι) :
    b.coord i (coneCentre b) = (Fintype.card ι : ℝ)⁻¹ := by
  rw [coneCentre, Finset.centroid_def, b.coord_apply_combination_of_mem (Finset.mem_univ i)
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
  simp [Finset.centroidWeights]

/-- The level of a point: one on the boundary and zero at the centre. -/
def coneLevel (b : AffineBasis ι ℝ E) (y : E) : ℝ :=
  1 - Fintype.card ι * Finset.univ.inf' Finset.univ_nonempty fun i => b.coord i y

/-- The level is taken at some coordinate. -/
theorem exists_coneLevel_eq (b : AffineBasis ι ℝ E) (y : E) :
    ∃ i, coneLevel b y = 1 - Fintype.card ι * b.coord i y := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => b.coord i y
  exact ⟨i, by rw [coneLevel, hi]⟩

/-- Every coordinate gives at most the level. -/
theorem le_coneLevel (b : AffineBasis ι ℝ E) (y : E) (i : ι) :
    1 - Fintype.card ι * b.coord i y ≤ coneLevel b y := by
  have h : (Finset.univ.inf' Finset.univ_nonempty fun i => b.coord i y) ≤ b.coord i y :=
    Finset.inf'_le (fun i => b.coord i y) (Finset.mem_univ i)
  rw [coneLevel]
  have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

/-- The level is nowhere negative. -/
theorem coneLevel_nonneg (b : AffineBasis ι ℝ E) (y : E) : 0 ≤ coneLevel b y := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => le_coneLevel b y i
  simp only [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    b.sum_coord_apply_eq_one, Finset.card_univ, nsmul_eq_mul, mul_one, sub_self] at h
  exact (mul_nonneg_iff_of_pos_left (Nat.cast_pos.2 Fintype.card_pos)).1 h

/-- Only the centre has level zero. -/
theorem eq_coneCentre (b : AffineBasis ι ℝ E) {y : E} (h : coneLevel b y = 0) :
    y = coneCentre b := by
  refine b.ext_elem fun i => ?_
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hi : ∀ j, (Fintype.card ι : ℝ)⁻¹ ≤ b.coord j y := fun j => by
    have := le_coneLevel b y j
    rw [h] at this
    rw [inv_le_iff_one_le_mul₀ hn]
    linarith
  have hsum : ∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ = ∑ j, b.coord j y := by
    rw [b.sum_coord_apply_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hn.ne']
  rw [coord_coneCentre, eq_comm]
  exact (Finset.sum_eq_sum_iff_of_le fun j _ => hi j).1 hsum i (Finset.mem_univ i)

/-- The point at level `r` over `x`. -/
def coneAt (b : AffineBasis ι ℝ E) (r : ℝ) (x : E) : E :=
  coneCentre b + r • (x - coneCentre b)

/-- Coordinates of a point over another. -/
theorem coord_coneAt (b : AffineBasis ι ℝ E) (r : ℝ) (x : E) (i : ι) :
    b.coord i (coneAt b r x) =
      (1 - r) * (Fintype.card ι : ℝ)⁻¹ + r * b.coord i x := by
  have : coneAt b r x = AffineMap.lineMap (coneCentre b) x r := by
    rw [coneAt, AffineMap.lineMap_apply_module']
    abel
  rw [this, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, coord_coneCentre]

/-- Levels multiply. -/
theorem coneLevel_coneAt (b : AffineBasis ι ℝ E) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    coneLevel b (coneAt b r x) = r * coneLevel b x := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_coneLevel_eq b (coneAt b r x)
    rw [hi, coord_coneAt]
    have := mul_le_mul_of_nonneg_left (le_coneLevel b x i) hr
    field_simp
    linarith
  · obtain ⟨i, hi⟩ := exists_coneLevel_eq b x
    refine le_trans (le_of_eq ?_) (le_coneLevel b _ i)
    rw [hi, coord_coneAt]
    field_simp
    ring

/-- The point over which a point lies. -/
def coneBase (b : AffineBasis ι ℝ E) (y : E) : E :=
  coneAt b (coneLevel b y)⁻¹ y

/-- A point lies over its base. -/
theorem coneAt_coneBase (b : AffineBasis ι ℝ E) {y : E} (h : coneLevel b y ≠ 0) :
    coneAt b (coneLevel b y) (coneBase b y) = y := by
  simp [coneBase, coneAt, smul_smul, h]

/-- The base has level one. -/
theorem coneLevel_coneBase (b : AffineBasis ι ℝ E) {y : E} (h : coneLevel b y ≠ 0) :
    coneLevel b (coneBase b y) = 1 := by
  rw [coneBase, coneLevel_coneAt b (inv_nonneg.2 (coneLevel_nonneg b y)), inv_mul_cancel₀ h]

/-- The base of a point over a boundary point is that point. -/
theorem coneBase_coneAt (b : AffineBasis ι ℝ E) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : coneLevel b x = 1) : coneBase b (coneAt b r x) = x := by
  rw [coneBase, coneLevel_coneAt b hr.le, hx, mul_one]
  simp [coneAt, smul_smul, hr.ne']

/-- **The extension** of `g` by the cone from the centre to the point `c`. -/
def coneExtend (b : AffineBasis ι ℝ E) (c : F) (g : E → F) (y : E) : F :=
  c + coneLevel b y • (g (coneBase b y) - c)

/-- The extension agrees with the map at level one. -/
theorem coneExtend_eq (b : AffineBasis ι ℝ E) (c : F) (g : E → F) {x : E}
    (hx : coneLevel b x = 1) : coneExtend b c g x = g x := by
  simp [coneExtend, coneBase, coneAt, hx]

/-- **The count of pieces.**  If `g` is everywhere one of `K` affine maps, the extension is
everywhere one of `n * K`. -/
theorem exists_coneExtend_pieces (b : AffineBasis ι ℝ E) (c : F) {g : E → F} {K : ℕ}
    (A : Fin K → E →ᵃ[ℝ] F) (hA : ∀ x, ∃ j, g x = A j x) :
    ∃ B : Fin (Fintype.card ι * K) → E →ᵃ[ℝ] F, ∀ y, ∃ j, coneExtend b c g y = B j y := by
  classical
  let e : Fin (Fintype.card ι * K) ≃ ι × Fin K :=
    finProdFinEquiv.symm.trans ((Fintype.equivFin ι).symm.prodCongr (Equiv.refl _))
  -- on the cone over a facet where `g` is `A j`
  let M : ι × Fin K → E →ᵃ[ℝ] F := fun p =>
    AffineMap.const ℝ E (c - (A p.2).linear (coneCentre b)) + (A p.2).linear.toAffineMap +
      ((LinearMap.toSpanSingleton ℝ F (A p.2 (coneCentre b) - c)).toAffineMap.comp
        (AffineMap.const ℝ E 1 - (Fintype.card ι : ℝ) • b.coord p.1))
  refine ⟨fun k => M (e k), fun y => ?_⟩
  obtain ⟨i, hi⟩ := exists_coneLevel_eq b y
  obtain ⟨j, hj⟩ := hA (coneBase b y)
  refine ⟨e.symm (i, j), ?_⟩
  simp only [e.apply_symm_apply, M, AffineMap.coe_add, AffineMap.coe_const, Pi.add_apply,
    Function.const_apply, LinearMap.coe_toAffineMap, AffineMap.coe_comp, Function.comp_apply,
    AffineMap.coe_sub, AffineMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
    LinearMap.toSpanSingleton_apply, smul_eq_mul, ← hi]
  rcases eq_or_ne (coneLevel b y) 0 with h0 | h0
  · obtain rfl := eq_coneCentre b h0
    simp [coneExtend, h0]
  · have hb : A j (coneBase b y) =
        A j (coneCentre b) + (coneLevel b y)⁻¹ • (A j).linear (y - coneCentre b) := by
      rw [← map_smul, add_comm, ← vadd_eq_add, ← AffineMap.map_vadd, vadd_eq_add, coneBase,
        coneAt, add_comm]
    rw [coneExtend, hj, hb, map_sub, smul_sub (coneLevel b y) _ c, smul_add, smul_smul,
      mul_inv_cancel₀ h0, one_smul, smul_sub]
    abel

/-- **Bijectivity.**  A bijection of the boundaries extends to a bijection of the simplices. -/
theorem bijOn_coneExtend (b : AffineBasis ι ℝ E) (b' : AffineBasis ι' ℝ F) {g : E → F}
    (hg : BijOn g {x | coneLevel b x = 1} {z | coneLevel b' z = 1}) :
    BijOn (coneExtend b (coneCentre b') g) {y | coneLevel b y ≤ 1} {z | coneLevel b' z ≤ 1} := by
  have hat : ∀ y, coneExtend b (coneCentre b') g y =
      coneAt b' (coneLevel b y) (g (coneBase b y)) := fun y => rfl
  have hlev : ∀ y, coneLevel b' (coneExtend b (coneCentre b') g y) = coneLevel b y := fun y => by
    rw [hat, coneLevel_coneAt b' (coneLevel_nonneg b y)]
    rcases eq_or_ne (coneLevel b y) 0 with h | h
    · rw [h, zero_mul]
    · rw [hg.mapsTo (coneLevel_coneBase b h), mul_one]
  refine ⟨fun y hy => (hlev y).trans_le hy, fun y _ z _ he => ?_, fun z hz => ?_⟩
  · have hs : coneLevel b y = coneLevel b z := by rw [← hlev, he, hlev]
    rcases eq_or_ne (coneLevel b y) 0 with h | h
    · exact (eq_coneCentre b h).trans (eq_coneCentre b (hs ▸ h)).symm
    have hpos := (coneLevel_nonneg b y).lt_of_ne' h
    have hgy := hg.mapsTo (coneLevel_coneBase b h)
    have hgz := hg.mapsTo (coneLevel_coneBase b (hs ▸ h))
    have := congrArg (coneBase b') he
    rw [hat, hat, ← hs, coneBase_coneAt b' hpos hgy, coneBase_coneAt b' hpos hgz] at this
    rw [← coneAt_coneBase b h, ← coneAt_coneBase b (hs ▸ h : coneLevel b z ≠ 0), ← hs,
      hg.injOn (coneLevel_coneBase b h) (coneLevel_coneBase b (hs ▸ h)) this]
  · rcases eq_or_ne (coneLevel b' z) 0 with h | h
    · refine ⟨coneCentre b, ?_, ?_⟩
      · change coneLevel b (coneCentre b) ≤ 1
        obtain ⟨i, hi⟩ := exists_coneLevel_eq b (coneCentre b)
        rw [hi, coord_coneCentre, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
        norm_num
      · obtain ⟨i, hi⟩ := exists_coneLevel_eq b (coneCentre b)
        rw [coord_coneCentre, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
          sub_self] at hi
        rw [coneExtend, hi, zero_smul, add_zero, eq_coneCentre b' h]
    · obtain ⟨x, hx, hgx⟩ := hg.surjOn (coneLevel_coneBase b' h)
      have hpos := (coneLevel_nonneg b' z).lt_of_ne' h
      have hl : coneLevel b (coneAt b (coneLevel b' z) x) = coneLevel b' z := by
        rw [coneLevel_coneAt b hpos.le, show coneLevel b x = 1 from hx, mul_one]
      refine ⟨coneAt b (coneLevel b' z) x, hl.trans_le hz, ?_⟩
      rw [hat, hl, coneBase_coneAt b hpos hx, hgx, coneAt_coneBase b' h]

variable [FiniteDimensional ℝ E]

/-- The level is continuous. -/
theorem continuous_coneLevel (b : AffineBasis ι ℝ E) : Continuous (coneLevel b) :=
  continuous_const.sub (continuous_const.mul (Continuous.finset_inf'_apply _ fun i _ =>
    (b.coord i).continuous_of_finiteDimensional))

/-- **Continuity.**  The extension of a map continuous and bounded at level one is continuous. -/
theorem continuousOn_coneExtend (b : AffineBasis ι ℝ E) (c : F) {g : E → F}
    (hg : ContinuousOn g {x | coneLevel b x = 1})
    (hb : Bornology.IsBounded (g '' {x | coneLevel b x = 1})) :
    Continuous (coneExtend b c g) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hb
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases eq_or_ne (coneLevel b y) 0 with h | h
  · -- at the centre the extension is squeezed
    have hb' : ∀ z, ‖coneExtend b c g z - c‖ ≤ coneLevel b z * (M + ‖c‖) := fun z => by
      rw [coneExtend, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (coneLevel_nonneg b z)]
      rcases eq_or_ne (coneLevel b z) 0 with hz | hz
      · simp [hz]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hM _ ⟨_, coneLevel_coneBase b hz, rfl⟩) le_rfl)) (coneLevel_nonneg b z)
    have hy : coneExtend b c g y = c := by simp [coneExtend, h]
    rw [ContinuousAt, hy, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hb' ?_
    simpa [h] using ((continuous_coneLevel b).tendsto y).mul_const (M + ‖c‖)
  · have hU : IsOpen {z | coneLevel b z ≠ 0} :=
      isOpen_ne.preimage (continuous_coneLevel b)
    have hbase : ContinuousOn (coneBase b) {z | coneLevel b z ≠ 0} :=
      continuousOn_const.add (((continuous_coneLevel b).continuousOn.inv₀ fun z hz => hz).smul
        (continuousOn_id.sub continuousOn_const))
    exact (continuousOn_const.add ((continuous_coneLevel b).continuousOn.smul
      ((hg.comp hbase fun z hz => coneLevel_coneBase b hz).sub continuousOn_const))).continuousAt
        (hU.mem_nhds h)

omit [FiniteDimensional ℝ E] in
/-- The simplex is the set of level at most one. -/
theorem coneLevel_le_one_iff (b : AffineBasis ι ℝ E) {y : E} :
    coneLevel b y ≤ 1 ↔ y ∈ convexHull ℝ (range b) := by
  rw [b.convexHull_eq_nonneg_coord, mem_ofPred_eq]
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · have := (le_coneLevel b y i).trans h
    nlinarith
  · obtain ⟨i, hi⟩ := exists_coneLevel_eq b y
    rw [hi]
    have := mul_nonneg hn.le (h i)
    linarith

omit [FiniteDimensional ℝ E] in
/-- The boundary of the simplex is the set of level one. -/
theorem coneLevel_eq_one_iff (b : AffineBasis ι ℝ E) {y : E} :
    coneLevel b y = 1 ↔ y ∈ frontier (convexHull ℝ (range b)) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hcl : IsClosed (convexHull ℝ (range b)) :=
    ((finite_range b).isCompact_convexHull ℝ).isClosed
  rw [frontier, hcl.closure_eq, b.interior_convexHull, Set.mem_sdiff, ← coneLevel_le_one_iff,
    mem_ofPred_eq, not_forall]
  refine ⟨fun h => ⟨h.le, ?_⟩, fun ⟨h, i, hi⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := exists_coneLevel_eq b y
    refine ⟨i, fun hpos => ?_⟩
    rw [h] at hi
    have := mul_pos hn hpos
    linarith
  · refine le_antisymm h (le_trans ?_ (le_coneLevel b y i))
    have := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 hi)
    linarith

end LowDimensionalTopology.Tower
