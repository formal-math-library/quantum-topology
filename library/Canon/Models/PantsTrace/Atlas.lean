import Canon.Models.PantsTrace.Lemmas

open Set Function Metric Topology Module Manifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

namespace PantsTrace

/-- The range of the model `𝓑 1` is the half-plane `0 ≤ y₂`. -/
theorem mem_range_model (y : E1 × E1) : y ∈ range (𝓑 1) ↔ 0 ≤ y.2 0 := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  simp only [modelWithCornersSelf_coe, range_id, Fin.isValue, mem_prod, mem_univ, mem_ofPred_eq,
    true_and]

/-- Two points of `ℝ²` with the same coordinates are equal. -/
theorem ext2 {v w : E2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i
  exacts [h0, h1]

/-- A point of `ℝ¹` is `single 0` of its coordinate. -/
theorem single_coord (y : E1) : EuclideanSpace.single (0 : Fin 1) (y 0) = y := by
  ext i; fin_cases i; exact single0_apply _

/-- Planar data of a chart of `Pants`: the source `S ⊆ pantsSet` (open in `Pants`), the smooth
formula `F`, an open set `U` whose trace on the half-plane is the target, and the inverse `g`,
smooth on `U`. -/
structure IsChartData (S : Set E2) (F : E2 → E1 × E1) (U : Set (E1 × E1))
    (g : E1 × E1 → E2) : Prop where
  subset : S ⊆ pantsSet
  isOpen_source : IsOpen (Subtype.val ⁻¹' S : Set Pants)
  isOpen_U : IsOpen U
  contDiff_F : ContDiff ℝ ∞ F
  contDiffOn_g : ContDiffOn ℝ ∞ g U
  mapsTo_F : ∀ q ∈ S, F q ∈ U ∧ 0 ≤ (F q).2 0
  mapsTo_g : ∀ y ∈ U, 0 ≤ y.2 0 → g y ∈ S
  left_inv : ∀ q ∈ S, g (F q) = q
  right_inv : ∀ y ∈ U, 0 ≤ y.2 0 → F (g y) = y

/-- A point of the model, read in `ℝ¹ × ℝ¹`, lies in the half-plane. -/
theorem model_nonneg (z : HM) : 0 ≤ ((𝓑 1) z).2 0 :=
  (mem_range_model _).1 (mem_range_self z)

/-- The chart of `Pants` given by planar data. -/
def IsChartData.chart {S : Set E2} {F : E2 → E1 × E1} {U : Set (E1 × E1)} {g : E1 × E1 → E2}
    (D : IsChartData S F U g) : OpenPartialHomeomorph Pants HM where
  toFun q := (𝓑 1).symm (F q.1)
  invFun z := toPants (g ((𝓑 1) z))
  source := Subtype.val ⁻¹' S
  target := (𝓑 1) ⁻¹' U
  map_source' q hq := by
    show (𝓑 1) ((𝓑 1).symm (F q.1)) ∈ U
    rw [(𝓑 1).right_inv ((mem_range_model _).2 (D.mapsTo_F _ hq).2)]
    exact (D.mapsTo_F _ hq).1
  map_target' z hz := by
    have h := D.mapsTo_g _ hz (model_nonneg z)
    show (toPants _ : E2) ∈ S
    rw [toPants_val (D.subset h)]
    exact h
  left_inv' q hq := by
    show toPants (g ((𝓑 1) ((𝓑 1).symm (F q.1)))) = q
    rw [(𝓑 1).right_inv ((mem_range_model _).2 (D.mapsTo_F _ hq).2), D.left_inv _ hq]
    exact Subtype.ext (toPants_val q.2)
  right_inv' z hz := by
    show (𝓑 1).symm (F (toPants (g ((𝓑 1) z))).1) = z
    rw [toPants_val (D.subset (D.mapsTo_g _ hz (model_nonneg z))),
      D.right_inv _ hz (model_nonneg z), (𝓑 1).left_inv]
  open_source := D.isOpen_source
  open_target := D.isOpen_U.preimage (𝓑 1).continuous
  continuousOn_toFun :=
    ((𝓑 1).continuous_symm.comp (D.contDiff_F.continuous.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (D.contDiffOn_g.continuousOn.comp (𝓑 1).continuous.continuousOn
      fun z hz => hz).congr fun z hz => ?_
    exact toPants_val (D.subset (D.mapsTo_g _ hz (model_nonneg z)))

/-- The chart of planar data reads `F` in `ℝ¹ × ℝ¹` on its source. -/
theorem IsChartData.model_chart {S : Set E2} {F : E2 → E1 × E1} {U : Set (E1 × E1)}
    {g : E1 × E1 → E2} (D : IsChartData S F U g) {q : Pants} (hq : q.1 ∈ S) :
    (𝓑 1) (D.chart q) = F q.1 :=
  (𝓑 1).right_inv ((mem_range_model _).2 (D.mapsTo_F _ hq).2)

/-- For a unit vector `u`, the squares of the components along `u`, `u^⊥` add up to `‖v‖²`. -/
theorem inner_sq_add_inner_sq {u : E2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (v : E2) :
    inner ℝ v u ^ 2 + inner ℝ v (perp u) ^ 2 = ‖v‖ ^ 2 := by
  rw [inner_coords, inner_coords, norm_sq_coords]
  simp only [perp, pt_zero, pt_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu

/-- For a unit vector `u`, `v` is the sum of its components along `u` and `u^⊥`. -/
theorem inner_smul_add_inner_smul {u : E2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (v : E2) :
    inner ℝ v u • u + inner ℝ v (perp u) • perp u = v := by
  rw [inner_coords, inner_coords]
  refine ext2 ?_ ?_
  · simp only [perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    linear_combination v 0 * hu
  · simp only [perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    linear_combination v 1 * hu

/-- The component along `u` of `r u + s u^⊥`. -/
theorem inner_comb_left {u : E2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (r s : ℝ) :
    inner ℝ (r • u + s • perp u) u = r := by
  rw [inner_coords]
  simp only [perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  linear_combination r * hu

/-- The component along `u^⊥` of `r u + s u^⊥`. -/
theorem inner_comb_perp {u : E2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (r s : ℝ) :
    inner ℝ (r • u + s • perp u) (perp u) = s := by
  rw [inner_coords]
  simp only [perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  linear_combination s * hu

/-- The squared norm of `r u + s u^⊥`. -/
theorem norm_sq_comb {u : E2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (r s : ℝ) :
    ‖r • u + s • perp u‖ ^ 2 = r ^ 2 + s ^ 2 := by
  rw [← inner_sq_add_inner_sq hu, inner_comb_left hu, inner_comb_perp hu]

/-- The source of the collar chart about `‖q - c‖ = ρ` in the direction `u`: the points of the
pants with `⟪q - c, u⟫ > 0` and normal coordinate `σ (‖q - c‖² - ρ²) < δ`. -/
def collarS (c u : E2) (σ ρ δ : ℝ) : Set E2 :=
  {q | q ∈ pantsSet ∧ 0 < inner ℝ (q - c) u ∧ σ * (‖q - c‖ ^ 2 - ρ ^ 2) < δ}

/-- The collar chart formula `q ↦ (⟪q - c, u^⊥⟫, σ (‖q - c‖² - ρ²))`. -/
def collarF (c u : E2) (σ ρ : ℝ) (q : E2) : E1 × E1 :=
  (EuclideanSpace.single 0 (inner ℝ (q - c) (perp u)),
    EuclideanSpace.single 0 (σ * (‖q - c‖ ^ 2 - ρ ^ 2)))

/-- The open set of `ℝ¹ × ℝ¹` cutting out the target of a collar chart: `n < δ`,
`s² < ρ² + σ n`. -/
def collarU (σ ρ δ : ℝ) : Set (E1 × E1) :=
  {y | y.2 0 < δ ∧ y.1 0 ^ 2 < ρ ^ 2 + σ * y.2 0}

/-- The inverse of a collar chart: `(s, n) ↦ c + √(ρ² + σ n - s²) u + s u^⊥`. -/
def collarG (c u : E2) (σ ρ : ℝ) (y : E1 × E1) : E2 :=
  c + (√(ρ ^ 2 + σ * y.2 0 - y.1 0 ^ 2) • u + y.1 0 • perp u)

/-- A collar chart is a chart of the pants, when the shell `0 ≤ σ (‖q - c‖² - ρ²) < δ` lies in
the pants and the pants lie in `0 ≤ σ (‖q - c‖² - ρ²)`. -/
theorem isChartData_collar {c u : E2} {σ ρ δ : ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hin : ∀ q, 0 ≤ σ * (‖q - c‖ ^ 2 - ρ ^ 2) → σ * (‖q - c‖ ^ 2 - ρ ^ 2) < δ → q ∈ pantsSet)
    (hpos : ∀ q ∈ pantsSet, 0 ≤ σ * (‖q - c‖ ^ 2 - ρ ^ 2)) :
    IsChartData (collarS c u σ ρ δ) (collarF c u σ ρ) (collarU σ ρ δ) (collarG c u σ ρ) := by
  have hsub : ∀ y, collarG c u σ ρ y - c =
      √(ρ ^ 2 + σ * y.2 0 - y.1 0 ^ 2) • u + y.1 0 • perp u := fun y => add_sub_cancel_left _ _
  have hcont : Continuous fun q : E2 => σ * (‖q - c‖ ^ 2 - ρ ^ 2) :=
    continuous_const.mul (((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const)
  have hsq : ∀ y ∈ collarU σ ρ δ, √(ρ ^ 2 + σ * y.2 0 - y.1 0 ^ 2) ^ 2 =
      ρ ^ 2 + σ * y.2 0 - y.1 0 ^ 2 := fun y hy => Real.sq_sqrt (by linarith [hy.2])
  have hnorm : ∀ y ∈ collarU σ ρ δ,
      σ * (‖collarG c u σ ρ y - c‖ ^ 2 - ρ ^ 2) = y.2 0 := fun y hy => by
    rw [hsub, norm_sq_comb hu, hsq y hy]
    linear_combination (y.2 0) * hσ
  refine ⟨fun q hq => hq.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (Subtype.val ⁻¹' collarS c u σ ρ δ : Set Pants) = Subtype.val ⁻¹'
        {q | 0 < inner ℝ (q - c) u ∧ σ * (‖q - c‖ ^ 2 - ρ ^ 2) < δ} := by
      ext q
      exact ⟨fun h => h.2, fun h => ⟨q.2, h⟩⟩
    rw [this]
    have hci : Continuous fun q : E2 => inner ℝ (q - c) u := by fun_prop
    exact ((isOpen_lt continuous_const hci).inter (isOpen_lt hcont continuous_const)).preimage
      continuous_subtype_val
  · exact (isOpen_lt contDiff_snd0.continuous continuous_const).inter
      (isOpen_lt (contDiff_fst0.continuous.pow 2)
        (continuous_const.add (continuous_const.mul contDiff_snd0.continuous)))
  · have hs : ContDiff ℝ ∞ fun q : E2 => q - c := contDiff_id.sub contDiff_const
    exact ContDiff.prodMk (contDiff_single0 (ContDiff.inner ℝ hs (contDiff_const (c := perp u))))
      (contDiff_single0 (contDiff_const.mul ((ContDiff.norm_sq ℝ hs).sub contDiff_const)))
  · refine contDiffOn_const.add ((ContDiffOn.sqrt ?_ fun y hy => ?_).smul contDiffOn_const |>.add
      (contDiff_fst0.contDiffOn.smul contDiffOn_const))
    · exact ((contDiff_const.add (contDiff_const.mul contDiff_snd0)).sub
        (contDiff_fst0.pow 2)).contDiffOn
    · exact ne_of_gt (by linarith [hy.2])
  · intro q hq
    have h1 := inner_sq_add_inner_sq hu (q - c)
    have h2 := hq.2.1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show EuclideanSpace.single (0 : Fin 1) (σ * (‖q - c‖ ^ 2 - ρ ^ 2)) 0 < δ
      rw [single0_apply]; exact hq.2.2
    · show EuclideanSpace.single (0 : Fin 1) (inner ℝ (q - c) (perp u)) 0 ^ 2 <
        ρ ^ 2 + σ * EuclideanSpace.single (0 : Fin 1) (σ * (‖q - c‖ ^ 2 - ρ ^ 2)) 0
      rw [single0_apply, single0_apply]
      nlinarith
    · show 0 ≤ EuclideanSpace.single (0 : Fin 1) (σ * (‖q - c‖ ^ 2 - ρ ^ 2)) 0
      rw [single0_apply]; exact hpos q hq.1
  · intro y hy hn
    refine ⟨hin _ (by rw [hnorm y hy]; exact hn) (by rw [hnorm y hy]; exact hy.1), ?_,
      by rw [hnorm y hy]; exact hy.1⟩
    rw [hsub, inner_comb_left hu]
    exact Real.sqrt_pos.2 (by linarith [hy.2])
  · intro q hq
    have h1 := inner_sq_add_inner_sq hu (q - c)
    have hr : √(ρ ^ 2 + σ * (σ * (‖q - c‖ ^ 2 - ρ ^ 2)) - inner ℝ (q - c) (perp u) ^ 2) =
        inner ℝ (q - c) u := by
      rw [show ρ ^ 2 + σ * (σ * (‖q - c‖ ^ 2 - ρ ^ 2)) - inner ℝ (q - c) (perp u) ^ 2 =
        inner ℝ (q - c) u ^ 2 by linear_combination (‖q - c‖ ^ 2 - ρ ^ 2) * hσ - h1]
      exact Real.sqrt_sq hq.2.1.le
    show c + (√(ρ ^ 2 + σ * EuclideanSpace.single (0 : Fin 1) (σ * (‖q - c‖ ^ 2 - ρ ^ 2)) 0 -
      EuclideanSpace.single (0 : Fin 1) (inner ℝ (q - c) (perp u)) 0 ^ 2) • u +
      EuclideanSpace.single (0 : Fin 1) (inner ℝ (q - c) (perp u)) 0 • perp u) = q
    rw [single0_apply, single0_apply, hr, inner_smul_add_inner_smul hu, add_sub_cancel]
  · intro y hy _
    refine Prod.ext ?_ ?_
    · show EuclideanSpace.single 0 (inner ℝ (collarG c u σ ρ y - c) (perp u)) = y.1
      rw [hsub, inner_comb_perp hu, single_coord]
    · show EuclideanSpace.single 0 (σ * (‖collarG c u σ ρ y - c‖ ^ 2 - ρ ^ 2)) = y.2
      rw [hnorm y hy, single_coord]

/-- The interior of the pants in coordinates. -/
theorem mem_interior_iff (q : E2) : q ∈ pantsSet \ boundarySet ↔
    q 0 ^ 2 + q 1 ^ 2 < R ^ 2 ∧ 1 < (q 0 - a) ^ 2 + q 1 ^ 2 ∧ 1 < (q 0 + a) ^ 2 + q 1 ^ 2 := by
  have hR : (0 : ℝ) ≤ R := by norm_num [R]
  rw [← norm_sq_coords, ← dist_cP_sq, ← dist_cM_sq, sq_lt_sq₀ (norm_nonneg _) hR,
    one_lt_sq_iff₀ dist_nonneg, one_lt_sq_iff₀ dist_nonneg]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hb⟩
    refine ⟨lt_of_le_of_ne h1 fun h => hb (Or.inl (Or.inl ?_)),
      lt_of_le_of_ne h2 fun h => hb (Or.inl (Or.inr ?_)), lt_of_le_of_ne h3 fun h => hb (Or.inr ?_)⟩
    · rw [mem_sphere, dist_zero_right]; exact h
    · rw [mem_sphere]; exact h.symm
    · rw [mem_sphere]; exact h.symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1.le, h2.le, h3.le⟩, ?_⟩
    rintro ((h | h) | h)
    · rw [mem_sphere, dist_zero_right] at h; exact h1.ne h
    · rw [mem_sphere] at h; exact h2.ne' h
    · rw [mem_sphere] at h; exact h3.ne' h

/-- The target of the interior chart, cut out in `ℝ¹ × ℝ¹`: `(x, y - 6)` in the interior. -/
def innerU : Set (E1 × E1) :=
  {y | y.1 0 ^ 2 + (y.2 0 - 6) ^ 2 < R ^ 2 ∧ 1 < (y.1 0 - a) ^ 2 + (y.2 0 - 6) ^ 2 ∧
    1 < (y.1 0 + a) ^ 2 + (y.2 0 - 6) ^ 2}

/-- The inverse of the interior chart: `(x, y) ↦ (x, y - 6)`. -/
def innerG (y : E1 × E1) : E2 := pt (y.1 0) (y.2 0 - 6)

/-- The interior chart formula `q ↦ (q₀, q₁ + 6)`. -/
def innerF (q : E2) : E1 × E1 :=
  (EuclideanSpace.single 0 (q 0), EuclideanSpace.single 0 (q 1 + 6))

/-- The coordinate `v ↦ vᵢ` of `ℝ²` is smooth. -/
theorem contDiff_coord2 (i : Fin 2) : ContDiff ℝ ∞ fun v : E2 => v i :=
  (contDiff_piLp 2).1 contDiff_id i

/-- The interior chart is a chart of the pants. -/
theorem isChartData_inner : IsChartData (pantsSet \ boundarySet) innerF innerU innerG := by
  have hc0 := (contDiff_coord2 0).continuous
  have hc1 := (contDiff_coord2 1).continuous
  have hf := contDiff_fst0.continuous
  have hs := contDiff_snd0.continuous
  refine ⟨sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (Subtype.val ⁻¹' (pantsSet \ boundarySet) : Set Pants) = Subtype.val ⁻¹'
        {q : E2 | q 0 ^ 2 + q 1 ^ 2 < R ^ 2 ∧ 1 < (q 0 - a) ^ 2 + q 1 ^ 2 ∧
          1 < (q 0 + a) ^ 2 + q 1 ^ 2} := by
      ext q
      exact mem_interior_iff q.1
    rw [this]
    exact ((isOpen_lt ((hc0.pow 2).add (hc1.pow 2)) continuous_const).inter
      ((isOpen_lt continuous_const (((hc0.sub continuous_const).pow 2).add (hc1.pow 2))).inter
      (isOpen_lt continuous_const (((hc0.add continuous_const).pow 2).add (hc1.pow 2))))).preimage
      continuous_subtype_val
  · have hs6 : Continuous fun y : E1 × E1 => (y.2 0 - 6) ^ 2 := (hs.sub continuous_const).pow 2
    exact (isOpen_lt ((hf.pow 2).add hs6) continuous_const).inter
      ((isOpen_lt continuous_const (((hf.sub continuous_const).pow 2).add hs6)).inter
      (isOpen_lt continuous_const (((hf.add continuous_const).pow 2).add hs6)))
  · exact ContDiff.prodMk (contDiff_single0 (contDiff_coord2 0))
      (contDiff_single0 ((contDiff_coord2 1).add contDiff_const))
  · exact ((contDiff_fst0.smul contDiff_const).add
      ((contDiff_snd0.sub contDiff_const).smul contDiff_const)).contDiffOn
  · intro q hq
    obtain ⟨h1, h2, h3⟩ := (mem_interior_iff q).1 hq
    have hR : R ^ 2 = 25 := by norm_num [R]
    refine ⟨?_, ?_⟩
    · show (EuclideanSpace.single (0 : Fin 1) (q 0) 0 ^ 2 +
        (EuclideanSpace.single (0 : Fin 1) (q 1 + 6) 0 - 6) ^ 2 < R ^ 2) ∧
        1 < (EuclideanSpace.single (0 : Fin 1) (q 0) 0 - a) ^ 2 +
          (EuclideanSpace.single (0 : Fin 1) (q 1 + 6) 0 - 6) ^ 2 ∧
        1 < (EuclideanSpace.single (0 : Fin 1) (q 0) 0 + a) ^ 2 +
          (EuclideanSpace.single (0 : Fin 1) (q 1 + 6) 0 - 6) ^ 2
      rw [single0_apply, single0_apply, add_sub_cancel_right]
      exact ⟨h1, h2, h3⟩
    · show 0 ≤ EuclideanSpace.single (0 : Fin 1) (q 1 + 6) 0
      rw [single0_apply]
      nlinarith [sq_nonneg (q 0)]
  · intro y hy _
    rw [mem_interior_iff]
    simp only [innerG, pt_zero, pt_one]
    exact hy
  · intro q _
    exact ext2 (by rw [innerG, innerF, pt_zero, single0_apply])
      (by rw [innerG, innerF, pt_one, single0_apply, add_sub_cancel_right])
  · intro y _ _
    refine Prod.ext ?_ ?_
    · show EuclideanSpace.single 0 (innerG y 0) = y.1
      rw [innerG, pt_zero, single_coord]
    · show EuclideanSpace.single 0 (innerG y 1 + 6) = y.2
      rw [innerG, pt_one, sub_add_cancel, single_coord]

/-- The outer collar is chosen at `p` only if `‖p‖ > 4`. -/
theorem lt_norm_of_outer {p : E2} (h : chartKind p = .outer) : 4 < ‖p‖ := by
  unfold chartKind at h
  split_ifs at h with h1 h2 h3
  exact h1

/-- The right hole collar is chosen at `p` only if `dist p cP < 21/20`. -/
theorem dist_lt_of_right {p : E2} (h : chartKind p = .right) : dist p cP < 21 / 20 := by
  unfold chartKind at h
  split_ifs at h with h1 h2 h3
  exact h2

/-- The left hole collar is chosen at `p` only if `dist p cM < 21/20`. -/
theorem dist_lt_of_left {p : E2} (h : chartKind p = .left) : dist p cM < 21 / 20 := by
  unfold chartKind at h
  split_ifs at h with h1 h2 h3
  exact h3

/-- The interior chart is chosen at `p` only if `p` is far from the three circles. -/
theorem of_inner {p : E2} (h : chartKind p = .inner) :
    ‖p‖ ≤ 4 ∧ 21 / 20 ≤ dist p cP ∧ 21 / 20 ≤ dist p cM := by
  unfold chartKind at h
  split_ifs at h with h1 h2 h3
  exact ⟨not_lt.1 h1, not_lt.1 h2, not_lt.1 h3⟩

/-- The direction `chartDir p` is a unit vector when `p` is off the centre `c` of its chart. -/
theorem chartDir_unit {p c : E2} (hc : kindCentre (chartKind p) = c) (hp : p ≠ c) :
    chartDir p 0 ^ 2 + chartDir p 1 ^ 2 = 1 := by
  rw [← norm_sq_coords, chartDir, hc, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hp)), one_pow]

/-- The component of `p - c` along `chartDir p` is `‖p - c‖`. -/
theorem inner_chartDir {p c : E2} (hc : kindCentre (chartKind p) = c) (hp : p ≠ c) :
    inner ℝ (p - c) (chartDir p) = ‖p - c‖ := by
  rw [chartDir, hc, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hp)), one_mul]

/-- The open set of `ℝ¹ × ℝ¹` cutting out the target of the chart at `p`. -/
def dataU (p : E2) : Set (E1 × E1) :=
  match chartKind p with
  | .outer => collarU (-1) R 16
  | .right => collarU 1 1 (21 / 100)
  | .left => collarU 1 1 (21 / 100)
  | .inner => innerU

/-- The inverse of the chart at `p`, in the plane. -/
def dataG (p : E2) : E1 × E1 → E2 :=
  match chartKind p with
  | .outer => collarG 0 (chartDir p) (-1) R
  | .right => collarG cP (chartDir p) 1 1
  | .left => collarG cM (chartDir p) 1 1
  | .inner => innerG

/-- The shell `1 ≤ dist q cP`, `dist q cP < 11/10` lies in the pants. -/
theorem mem_pantsSet_of_right {q : E2} (h1 : 0 ≤ 1 * (‖q - cP‖ ^ 2 - 1 ^ 2))
    (h2 : 1 * (‖q - cP‖ ^ 2 - 1 ^ 2) < 21 / 100) : q ∈ pantsSet := by
  rw [← dist_eq_norm, dist_cP_sq] at h1 h2
  rw [mem_pantsSet_iff]
  norm_num [R, a] at h1 h2 ⊢
  have h0 : 0 < q 0 := by nlinarith [sq_nonneg (q 1)]
  refine ⟨by nlinarith [sq_nonneg (q 1)], by linarith, by nlinarith [sq_nonneg (q 1)]⟩

/-- The shell `1 ≤ dist q cM`, `dist q cM < 11/10` lies in the pants. -/
theorem mem_pantsSet_of_left {q : E2} (h1 : 0 ≤ 1 * (‖q - cM‖ ^ 2 - 1 ^ 2))
    (h2 : 1 * (‖q - cM‖ ^ 2 - 1 ^ 2) < 21 / 100) : q ∈ pantsSet := by
  rw [← dist_eq_norm, dist_cM_sq] at h1 h2
  rw [mem_pantsSet_iff]
  norm_num [R, a] at h1 h2 ⊢
  have h0 : q 0 < 0 := by nlinarith [sq_nonneg (q 1)]
  refine ⟨by nlinarith [sq_nonneg (q 1)], by nlinarith [sq_nonneg (q 1)], by linarith⟩

/-- The shell `3 < ‖q‖ ≤ R` lies in the pants. -/
theorem mem_pantsSet_of_outer {q : E2} (h1 : 0 ≤ -1 * (‖q - 0‖ ^ 2 - R ^ 2))
    (h2 : -1 * (‖q - 0‖ ^ 2 - R ^ 2) < 16) : q ∈ pantsSet := by
  rw [sub_zero, norm_sq_coords] at h1 h2
  rw [mem_pantsSet_iff]
  norm_num [R, a] at h1 h2 ⊢
  refine ⟨by linarith, by nlinarith [sq_nonneg (q 0 - 3), sq_nonneg (q 1)],
    by nlinarith [sq_nonneg (q 0 + 3), sq_nonneg (q 1)]⟩

/-- The chart at `p` is given by planar data, and its source contains `p`. -/
theorem chartData_at (p : Pants) :
    IsChartData (chartSrc p.1) (chartFormula p.1) (dataU p.1) (dataG p.1) ∧
      p.1 ∈ chartSrc p.1 := by
  obtain ⟨p, hp⟩ := p
  have hp' := hp
  obtain ⟨hpR, hpP, hpM⟩ := hp'
  rcases hk : chartKind p with _ | _ | _ | _
  · have h4 := lt_norm_of_outer hk
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h4
      norm_num at h4
    have hc : kindCentre (chartKind p) = 0 := by rw [hk]; rfl
    have e1 : chartSrc p = collarS 0 (chartDir p) (-1) R 16 := by
      simp only [chartSrc, hk]
      refine Set.ext fun q => ?_
      show (q ∈ pantsSet ∧ 0 < inner ℝ q (chartDir p) ∧ 3 < ‖q‖) ↔
        (q ∈ pantsSet ∧ 0 < inner ℝ (q - 0) (chartDir p) ∧ -1 * (‖q - 0‖ ^ 2 - R ^ 2) < 16)
      rw [sub_zero]
      norm_num [R]
      intro _ _
      constructor
      · intro h; nlinarith [norm_nonneg q]
      · intro h; nlinarith [norm_nonneg q]
    have e2 : chartFormula p = collarF 0 (chartDir p) (-1) R := by
      funext q
      simp only [chartFormula, hk, collarF, sub_zero]
      rw [show R ^ 2 - ‖q‖ ^ 2 = -1 * (‖q‖ ^ 2 - R ^ 2) by ring]
    have eU : dataU p = collarU (-1) R 16 := by simp only [dataU, hk]
    have eG : dataG p = collarG 0 (chartDir p) (-1) R := by simp only [dataG, hk]
    rw [e1, e2, eU, eG]
    refine ⟨isChartData_collar (chartDir_unit hc hp0) (by norm_num)
      (fun q h1 h2 => mem_pantsSet_of_outer h1 h2) fun q hq => ?_, hp, ?_, ?_⟩
    · have hR : (0 : ℝ) ≤ R := by norm_num [R]
      have := pow_le_pow_left₀ (norm_nonneg _) hq.1 2
      rw [sub_zero]
      linarith
    · rw [inner_chartDir hc hp0]; exact norm_pos_iff.2 (sub_ne_zero.2 hp0)
    · rw [sub_zero]; norm_num [R]; nlinarith [norm_nonneg p]
  · have hd := dist_lt_of_right hk
    have hp0 : p ≠ cP := by rintro rfl; rw [dist_self] at hpP; norm_num at hpP
    have hc : kindCentre (chartKind p) = cP := by rw [hk]; rfl
    have e1 : chartSrc p = collarS cP (chartDir p) 1 1 (21 / 100) := by
      simp only [chartSrc, hk]
      refine Set.ext fun q => ?_
      show (q ∈ pantsSet ∧ 0 < inner ℝ (q - cP) (chartDir p) ∧ dist q cP < 11 / 10) ↔
        (q ∈ pantsSet ∧ 0 < inner ℝ (q - cP) (chartDir p) ∧
          1 * (‖q - cP‖ ^ 2 - 1 ^ 2) < 21 / 100)
      rw [← dist_eq_norm]
      norm_num
      intro _ _
      constructor
      · intro h; nlinarith [dist_nonneg (x := q) (y := cP)]
      · intro h; nlinarith [dist_nonneg (x := q) (y := cP)]
    have e2 : chartFormula p = collarF cP (chartDir p) 1 1 := by
      funext q
      simp only [chartFormula, hk, collarF]
      rw [show ‖q - cP‖ ^ 2 - 1 = 1 * (‖q - cP‖ ^ 2 - 1 ^ 2) by ring]
    have eU : dataU p = collarU 1 1 (21 / 100) := by simp only [dataU, hk]
    have eG : dataG p = collarG cP (chartDir p) 1 1 := by simp only [dataG, hk]
    rw [e1, e2, eU, eG]
    refine ⟨isChartData_collar (chartDir_unit hc hp0) (by norm_num)
      (fun q h1 h2 => mem_pantsSet_of_right h1 h2) fun q hq => ?_, hp, ?_, ?_⟩
    · have := pow_le_pow_left₀ zero_le_one hq.2.1 2
      rw [← dist_eq_norm]
      linarith
    · rw [inner_chartDir hc hp0]; exact norm_pos_iff.2 (sub_ne_zero.2 hp0)
    · rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := p) (y := cP)]
  · have hd := dist_lt_of_left hk
    have hp0 : p ≠ cM := by rintro rfl; rw [dist_self] at hpM; norm_num at hpM
    have hc : kindCentre (chartKind p) = cM := by rw [hk]; rfl
    have e1 : chartSrc p = collarS cM (chartDir p) 1 1 (21 / 100) := by
      simp only [chartSrc, hk]
      refine Set.ext fun q => ?_
      show (q ∈ pantsSet ∧ 0 < inner ℝ (q - cM) (chartDir p) ∧ dist q cM < 11 / 10) ↔
        (q ∈ pantsSet ∧ 0 < inner ℝ (q - cM) (chartDir p) ∧
          1 * (‖q - cM‖ ^ 2 - 1 ^ 2) < 21 / 100)
      rw [← dist_eq_norm]
      norm_num
      intro _ _
      constructor
      · intro h; nlinarith [dist_nonneg (x := q) (y := cM)]
      · intro h; nlinarith [dist_nonneg (x := q) (y := cM)]
    have e2 : chartFormula p = collarF cM (chartDir p) 1 1 := by
      funext q
      simp only [chartFormula, hk, collarF]
      rw [show ‖q - cM‖ ^ 2 - 1 = 1 * (‖q - cM‖ ^ 2 - 1 ^ 2) by ring]
    have eU : dataU p = collarU 1 1 (21 / 100) := by simp only [dataU, hk]
    have eG : dataG p = collarG cM (chartDir p) 1 1 := by simp only [dataG, hk]
    rw [e1, e2, eU, eG]
    refine ⟨isChartData_collar (chartDir_unit hc hp0) (by norm_num)
      (fun q h1 h2 => mem_pantsSet_of_left h1 h2) fun q hq => ?_, hp, ?_, ?_⟩
    · have := pow_le_pow_left₀ zero_le_one hq.2.2 2
      rw [← dist_eq_norm]
      linarith
    · rw [inner_chartDir hc hp0]; exact norm_pos_iff.2 (sub_ne_zero.2 hp0)
    · rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := p) (y := cM)]
  · obtain ⟨h4, h5, h6⟩ := of_inner hk
    have e1 : chartSrc p = pantsSet \ boundarySet := by simp only [chartSrc, hk]
    have e2 : chartFormula p = innerF := by
      funext q
      simp only [chartFormula, hk, innerF]
    have eU : dataU p = innerU := by simp only [dataU, hk]
    have eG : dataG p = innerG := by simp only [dataG, hk]
    rw [e1, e2, eU, eG]
    refine ⟨isChartData_inner, hp, ?_⟩
    rintro ((h | h) | h)
    · rw [mem_sphere, dist_zero_right] at h; norm_num [h, R] at h4
    · rw [mem_sphere] at h; norm_num [h] at h5
    · rw [mem_sphere] at h; norm_num [h] at h6

/-- The charted space of the pants: the chart at `p` has source `chartSrc p` and reads
`chartFormula p`. -/
@[instance_reducible] def pantsCharted : ChartedSpace HM Pants where
  atlas := range fun p : Pants => (chartData_at p).1.chart
  chartAt p := (chartData_at p).1.chart
  mem_chart_source p := (chartData_at p).2
  chart_mem_atlas p := ⟨p, rfl⟩

/-- The pants are a smooth manifold with boundary: the transition from the chart at `p` to the
chart at `p'` is the restriction of `chartFormula p' ∘ dataG p`, smooth on the open set
`dataU p`. -/
theorem pants_isManifold : letI := pantsCharted; IsManifold (𝓑 1) ∞ Pants := by
  let _ : ChartedSpace HM Pants := pantsCharted
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
  have D := (chartData_at p).1
  have D' := (chartData_at p').1
  refine (D'.contDiff_F.comp_contDiffOn D.contDiffOn_g).mono (fun y hy => ?_) |>.congr
    fun y hy => ?_
  · have h : (𝓑 1) ((𝓑 1).symm y) ∈ dataU p.1 := hy.1.1
    rwa [(𝓑 1).right_inv hy.2] at h
  · have h : (𝓑 1) ((𝓑 1).symm y) ∈ dataU p.1 := hy.1.1
    rw [(𝓑 1).right_inv hy.2] at h
    have hS := D.mapsTo_g y h ((mem_range_model y).1 hy.2)
    have hv : (toPants (dataG p.1 y) : E2) = dataG p.1 y := toPants_val (D.subset hS)
    have hS' : (toPants (dataG p.1 ((𝓑 1) ((𝓑 1).symm y))) : E2) ∈ chartSrc p'.1 := hy.1.2
    rw [(𝓑 1).right_inv hy.2, hv] at hS'
    show (𝓑 1) ((chartData_at p').1.chart (toPants (dataG p.1 ((𝓑 1) ((𝓑 1).symm y))))) =
      chartFormula p'.1 (dataG p.1 y)
    rw [(𝓑 1).right_inv hy.2, (chartData_at p').1.model_chart (by rw [hv]; exact hS'), hv]

/-- The charts of `pantsCharted` have the sources and formulas of the header. -/
theorem pants_chartSpec : letI := pantsCharted; ChartSpec := by
  let _ : ChartedSpace HM Pants := pantsCharted
  intro p
  refine ⟨?_, fun q hq => ?_⟩
  · show Subtype.val '' (Subtype.val ⁻¹' chartSrc p.1) = chartSrc p.1
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 (chartData_at p).1.subset
  · rw [extChartAt_coe]
    exact (chartData_at p).1.model_chart hq

/-- The atlas of the pants: the charted space with the chart formulas of the header,
`IsManifold`, and `ChartSpec`. -/
def pantsAtlas : PantsAtlas where
  charted := pantsCharted
  isManifold := pants_isManifold
  chartSpec := pants_chartSpec

end PantsTrace
