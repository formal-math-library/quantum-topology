/-
The compression of a surface in space along a plane disc is a surgery along this disc.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Knot.LevelPlane
import Canon.Lemmas.Knot.SphereSurgery.Separation
import Canon.Published3.Surface.DiscSurgery

/-!
# Compressions are surgeries along discs

`Knot.IsCompression` describes by a function `g` how a subset of space that is a cylinder near a
plane is cut there, and closed by two curved caps over the part `g ≤ 0` of the plane.  When this
part is a disc with the boundary `g = 0`, the result is that of the surgery along this disc.

## Main result

* `Published3.Links.DiscSurgery.isSurgeryAlongDisc_of_isCompression`
-/

open Knot Set Topology Metric

noncomputable section

namespace Published3.Links.DiscSurgery

/-- The height at which the bump of half-width `δ` takes the value `y`. -/
def bumpHeight (δ y : ℝ) : ℝ := √(δ ^ 2 + (Real.log y)⁻¹)

/-- Values of the bump are less than one. -/
theorem lt_one_of_lt_levelBump {δ y : ℝ} (hδ : 0 < δ) (hy : y < levelBump δ 0) : y < 1 := by
  refine hy.trans ?_
  rw [levelBump, zero_pow two_ne_zero, sub_zero, expNegInvGlue, if_neg (not_le.2 (by positivity)),
    Real.exp_lt_one_iff]
  exact neg_neg_of_pos (by positivity)

/-- The square of the height of a value less than that of the bump at zero is positive. -/
theorem bumpHeight_arg_pos {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (hy' : y < levelBump δ 0) :
    0 < δ ^ 2 + (Real.log y)⁻¹ := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  rcases hy.eq_or_lt with rfl | hy
  · simpa
  · rw [levelBump, zero_pow two_ne_zero, sub_zero, expNegInvGlue, if_neg hδ2.not_ge] at hy'
    have h1 := (Real.log_lt_iff_lt_exp hy).2 hy'
    have h2 : 0 < -Real.log y := by linarith [inv_pos.2 hδ2]
    have h3 : (-Real.log y)⁻¹ < δ ^ 2 := inv_lt_of_inv_lt₀ hδ2 (by linarith)
    rw [inv_neg] at h3
    linarith

/-- The bump takes a value exactly at its height. -/
theorem levelBump_eq_iff {δ y s : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (hy' : y < levelBump δ 0)
    (hs : |s| ≤ δ) : levelBump δ s = y ↔ |s| = bumpHeight δ y := by
  have hpos := bumpHeight_arg_pos hδ hy hy'
  rw [bumpHeight, eq_comm (a := |s|), Real.sqrt_eq_iff_mul_self_eq hpos.le (abs_nonneg s), ← sq,
    sq_abs]
  rcases hy.eq_or_lt with rfl | hy
  · rw [levelBump_eq_zero_iff hδ, Real.log_zero, inv_zero, add_zero, ← sq_abs s]
    exact ⟨fun h => by rw [le_antisymm hs h], fun h => (pow_le_pow_iff_left₀ hδ.le (abs_nonneg s)
      two_ne_zero).1 h.le⟩
  · rw [levelBump, expNegInvGlue]
    split_ifs with h
    · refine ⟨fun h' => absurd h' hy.ne, fun h' => ?_⟩
      have := inv_lt_zero.2 (Real.log_neg hy (lt_one_of_lt_levelBump hδ hy'))
      linarith
    · rw [← Real.log_injOn_pos.eq_iff (Real.exp_pos _) hy, Real.log_exp, ← inv_inj, inv_neg,
        inv_inv]
      constructor <;> intro h' <;> linarith

/-- The height is positive. -/
theorem bumpHeight_pos {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (hy' : y < levelBump δ 0) :
    0 < bumpHeight δ y :=
  Real.sqrt_pos.2 (bumpHeight_arg_pos hδ hy hy')

/-- The height is at most the half-width. -/
theorem bumpHeight_le {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) (hy' : y < levelBump δ 0) :
    bumpHeight δ y ≤ δ := by
  have h := inv_nonpos.2 (Real.log_nonpos hy (lt_one_of_lt_levelBump hδ hy').le)
  exact Real.sqrt_le_iff.2 ⟨hδ.le, by linarith⟩

/-- The height depends continuously on the value. -/
theorem continuousOn_bumpHeight {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (bumpHeight δ) (Ico 0 (levelBump δ 0)) := by
  have h : ContinuousOn (fun y => (Real.log y)⁻¹) (Ico 0 (levelBump δ 0)) := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    rcases hy.1.eq_or_lt with rfl | h0
    · rw [continuousAt_iff_punctured_nhds, Real.log_zero, inv_zero]
      exact tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero
    · exact (Real.continuousAt_log h0.ne').inv₀
        (Real.log_neg h0 (lt_one_of_lt_levelBump hδ hy.2)).ne
  exact (continuousOn_const.add h).sqrt

/-- Space is the product of the plane and the line. -/
def spaceHomeo : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := levelPoint q.2 q.1
  invFun p := (planeCoord p, p 0)
  left_inv _ := rfl
  right_inv := levelPoint_planeCoord
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_snd
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst)
  continuous_invFun := (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (p 1, p 2))).prodMk (by fun_prop)

/-- The points of a normed space over each point of a space are mapped to a ball, in proportions
that vary with the point. -/
theorem isOpenEmbedding_squeeze {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {κ : X → ℝ} (hκ : Continuous κ) (h0 : ∀ x, 0 < κ x) (a : V) {ε : ℝ}
    (hε : 0 < ε) :
    IsOpenEmbedding (fun q : X × V => (q.1, a + (ε / (‖q.2‖ + κ q.1)) • q.2)) ∧
      ∀ x t, ‖t - a‖ < ε → ∃ s, a + (ε / (‖s‖ + κ x)) • s = t := by
  have hpos : ∀ q : X × V, 0 < ‖q.2‖ + κ q.1 := fun q => add_pos_of_nonneg_of_pos (norm_nonneg _)
    (h0 _)
  let T : OpenPartialHomeomorph (X × V) (X × V) :=
    { toFun := fun q => (q.1, a + (ε / (‖q.2‖ + κ q.1)) • q.2)
      invFun := fun q => (q.1, (κ q.1 / (ε - ‖q.2 - a‖)) • (q.2 - a))
      source := univ
      target := {q | ‖q.2 - a‖ < ε}
      map_source' := fun q _ => by
        have := hpos q
        show ‖a + (ε / (‖q.2‖ + κ q.1)) • q.2 - a‖ < ε
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_lt_iff₀ (hpos q)]
        nlinarith [h0 q.1]
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => Prod.ext rfl (by
        have h1 := hpos q
        have h2 := h0 q.1
        simp only [add_sub_cancel_left, norm_smul]
        rw [Real.norm_of_nonneg (by positivity), smul_smul,
          show ε - ε / (‖q.2‖ + κ q.1) * ‖q.2‖ = ε * κ q.1 / (‖q.2‖ + κ q.1) by field_simp; ring]
        field_simp
        exact one_smul ℝ _)
      right_inv' := fun q hq => Prod.ext rfl (by
        have h1 : 0 < ε - ‖q.2 - a‖ := sub_pos.2 hq
        have h2 := h0 q.1
        simp only [norm_smul]
        rw [Real.norm_of_nonneg (by positivity), smul_smul,
          show κ q.1 / (ε - ‖q.2 - a‖) * ‖q.2 - a‖ + κ q.1 = κ q.1 * ε / (ε - ‖q.2 - a‖) by
            field_simp; ring,
          show ε / (κ q.1 * ε / (ε - ‖q.2 - a‖)) * (κ q.1 / (ε - ‖q.2 - a‖)) = 1 by field_simp,
          one_smul, add_sub_cancel])
      open_source := isOpen_univ
      open_target := isOpen_lt (by fun_prop) continuous_const
      continuousOn_toFun := Continuous.continuousOn (continuous_fst.prodMk (continuous_const.add
        ((continuous_const.div₀ (by fun_prop) fun q => (hpos q).ne').smul continuous_snd)))
      continuousOn_invFun := continuousOn_fst.prodMk (ContinuousOn.smul (ContinuousOn.div₀
        (by fun_prop) (by fun_prop) fun q hq => (sub_pos.2 hq).ne') (by fun_prop)) }
  exact ⟨T.isOpenEmbedding rfl, fun x t ht =>
    ⟨_, congrArg Prod.snd (T.right_inv (x := (x, t)) ht)⟩⟩

variable {F F' U : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {a ε δ M : ℝ}

/-- A compression along a disc with a given parametrisation is a surgery along the disc. -/
theorem isSurgeryAlongDisc_of_isOpenEmbedding (h : IsCompression F F' U g a ε δ M)
    (hg : ContinuousOn g U) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsOpenEmbedding φ)
    (hφU : ∀ v, levelPoint a (φ v) ∈ U) (h0 : ∀ v, g (levelPoint a (φ v)) = 0 ↔ ‖v‖ = 1)
    (h1 : ∀ v, g (levelPoint a (φ v)) ≤ 0 ↔ ‖v‖ ≤ 1)
    (hK : ∀ z, levelPoint a z ∈ U → g (levelPoint a z) ≤ 0 → z ∈ range φ) :
    IsSurgeryAlongDisc F {p | p ∈ U ∧ p 0 = a ∧ g p ≤ 0} F' := by
  have hδ := h.pos
  have hε := hδ.trans h.lt
  have hM := h.factor_pos
  -- the value of the bump over a point of the disc, and the height of the caps there
  let y : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => max 0 (-g (levelPoint a (φ v)) / M)
  have hy : ∀ v, y v ∈ Ico 0 (levelBump δ 0) := fun v => by
    refine ⟨le_max_left _ _, max_lt (levelBump_pos hδ (by simpa)) ?_⟩
    rcases le_or_gt (g (levelPoint a (φ v))) 0 with hv | hv
    · rw [div_lt_iff₀ hM, mul_comm]
      exact h.lt_bump _ (hφU v) rfl hv
    · exact (div_neg_of_neg_of_pos (neg_neg_of_pos hv) hM).trans (levelBump_pos hδ (by simpa))
  let τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => bumpHeight δ (y v)
  have hτ0 : ∀ v, 0 < τ v := fun v => bumpHeight_pos hδ (hy v).1 (hy v).2
  have hτδ : ∀ v, τ v ≤ δ := fun v => bumpHeight_le hδ (hy v).1 (hy v).2
  have hτ1 : ∀ v, ‖v‖ = 1 → τ v = δ := fun v hv => by
    simp [τ, y, (h0 v).2 hv, bumpHeight, hδ.le]
  have hτc : Continuous τ := by
    refine (continuousOn_bumpHeight hδ).comp_continuous ?_ hy
    have hlev : Continuous (levelPoint a) :=
      spaceHomeo.continuous.comp (continuous_id.prodMk continuous_const)
    exact continuous_const.max
      ((hg.comp_continuous (hlev.comp hφ.continuous) hφU).neg.div_const M)
  -- the product neighbourhood, in which the caps have the heights `1` and `-1`
  let κ : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => ε / τ v - 1
  have hκ0 : ∀ v, 0 < κ v := fun v => by
    rw [sub_pos, one_lt_div (hτ0 v)]
    exact (hτδ v).trans_lt h.lt
  have hκc : Continuous κ := (continuous_const.div₀ hτc fun v => (hτ0 v).ne').sub continuous_const
  let e : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    levelPoint (a + (ε / (‖q.2‖ + κ q.1)) • q.2) (φ q.1)
  have he : IsOpenEmbedding e := spaceHomeo.isOpenEmbedding.comp
    ((hφ.prodMap .id).comp (isOpenEmbedding_squeeze hκc hκ0 a hε).1)
  have hpos : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, 0 < |q.2| + κ q.1 := fun q =>
    add_pos_of_nonneg_of_pos (abs_nonneg _) (hκ0 _)
  have he0 : ∀ q, |e q 0 - a| = ε * |q.2| / (|q.2| + κ q.1) := fun q => by
    show |a + (ε / (|q.2| + κ q.1)) * q.2 - a| = _
    rw [add_sub_cancel_left, abs_mul, abs_div, abs_of_pos hε, abs_of_pos (hpos q),
      div_mul_eq_mul_div]
  have heε : ∀ q, |e q 0 - a| < ε := fun q => by
    rw [he0, div_lt_iff₀ (hpos q)]
    nlinarith [hκ0 q.1]
  have hκτ : ∀ v, τ v * κ v = ε - τ v := fun v => by
    have := (hτ0 v).ne'
    simp only [κ]
    field_simp
  have hlt : ∀ q, |e q 0 - a| < τ q.1 ↔ |q.2| < 1 := fun q => by
    have h2 : 0 < ε - τ q.1 := sub_pos.2 ((hτδ _).trans_lt h.lt)
    rw [he0, div_lt_iff₀ (hpos q), mul_add, hκτ]
    constructor <;> intro h' <;> nlinarith
  have heq : ∀ q, |e q 0 - a| = τ q.1 ↔ |q.2| = 1 := fun q => by
    have h2 : 0 < ε - τ q.1 := sub_pos.2 ((hτδ _).trans_lt h.lt)
    rw [he0, div_eq_iff (hpos q).ne', mul_add, hκτ]
    constructor <;> intro h'
    · exact mul_left_cancel₀ h2.ne' (by linarith)
    · rw [h']; ring
  have heU : ∀ q, e q ∈ U := fun q => h.mem_of_eq _ _ (hφU q.1) rfl rfl
  have heg : ∀ q, g (e q) = g (levelPoint a (φ q.1)) := fun q => h.apply_eq _ _ rfl rfl
  have hFe : ∀ q, e q ∈ F ↔ ‖q.1‖ = 1 := fun q => by
    rw [h.mem_iff _ (heU q) (heε q), heg, h0]
  have hbox : ∀ p ∈ compressionBox U g a δ, ∃ q, e q = p ∧ ‖q.1‖ ≤ 1 := fun p hp => by
    have hg' : g (levelPoint a (planeCoord p)) = g p := h.apply_eq _ _ rfl rfl
    obtain ⟨v, hv⟩ := hK (planeCoord p) (h.mem_of_eq _ _ hp.1 rfl rfl) (hg'.trans_le hp.2.2)
    obtain ⟨s, hs⟩ := (isOpenEmbedding_squeeze hκc hκ0 a hε).2 v (p 0) (hp.2.1.trans_lt h.lt)
    refine ⟨(v, s), ?_, (h1 v).1 (hv ▸ hg'.trans_le hp.2.2)⟩
    show levelPoint (a + (ε / (‖s‖ + κ v)) • s) (φ v) = p
    rw [hs, hv, levelPoint_planeCoord]
  refine ⟨e, he, hFe, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨hp, hpa, hpg⟩
      obtain ⟨q, rfl, hq⟩ := hbox p ⟨hp, by simpa [hpa] using hδ.le, hpg⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      have h2 := he0 q
      rw [hpa, sub_self, abs_zero, eq_comm, div_eq_zero_iff] at h2
      simpa [hε.ne', (hpos q).ne'] using h2
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      refine ⟨heU q, ?_, by rw [heg]; exact (h1 _).2 hq⟩
      show a + (ε / (‖q.2‖ + κ q.1)) • q.2 = a
      rw [hq0, smul_zero, add_zero]
  · ext p
    by_cases hp : p ∈ compressionBox U g a δ
    · obtain ⟨q, rfl, hq⟩ := hbox p hp
      have hyq : y q.1 = -g (e q) / M := by
        rw [heg]
        exact max_eq_right (div_nonneg (neg_nonneg.2 ((h1 _).2 hq)) hM.le)
      have hF' : e q ∈ F' ↔ |q.2| = 1 := by
        rw [h.mem_iff_of_mem _ hp.1 (heε q), ← heq, ← levelBump_eq_iff hδ (hy _).1 (hy _).2 hp.2.1,
          hyq, eq_div_iff hM.ne']
        constructor <;> intro h' <;> linarith
      rw [hF', mem_union, mem_sdiff, hFe, he.injective.mem_set_image, he.injective.mem_set_image]
      refine ⟨fun h' => Or.inr ⟨hq, h'⟩, ?_⟩
      rintro (⟨h2, h3⟩ | h2)
      · rw [mem_ofPred_eq, ← hlt, not_lt] at h3
        exact (heq q).1 (le_antisymm (hτ1 _ h2 ▸ hp.2.1) h3)
      · exact h2.2
    · have hmem : ∀ q, ‖q.1‖ ≤ 1 → |e q 0 - a| ≤ τ q.1 → e q ∈ compressionBox U g a δ :=
        fun q h2 h3 => ⟨heU q, h3.trans (hτδ _), by rw [heg]; exact (h1 _).2 h2⟩
      rw [h.mem_iff_of_notMem p hp]
      constructor
      · refine fun h2 => Or.inl ⟨h2, ?_⟩
        rintro ⟨q, h3, rfl⟩
        exact hp (hmem q ((hFe q).1 h2).le ((hlt q).2 h3).le)
      · rintro (h2 | ⟨q, h2, rfl⟩)
        · exact h2.1
        · exact absurd (hmem q h2.1 ((heq q).2 h2.2).le) hp

/-- **Compressions are surgeries along discs.**  If a Jordan curve bounds the part `g ≤ 0` of the
plane, and `g = 0` on this curve alone, then the compression of `F` is the result of surgery of `F`
along this disc. -/
theorem isSurgeryAlongDisc_of_isCompression (h : IsCompression F F' U g a ε δ M)
    (hg : ContinuousOn g U) {J : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (h0 : ∀ z, levelPoint a z ∈ U ∧ g (levelPoint a z) = 0 ↔ z ∈ J)
    (h1 : ∀ z, levelPoint a z ∈ U ∧ g (levelPoint a z) ≤ 0 ↔ z ∈ Jordan.cell J) :
    IsSurgeryAlongDisc F {p | p ∈ U ∧ p 0 = a ∧ g p ≤ 0} F' := by
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hΨJ : ∀ z, Ψ z ∈ sphere (0 : ℂ) 1 ↔ z ∈ J := fun z => by
    rw [← hΨ, Ψ.injective.mem_set_image]
  have hΨcell : ∀ z, Ψ z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ Jordan.cell J := fun z => by
    rw [← ball_union_sphere, ← Jordan.inside_sphere one_pos, ← hΨ, Jordan.inside_image,
      ← image_union, Ψ.injective.mem_set_image]
    rfl
  -- a disc around the curve inside `U`
  have hN : IsOpen (Ψ.symm ⁻¹' (levelPoint a ⁻¹' U)) := (h.isOpen.preimage
    (spaceHomeo.continuous.comp (continuous_id.prodMk continuous_const))).preimage
      Ψ.symm.continuous
  obtain ⟨r, hr, hrN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hN
    fun w hw => ((h1 _).2 ((hΨcell _).1 ((Ψ.apply_symm_apply w).symm ▸ hw))).1
  rw [thickening_closedBall hr zero_le_one] at hrN
  -- the plane, mapped to this disc so that the unit circle stays in place
  let S : ℂ → ℂ := fun w => 0 + ((r + 1) / (‖w‖ + r)) • w
  have hS := isOpenEmbedding_squeeze (X := Unit) (V := ℂ) (κ := fun _ => r) continuous_const
    (fun _ => hr) 0 (add_pos hr one_pos)
  have hSo : IsOpenEmbedding S := (Homeomorph.punitProd ℂ).isOpenEmbedding.comp
    (hS.1.comp (Homeomorph.punitProd ℂ).symm.isOpenEmbedding)
  have hpos : ∀ w : ℂ, 0 < ‖w‖ + r := fun w => add_pos_of_nonneg_of_pos (norm_nonneg w) hr
  have hSn : ∀ w, ‖S w‖ = (r + 1) * ‖w‖ / (‖w‖ + r) := fun w => by
    rw [show S w = _ from zero_add _, norm_smul, Real.norm_of_nonneg
      (div_nonneg (add_pos hr one_pos).le (hpos w).le), div_mul_eq_mul_div]
  have hS1 : ∀ w, ‖S w‖ = 1 ↔ ‖w‖ = 1 := fun w => by
    rw [hSn, div_eq_one_iff_eq (hpos w).ne']
    exact ⟨fun h => mul_left_cancel₀ hr.ne' (by linarith), fun h => by rw [h]; ring⟩
  have hS2 : ∀ w, ‖S w‖ ≤ 1 ↔ ‖w‖ ≤ 1 := fun w => by
    rw [hSn, div_le_one (hpos w)]
    constructor <;> intro h <;> nlinarith
  let ι := Complex.orthonormalBasisOneI.repr.symm
  have hι : ∀ v, ‖ι v‖ = ‖v‖ := ι.norm_map
  have hU : ∀ w, levelPoint a (Ψ.symm (S w)) ∈ U := fun w => hrN (mem_ball_zero_iff.2 (by
    rw [hSn, div_lt_iff₀ (hpos w)]
    nlinarith))
  refine isSurgeryAlongDisc_of_isOpenEmbedding h hg (φ := fun v => Ψ.symm (S (ι v)))
    (Ψ.symm.isOpenEmbedding.comp (hSo.comp ι.toHomeomorph.isOpenEmbedding)) (fun v => hU _)
    (fun v => ?_) (fun v => ?_) fun z hz hgz => ?_
  · rw [← and_iff_right (hU (ι v)) (b := g _ = 0), h0, ← hΨJ, Ψ.apply_symm_apply,
      mem_sphere_zero_iff_norm, hS1, hι]
  · rw [← and_iff_right (hU (ι v)) (b := g _ ≤ 0), h1, ← hΨcell, Ψ.apply_symm_apply,
      mem_closedBall_zero_iff, hS2, hι]
  · have hz' := mem_closedBall_zero_iff.1 ((hΨcell z).2 ((h1 z).1 ⟨hz, hgz⟩))
    obtain ⟨w, hw⟩ := hS.2 () (Ψ z) (by rw [sub_zero]; linarith)
    refine ⟨ι.symm w, ?_⟩
    show Ψ.symm (S (ι (ι.symm w))) = z
    rw [ι.apply_symm_apply, show S w = Ψ z from hw, Ψ.symm_apply_apply]

end Published3.Links.DiscSurgery
