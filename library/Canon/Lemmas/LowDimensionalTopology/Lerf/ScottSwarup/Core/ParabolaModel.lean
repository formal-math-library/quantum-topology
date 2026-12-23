/-
A linear model of the lines of the hyperbolic plane.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Convex.PathConnected

/-!
# Lines of the hyperbolic plane as straight lines

`z ↦ (re z, |z|²)` carries the upper half-plane onto the convex region above the parabola, and
carries the lines `a |z|² + b re z + c = 0` to straight lines.  So the pieces which finitely many
lines cut from a small neighbourhood are connected.

## Main results

* `LowDimensionalTopology.Lerf.exists_lineEqn_smul`: matrices of determinant one move lines to lines.
* `LowDimensionalTopology.Lerf.finite_components_nhds`: near each point, the complement of a set that lies
  locally on finitely many lines has finitely many components.
-/

open Set Filter Topology
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- The point of the region above the parabola. -/
def parabolaPoint (z : ℍ) : ℝ × ℝ := (z.re, z.re ^ 2 + z.im ^ 2)

/-- The point of the plane over a point of the region above the parabola, and `i` elsewhere. -/
def ofParabolaPoint (p : ℝ × ℝ) : ℍ :=
  if h : p.1 ^ 2 < p.2 then
    UpperHalfPlane.mk ⟨p.1, √(p.2 - p.1 ^ 2)⟩ (Real.sqrt_pos.2 (sub_pos.2 h))
  else UpperHalfPlane.I

theorem parabolaPoint_mem (z : ℍ) : (parabolaPoint z).1 ^ 2 < (parabolaPoint z).2 := by
  simp only [parabolaPoint]; nlinarith [z.im_pos]

theorem ofParabolaPoint_parabolaPoint (z : ℍ) : ofParabolaPoint (parabolaPoint z) = z := by
  rw [ofParabolaPoint, dif_pos (parabolaPoint_mem z)]
  refine UpperHalfPlane.ext (Complex.ext rfl ?_)
  show √(z.re ^ 2 + z.im ^ 2 - z.re ^ 2) = z.im
  rw [add_sub_cancel_left, Real.sqrt_sq z.im_pos.le]

theorem parabolaPoint_ofParabolaPoint {p : ℝ × ℝ} (h : p.1 ^ 2 < p.2) :
    parabolaPoint (ofParabolaPoint p) = p := by
  rw [ofParabolaPoint, dif_pos h]
  refine Prod.ext rfl ?_
  show p.1 ^ 2 + √(p.2 - p.1 ^ 2) ^ 2 = p.2
  rw [Real.sq_sqrt (by linarith)]; ring

theorem continuous_parabolaPoint : Continuous parabolaPoint :=
  UpperHalfPlane.continuous_re.prodMk
    ((UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2))

theorem isOpen_parabolaRegion : IsOpen {p : ℝ × ℝ | p.1 ^ 2 < p.2} :=
  isOpen_lt (by fun_prop) continuous_snd

theorem convex_parabolaRegion : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 < p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - q.1)),
    mul_le_mul_of_nonneg_left hp.le ha, mul_le_mul_of_nonneg_left hq.le hb]

theorem continuousOn_ofParabolaPoint :
    ContinuousOn ofParabolaPoint {p : ℝ × ℝ | p.1 ^ 2 < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  have : (((↑) : ℍ → ℂ) ∘ ({p : ℝ × ℝ | p.1 ^ 2 < p.2}).domRestrict ofParabolaPoint) =
      fun p => ((p.1.1 : ℝ) : ℂ) + (√(p.1.2 - p.1.1 ^ 2) : ℝ) * Complex.I := by
    funext p
    simp only [Function.comp, domRestrict_apply, ofParabolaPoint,
      dif_pos (show p.1.1 ^ 2 < p.1.2 from p.2)]
    exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  fun_prop

/-- The path between two points along a straight line of the model. -/
def linePath (z w : ℍ) (t : ℝ) : ℍ :=
  ofParabolaPoint (AffineMap.lineMap (parabolaPoint z) (parabolaPoint w) t)

theorem parabolaPoint_linePath {z w : ℍ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parabolaPoint (linePath z w t) = AffineMap.lineMap (parabolaPoint z) (parabolaPoint w) t :=
  parabolaPoint_ofParabolaPoint
    (convex_parabolaRegion.lineMap_mem (parabolaPoint_mem z) (parabolaPoint_mem w) ht)

theorem continuousOn_linePath (z w : ℍ) : ContinuousOn (linePath z w) (Icc 0 1) :=
  continuousOn_ofParabolaPoint.comp AffineMap.lineMap_continuous.continuousOn fun _ ht =>
    convex_parabolaRegion.lineMap_mem (parabolaPoint_mem z) (parabolaPoint_mem w) ht

theorem linePath_zero (z w : ℍ) : linePath z w 0 = z := by
  simp [linePath, ofParabolaPoint_parabolaPoint]

theorem linePath_one (z w : ℍ) : linePath z w 1 = w := by
  simp [linePath, ofParabolaPoint_parabolaPoint]

/-- The equation of a line. -/
def lineEqn (l : ℝ × ℝ × ℝ) (z : ℍ) : ℝ :=
  l.1 * (parabolaPoint z).2 + l.2.1 * (parabolaPoint z).1 + l.2.2

theorem continuous_lineEqn (l : ℝ × ℝ × ℝ) : Continuous (lineEqn l) := by
  have := continuous_parabolaPoint
  unfold lineEqn; fun_prop

/-- The straight path between two points lies on a line. -/
theorem exists_lineEqn_linePath_eq_zero (z w : ℍ) :
    ∃ l : ℝ × ℝ × ℝ, l ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, lineEqn l (linePath z w t) = 0 := by
  set p := parabolaPoint z
  set q := parabolaPoint w
  have key : ∀ a b : ℝ, a * (q.2 - p.2) + b * (q.1 - p.1) = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      lineEqn (a, b, -(a * p.2 + b * p.1)) (linePath z w t) = 0 := fun a b h t ht => by
    rw [lineEqn, parabolaPoint_linePath ht, AffineMap.lineMap_apply_module']
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    linear_combination t * h
  by_cases hpq : q.1 - p.1 = 0
  · exact ⟨(0, 1, -(0 * p.2 + 1 * p.1)), by simp, key 0 1 (by simp [hpq])⟩
  · exact ⟨(q.1 - p.1, -(q.2 - p.2), _), by simp [Prod.ext_iff, hpq], key _ _ (by ring)⟩

/-- The coordinates of a moved point. -/
theorem parabolaPoint_smul (M : SL(2, ℝ)) (z : ℍ) :
    0 < (M 1 0 * z.re + M 1 1) ^ 2 + (M 1 0 * z.im) ^ 2 ∧
    (M • z).re = ((M 0 0 * z.re + M 0 1) * (M 1 0 * z.re + M 1 1) + M 0 0 * M 1 0 * z.im ^ 2) /
        ((M 1 0 * z.re + M 1 1) ^ 2 + (M 1 0 * z.im) ^ 2) ∧
      (M • z).re ^ 2 + (M • z).im ^ 2 = ((M 0 0 * z.re + M 0 1) ^ 2 + (M 0 0 * z.im) ^ 2) /
        ((M 1 0 * z.re + M 1 1) ^ 2 + (M 1 0 * z.im) ^ 2) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  set p := M 0 0
  set q := M 0 1
  set r := M 1 0
  set s := M 1 1
  set u := z.re with hu
  set v := z.im with hv
  have hd : 0 < (r * u + s) ^ 2 + (r * v) ^ 2 := by
    by_contra h
    have h1 : r * v = 0 := by nlinarith [sq_nonneg (r * u + s), sq_nonneg (r * v)]
    have h2 : r = 0 := (mul_eq_zero.1 h1).resolve_right z.im_pos.ne'
    have h3 : s = 0 := by
      have h4 : r * u + s = 0 := by nlinarith [sq_nonneg (r * u + s), sq_nonneg (r * v)]
      simpa [h2] using h4
    simp [h2, h3] at hdet
  have hre : (M • z).re = ((p * u + q) * (r * u + s) + p * r * v ^ 2) /
        ((r * u + s) ^ 2 + (r * v) ^ 2) ∧
      (M • z).re ^ 2 + (M • z).im ^ 2 =
        ((p * u + q) ^ 2 + (p * v) ^ 2) / ((r * u + s) ^ 2 + (r * v) ^ 2) := by
    have hc : ((M • z : ℍ) : ℂ) = ((p : ℂ) * z + q) / ((r : ℂ) * z + s) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [p, q, r, s]
    have h2 : (M • z).re ^ 2 + (M • z).im ^ 2 = Complex.normSq (M • z : ℍ) := by
      simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
    have hn : Complex.normSq ((r : ℂ) * z + s) = (r * u + s) ^ 2 + (r * v) ^ 2 := by
      simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hu, hv]; ring
    refine ⟨?_, ?_⟩
    · rw [← UpperHalfPlane.coe_re, hc, Complex.div_re, ← add_div, hn]
      congr 1
      simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hu, hv]; ring
    · rw [h2, hc, map_div₀, hn]
      congr 1
      simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hu, hv]; ring
  exact ⟨hd, hre.1, hre.2⟩

/-- A matrix of determinant one moves straight segments to straight segments. -/
theorem smul_mem_segment (M : SL(2, ℝ)) {x y z : ℍ}
    (h : parabolaPoint x ∈ segment ℝ (parabolaPoint y) (parabolaPoint z)) :
    parabolaPoint (M • x) ∈ segment ℝ (parabolaPoint (M • y)) (parabolaPoint (M • z)) := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := h
  obtain ⟨hu, hv⟩ : a * y.re + b * z.re = x.re ∧
      a * (y.re ^ 2 + y.im ^ 2) + b * (z.re ^ 2 + z.im ^ 2) = x.re ^ 2 + x.im ^ 2 := by
    simpa [parabolaPoint, Prod.ext_iff] using h
  obtain ⟨hy, hy1, hy2⟩ := parabolaPoint_smul M y
  obtain ⟨hz, hz1, hz2⟩ := parabolaPoint_smul M z
  obtain ⟨hx, hx1, hx2⟩ := parabolaPoint_smul M x
  set p := M 0 0
  set q := M 0 1
  set r := M 1 0
  set s := M 1 1
  have hden : (r * x.re + s) ^ 2 + (r * x.im) ^ 2 =
      a * ((r * y.re + s) ^ 2 + (r * y.im) ^ 2) + b * ((r * z.re + s) ^ 2 + (r * z.im) ^ 2) := by
    linear_combination (-r ^ 2) * hv - (2 * r * s) * hu - s ^ 2 * hab
  refine ⟨a * ((r * y.re + s) ^ 2 + (r * y.im) ^ 2) / ((r * x.re + s) ^ 2 + (r * x.im) ^ 2),
    b * ((r * z.re + s) ^ 2 + (r * z.im) ^ 2) / ((r * x.re + s) ^ 2 + (r * x.im) ^ 2),
    by positivity, by positivity, by rw [← add_div, ← hden, div_self hx.ne'], ?_⟩
  simp only [parabolaPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [hy2, hz2, hx2, hy1, hz1, hx1]
  have cancel : ∀ (k N D : ℝ), D ≠ 0 → ∀ X : ℝ, k * D / X * (N / D) = k * N / X :=
    fun k N D hD X => by field_simp
  rw [cancel _ _ _ hy.ne', cancel _ _ _ hz.ne', cancel _ _ _ hy.ne', cancel _ _ _ hz.ne']
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [← add_div] <;> congr 1
  · linear_combination (p * r) * hv + (p * s + q * r) * hu + (q * s) * hab
  · linear_combination p ^ 2 * hv + (2 * p * q) * hu + q ^ 2 * hab

/-- A matrix of determinant one moves each line to a line. -/
theorem exists_lineEqn_smul (M : SL(2, ℝ)) {l : ℝ × ℝ × ℝ} (hl : l ≠ 0) :
    ∃ l' : ℝ × ℝ × ℝ, l' ≠ 0 ∧ ∀ z : ℍ, lineEqn l (M • z) = 0 → lineEqn l' z = 0 := by
  obtain ⟨a, b, c⟩ := l
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  set p := M 0 0
  set q := M 0 1
  set r := M 1 0
  set s := M 1 1
  refine ⟨(a * p ^ 2 + b * (p * r) + c * r ^ 2,
    2 * a * (p * q) + b * (p * s + q * r) + 2 * c * (r * s),
    a * q ^ 2 + b * (q * s) + c * s ^ 2), fun h => hl ?_, fun z hz => ?_⟩
  · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (s ^ 2) * h1 - (r * s) * h2 + r ^ 2 * h3 -
        a * (p * s - q * r + 1) * hdet
    · linear_combination (-2 * q * s) * h1 + (p * s + q * r) * h2 - (2 * p * r) * h3 -
        b * (p * s - q * r + 1) * hdet
    · linear_combination (q ^ 2) * h1 - (p * q) * h2 + p ^ 2 * h3 -
        c * (p * s - q * r + 1) * hdet
  · obtain ⟨hd, hre⟩ := parabolaPoint_smul M z
    set u := z.re with hu
    set v := z.im with hv
    simp only [lineEqn, parabolaPoint] at hz ⊢
    rw [hre.2, hre.1] at hz
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_add' _ _ _ hd.ne', div_eq_zero_iff] at hz
    linear_combination hz.resolve_right hd.ne'

/-- A line contains no open set. -/
theorem dense_compl_line {l : ℝ × ℝ × ℝ} (hl : l ≠ 0) : Dense {z : ℍ | lineEqn l z ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨z, hz⟩
  obtain ⟨a, b, c⟩ := l
  -- move in a direction transversal to the line
  set d : ℝ × ℝ := (b, a)
  have hline : ∀ t : ℝ, a * (parabolaPoint z + t • d).2 + b * (parabolaPoint z + t • d).1 + c =
      lineEqn (a, b, c) z + t * (a ^ 2 + b ^ 2) := fun t => by
    simp [lineEqn, d]; ring
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨z, hz, ?_⟩
    obtain ⟨rfl, rfl⟩ := hab
    simp only [ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, true_and] at hl
    simpa [lineEqn] using hl
  have hn : 0 < a ^ 2 + b ^ 2 := by
    rcases not_and_or.1 hab with h | h
    · nlinarith [pow_two_pos_of_ne_zero h, sq_nonneg b]
    · nlinarith [pow_two_pos_of_ne_zero h, sq_nonneg a]
  have hS : {t : ℝ | parabolaPoint z + t • d ∈
      {p : ℝ × ℝ | p.1 ^ 2 < p.2} ∩ ofParabolaPoint ⁻¹' U} ∈ 𝓝 (0 : ℝ) := by
    refine ((Continuous.tendsto' (by fun_prop) _ _ (by simp))).eventually
      ((continuousOn_ofParabolaPoint.isOpen_inter_preimage isOpen_parabolaRegion hU).mem_nhds
        ⟨parabolaPoint_mem z, ?_⟩)
    rwa [mem_preimage, ofParabolaPoint_parabolaPoint]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨t, ht, hne⟩ : ∃ t ∈ Metric.ball (0 : ℝ) ε,
      lineEqn (a, b, c) z + t * (a ^ 2 + b ^ 2) ≠ 0 := by
    by_cases h0 : lineEqn (a, b, c) z = 0
    · refine ⟨ε / 2, by simp [abs_of_pos hε]; linarith, ?_⟩
      rw [h0, zero_add]; positivity
    · exact ⟨0, by simp [hε], by simpa using h0⟩
  refine ⟨ofParabolaPoint (parabolaPoint z + t • d), (hball ht).2, ?_⟩
  show lineEqn _ _ ≠ 0
  rw [lineEqn, parabolaPoint_ofParabolaPoint (hball ht).1, hline]
  exact hne

/-- **Finitely many components near each point.**  If near `z` a set lies on finitely many lines,
then only finitely many components of its complement come near `z`. -/
theorem finite_components_nhds {X : Set ℍ} (hX : IsClosed X) {z : ℍ}
    (h : ∃ U ∈ 𝓝 z, ∃ F : Set (ℝ × ℝ × ℝ), F.Finite ∧ (∀ l ∈ F, l ≠ 0) ∧
      ∀ x ∈ X ∩ U, ∃ l ∈ F, lineEqn l x = 0) :
    ∃ V ∈ 𝓝 z, {W : Set ℍ | (∃ x ∈ Xᶜ, W = connectedComponentIn Xᶜ x) ∧
      (W ∩ V).Nonempty}.Finite := by
  classical
  obtain ⟨U, hU, F, hF, hne, hcov⟩ := h
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball (parabolaPoint z) r ⊆
      {p : ℝ × ℝ | p.1 ^ 2 < p.2} ∩ ofParabolaPoint ⁻¹' (interior U) :=
    Metric.mem_nhds_iff.1 ((continuousOn_ofParabolaPoint.isOpen_inter_preimage
      isOpen_parabolaRegion isOpen_interior).mem_nhds
        ⟨parabolaPoint_mem z, by rwa [mem_preimage, ofParabolaPoint_parabolaPoint,
          mem_interior_iff_mem_nhds]⟩)
  set V := parabolaPoint ⁻¹' Metric.ball (parabolaPoint z) r
  have hV : IsOpen V := Metric.isOpen_ball.preimage continuous_parabolaPoint
  refine ⟨V, hV.mem_nhds (Metric.mem_ball_self hr), ?_⟩
  set piece : Set (ℝ × ℝ × ℝ) → Set (ℝ × ℝ) := fun P => Metric.ball (parabolaPoint z) r ∩
    ⋂ l ∈ F, {p | if l ∈ P then 0 < l.1 * p.2 + l.2.1 * p.1 + l.2.2
      else l.1 * p.2 + l.2.1 * p.1 + l.2.2 < 0}
  have hconv : ∀ P, Convex ℝ (piece P) := fun P => by
    refine (convex_ball _ _).inter (convex_iInter₂ fun l _ => ?_)
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq] at hp hq ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    split_ifs at hp hq ⊢ <;> rcases ha.lt_or_eq with ha' | rfl
    · nlinarith [mul_pos ha' hp, mul_nonneg hb hq.le]
    · simpa using hq
    · nlinarith [mul_pos ha' (neg_pos.2 hp), mul_nonneg hb (neg_pos.2 hq).le]
    · simpa using hq
  have hpre : ∀ P, IsPreconnected (ofParabolaPoint '' piece P) := fun P =>
    (hconv P).isPreconnected.image _
      (continuousOn_ofParabolaPoint.mono fun p hp => (hball hp.1).1)
  have hsub : ∀ P, ofParabolaPoint '' piece P ⊆ Xᶜ := by
    rintro P - ⟨p, hp, rfl⟩ hpX
    obtain ⟨l, hl, h0⟩ := hcov _ ⟨hpX, interior_subset (hball hp.1).2⟩
    have h1 := mem_iInter₂.1 hp.2 l hl
    rw [lineEqn, parabolaPoint_ofParabolaPoint (hball hp.1).1] at h0
    simp only [mem_ofPred_eq, h0, lt_irrefl, ite_self] at h1
  refine ((hF.finite_subsets.image fun P => ⋃ y ∈ ofParabolaPoint '' piece P,
    connectedComponentIn Xᶜ y).subset ?_)
  rintro W ⟨⟨x, hx, rfl⟩, hWV⟩
  have hopen : IsOpen (connectedComponentIn Xᶜ x ∩ V) :=
    hX.isOpen_compl.connectedComponentIn.inter hV
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ connectedComponentIn Xᶜ x ∩ V, ∀ l ∈ F, lineEqn l y ≠ 0 := by
    clear hconv hpre hsub hcov piece
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨_, hWV.some_mem, by simp⟩
    | @insert l F hlF hF ih =>
      set O := (connectedComponentIn Xᶜ x ∩ V) ∩ ⋂ l ∈ F, {y : ℍ | lineEqn l y ≠ 0}
      have hO : IsOpen O := hopen.inter (hF.isOpen_biInter fun m _ =>
        isOpen_ne_fun (continuous_lineEqn m) continuous_const)
      obtain ⟨y, hy, hyF⟩ := ih fun m hm => hne m (mem_insert_of_mem l hm)
      obtain ⟨y', hy', hl'⟩ := (dense_compl_line (hne l (mem_insert l F))).exists_mem_open hO
        ⟨y, hy, mem_iInter₂.2 hyF⟩
      exact ⟨y', hl'.1, forall_mem_insert.2 ⟨hy', mem_iInter₂.1 hl'.2⟩⟩
  set P := {l ∈ F | 0 < lineEqn l y}
  have hyP : y ∈ ofParabolaPoint '' piece P := by
    refine ⟨parabolaPoint y, ⟨hy.2, mem_iInter₂.2 fun l hl => ?_⟩, ofParabolaPoint_parabolaPoint y⟩
    rw [mem_ofPred_eq]
    split_ifs with h
    · exact h.2
    · exact lt_of_le_of_ne (not_lt.1 fun h' => h ⟨hl, h'⟩) (hyn l hl)
  refine ⟨P, sep_subset _ _, ?_⟩
  refine Subset.antisymm (iUnion₂_subset fun y' hy' => ?_) (Subset.trans ?_
    (subset_biUnion_of_mem (u := fun y' => connectedComponentIn Xᶜ y') hyP))
  · rw [connectedComponentIn_eq hy.1]
    exact (connectedComponentIn_eq ((hpre P).subset_connectedComponentIn hyP (hsub P) hy')).ge
  · rw [connectedComponentIn_eq hy.1]

end LowDimensionalTopology.Lerf
