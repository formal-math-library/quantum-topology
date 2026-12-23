/-
Sliding along the join lines around a full subpolyhedron.
-/
import Canon.Lemmas.RegularNeighbourhood.Join
import Canon.Surface.Intersection

/-!
# Sliding along join lines

A point between a full subpolyhedron `X` and the opposite simplices lies on a join line.  A slide
multiplies the ratio of the weights outside and in `X` by a positive factor.  Slides by a bounded
factor that is constant along the join lines form an isotopy of the whole space; the inverse slide
has the inverse factor.

## Main definition and result

* `ComparisonTheorems.RegularNeighbourhood.slide K X m x`: the slide of `x` by the factor `m`.
* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.exists_isotopy_slide`: the isotopy.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Set Filter Topology

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {X : Set E} {x : E} {m n : ℝ}

/-- The point on the join line of `x` at which the vertices outside `X` have `m` times as much
weight, compared with those in `X`, as at `x`. -/
def slide (K : SimplicialComplex ℝ E) (X : Set E) (m : ℝ) (x : E) : E :=
  (weight K X x + m * (1 - weight K X x))⁻¹ • (part K X x + m • (x - part K X x))

/-- The factor in the definition of a slide is positive. -/
theorem weight_add_pos (K : SimplicialComplex ℝ E) (X : Set E) (x : E) (hm : 0 < m) :
    0 < weight K X x + m * (1 - weight K X x) := by
  have h0 := weight_nonneg K X x
  have h1 := weight_le_one K X x
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have := mul_nonneg hm.le (sub_nonneg.2 h1)
    linarith

/-- How far a slide moves a point. -/
theorem slide_eq_add (hm : 0 < m) (x : E) : slide K X m x =
    x + ((1 - m) / (weight K X x + m * (1 - weight K X x))) •
      (part K X x - weight K X x • x) := by
  have h := (weight_add_pos K X x hm).ne'
  set w := weight K X x
  have hx : x = (w + m * (1 - w))⁻¹ • (w + m * (1 - w)) • x := by
    rw [smul_smul, inv_mul_cancel₀ h, one_smul]
  conv_rhs => rw [div_eq_inv_mul, mul_smul]; arg 1; rw [hx]
  rw [slide, ← smul_add]
  congr 1
  module

/-- The weight and the part in `X` after a slide. -/
theorem weight_part_slide (hm : 0 < m) (x : E) :
    weight K X (slide K X m x) =
        (weight K X x + m * (1 - weight K X x))⁻¹ * weight K X x ∧
      part K X (slide K X m x) =
        (weight K X x + m * (1 - weight K X x))⁻¹ • part K X x := by
  have h := weight_add_pos K X x hm
  by_cases hx : x ∈ K.space
  · have h1 := weight_part_rescale (X := X) (α := (weight K X x + m * (1 - weight K X x))⁻¹)
      (β := (weight K X x + m * (1 - weight K X x))⁻¹ * m) hx (inv_nonneg.2 h.le)
      (mul_nonneg (inv_nonneg.2 h.le) hm.le) (by rw [mul_assoc, ← mul_add, inv_mul_cancel₀ h.ne'])
    rw [mul_smul, ← smul_add] at h1
    exact h1
  · have h0 : weight K X x = 0 := weight_of_notMem hx
    have hs : slide K X m x = x := by
      simp [slide, h0, part_eq_zero h0, hm.ne']
    rw [hs, part_eq_zero h0, h0]
    simp

/-- A slide of a point of the polyhedron stays in the interior of its simplex. -/
theorem support_coord_slide (hm : 0 < m) (hx : x ∈ K.space) : slide K X m x ∈ K.space ∧
    (coord K (slide K X m x)).support = (coord K x).support := by
  have h := weight_add_pos K X x hm
  have h1 : (weight K X x + m * (1 - weight K X x))⁻¹ * weight K X x +
      (weight K X x + m * (1 - weight K X x))⁻¹ * m * (1 - weight K X x) = 1 := by
    rw [mul_assoc, ← mul_add, inv_mul_cancel₀ h.ne']
  have h2 := inv_pos.2 h
  have h3 := support_coord_rescale hx h2 (mul_pos h2 hm) h1
  have h4 := (coord_rescale hx h2.le (mul_pos h2 hm).le h1).1
  rw [mul_smul, ← smul_add] at h3 h4
  exact ⟨h4, h3⟩

/-- Slides by different factors add up. -/
theorem slide_slide (hm : 0 < m) (hn : 0 < n) (x : E) :
    slide K X n (slide K X m x) = slide K X (n * m) x := by
  obtain ⟨h1, h2⟩ := weight_part_slide (K := K) (X := X) hm x
  have h := weight_add_pos K X x hm
  have h' := weight_add_pos K X x (mul_pos hn hm)
  rw [slide, h1, h2]
  set w := weight K X x
  set W := w + m * (1 - w)
  have e : W⁻¹ * w + n * (1 - W⁻¹ * w) = W⁻¹ * (w + n * m * (1 - w)) := by
    field_simp
    simp only [W]
    ring
  rw [e, mul_inv, inv_inv, slide, slide]
  change (W * _) • (W⁻¹ • _ + n • (W⁻¹ • _ - W⁻¹ • _)) = _
  rw [← smul_sub, smul_comm n, ← smul_add, smul_smul, mul_right_comm, mul_inv_cancel₀ h.ne',
    one_mul]
  congr 1
  module

/-- The slide by the factor one. -/
theorem slide_one (x : E) : slide K X 1 x = x := by
  simp [slide_eq_add one_pos]

/-- A point that does not lie between `X` and the opposite simplices is fixed by every slide. -/
theorem slide_eq_self (hm : 0 < m) (hx : weight K X x = 0 ∨ weight K X x = 1) :
    slide K X m x = x := by
  rw [slide_eq_add hm]
  rcases hx with h | h
  · simp [h, part_eq_zero h]
  · simp [h, part_eq_self h]

/-- A point off the polyhedron of the complex is fixed by every slide. -/
theorem slide_of_notMem (hm : 0 < m) (hx : x ∉ K.space) : slide K X m x = x :=
  slide_eq_self hm (.inl (weight_of_notMem hx))

variable [FiniteDimensional ℝ E]

/-- Slides whose factor is bounded, and continuous between `X` and the opposite simplices, are
continuous. -/
theorem IsFullNeighbourhood.continuous_slide (h : IsFullNeighbourhood K X) {T : Type*}
    [TopologicalSpace T] {k : T × E → ℝ} {a b : ℝ} (ha : 0 < a) (hk : ∀ p, k p ∈ Icc a b)
    (hc : ContinuousOn k {p | weight K X p.2 ∈ Ioo (0 : ℝ) 1}) :
    Continuous fun p : T × E => slide K X (k p) p.2 := by
  have hpos : ∀ p, 0 < k p := fun p => ha.trans_le (hk p).1
  have hw : Continuous fun p : T × E => weight K X p.2 := h.continuous_weight.comp continuous_snd
  have hp : Continuous fun p : T × E => part K X p.2 := h.continuous_part.comp continuous_snd
  rw [continuous_iff_continuousAt]
  rintro p
  by_cases hx : weight K X p.2 ∈ Ioo (0 : ℝ) 1
  · have hkp : ContinuousAt k p := hc.continuousAt ((isOpen_Ioo.preimage hw).mem_nhds hx)
    exact ((hw.continuousAt.add (hkp.mul (continuousAt_const.sub hw.continuousAt))).inv₀
      (weight_add_pos K X p.2 (hpos p)).ne').smul
      (hp.continuousAt.add (hkp.smul (continuousAt_snd.sub hp.continuousAt)))
  · have hx' : weight K X p.2 = 0 ∨ weight K X p.2 = 1 := by
      rcases (weight_nonneg K X p.2).eq_or_lt with h0 | h0
      · exact .inl h0.symm
      · exact .inr ((weight_le_one K X p.2).eq_of_not_lt fun h1 => hx ⟨h0, h1⟩)
    have hD : Tendsto (fun q : T × E => part K X q.2 - weight K X q.2 • q.2) (𝓝 p) (𝓝 0) := by
      have hc : Continuous fun q : T × E => part K X q.2 - weight K X q.2 • q.2 := by fun_prop
      convert hc.tendsto p
      rcases hx' with h | h
      · simp [h, part_eq_zero h]
      · simp [h, part_eq_self h]
    have hb : ∀ q, ‖(1 - k q) / (weight K X q.2 + k q * (1 - weight K X q.2))‖ ≤
        (1 + b) / min 1 a := fun q => by
      have h0 := weight_nonneg K X q.2
      have h1 := weight_le_one K X q.2
      have hle : min 1 a ≤ weight K X q.2 + k q * (1 - weight K X q.2) := by
        have h2 : min 1 a ≤ 1 := min_le_left _ _
        have h3 : min 1 a ≤ k q := (min_le_right _ _).trans (hk q).1
        nlinarith
      have hmin : 0 < min 1 a := lt_min one_pos ha
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (hmin.le.trans hle)]
      refine div_le_div₀ ?_ ?_ hmin hle
      · linarith [(hk q).1, (hk q).2]
      · rw [abs_le]
        constructor <;> linarith [(hk q).1, (hk q).2]
    have h0 := (isBoundedUnder_of ⟨_, hb⟩ : IsBoundedUnder (· ≤ ·) (𝓝 p) _).smul_tendsto_zero hD
    rw [ContinuousAt, slide_eq_self (hpos p) hx']
    have := (continuous_snd.tendsto p).add h0
    rw [add_zero] at this
    exact this.congr fun q => (slide_eq_add (hpos q) q.2).symm

open unitInterval in
/-- **Sliding along join lines is an isotopy.**  The slides by a bounded positive factor that is
constant along the join lines and continuous between `X` and the opposite simplices form an isotopy
with compact support. -/
theorem IsFullNeighbourhood.exists_isotopy_slide (h : IsFullNeighbourhood K X) {k : E → ℝ}
    {a b : ℝ} (ha : 0 < a) (hk : ∀ x, k x ∈ Icc a b)
    (hc : ContinuousOn k {x | weight K X x ∈ Ioo (0 : ℝ) 1})
    (hline : ∀ m x, 0 < m → k (slide K X m x) = k x) :
    ∃ H : I → E ≃ₜ E, Continuous (fun p : I × E => H p.1 p.2) ∧ H 0 = Homeomorph.refl E ∧
      (∃ S : Set E, IsCompact S ∧ ∀ t, ∀ x ∉ S, H t x = x) ∧ ∀ x, H 1 x = slide K X (k x) x := by
  set κ : I × E → ℝ := fun p => 1 + p.1 * (k p.2 - 1) with hκ
  have hκa : ∀ p, κ p ∈ Icc (min 1 a) (max 1 b) := fun ⟨t, x⟩ => by
    obtain ⟨h0, h1⟩ := t.2
    obtain ⟨h2, h3⟩ := hk x
    have h4 := min_le_left 1 a
    have h5 := min_le_right 1 a
    have h6 := le_max_left 1 b
    have h7 := le_max_right 1 b
    constructor <;> simp only [hκ] <;> nlinarith
  have hmin : 0 < min 1 a := lt_min one_pos ha
  have hpos : ∀ p, 0 < κ p := fun p => hmin.trans_le (hκa p).1
  have hκc : ContinuousOn κ {p | weight K X p.2 ∈ Ioo (0 : ℝ) 1} :=
    continuousOn_const.add ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
      ((hc.comp continuousOn_snd fun p hp => hp).sub continuousOn_const))
  have hκl : ∀ m t x, 0 < m → κ (t, slide K X m x) = κ (t, x) := fun m t x hm => by
    simp only [hκ, hline m x hm]
  have hcont := h.continuous_slide hmin hκa hκc
  have hcont' := h.continuous_slide (k := fun p => (κ p)⁻¹) (a := (max 1 b)⁻¹)
    (b := (min 1 a)⁻¹) (by positivity)
    (fun p => ⟨inv_anti₀ (hpos p) (hκa p).2, inv_anti₀ hmin (hκa p).1⟩)
    (hκc.inv₀ fun p _ => (hpos p).ne')
  let H : I → E ≃ₜ E := fun t =>
    { toFun := fun x => slide K X (κ (t, x)) x
      invFun := fun x => slide K X (κ (t, x))⁻¹ x
      left_inv := fun x => by
        beta_reduce
        rw [hκl _ _ _ (hpos _), slide_slide (hpos _) (inv_pos.2 (hpos _)),
          inv_mul_cancel₀ (hpos _).ne', slide_one]
      right_inv := fun x => by
        beta_reduce
        rw [hκl _ _ _ (inv_pos.2 (hpos _)), slide_slide (inv_pos.2 (hpos _)) (hpos _),
          mul_inv_cancel₀ (hpos _).ne', slide_one]
      continuous_toFun := hcont.comp (Continuous.prodMk_right t)
      continuous_invFun := hcont'.comp (Continuous.prodMk_right t) }
  refine ⟨H, hcont, ?_, ⟨K.space, ?_, fun t x hx => slide_of_notMem (hpos _) hx⟩, fun x => ?_⟩
  · ext x
    change slide K X (κ (0, x)) x = x
    simp [hκ, slide_one]
  · exact h.finite.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  · change slide K X (κ (1, x)) x = _
    simp [hκ]

end ComparisonTheorems.RegularNeighbourhood
