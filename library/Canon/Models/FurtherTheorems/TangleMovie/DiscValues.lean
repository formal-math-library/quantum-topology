/-
The invariants of the cobordisms of a strand with a disc and with a sphere beside it.
-/
import Canon.Models.FurtherTheorems.TangleMovie.CircleMovie
import Canon.Models.FurtherTheorems.TangleMovie.MotionSurface
import Canon.Models.FurtherTheorems.TangleMovie.Surface

/-!
# A strand with a disc or a sphere beside it

The product of a strand with the interval together with a disc has the Euler characteristic `2`, so
its parity is `1` and its degree is `n - 1`.  With a sphere instead of the disc the surface is not
connected, so this cobordism is not isotopic to the product.

## Main results

* `FurtherTheorems.TangleMovie.degreeShift_discCobordism`
* `FurtherTheorems.TangleMovie.not_isotopicB_sphereCobordism`
-/

open Set AlgebraicTopology Metric
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- The surface of the strand with circles beside it. -/
theorem mem_surface_circleCobordism {q : ℝ → ℝ} (hq : IsSquaredRadius q) {l₀ l₁ : ℕ} {hl₀ : l₀ ≤ 1}
    {hl₁ : l₁ ≤ 1} {h₀ : ∃ δ > 0, ∀ t < δ, ShowsCircle q l₀ t}
    {h₁ : ∃ δ > 0, ∀ t > 1 - δ, ShowsCircle q l₁ t} {p : (ℝ × ℝ × ℝ) × ℝ} :
    p ∈ (circleCobordism hq l₀ l₁ hl₀ hl₁ h₀ h₁).surface ↔ p.1.2.1 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      (p.1.1 = 1 ∧ p.1.2.2 ∈ Icc (0 : ℝ) 1 ∨
        (p.1.1 - 3) ^ 2 + (p.1.2.2 - 1 / 2) ^ 2 = q p.2) := by
  have hb : p.1 ∈ closure (TangleB.openBox (4 : ℝ) 1) ↔
      p.1.1 ∈ Icc (0 : ℝ) 4 ∧ p.1.2.1 ∈ Icc (-1 : ℝ) 1 ∧ p.1.2.2 ∈ Icc (0 : ℝ) 1 := by
    rw [show TangleB.openBox (4 : ℝ) 1 = TangleB.openBox (strandTangle 0 zero_le_one).width
      (strandTangle 0 zero_le_one).height from rfl, closure_openBox]
    exact Iff.rfl
  constructor
  · rintro ⟨hp, hb', ht⟩
    obtain ⟨hy, h⟩ := (mem_flatSurface_circleFun p).1 hp
    exact ⟨hy, ht, h.imp_left fun h => ⟨h, (hb.1 hb').2.2⟩⟩
  · rintro ⟨hy, ht, h⟩
    refine ⟨(mem_flatSurface_circleFun p).2 ⟨hy, h.imp_left And.left⟩, ?_, ht⟩
    rcases h with ⟨hx, hz⟩ | h
    · exact hb.2 ⟨by rw [hx]; norm_num, by rw [hy]; norm_num, hz⟩
    · exact subset_closure (mem_openBox_of_circle hy (h.le.trans (hq.le _)))

section Disc

/-- The parametrization of the disc by the closed unit disc: the circle of radius `r` is the circle
of the disc at the time `(1 + r) / 2`. -/
noncomputable def discMap (v : ℂ) : (ℝ × ℝ × ℝ) × ℝ :=
  ((3 + √(bornRadius ((1 + ‖v‖) / 2)) * (v.re / ‖v‖), 0,
    1 / 2 + √(bornRadius ((1 + ‖v‖) / 2)) * (v.im / ‖v‖)), (1 + ‖v‖) / 2)

theorem bornRadius_half : bornRadius (1 / 2) = 0 := by
  rw [bornRadius, Knot.capProfile_of_le (by norm_num)]
  norm_num

theorem continuous_discMap : Continuous discMap := by
  have hq : Continuous bornRadius := isSquaredRadius_bornRadius.contDiff.continuous
  have hr : Continuous fun v : ℂ => √(bornRadius ((1 + ‖v‖) / 2)) := by fun_prop
  have key : ∀ f : ℂ → ℝ, Continuous f → (∀ v, |f v| ≤ ‖v‖) →
      Continuous fun v : ℂ => √(bornRadius ((1 + ‖v‖) / 2)) * (f v / ‖v‖) := by
    intro f hf hle
    refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v = 0
    · subst hv
      have h0 : √(bornRadius ((1 + ‖(0 : ℂ)‖) / 2)) = 0 := by
        rw [norm_zero, add_zero, bornRadius_half, Real.sqrt_zero]
      have h1 := hr.tendsto 0
      rw [h0] at h1
      rw [ContinuousAt, h0, zero_mul]
      refine squeeze_zero_norm (fun v => ?_) h1
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, norm_norm, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (div_le_one_of_le₀ (hle v) (norm_nonneg v))
    · exact hr.continuousAt.mul
        (hf.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hv))
  unfold discMap
  have hx := (key _ Complex.continuous_re Complex.abs_re_le_norm).const_add 3
  have hz := (key _ Complex.continuous_im Complex.abs_im_le_norm).const_add (1 / 2)
  exact (hx.prodMk (continuous_const.prodMk hz)).prodMk (by fun_prop)

theorem discMap_injective : Function.Injective discMap := by
  intro v w h
  obtain ⟨h1, ht⟩ := Prod.ext_iff.1 h
  obtain ⟨hx, hyz⟩ := Prod.ext_iff.1 h1
  obtain ⟨-, hz⟩ := Prod.ext_iff.1 hyz
  simp only [discMap] at ht hx hz
  have hn : ‖v‖ = ‖w‖ := by linarith
  rw [hn] at hx hz
  by_cases hw : w = 0
  · rw [hw, norm_zero, norm_eq_zero] at hn
    rw [hn, hw]
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hr : √(bornRadius ((1 + ‖w‖) / 2)) ≠ 0 :=
    (Real.sqrt_pos.2 (bornRadius_pos (by linarith))).ne'
  have h2 := mul_left_cancel₀ hr (add_left_cancel hx)
  have h3 := mul_left_cancel₀ hr (add_left_cancel hz)
  exact Complex.ext ((div_left_inj' hw'.ne').1 h2) ((div_left_inj' hw'.ne').1 h3)

theorem image_discMap : discMap '' closedBall 0 1 =
    {p | p.1.2.1 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      (p.1.1 - 3) ^ 2 + (p.1.2.2 - 1 / 2) ^ 2 = bornRadius p.2} := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    have hv0 := norm_nonneg v
    refine ⟨rfl, ⟨by simp only [discMap]; linarith, by simp only [discMap]; linarith⟩, ?_⟩
    simp only [discMap, add_sub_cancel_left]
    by_cases h0 : v = 0
    · subst h0
      rw [norm_zero, add_zero, bornRadius_half]
      simp
    · have hw' : 0 < ‖v‖ := norm_pos_iff.2 h0
      have hr := Real.sq_sqrt (bornRadius_pos (show 1 / 2 < (1 + ‖v‖) / 2 by linarith)).le
      have hs : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [mul_pow, mul_pow, hr, ← mul_add, div_pow, div_pow, ← add_div, hs,
        div_self (by positivity), mul_one]
  · rintro ⟨hy, ht, h⟩
    have hq : 0 ≤ bornRadius p.2 := h ▸ by positivity
    have ht2 : 1 / 2 ≤ p.2 := by
      by_contra hcon
      exact absurd (bornRadius_neg (not_le.1 hcon)) (not_lt.2 hq)
    rcases eq_or_lt_of_le ht2 with h2 | h2
    · rw [← h2, bornRadius_half] at h
      have hx : p.1.1 - 3 = 0 := by nlinarith [sq_nonneg (p.1.1 - 3), sq_nonneg (p.1.2.2 - 1 / 2)]
      have hz : p.1.2.2 - 1 / 2 = 0 := by
        nlinarith [sq_nonneg (p.1.1 - 3), sq_nonneg (p.1.2.2 - 1 / 2)]
      refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
      simp only [discMap, Complex.zero_re, Complex.zero_im, zero_div, mul_zero, add_zero, norm_zero]
      exact Prod.ext (Prod.ext (by linarith) (Prod.ext hy.symm (by linarith))) h2
    · have hr : 0 < √(bornRadius p.2) := Real.sqrt_pos.2 (bornRadius_pos h2)
      have hρ : 0 < 2 * p.2 - 1 := by linarith
      set v : ℂ := ⟨(2 * p.2 - 1) / √(bornRadius p.2) * (p.1.1 - 3),
        (2 * p.2 - 1) / √(bornRadius p.2) * (p.1.2.2 - 1 / 2)⟩ with hv
      have hn : ‖v‖ = 2 * p.2 - 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, Complex.sq_norm, Complex.normSq_apply]
        simp only [hv]
        have : (2 * p.2 - 1) / √(bornRadius p.2) * (p.1.1 - 3) *
            ((2 * p.2 - 1) / √(bornRadius p.2) * (p.1.1 - 3)) +
            (2 * p.2 - 1) / √(bornRadius p.2) * (p.1.2.2 - 1 / 2) *
            ((2 * p.2 - 1) / √(bornRadius p.2) * (p.1.2.2 - 1 / 2)) =
            (2 * p.2 - 1) ^ 2 / √(bornRadius p.2) ^ 2 *
              ((p.1.1 - 3) ^ 2 + (p.1.2.2 - 1 / 2) ^ 2) := by ring
        rw [this, h, Real.sq_sqrt hq, div_mul_cancel₀ _ (bornRadius_pos h2).ne']
      have ht' : (1 + ‖v‖) / 2 = p.2 := by rw [hn]; ring
      refine ⟨v, mem_closedBall_zero_iff.2 (by rw [hn]; linarith [ht.2]), ?_⟩
      rw [discMap, ht', hn]
      refine Prod.ext (Prod.ext ?_ (Prod.ext hy.symm ?_)) rfl
      · simp only [hv]
        field_simp
        ring
      · simp only [hv]
        field_simp
        ring

/-- The surface of the strand with a disc beside it is the disjoint union of a square and a disc. -/
theorem nonempty_homeomorph_discCobordism :
    Nonempty ((Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ⊕ closedBall (0 : ℂ) 1 ≃ₜ discCobordism.surface) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ⊕ closedBall (0 : ℂ) 1 → (ℝ × ℝ × ℝ) × ℝ :=
    Sum.elim (fun q => ((1, 0, q.1), q.2)) fun v => discMap v
  refine nonempty_homeomorph_of_range_eq (f := f)
    (Continuous.sumElim (by fun_prop) (continuous_discMap.comp continuous_subtype_val)) ?_ ?_
  · have hd : ∀ v ∈ closedBall (0 : ℂ) 1, (discMap v).1.1 ≠ 1 := by
      intro v hv h1
      obtain ⟨-, -, h⟩ := image_discMap ▸ mem_image_of_mem discMap hv
      have := isSquaredRadius_bornRadius.le (discMap v).2
      rw [← h, h1] at this
      nlinarith [sq_nonneg ((discMap v).1.2.2 - 1 / 2)]
    rintro (⟨s, t⟩ | v) (⟨s', t'⟩ | v') h
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨-, h3⟩ := Prod.ext_iff.1 h1
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (Prod.ext_iff.1 h3).2) (Subtype.ext h2))
    · exact (hd v' v'.2 (congrArg (fun p => p.1.1) h).symm).elim
    · exact (hd v v.2 (congrArg (fun p => p.1.1) h)).elim
    · exact congrArg Sum.inr (Subtype.ext (discMap_injective h))
  · ext p
    rw [Sum.elim_range, discCobordism, mem_surface_circleCobordism]
    have h1 := Set.ext_iff.1 image_discMap p
    constructor
    · rintro (⟨⟨s, t⟩, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨rfl, t.2, Or.inl ⟨rfl, s.2⟩⟩
      · obtain ⟨hy, ht, h⟩ := image_discMap ▸ mem_image_of_mem discMap v.2
        exact ⟨hy, ht, Or.inr h⟩
    · rintro ⟨hy, ht, ⟨hx, hz⟩ | h⟩
      · exact Or.inl ⟨(⟨_, hz⟩, ⟨_, ht⟩), Prod.ext (Prod.ext hx.symm (Prod.ext hy.symm rfl)) rfl⟩
      · obtain ⟨v, hv, hp⟩ := h1.2 ⟨hy, ht, h⟩
        exact Or.inr ⟨⟨v, hv⟩, hp⟩

/-- The degree of the strand with a disc beside it is `n - 1`. -/
theorem degreeShift_discCobordism (n : ℕ) : discCobordism.degreeShift n = n - 1 := by
  have hI : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hD : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨e⟩ := nonempty_homeomorph_discCobordism
  have h := (isHomologyFinite_of_contractibleSpace (X := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)).sum
    (isHomologyFinite_of_contractibleSpace (X := closedBall (0 : ℂ) 1))
  rw [TangleCobordism.degreeShift, ← eulerCharacteristic_eq_of_homeomorph e, h.2,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]
  ring

/-- The parity of the strand with a disc beside it is odd. -/
theorem parityShift_discCobordism : discCobordism.parityShift = 1 := by
  rw [TangleCobordism.parityShift_eq discCobordism fun i => ⟨rfl, rfl⟩]
  simp

end Disc

/-- The strand with a sphere beside it is not isotopic to a product with the interval. -/
theorem not_isotopicB_sphereCobordism
    {S₀ : TangleCobordism (strandTangle 0 zero_le_one) (strandTangle 0 zero_le_one)}
    (h₀ : S₀.carrier = {p | p.1 ∈ longCarrier (strandTangle 0 zero_le_one)}) :
    ¬ sphereCobordism.IsotopicB S₀ := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph
  have hT : (strandTangle 0 zero_le_one).carrier =
      (strandTangle 0 zero_le_one).arc 0 '' Icc (0 : ℝ) 1 := by
    ext p
    simp only [TangleB.carrier, mem_union, mem_iUnion, Fin.exists_fin_one, IsEmpty.exists_iff,
      or_false]
  have hpre : IsPreconnected S₀.surface := by
    rw [TangleCobordism.surface_eq_of_product h₀, hT]
    exact (isPreconnected_Icc.image _ ((strandTangle 0 zero_le_one).arc_contDiff
      0).continuous.continuousOn).prod isPreconnected_Icc
  have hpre' : IsPreconnected sphereCobordism.surface := by
    rw [isPreconnected_iff_preconnectedSpace] at hpre ⊢
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have hx : IsPreconnected ((fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.1) '' sphereCobordism.surface) :=
    hpre'.image _ (by fun_prop)
  have hmem : ∀ p, p ∈ sphereCobordism.surface ↔ p.1.2.1 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      (p.1.1 = 1 ∧ p.1.2.2 ∈ Icc (0 : ℝ) 1 ∨
        (p.1.1 - 3) ^ 2 + (p.1.2.2 - 1 / 2) ^ 2 = sphereRadius p.2) := fun _ =>
    mem_surface_circleCobordism isSquaredRadius_sphereRadius
  have h1 : (1 : ℝ) ∈ (fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.1) '' sphereCobordism.surface :=
    ⟨((1, 0, 0), 0), (hmem _).2 ⟨rfl, by simp, Or.inl ⟨rfl, by simp⟩⟩, rfl⟩
  have h2 : (13 / 4 : ℝ) ∈ (fun p : (ℝ × ℝ × ℝ) × ℝ => p.1.1) '' sphereCobordism.surface := by
    refine ⟨((13 / 4, 0, 1 / 2), 1 / 2), (hmem _).2 ⟨rfl, by norm_num, Or.inr ?_⟩, rfl⟩
    rw [sphereRadius_of_le (by norm_num), bornRadius_of_ge (by norm_num)]
    norm_num
  obtain ⟨p, hp, h3⟩ := hx.ordConnected.out h1 h2 (show (2 : ℝ) ∈ Icc (1 : ℝ) (13 / 4) by norm_num)
  change p.1.1 = 2 at h3
  obtain ⟨-, -, h | h⟩ := (hmem p).1 hp
  · rw [h3] at h
    norm_num at h
  · have := isSquaredRadius_sphereRadius.le p.2
    rw [← h, h3] at this
    nlinarith [sq_nonneg (p.1.2.2 - 1 / 2)]

/-- The movie without steps does not present the strand with a sphere beside it. -/
theorem not_presents_nil_sphereCobordism (m : ℕ) :
    ¬ Movie.Presents (@Quiver.Path.nil _ (movieQuiver _) (aloneFrame m)) sphereCobordism := fun h =>
  not_isotopicB_sphereCobordism (S₀ := TangleCobordism.product hasStraightEnds_strandTangle) rfl
    ((presents_nil_iff rfl).1 h)

end FurtherTheorems.TangleMovie
