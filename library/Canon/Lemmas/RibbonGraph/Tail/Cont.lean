/-
The continuations of the legs of a coupon in space.
-/
import Canon.Lemmas.RibbonGraph.Tail.Chart

/-!
# The continuations of the legs in space

The continuation of a leg of a ribbon diagram with a system of tails is the image under the chart
of its coupon of a plane curve, run at the speed at which the ribbon reaches the coupon. This
file gives its first properties: it starts at the end of the ribbon with a velocity that crosses
the base of the coupon as fast as the ribbon does, it is smooth with the normal of the chart as a
framing, and it ends vertically at the foot of the leg.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The vector product of two smooth vector fields is smooth. -/
theorem ContDiff.cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => cross3 (f x) (g x) := by
  have f1 := hf.fst
  have f2 := hf.snd.fst
  have f3 := hf.snd.snd
  have g1 := hg.fst
  have g2 := hg.snd.fst
  have g3 := hg.snd.snd
  exact ((f2.mul g3).sub (f3.mul g2)).prodMk
    (((f3.mul g1).sub (f1.mul g3)).prodMk ((f1.mul g2).sub (f2.mul g1)))

/-- The normal vector of a smooth chart is smooth. -/
theorem contDiff_chartNormal {K : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (chartNormal K) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ K) := hK.fderiv_right (by simp)
  exact ContDiff.cross3 (h.clm_apply contDiff_const) (h.clm_apply contDiff_const)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem)

/-- The chart of the tail of a coupon is an immersion at the points where legs are attached. -/
theorem injective_fderiv_legBase (ℓ : D.graph.Leg) :
    Function.Injective (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ)) :=
  (τ ℓ.coupon).chart_immersion _ (Or.inl (D.legBase_mem_unitSquare ℓ))

/-- The determinant that measures the normal vector at a leg is positive. -/
theorem det3_legNormal_pos (ℓ : D.graph.Leg) :
    0 < det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
      (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (τ.legNormal ℓ) :=
  det3_cross3_pos (linearIndependent_partials (τ.injective_fderiv_legBase ℓ))

/-- The speed of a leg is positive, and the velocity with which the ribbon of the leg passes its
end has, along the second direction of the chart, the coefficient that points into the coupon
with that size. -/
theorem legSpeed_spec (ℓ : D.graph.Leg) :
    0 < τ.legSpeed ℓ ∧ ∃ a : ℝ, outward (D.graph.legEnd ℓ).2 •
      deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2) =
        a • fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0) +
          (-outward ℓ.top * τ.legSpeed ℓ) • fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1) := by
  obtain ⟨-, ⟨a, b, hb, hv⟩, -⟩ := D.isLegAt_leg ℓ
  have hF : fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) = fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) :=
    (τ ℓ.coupon).fderiv_chart_of_mem (D.legBase_mem_unitSquare ℓ)
  have hpos := τ.det3_legNormal_pos ℓ
  have ho : outward ℓ.top * outward ℓ.top = 1 := outward_mul_self _
  have hg : outward (D.graph.legEnd ℓ).2 •
      deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2) =
      (-a) • fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0) +
        (-(b * outward ℓ.top)) • fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1) := by
    rw [hF]
    have : outward (D.graph.legEnd ℓ).2 •
        deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2) =
        -(-outward (D.graph.legEnd ℓ).2 •
          deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2)) := by
      rw [neg_smul, neg_neg]
    rw [this, hv, neg_add, neg_smul, neg_smul]
    rfl
  have hs : τ.legSpeed ℓ = b := by
    unfold legSpeed
    rw [hg]
    have e : det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
        ((-a) • fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0) +
          (-(b * outward ℓ.top)) • fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1))
        (τ.legNormal ℓ) = -(b * outward ℓ.top) *
          det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
            (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (τ.legNormal ℓ) := by
      have := (det3Mid (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0)) (τ.legNormal ℓ)).map_add
        ((-a) • fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
        ((-(b * outward ℓ.top)) • fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1))
      simp only [det3Mid_apply, map_smul, smul_eq_mul, det3_self_left, mul_zero, zero_add] at this
      exact this
    rw [e, show -outward ℓ.top * (-(b * outward ℓ.top) *
        det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
          (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (τ.legNormal ℓ)) =
        b * (outward ℓ.top * outward ℓ.top) *
          det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
            (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (τ.legNormal ℓ) by ring,
      ho, mul_one, mul_div_cancel_right₀ _ hpos.ne']
  refine ⟨hs ▸ hb, -a, ?_⟩
  rw [hg, hs]
  congr 2
  ring

theorem legSpeed_pos (ℓ : D.graph.Leg) : 0 < τ.legSpeed ℓ := (τ.legSpeed_spec ℓ).1

theorem lead_pos (ℓ : D.graph.Leg) : 0 < τ.lead ℓ :=
  div_pos (τ.legTime_pos ℓ) (τ.legSpeed_pos ℓ)

theorem legSpeed_mul_lead (ℓ : D.graph.Leg) : τ.legSpeed ℓ * τ.lead ℓ = τ.legTime ℓ := by
  rw [lead, mul_div_cancel₀ _ (τ.legSpeed_pos ℓ).ne']

/-- The chart time of a time of the continuation of a leg. -/
theorem legSpeed_mul_mem (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    τ.legSpeed ℓ * t ∈ Icc 0 (τ.legTime ℓ) := by
  have hs := τ.legSpeed_pos ℓ
  refine ⟨mul_nonneg hs.le ht.1, ?_⟩
  rw [← τ.legSpeed_mul_lead ℓ]
  exact mul_le_mul_of_nonneg_left ht.2 hs.le

theorem contDiff_cont (ℓ : D.graph.Leg) : ContDiff ℝ ∞ (τ.cont ℓ) :=
  (τ ℓ.coupon).chart_contDiff.comp ((τ.contDiff_legCurve ℓ).comp (contDiff_const.mul contDiff_id))

theorem contDiff_contFrame (ℓ : D.graph.Leg) : ContDiff ℝ ∞ (τ.contFrame ℓ) :=
  (contDiff_chartNormal (τ ℓ.coupon).chart_contDiff).comp
    ((τ.contDiff_legCurve ℓ).comp (contDiff_const.mul contDiff_id))

/-- The continuation of a leg starts at the end of the ribbon of the leg. -/
theorem cont_zero (ℓ : D.graph.Leg) :
    τ.cont ℓ 0 = D.strand (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) := by
  rw [cont, mul_zero, τ.legCurve_zero, (τ ℓ.coupon).chart_eq_plaque (D.legBase_mem_unitSquare ℓ),
    D.strand_legEnd]

theorem contFrame_zero (ℓ : D.graph.Leg) : τ.contFrame ℓ 0 = τ.legNormal ℓ := by
  rw [contFrame, mul_zero, τ.legCurve_zero, legNormal]

/-- The velocity of the plane curve of a leg, run at the speed of the leg. -/
theorem hasDerivAt_legCurve_mul (ℓ : D.graph.Leg) (t : ℝ) :
    HasDerivAt (fun t => τ.legCurve ℓ (τ.legSpeed ℓ * t))
      (τ.legSpeed ℓ • deriv (τ.legCurve ℓ) (τ.legSpeed ℓ * t)) t := by
  have h1 : HasDerivAt (τ.legCurve ℓ) (deriv (τ.legCurve ℓ) (τ.legSpeed ℓ * t))
      (τ.legSpeed ℓ * t) :=
    ((τ.contDiff_legCurve ℓ).differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => τ.legSpeed ℓ * t) (τ.legSpeed ℓ) t := by
    simpa using (hasDerivAt_id t).const_mul (τ.legSpeed ℓ)
  exact h1.scomp t h2

/-- The velocity of the continuation of a leg. -/
theorem hasDerivAt_cont (ℓ : D.graph.Leg) (t : ℝ) :
    HasDerivAt (τ.cont ℓ) (fderiv ℝ (τ ℓ.coupon).chart (τ.legCurve ℓ (τ.legSpeed ℓ * t))
      (τ.legSpeed ℓ • deriv (τ.legCurve ℓ) (τ.legSpeed ℓ * t))) t :=
  (((τ ℓ.coupon).chart_contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
    (τ.hasDerivAt_legCurve_mul ℓ t)

/-- The velocity of the continuation of a leg at its start crosses the base of the coupon with
the speed of the leg. -/
theorem hasDerivAt_cont_zero (ℓ : D.graph.Leg) :
    HasDerivAt (τ.cont ℓ) ((-outward ℓ.top * τ.legSpeed ℓ) •
      fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) 0 := by
  have h := τ.hasDerivAt_cont ℓ 0
  have e : τ.legSpeed ℓ • ((0 : ℝ), -outward ℓ.top) =
      (-outward ℓ.top * τ.legSpeed ℓ) • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      ring
  rw [mul_zero, τ.legCurve_zero, (τ.hasDerivAt_legCurve_zero ℓ).deriv, e, map_smul] at h
  exact h

/-- The framing of the continuation of a leg is nowhere tangent to it. -/
theorem linearIndependent_cont (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    LinearIndependent ℝ ![deriv (τ.cont ℓ) t, τ.contFrame ℓ t] := by
  have hinj := (τ ℓ.coupon).chart_immersion _ (τ.legCurve_mem_region ℓ (τ.legSpeed_mul_mem ℓ ht))
  have hσ := (τ.hasDerivAt_legCurve_mul ℓ t)
  refine linearIndependent_deriv_chartNormal (K := (τ ℓ.coupon).chart)
    (σ := fun t => τ.legCurve ℓ (τ.legSpeed ℓ * t))
    (((τ ℓ.coupon).chart_contDiff.differentiable (by simp)) _) hinj hσ.differentiableAt ?_
  rw [hσ.deriv]
  exact smul_ne_zero (τ.legSpeed_pos ℓ).ne' (τ.deriv_legCurve_ne_zero ℓ _)

/-- The point of the chart under a point of the continuation of a leg lies in the unit square
and the band. -/
theorem legCurve_mul_mem_region (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    τ.legCurve ℓ (τ.legSpeed ℓ * t) ∈ (τ ℓ.coupon).region :=
  τ.legCurve_mem_region ℓ (τ.legSpeed_mul_mem ℓ ht)

/-- A point of the continuation of a leg lies on the square of the coupon or on its band. -/
theorem cont_mem_cases (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    (τ.legCurve ℓ (τ.legSpeed ℓ * t) ∈ unitSquare ∧
      τ.cont ℓ t = D.plaque ℓ.coupon (τ.legCurve ℓ (τ.legSpeed ℓ * t))) ∨
    τ.legCurve ℓ (τ.legSpeed ℓ * t) ∈ (τ ℓ.coupon).band := by
  have hm := τ.legSpeed_mul_mem ℓ ht
  rcases le_or_gt (τ.legSpeed ℓ * t) (τ.legTime ℓ - (τ ℓ.coupon).depth) with h | h
  · have hq := τ.legCurve_mem_unitSquare ℓ hm.1 h
    exact Or.inl ⟨hq, (τ ℓ.coupon).chart_eq_plaque hq⟩
  · exact Or.inr (τ.legCurve_mem_band ℓ h.le hm.2)

/-- The point of the plane curve of a leg at a time of its continuation lies on the plane curves
of the legs of the coupon. -/
theorem legCurve_mul_mem_core (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    τ.legCurve ℓ (τ.legSpeed ℓ * t) ∈ τ.core ℓ.coupon := by
  simp only [core, mem_iUnion]
  exact ⟨ℓ, rfl, _, τ.legSpeed_mul_mem ℓ ht, rfl⟩

/-- A point of the continuation of a leg is a point of the chart over the plane curves of the
legs of the coupon. -/
theorem cont_mem_image_core (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    τ.cont ℓ t ∈ (τ ℓ.coupon).chart '' τ.core ℓ.coupon :=
  ⟨_, τ.legCurve_mul_mem_core ℓ ht, rfl⟩

/-- The plane curves of the legs of a coupon lie in the unit square and the rectangle of the
band. -/
theorem core_subset_region (c : Fin D.graph.coupons) : τ.core c ⊆ (τ c).region := by
  intro q hq
  simp only [core, mem_iUnion] at hq
  obtain ⟨ℓ, rfl, s, hs, rfl⟩ := hq
  exact τ.legCurve_mem_region ℓ hs

variable {τ} in
/-- A clear system of tails is separated. -/
theorem IsClear.isSeparated (hτ : τ.IsClear) : τ.IsSeparated where
  injOn c := (hτ.injOn c).mono subset_union_left
  disjoint c c' hne := by
    rw [Set.disjoint_left]
    rintro x ⟨q, hq, rfl⟩ ⟨q', hq', hx⟩
    rcases τ.core_subset_region c hq with h | h
    · rcases τ.core_subset_region c' hq' with h' | h'
      · rw [(τ c).chart_eq_plaque h, (τ c').chart_eq_plaque h'] at hx
        exact hne (D.plaque_injective _ _ _ _ h' h hx).1.symm
      · exact Set.disjoint_left.1 (hτ.disjoint c' c (Ne.symm hne)) ⟨q', h', hx⟩ ⟨q, hq, rfl⟩
    · exact Set.disjoint_left.1 (hτ.disjoint c c' hne) ⟨q, h, rfl⟩ ⟨q', hq', hx⟩
  strand c r s hs q hq h := by
    rcases τ.core_subset_region c hq with h' | h'
    · exact h'
    · exact absurd ⟨q, h', h.symm⟩ (hτ.strand_notMem c r s hs)

/-- The continuations of the legs of one coupon of a separated system of tails are injective
and pairwise disjoint. -/
theorem cont_inj (hτ : τ.IsSeparated) {ℓ ℓ' : D.graph.Leg} (hc : ℓ.coupon = ℓ'.coupon)
    {t t' : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) (ht' : t' ∈ Icc 0 (τ.lead ℓ'))
    (h : τ.cont ℓ t = τ.cont ℓ' t') : ℓ = ℓ' ∧ t = t' := by
  have h1 := τ.legCurve_mul_mem_core ℓ ht
  have h2 := τ.legCurve_mul_mem_core ℓ' ht'
  have h3 : τ.legCurve ℓ (τ.legSpeed ℓ * t) = τ.legCurve ℓ' (τ.legSpeed ℓ' * t') := by
    obtain ⟨c, top, i⟩ := ℓ
    obtain ⟨c', top', i'⟩ := ℓ'
    obtain rfl : c = c' := hc
    exact hτ.injOn c h1 h2 h
  obtain ⟨rfl, h4⟩ := τ.legCurve_inj hc h3
  exact ⟨rfl, mul_left_cancel₀ (τ.legSpeed_pos ℓ).ne' h4⟩

/-- The continuations of the legs of distinct coupons of a separated system of tails are
disjoint. -/
theorem cont_ne_of_coupon_ne (hτ : τ.IsSeparated) {ℓ ℓ' : D.graph.Leg}
    (hc : ℓ.coupon ≠ ℓ'.coupon) {t t' : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ))
    (ht' : t' ∈ Icc 0 (τ.lead ℓ')) : τ.cont ℓ t ≠ τ.cont ℓ' t' := by
  intro h
  have h2 := τ.cont_mem_image_core ℓ' ht'
  rw [← h] at h2
  exact Set.disjoint_left.1 (hτ.disjoint ℓ.coupon ℓ'.coupon hc) (τ.cont_mem_image_core ℓ ht) h2

/-- After its start, the continuation of a leg of a separated system of tails does not meet the
ribbons of the diagram. -/
theorem cont_ne_strand (hτ : τ.IsSeparated) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : t ∈ Ioc 0 (τ.lead ℓ)) (r : Fin D.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    τ.cont ℓ t ≠ D.strand r u := by
  intro h
  have ht' : t ∈ Icc 0 (τ.lead ℓ) := ⟨ht.1.le, ht.2⟩
  have hq := hτ.strand ℓ.coupon r u hu _ (τ.legCurve_mul_mem_core ℓ ht') h.symm
  rw [cont, (τ ℓ.coupon).chart_eq_plaque hq] at h
  obtain ⟨ℓ', hc, -, -, hq'⟩ := D.exists_leg_of_strand_eq_plaque hu hq h.symm
  have := (τ.legCurve_eq_legBase hc.symm (τ.legSpeed_mul_mem ℓ ht') hq').2
  rcases mul_eq_zero.1 this with h0 | h0
  · exact (τ.legSpeed_pos ℓ).ne' h0
  · exact ht.1.ne' h0

/-- Before it reaches the bottom face, the continuation of a leg lies in the open cube. -/
theorem cont_mem_openCube (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Ico 0 (τ.lead ℓ)) :
    τ.cont ℓ t ∈ openCube := by
  have ht' : t ∈ Icc 0 (τ.lead ℓ) := ⟨ht.1, ht.2.le⟩
  rcases τ.cont_mem_cases ℓ ht' with ⟨hq, hp⟩ | hb
  · rw [hp]
    exact D.plaque_mem_openCube _ _ hq
  · refine (τ ℓ.coupon).chart_mem_openCube _ hb ?_
    have hlt : τ.legSpeed ℓ * t < τ.legTime ℓ := by
      rw [← τ.legSpeed_mul_lead ℓ]
      exact mul_lt_mul_of_pos_left ht.2 (τ.legSpeed_pos ℓ)
    rcases le_or_gt (τ.legTime ℓ - (τ ℓ.coupon).depth) (τ.legSpeed ℓ * t) with h | h
    · rw [τ.legCurve_of_ge ℓ h]
      simp only
      linarith
    · exact lt_of_lt_of_le (neg_lt_zero.2 (τ ℓ.coupon).depth_pos)
        (τ.legCurve_mem_unitSquare ℓ (mul_nonneg (τ.legSpeed_pos ℓ).le ht.1) h.le).2.1

/-- Near the bottom face the continuation of a leg is the vertical line over its foot. -/
theorem cont_of_gt (ℓ : D.graph.Leg) {t : ℝ}
    (ht : τ.legTime ℓ - (τ ℓ.coupon).margin < τ.legSpeed ℓ * t) :
    τ.cont ℓ t = (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ, τ.legTime ℓ - τ.legSpeed ℓ * t) := by
  have hm := (τ ℓ.coupon).margin_lt
  rw [cont, τ.legCurve_of_ge ℓ (by linarith), (τ ℓ.coupon).chart_foot _ (by simp only; linarith)]
  ext
  · rfl
  · rfl
  · simp only
    ring

/-- Near the bottom face the framing of the continuation of a leg is the first coordinate
direction. -/
theorem contFrame_of_gt (ℓ : D.graph.Leg) {t : ℝ}
    (ht : τ.legTime ℓ - (τ ℓ.coupon).margin < τ.legSpeed ℓ * t) :
    τ.contFrame ℓ t = (1, 0, 0) := by
  have hm := (τ ℓ.coupon).margin_lt
  rw [contFrame, τ.legCurve_of_ge ℓ (by linarith)]
  exact (τ ℓ.coupon).chartNormal_foot (by simp only; linarith)

/-- The continuation of a leg ends at the foot of the leg. -/
theorem cont_lead (ℓ : D.graph.Leg) :
    τ.cont ℓ (τ.lead ℓ) = (1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ, 0) := by
  rw [τ.cont_of_gt ℓ (by rw [τ.legSpeed_mul_lead]; linarith [(τ ℓ.coupon).margin_pos]),
    τ.legSpeed_mul_lead, sub_self]

end TailSystem

end Diagram

end RibbonGraphB

end
