import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column

/-!
# A moving link during a part of its time

A moving link run during a part of its time only, at constant speed, has the links of that time
and the same cusps, tangencies and triple points there.

## Main definitions

* `CurveFamily.subFamily`.

## Main results

* `CurveFamily.IsCuspAt.subFamily`, `CurveFamily.IsTangencyAt.subFamily`,
  `CurveFamily.IsTripleAt.subFamily`;
* `LinkCobordism.IsSliceFamily.subFamily`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

/-- Derivatives after a change of time at constant speed. -/
theorem partialDeriv_retimed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Differentiable ℝ f) (α k : ℝ) (q : ℝ × ℝ) :
    partialParam (fun p => f (α + p.1 * k, p.2)) q = partialParam f (α + q.1 * k, q.2) ∧
      partialTime (fun p => f (α + p.1 * k, p.2)) q =
        k • partialTime f (α + q.1 * k, q.2) := by
  have hφ := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).mul_const k).const_add
    α).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hd := ((hf _).hasFDerivAt.comp q hφ).fderiv
  simp only [Function.comp_def] at hd
  simp only [partialParam, partialTime, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ← map_smul]
  constructor <;> simp

namespace CurveFamily

variable (F : CurveFamily) {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
include hα hβ

theorem mem_Icc_subFamily {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    α + τ * (β - α) ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hα.1, mul_nonneg hτ.1 hβ.1],
    by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) (sub_nonneg.2 hα.2),
      mul_nonneg hτ.1 (sub_nonneg.2 hβ.2)]⟩

/-- The moving link from `α` to `β`, run from `0` to `1`. -/
def subFamily : CurveFamily where
  numComponents := F.numComponents
  plane i q := F.plane i (α + q.1 * (β - α), q.2)
  height i q := F.height i (α + q.1 * (β - α), q.2)
  contDiff_plane i := (F.contDiff_plane i).comp
    ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  contDiff_height i := (F.contDiff_height i).comp
    ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  periodic_plane i τ t := F.periodic_plane i _ t
  periodic_height i τ t := F.periodic_height i _ t
  injective τ hτ i j s t := F.injective _ (mem_Icc_subFamily hα hβ hτ) i j s t
  immersed τ hτ i t := by
    rw [(partialDeriv_retimed ((F.contDiff_plane i).differentiable (by simp)) _ _ _).1,
      (partialDeriv_retimed ((F.contDiff_height i).differentiable (by simp)) _ _ _).1]
    exact F.immersed _ (mem_Icc_subFamily hα hβ hτ) i t

theorem partialParam_subFamily (i : Fin (F.subFamily hα hβ).numComponents) :
    partialParam ((F.subFamily hα hβ).plane i) =
      fun q => partialParam (F.plane i) (α + q.1 * (β - α), q.2) :=
  funext fun q =>
    (partialDeriv_retimed ((F.contDiff_plane i).differentiable (by simp)) α (β - α) q).1

theorem partialTime_subFamily (i : Fin (F.subFamily hα hβ).numComponents) (q : ℝ × ℝ) :
    partialTime ((F.subFamily hα hβ).plane i) q =
      (β - α) • partialTime (F.plane i) (α + q.1 * (β - α), q.2) :=
  (partialDeriv_retimed ((F.contDiff_plane i).differentiable (by simp)) α (β - α) q).2

theorem partialParam_partialParam_subFamily (i : Fin (F.subFamily hα hβ).numComponents) :
    partialParam (partialParam ((F.subFamily hα hβ).plane i)) =
      fun q => partialParam (partialParam (F.plane i)) (α + q.1 * (β - α), q.2) := by
  rw [F.partialParam_subFamily hα hβ]
  exact funext fun q => (partialDeriv_retimed ((contDiff_partialParam
    (F.contDiff_plane i)).differentiable (by simp)) α (β - α) q).1

theorem cross_subFamily (τ : ℝ) (p q : Fin (F.subFamily hα hβ).numComponents × ℝ) :
    (F.subFamily hα hβ).cross τ p q = F.cross (α + τ * (β - α)) p q := by
  simp only [cross]
  rw [F.partialParam_subFamily hα hβ p.1, F.partialParam_subFamily hα hβ q.1]

variable {F} {τ : ℝ} (hαβ : α ≠ β)
include hαβ

/-- A cusp is one of the part. -/
theorem IsCuspAt.subFamily {x} (h : F.IsCuspAt (α + τ * (β - α)) x) :
    (F.subFamily hα hβ).IsCuspAt τ x where
  eq_zero := (congrFun (F.partialParam_subFamily hα hβ x.1) (τ, x.2)).trans h.eq_zero
  sameParam p hp :=
    h.sameParam p ((congrFun (F.partialParam_subFamily hα hβ p.1) (τ, p.2)).symm.trans hp)
  third_ne := by
    rw [F.partialParam_partialParam_subFamily hα hβ, (partialDeriv_retimed ((contDiff_partialParam
      (contDiff_partialParam (F.contDiff_plane x.1))).differentiable (by simp)) α (β - α)
        (τ, x.2)).1]
    exact h.third_ne
  speed_ne := by
    rw [F.partialParam_partialParam_subFamily hα hβ, F.partialParam_subFamily hα hβ,
      (partialDeriv_retimed ((contDiff_partialParam
        (F.contDiff_plane x.1)).differentiable (by simp)) α (β - α) (τ, x.2)).2]
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    intro h0
    exact h.speed_ne (mul_left_cancel₀ (sub_ne_zero.2 hαβ.symm)
      (by simp only [Link.planeCross]; linear_combination h0))
  not_isMeeting q hq := h.not_isMeeting q hq
  cross_ne p q hpq := (F.cross_subFamily hα hβ τ p q).trans_ne (h.cross_ne p q hpq)
  noTriple := h.noTriple

/-- A tangency is one of the part. -/
theorem IsTangencyAt.subFamily {x y} (h : F.IsTangencyAt (α + τ * (β - α)) x y) :
    (F.subFamily hα hβ).IsTangencyAt τ x y where
  immersed i t :=
    (congrFun (F.partialParam_subFamily hα hβ i) (τ, t)).trans_ne (h.immersed i t)
  isMeeting := h.isMeeting
  cross_eq_zero := (F.cross_subFamily hα hβ τ x y).trans h.cross_eq_zero
  sameParam p q hpq h0 := h.sameParam p q hpq ((F.cross_subFamily hα hβ τ p q).symm.trans h0)
  curvature_ne c := by
    rw [F.partialParam_partialParam_subFamily hα hβ x.1,
      F.partialParam_partialParam_subFamily hα hβ y.1, F.partialParam_subFamily hα hβ x.1,
      F.partialParam_subFamily hα hβ y.1]
    exact h.curvature_ne c
  speed_ne := by
    simp only [F.partialTime_subFamily hα hβ, F.partialParam_subFamily hα hβ]
    intro h0
    refine h.speed_ne (mul_left_cancel₀ (sub_ne_zero.2 hαβ.symm) ?_)
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul] at h0 ⊢
    linear_combination h0
  noTriple := h.noTriple

/-- A triple point is one of the part. -/
theorem IsTripleAt.subFamily {x y z} (h : F.IsTripleAt (α + τ * (β - α)) x y z) :
    (F.subFamily hα hβ).IsTripleAt τ x y z where
  immersed i t :=
    (congrFun (F.partialParam_subFamily hα hβ i) (τ, t)).trans_ne (h.immersed i t)
  cross_ne p q hpq := (F.cross_subFamily hα hβ τ p q).trans_ne (h.cross_ne p q hpq)
  isMeeting_top_middle := h.isMeeting_top_middle
  isMeeting_top_bottom := h.isMeeting_top_bottom
  isMeeting_middle_bottom := h.isMeeting_middle_bottom
  middle_lt_top := h.middle_lt_top
  bottom_lt_middle := h.bottom_lt_middle
  sameParam := h.sameParam
  sameParam_of_isMeeting := h.sameParam_of_isMeeting
  speed_ne := by
    simp only [F.partialTime_subFamily hα hβ, F.partialParam_subFamily hα hβ]
    rintro ⟨u, v, w, h₁, h₂⟩
    have hk : β - α ≠ 0 := sub_ne_zero.2 hαβ.symm
    refine h.speed_ne ⟨(β - α)⁻¹ * u, (β - α)⁻¹ * v, (β - α)⁻¹ * w, ?_, ?_⟩
    · simpa [smul_add, smul_smul, inv_mul_cancel₀ hk] using congrArg ((β - α)⁻¹ • ·) h₁
    · simpa [smul_add, smul_smul, inv_mul_cancel₀ hk] using congrArg ((β - α)⁻¹ • ·) h₂

end CurveFamily

/-- The slices during a part of a family of slices are the family of that part. -/
theorem LinkCobordism.IsSliceFamily.subFamily {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ}
    {F : CurveFamily} (hF : T.IsSliceFamily a b F) {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (hαβ : α < β) :
    T.IsSliceFamily (a + α * (b - a)) (a + β * (b - a)) (F.subFamily hα hβ) := by
  refine ⟨by nlinarith [hF.1], fun s hs => ?_⟩
  rw [show a + α * (b - a) + s * (a + β * (b - a) - (a + α * (b - a))) =
    a + (α + s * (β - α)) * (b - a) by ring]
  exact hF.2 _ (CurveFamily.mem_Icc_subFamily hα hβ hs)

end Canon

end
