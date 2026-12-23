import Canon.Other.Proofs.Lemmas.Analysis.ParametricIntegral
import Canon.Other.Proofs.Lemmas.Analysis.SeamPinch
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted

/-!
# Isotopies joined along a middle time

An isotopy of space-time below a time and one above it, both resting on the space at that time,
join to a continuous isotopy that need not be smooth there. Conjugated by a flat pinch of time it
is smooth. Surfaces that are cylinders near that time are unchanged by the pinch, so two such
surfaces with isotopic halves are isotopic.

## Main results

* `LinkCobordism.IsSeamFamily.contDiff_joined`;
* `LinkCobordism.isIsotopicRelBoundary_of_halves`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

open SeamPinch (pinch pinchIso)
open Product (form form_apply)

variable {c δ : ℝ}

/-- A smooth family of diffeomorphisms of space-time that fix the space at time `c` and keep its
two sides. -/
structure IsSeamFamily (c : ℝ) (A : ℝ → SpaceTime ≃ SpaceTime) : Prop where
  /-- The family is smooth. -/
  contDiff : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => A q.1 q.2
  /-- So are the inverses. -/
  contDiff_symm : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (A q.1).symm q.2
  /-- The seam is fixed pointwise. -/
  eq_self : ∀ s x, A s (x, c) = (x, c)
  /-- The sides are kept. -/
  lt_iff : ∀ s p, (A s p).2 < c ↔ p.2 < c

namespace IsSeamFamily

variable {A B : ℝ → SpaceTime ≃ SpaceTime}

theorem symm_eq_self (hA : IsSeamFamily c A) (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (A s).symm (x, c) = (x, c) :=
  (A s).symm_apply_eq.2 (hA.eq_self s x).symm

theorem eq_seam_iff (hA : IsSeamFamily c A) (s : ℝ) (p : SpaceTime) :
    (A s p).2 = c ↔ p.2 = c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y, A s p = (y, c) := ⟨(A s p).1, Prod.ext rfl h⟩
    rw [← hA.eq_self s y] at hy
    rw [(A s).injective hy]
  · rw [show p = (p.1, c) from Prod.ext rfl h, hA.eq_self]

theorem le_iff (hA : IsSeamFamily c A) (s : ℝ) (p : SpaceTime) : (A s p).2 ≤ c ↔ p.2 ≤ c := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hA.lt_iff, hA.eq_seam_iff]

/-- The inverses form such a family too. -/
theorem symm (hA : IsSeamFamily c A) : IsSeamFamily c fun s => (A s).symm where
  contDiff := hA.contDiff_symm
  contDiff_symm := by simpa using hA.contDiff
  eq_self := hA.symm_eq_self
  lt_iff s p := by rw [← hA.lt_iff s ((A s).symm p), Equiv.apply_symm_apply]

private theorem exists_slope (hA : IsSeamFamily c A) :
    ∃ a : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ → ℝ, ContDiff ℝ ∞ a ∧
      ∀ q τ, (A q.1 (q.2, c + τ)).2 = c + τ * a (q, τ) := by
  let U : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ → ℝ := fun w => (A w.1.1 (w.1.2, c + w.2)).2
  have hU : ContDiff ℝ ∞ U := (hA.contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_const.add contDiff_snd)))).snd
  refine ⟨fun w => ∫ u in (0 : ℝ)..1, fderiv ℝ U (w.1, u * w.2) (0, 1), ?_, fun q τ => ?_⟩
  · have : ProperSpace ((ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) := FiniteDimensional.proper ℝ _
    exact contDiff_infty.2 fun n => contDiff_integral_unitInterval
      (F := fun z : ((ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) × ℝ =>
        fderiv ℝ U (z.1.1, z.2 * z.1.2) (0, 1)) n
      (((hU.fderiv_right (by simp)).comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))).clm_apply contDiff_const)
  · have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => U (q, u * τ))
        (τ * fderiv ℝ U (q, u * τ) (0, 1)) u := fun u => by
      have h := (hU.differentiable (by simp) (q, u * τ)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u q).prodMk ((hasDerivAt_id u).mul_const τ))
      refine h.congr_deriv ?_
      rw [show ((0 : ℝ × EuclideanSpace ℝ (Fin 3)), 1 * τ) = τ • ((0 : ℝ × _), (1 : ℝ)) by simp,
        map_smul, smul_eq_mul]
    have hc : Continuous fun u : ℝ => fderiv ℝ U (q, u * τ) (0, 1) :=
      ((hU.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((hc.const_mul τ).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at h
    rw [h]
    simp [U, hA.eq_self]

/-- The time of the image is, measured from the seam, a positive smooth multiple of the time. -/
theorem exists_slope_pos (hA : IsSeamFamily c A) :
    ∃ a : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ q, 0 < a (q, 0)) ∧
      ∀ q τ, (A q.1 (q.2, c + τ)).2 = c + τ * a (q, τ) := by
  obtain ⟨a, ha, hval⟩ := hA.exists_slope
  obtain ⟨b, hb, hbval⟩ := hA.symm.exists_slope
  refine ⟨a, ha, fun q => ?_, hval⟩
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => (A q.1 (q.2, c + τ)).1
  have hy : Continuous y := (hA.contDiff.continuous.comp
    (show Continuous fun τ : ℝ => (q.1, (q.2, c + τ)) by fun_prop)).fst
  have hy0 : y 0 = q.2 := by simp [y, hA.eq_self]
  have key : ∀ τ ∈ Ioi (0 : ℝ), 0 < a (q, τ) ∧ a (q, τ) * b ((q.1, y τ), τ * a (q, τ)) = 1 := by
    intro τ hτ
    have hpos : 0 < τ * a (q, τ) := by
      have h : ¬(A q.1 (q.2, c + τ)).2 ≤ c := fun h => by
        have : c + τ ≤ c := (hA.le_iff _ (q.2, c + τ)).1 h
        linarith [show 0 < τ from hτ]
      rw [hval] at h
      linarith [not_le.1 h]
    refine ⟨(mul_pos_iff_of_pos_left (show 0 < τ from hτ)).1 hpos, ?_⟩
    have h := hbval (q.1, y τ) (τ * a (q, τ))
    rw [show ((q.1, y τ).2, c + τ * a (q, τ)) = A q.1 (q.2, c + τ) from
      Prod.ext rfl (hval q τ).symm] at h
    simp only [Equiv.symm_apply_apply] at h
    refine mul_left_cancel₀ (show τ ≠ 0 from ne_of_gt hτ) ?_
    linear_combination -h
  have hca : Continuous fun τ => a (q, τ) := ha.continuous.comp (by fun_prop)
  have hcm : Continuous fun τ => a (q, τ) * b ((q.1, y τ), τ * a (q, τ)) :=
    hca.mul (hb.continuous.comp ((continuous_const.prodMk hy).prodMk (continuous_id.mul hca)))
  have h1 : a (q, 0) * b (q, 0) = 1 := by
    have h : Tendsto (fun τ => a (q, τ) * b ((q.1, y τ), τ * a (q, τ))) (𝓝[>] 0)
        (𝓝 (a (q, 0) * b (q, 0))) := by
      simpa [hy0] using (hcm.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun τ hτ => (key τ hτ).2.symm))
  have h0 : 0 ≤ a (q, 0) := ge_of_tendsto ((hca.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_nhdsWithin_of_forall fun τ hτ => (key τ hτ).1.le)
  exact h0.lt_of_ne fun h => by simp [← h] at h1

end IsSeamFamily

/-! ### The pinch of time at the seam -/

/-- Space-time with the time pinched at `c` within `δ`. -/
def pinchTime (c : ℝ) (hδ : 0 < δ) : SpaceTime ≃ SpaceTime where
  toFun p := (p.1, c + pinch δ (p.2 - c))
  invFun p := (p.1, c + (pinchIso hδ).symm (p.2 - c))
  left_inv p := Prod.ext rfl (by
    show c + (pinchIso hδ).symm (c + pinchIso hδ (p.2 - c) - c) = p.2
    rw [add_sub_cancel_left, OrderIso.symm_apply_apply, add_sub_cancel])
  right_inv p := Prod.ext rfl (by
    show c + pinchIso hδ (c + (pinchIso hδ).symm (p.2 - c) - c) = p.2
    rw [add_sub_cancel_left, OrderIso.apply_symm_apply, add_sub_cancel])

variable (hδ : 0 < δ)

theorem pinchTime_apply (p : SpaceTime) :
    pinchTime c hδ p = (p.1, c + pinch δ (p.2 - c)) := rfl

theorem pinchTime_symm_apply (p : SpaceTime) :
    (pinchTime c hδ).symm p = (p.1, c + (pinchIso hδ).symm (p.2 - c)) := rfl

theorem pinchTime_eq_self {p : SpaceTime} (hp : δ ≤ |p.2 - c|) : pinchTime c hδ p = p := by
  rw [pinchTime_apply, SeamPinch.pinch_eq_self hδ hp, add_sub_cancel]

theorem pinchTime_seam (x : EuclideanSpace ℝ (Fin 3)) : pinchTime c hδ (x, c) = (x, c) := by
  simp [pinchTime_apply]

theorem pinchTime_le_pinchTime {p q : SpaceTime} :
    (pinchTime c hδ p).2 ≤ (pinchTime c hδ q).2 ↔ p.2 ≤ q.2 := by
  simp [pinchTime_apply, (SeamPinch.strictMono_pinch hδ).le_iff_le]

theorem pinchTime_lt_iff {p : SpaceTime} : (pinchTime c hδ p).2 < c ↔ p.2 < c := by
  rw [← not_le, ← not_le]
  refine not_congr ?_
  have := pinchTime_le_pinchTime (c := c) hδ (p := (p.1, c)) (q := p)
  rwa [pinchTime_seam] at this

theorem pinchTime_le_iff {p : SpaceTime} : (pinchTime c hδ p).2 ≤ c ↔ p.2 ≤ c := by
  have := pinchTime_le_pinchTime (c := c) hδ (p := p) (q := (p.1, c))
  rwa [pinchTime_seam] at this

/-- Below the seam the first map, above it the second. -/
def piecewiseSeam {A B : ℝ → SpaceTime ≃ SpaceTime} (hA : IsSeamFamily c A)
    (hB : IsSeamFamily c B) (s : ℝ) : SpaceTime ≃ SpaceTime where
  toFun p := if p.2 ≤ c then A s p else B s p
  invFun p := if p.2 ≤ c then (A s).symm p else (B s).symm p
  left_inv p := by
    by_cases h : p.2 ≤ c
    · simp [h, (hA.le_iff s p).2 h]
    · simp [h, mt (hB.le_iff s p).1 h]
  right_inv p := by
    by_cases h : p.2 ≤ c
    · simp [h, (hA.symm.le_iff s p).2 h]
    · simp [h, mt (hB.symm.le_iff s p).1 h]

/-- The joined family, conjugated by the pinch. -/
def joined {A B : ℝ → SpaceTime ≃ SpaceTime} (hA : IsSeamFamily c A)
    (hB : IsSeamFamily c B) (s : ℝ) : SpaceTime ≃ SpaceTime :=
  (pinchTime c hδ).trans ((piecewiseSeam hA hB s).trans (pinchTime c hδ).symm)

variable {A B : ℝ → SpaceTime ≃ SpaceTime} (hA : IsSeamFamily c A) (hB : IsSeamFamily c B)

theorem pinchTime_joined_of_le {s : ℝ} {p : SpaceTime} (hp : p.2 ≤ c) :
    pinchTime c hδ (joined hδ hA hB s p) = A s (pinchTime c hδ p) := by
  simp [joined, piecewiseSeam, (pinchTime_le_iff hδ).2 hp]

theorem pinchTime_joined_of_lt {s : ℝ} {p : SpaceTime} (hp : c < p.2) :
    pinchTime c hδ (joined hδ hA hB s p) = B s (pinchTime c hδ p) := by
  simp [joined, piecewiseSeam, mt (pinchTime_le_iff hδ (p := p)).1 (not_le.2 hp)]

theorem joined_symm (s : ℝ) :
    (joined hδ hA hB s).symm = joined hδ hA.symm hB.symm s := by
  ext p : 1
  rfl

theorem joined_lt_iff (s : ℝ) (p : SpaceTime) : (joined hδ hA hB s p).2 < c ↔ p.2 < c := by
  rw [← pinchTime_lt_iff hδ]
  rcases le_or_gt p.2 c with h | h
  · rw [pinchTime_joined_of_le hδ hA hB h, hA.lt_iff, pinchTime_lt_iff]
  · rw [pinchTime_joined_of_lt hδ hA hB h, hB.lt_iff, pinchTime_lt_iff]

theorem joined_seam (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    joined hδ hA hB s (x, c) = (x, c) :=
  (pinchTime c hδ).injective (by
    rw [pinchTime_joined_of_le hδ hA hB le_rfl, pinchTime_seam, hA.eq_self])

/-- The joined family is smooth. -/
theorem IsSeamFamily.contDiff_joined :
    ContDiff ℝ ∞ fun q : ℝ × SpaceTime => joined hδ hA hB q.1 q.2 := by
  have hΦ : ContDiff ℝ ∞ (pinchTime c hδ) := contDiff_fst.prodMk
    (contDiff_const.add (SeamPinch.contDiff_pinch.comp (contDiff_snd.sub contDiff_const)))
  have hΦ' : ∀ p : SpaceTime, p.2 ≠ c → ContDiffAt ℝ ∞ (pinchTime c hδ).symm p := fun p hp =>
    contDiffAt_fst.prodMk (contDiffAt_const.add
      ((SeamPinch.contDiffAt_pinchIso_symm hδ (sub_ne_zero.2 hp)).comp p
        (contDiffAt_snd.sub contDiffAt_const)))
  have side : ∀ {C : ℝ → SpaceTime ≃ SpaceTime}, IsSeamFamily c C → ∀ q : ℝ × SpaceTime,
      q.2.2 ≠ c → ContDiffAt ℝ ∞
        (fun q : ℝ × SpaceTime => (pinchTime c hδ).symm (C q.1 (pinchTime c hδ q.2))) q := by
    intro C hC q hq
    refine (hΦ' _ fun h => ?_).comp q
      (hC.contDiff.comp (contDiff_fst.prodMk (hΦ.comp contDiff_snd))).contDiffAt
    rw [hC.eq_seam_iff] at h
    rcases lt_or_gt_of_ne hq with h' | h'
    · exact ((pinchTime_lt_iff hδ).2 h').ne h
    · exact absurd ((pinchTime_le_iff hδ).1 h.le) (not_le.2 h')
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_trichotomy q.2.2 c with h | h | h
  · refine (side hA q h.ne).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually (gt_mem_nhds h)]
      with r hr
    rw [← pinchTime_joined_of_le hδ hA hB hr.le, Equiv.symm_apply_apply]
  · obtain ⟨s, x, t⟩ := q
    obtain rfl : t = c := h
    obtain ⟨a, ha, ha0, hav⟩ := hA.exists_slope_pos
    obtain ⟨b, hb, hb0, hbv⟩ := hB.exists_slope_pos
    let w : ℝ × SpaceTime → (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ := fun r =>
      ((r.1, r.2.1), r.2.2 - t)
    have hw : ContDiff ℝ ∞ w := (contDiff_fst.prodMk contDiff_snd.fst).prodMk
      (contDiff_snd.snd.sub contDiff_const)
    have hfirst : ∀ {C : ℝ → SpaceTime ≃ SpaceTime}, IsSeamFamily t C → ContDiff ℝ ∞
        fun v : (ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ => (C v.1.1 (v.1.2, t + v.2)).1 := fun hC =>
      (hC.contDiff.comp (contDiff_fst.fst.prodMk
        (contDiff_fst.snd.prodMk (contDiff_const.add contDiff_snd)))).fst
    have hw0 : w (s, x, t) = ((s, x), 0) := by simp [w]
    have h1 := SeamPinch.contDiffAt_ite_pinch hδ (hfirst hA) (hfirst hB)
      (fun r => by simp [hA.eq_self, hB.eq_self]) (s, x)
    have h2 := SeamPinch.contDiffAt_ite_symm hδ ha hb (ha0 (s, x)) (hb0 (s, x))
    rw [← hw0] at h1 h2
    refine ((h1.comp _ hw.contDiffAt).prodMk
      ((contDiffAt_const (c := t)).add (h2.comp _ hw.contDiffAt))).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun r => ?_
    show joined hδ hA hB r.1 r.2 = (_, t + _)
    simp only [Function.comp_apply, w, joined, piecewiseSeam, Equiv.trans_apply, Equiv.coe_fn_mk,
      pinchTime_symm_apply]
    by_cases hr : r.2.2 ≤ t
    · rw [if_pos ((pinchTime_le_iff hδ).2 hr), if_pos (sub_nonpos.2 hr), if_pos (sub_nonpos.2 hr),
        pinchTime_apply, hav (r.1, r.2.1), add_sub_cancel_left]
    · rw [if_neg (mt (pinchTime_le_iff hδ).1 hr), if_neg (mt sub_nonpos.1 hr),
        if_neg (mt sub_nonpos.1 hr), pinchTime_apply, hbv (r.1, r.2.1), add_sub_cancel_left]
  · refine (side hB q h.ne').congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually (lt_mem_nhds h)]
      with r hr
    rw [← pinchTime_joined_of_lt hδ hA hB hr, Equiv.symm_apply_apply]

variable {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁} {L : Link}

private theorem hasFDerivAt_pinchTime (p : SpaceTime) :
    HasFDerivAt (pinchTime c hδ) ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
      (deriv (pinch δ) (p.2 - c) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p := by
  refine hasFDerivAt_fst.prodMk ?_
  exact ((SeamPinch.contDiff_pinch.differentiable (by simp) (p.2 - c)).hasDerivAt.comp_hasFDerivAt p
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const c)).const_add c

private theorem mem_pinchTime_iff (hT : ∀ t ∈ Icc (c - δ) (c + δ), T.IsProductAt L t)
    (p : SpaceTime) : pinchTime c hδ p ∈ T.carrier ↔ p ∈ T.carrier := by
  by_cases h : δ ≤ |p.2 - c|
  · rw [pinchTime_eq_self hδ h]
  have h' := abs_lt.1 (not_le.1 h)
  have e : ∀ u, δ ≤ |u| → pinch δ u = u := fun u => SeamPinch.pinch_eq_self hδ
  have hm := (SeamPinch.strictMono_pinch hδ).monotone
  have h1 := (hm h'.1.le).trans' (e (-δ) (by rw [abs_neg, abs_of_pos hδ])).ge
  have h2 := (hm h'.2.le).trans (e δ (by rw [abs_of_pos hδ])).le
  rw [pinchTime_apply, (hT _ ⟨by linarith, by linarith⟩).mem_iff p.1,
    ← (hT p.2 ⟨by linarith, by linarith⟩).mem_iff p.1]

private theorem pos_pinchTime_iff (hT : ∀ t ∈ Icc (c - δ) (c + δ), T.IsProductAt L t)
    {p : SpaceTime} (hp : p.2 ≠ c) (u v : SpaceTime) :
    T.IsPositiveFrame (pinchTime c hδ p) (fderiv ℝ (pinchTime c hδ) p u)
      (fderiv ℝ (pinchTime c hδ) p v) ↔ T.IsPositiveFrame p u v := by
  have hd : 0 < deriv (pinch δ) (p.2 - c) := SeamPinch.deriv_pinch_pos hδ (sub_ne_zero.2 hp)
  rw [(hasFDerivAt_pinchTime hδ p).fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  by_cases h : δ < |p.2 - c|
  · have : deriv (pinch δ) (p.2 - c) = 1 := by
      rw [(EventuallyEq.deriv_eq (f := id) ?_), deriv_id']
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with v hv
      exact SeamPinch.pinch_eq_self hδ hv.le
    rw [pinchTime_eq_self hδ h.le, this, one_mul, one_mul]
  have h' := abs_le.1 (not_lt.1 h)
  have e : ∀ u, δ ≤ |u| → pinch δ u = u := fun u => SeamPinch.pinch_eq_self hδ
  have hm := (SeamPinch.strictMono_pinch hδ).monotone
  have h1 := (hm h'.1).trans' (e (-δ) (by rw [abs_neg, abs_of_pos hδ])).ge
  have h2 := (hm h'.2).trans (e δ (by rw [abs_of_pos hδ])).le
  have H := hT p.2 ⟨by linarith, by linarith⟩
  have H' := hT (c + pinch δ (p.2 - c)) ⟨by linarith, by linarith⟩
  obtain ⟨x, t⟩ := p
  rw [pinchTime_apply, H.pos_iff, H'.pos_iff]
  refine and_congr_right fun hx => ?_
  rw [H.mem_span_iff x hx, H.mem_span_iff x hx, H'.mem_span_iff x hx, H'.mem_span_iff x hx]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have : form L (x, c + pinch δ (t - c)) (u.1, deriv (pinch δ) (t - c) * u.2)
      (v.1, deriv (pinch δ) (t - c) * v.2) = deriv (pinch δ) (t - c) * form L (x, t) u v := by
    simp only [form_apply]
    ring
  rw [this, mul_pos_iff_of_pos_left hd]

/-- Two cobordisms that are cylinders on one link near a time and whose parts below and above it
seam families carry onto each other, orientations included, correspond under a smooth family fixing
both ends, which rests outside the window wherever the seam families rest, and at every time over a
point of space where both rest at all times. -/
theorem exists_joined_isotopy {η : ℝ} (hη : 0 < η)
    (hband : Icc (c - η) (c + η) ⊆ Ioo (0 : ℝ) 1)
    (hTs : T.IsSliceAt c L) (hT's : T'.IsSliceAt c L)
    (hTc : ∀ x, ∀ t ∈ Icc (c - η) (c + η), (x, t) ∈ T.carrier ↔ x ∈ L.image)
    (hT'c : ∀ x, ∀ t ∈ Icc (c - η) (c + η), (x, t) ∈ T'.carrier ↔ x ∈ L.image)
    (hA : IsSeamFamily c A) (hB : IsSeamFamily c B)
    (hA0 : A 0 = Equiv.refl SpaceTime) (hB0 : B 0 = Equiv.refl SpaceTime)
    (hAend : ∀ s x, A s (x, 0) = (x, 0)) (hBend : ∀ s x, B s (x, 1) = (x, 1))
    (hAslab : ∀ s p, p.2 < c → (0 ≤ (A s p).2 ↔ 0 ≤ p.2))
    (hBslab : ∀ s p, c < p.2 → ((B s p).2 ≤ 1 ↔ p.2 ≤ 1))
    (hAmem : ∀ p, p.2 ≤ c → (A 1 p ∈ T'.carrier ↔ p ∈ T.carrier))
    (hBmem : ∀ p, c ≤ p.2 → (B 1 p ∈ T'.carrier ↔ p ∈ T.carrier))
    (hApos : ∀ p u v, p.2 < c → T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (A 1 p) (fderiv ℝ (A 1) p u) (fderiv ℝ (A 1) p v))
    (hBpos : ∀ p u v, c < p.2 → T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (B 1 p) (fderiv ℝ (B 1) p u) (fderiv ℝ (B 1) p v)) :
    ∃ K : ℝ → SpaceTime ≃ SpaceTime,
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => K q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => (K q.1).symm q.2) ∧ K 0 = Equiv.refl SpaceTime ∧
      (∀ s x, K s (x, 0) = (x, 0) ∧ K s (x, 1) = (x, 1)) ∧
      (∀ s p, (K s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) ∧
      K 1 '' T.carrier = T'.carrier ∧
      (∀ p u v, T.IsPositiveFrame p u v →
        T'.IsPositiveFrame (K 1 p) (fderiv ℝ (K 1) p u) (fderiv ℝ (K 1) p v)) ∧
      (∀ s p, p.2 ≤ c - η → A s p = p → K s p = p) ∧
      (∀ s p, c + η ≤ p.2 → B s p = p → K s p = p) ∧
      ∀ s p, (∀ t, A s (p.1, t) = (p.1, t)) → (∀ t, B s (p.1, t) = (p.1, t)) → K s p = p := by
  have hend0 := (hband (left_mem_Icc.2 (by linarith))).1
  have hend1 := (hband (right_mem_Icc.2 (by linarith))).2
  set δ := η / 2 with hδdef
  have hδ : 0 < δ := half_pos hη
  have hin : Icc (c - δ) (c + δ) ⊆ Ioo (c - η) (c + η) ∩ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
  have hcI : c ∈ Icc (c - δ) (c + δ) := ⟨by linarith, by linarith⟩
  have hP : ∀ t ∈ Icc (c - δ) (c + δ), T.IsProductAt L t := fun t ht =>
    T.isProductAt_of_open isOpen_Ioo isPreconnected_Icc hin
      (fun x r hr => hTc x r (Ioo_subset_Icc_self hr.1)) hcI hTs ht
  have hP' : ∀ t ∈ Icc (c - δ) (c + δ), T'.IsProductAt L t := fun t ht =>
    T'.isProductAt_of_open isOpen_Ioo isPreconnected_Icc hin
      (fun x r hr => hT'c x r (Ioo_subset_Icc_self hr.1)) hcI hT's ht
  let K : ℝ → SpaceTime ≃ SpaceTime := joined hδ hA hB
  have hK : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => K q.1 q.2 := hA.contDiff_joined hδ hB
  have hK' : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (K q.1).symm q.2 := by
    simp only [K, joined_symm]
    exact hA.symm.contDiff_joined hδ hB.symm
  have hK0 : K 0 = Equiv.refl SpaceTime := by
    refine Equiv.ext fun p => (pinchTime c hδ).injective ?_
    rcases le_or_gt p.2 c with h | h
    · rw [pinchTime_joined_of_le hδ hA hB h, hA0]; rfl
    · rw [pinchTime_joined_of_lt hδ hA hB h, hB0]; rfl
  have hf0 : ∀ x : EuclideanSpace ℝ (Fin 3), pinchTime c hδ (x, 0) = (x, 0) := fun x =>
    pinchTime_eq_self hδ (by rw [zero_sub, abs_neg]; exact le_trans (by linarith) (le_abs_self c))
  have hf1 : ∀ x : EuclideanSpace ℝ (Fin 3), pinchTime c hδ (x, 1) = (x, 1) := fun x =>
    pinchTime_eq_self hδ (le_trans (by linarith) (le_abs_self _))
  have hends : ∀ s x, K s (x, 0) = (x, 0) ∧ K s (x, 1) = (x, 1) := fun s x => by
    refine ⟨(pinchTime c hδ).injective ?_, (pinchTime c hδ).injective ?_⟩
    · rw [pinchTime_joined_of_le hδ hA hB (show (0 : ℝ) ≤ c by linarith), hf0, hAend]
    · rw [pinchTime_joined_of_lt hδ hA hB (show c < (1 : ℝ) by linarith), hf1, hBend]
  have hge0 : ∀ p : SpaceTime, 0 ≤ (pinchTime c hδ p).2 ↔ 0 ≤ p.2 := fun p => by
    simpa [hf0] using pinchTime_le_pinchTime (c := c) hδ (p := (p.1, 0)) (q := p)
  have hle1 : ∀ p : SpaceTime, (pinchTime c hδ p).2 ≤ 1 ↔ p.2 ≤ 1 := fun p => by
    simpa [hf1] using pinchTime_le_pinchTime (c := c) hδ (p := p) (q := (p.1, 1))
  have hslab : ∀ s p, (K s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by
    have hside := joined_lt_iff hδ hA hB s p
    rcases lt_trichotomy p.2 c with h | h | h
    · have h' : (K s p).2 < c := hside.2 h
      have e := hge0 (K s p)
      rw [show pinchTime c hδ (K s p) = _ from pinchTime_joined_of_le hδ hA hB h.le,
        hAslab s _ ((pinchTime_lt_iff hδ).2 h), hge0] at e
      rw [mem_Icc, mem_Icc, e]
      exact and_congr_right fun _ => iff_of_true (by linarith) (by linarith)
    · rw [show p = (p.1, c) from Prod.ext rfl h, show K s (p.1, c) = _ from joined_seam hδ hA hB s _]
    · have h' : ¬(K s p).2 < c := mt hside.1 (by linarith)
      have e := hle1 (K s p)
      rw [show pinchTime c hδ (K s p) = _ from pinchTime_joined_of_lt hδ hA hB h,
        hBslab s _ (not_le.1 (mt (pinchTime_le_iff hδ).1 (not_le.2 h))), hle1] at e
      rw [mem_Icc, mem_Icc, e]
      exact and_congr_left fun _ => iff_of_true (by linarith [not_lt.1 h']) (by linarith)
  have hmem : ∀ p, K 1 p ∈ T'.carrier ↔ p ∈ T.carrier := fun p => by
    rw [← mem_pinchTime_iff hδ hP', ← mem_pinchTime_iff (T := T) hδ hP p]
    rcases le_or_gt p.2 c with h | h
    · rw [show pinchTime c hδ (K 1 p) = _ from pinchTime_joined_of_le hδ hA hB h,
        hAmem _ ((pinchTime_le_iff hδ).2 h)]
    · rw [show pinchTime c hδ (K 1 p) = _ from pinchTime_joined_of_lt hδ hA hB h,
        hBmem _ (not_le.1 (mt (pinchTime_le_iff hδ).1 (not_le.2 h))).le]
  have hk := contDiff_apply_one hK
  have hk' := contDiff_symm_apply_one hK'
  have hkd := hk.differentiable (by simp)
  have hkd' := hk'.differentiable (by simp)
  -- off the seam the frames go to positive frames
  have hframe : ∀ p u v, p.2 ≠ c → T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (K 1 p) (fderiv ℝ (K 1) p u) (fderiv ℝ (K 1) p v) := by
    intro p u v hp hpos
    have hside := joined_lt_iff hδ hA hB 1 p
    have hd := fun r => (hasFDerivAt_pinchTime (c := c) hδ r)
    have h0 := (pos_pinchTime_iff hδ hP hp u v).2 hpos
    have hne : (K 1 p).2 ≠ c := fun h => hp (by
      have h2 : K 1 ((K 1 p).1, c) = K 1 p := by
        rw [show K 1 ((K 1 p).1, c) = _ from joined_seam hδ hA hB 1 _, ← h]
      exact (congrArg Prod.snd ((K 1).injective h2)).symm)
    rw [← pos_pinchTime_iff hδ hP' hne]
    have main : ∀ C : ℝ → SpaceTime ≃ SpaceTime, IsSeamFamily c C →
        (∀ᶠ r in 𝓝 p, pinchTime c hδ (K 1 r) = C 1 (pinchTime c hδ r)) →
        T'.IsPositiveFrame (C 1 (pinchTime c hδ p))
          (fderiv ℝ (C 1) (pinchTime c hδ p) (fderiv ℝ (pinchTime c hδ) p u))
          (fderiv ℝ (C 1) (pinchTime c hδ p) (fderiv ℝ (pinchTime c hδ) p v)) →
        T'.IsPositiveFrame (pinchTime c hδ (K 1 p))
          (fderiv ℝ (pinchTime c hδ) (K 1 p) (fderiv ℝ (K 1) p u))
          (fderiv ℝ (pinchTime c hδ) (K 1 p) (fderiv ℝ (K 1) p v)) := by
      intro C hC hev h
      have l := (hd (K 1 p)).comp p (hkd p).hasFDerivAt
      have r := ((contDiff_apply_one hC.contDiff).differentiable (by simp) _).hasFDerivAt.comp p
        (hd p)
      have e := (l.congr_of_eventuallyEq (EventuallyEq.symm hev)).unique r
      rw [← (hd (K 1 p)).fderiv, ← (hd p).fderiv] at e
      rw [hev.self_of_nhds, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply, e]
      exact h
    rcases hp.lt_or_gt with h | h
    · refine main A hA ?_ (hApos _ _ _ ((pinchTime_lt_iff hδ).2 h) h0)
      filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with r hr
      exact pinchTime_joined_of_le hδ hA hB hr.le
    · refine main B hB ?_ (hBpos _ _ _ (not_le.1 (mt (pinchTime_le_iff hδ).1 (not_le.2 h))) h0)
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with r hr
      exact pinchTime_joined_of_lt hδ hA hB hr
  let T'' := T.map (K 1) hk hk' (hends 1) (hslab 1)
  have hc'' : T''.carrier = T'.carrier := by
    ext q
    show q ∈ K 1 '' T.carrier ↔ _
    rw [mem_image_equiv, ← hmem, Equiv.apply_symm_apply]
  have hoff : ∀ q u v, q.2 ≠ c → T''.IsPositiveFrame q u v → T'.IsPositiveFrame q u v := by
    intro q u v hq h
    have hp : ((K 1).symm q).2 ≠ c := fun e => hq (by
      have h2 : K 1 (((K 1).symm q).1, c) = q := by
        rw [← e, Equiv.apply_symm_apply]
      rw [← h2, show K 1 (((K 1).symm q).1, c) = _ from joined_seam hδ hA hB 1 _])
    have h' := hframe _ _ _ hp h
    simpa [EndFixed.fderiv_fderiv_symm hkd hkd'] using h'
  have hI : c - δ ∈ Icc (c - δ) (c + δ) := ⟨le_rfl, by linarith⟩
  have hs : T''.IsSliceAt (c - δ) L := by
    refine ⟨?_, fun i s => ?_⟩
    · rw [hc'']
      exact Set.ext fun x => (hP' _ hI).mem_iff x
    have hx := L.mem_image_curve i s
    have hspan := (hP' _ hI).mem_span_iff _ hx
    have hv := L.velocityAt_curve i s
    have hpos : T'.IsPositiveFrame (L.curve i s, c - δ) (0, 1) (deriv (L.curve i) s, 0) :=
      ((hP' _ hI).pos_iff _ _ _).2 ⟨hx, (hspan _).2 ⟨0, by simp⟩, (hspan _).2 ⟨1, by simp [hv]⟩, by
        rw [form_apply, hv]
        simpa using real_inner_self_pos.2 (L.deriv_ne_zero i s)⟩
    obtain ⟨hu, hw⟩ := T'.mem_tangentSpan_of_isPositiveFrame hpos
    rw [← hc''] at hu hw
    refine ⟨(0, 1), one_pos, (T''.isPositiveFrame_or_swap
      (hc'' ▸ T'.mem_carrier_of_isPositiveFrame hpos) hu hw
      (T'.linearIndependent_of_isPositiveFrame hpos)).resolve_right fun h => ?_⟩
    exact T'.not_isPositiveFrame_swap hpos (hoff _ _ _ (by simp [hδ.ne']) h)
  have hP'' : T''.IsProductAt L c :=
    T''.isProductAt_of_open isOpen_Ioo isPreconnected_Icc hin
      (fun x r hr => hc'' ▸ hT'c x r (Ioo_subset_Icc_self hr.1)) hI hs hcI
  have heq : T'' = T' := eq_of_isPositiveFrame_imp hc'' fun q u v h => by
    by_cases hq : q.2 = c
    · obtain ⟨x, t⟩ := q
      obtain rfl : t = c := hq
      rw [(hP' t hcI).pos_iff, ← hc'']
      exact (hP''.pos_iff x u v).1 h
    · exact hoff q u v hq h
  refine ⟨K, hK, hK', hK0, hends, hslab, hc'', fun p u v h => ?_, fun s p hp hAp => ?_,
    fun s p hp hBp => ?_, fun s p hAp hBp => ?_⟩
  · rw [← heq]
    simpa only [T'', map, pushforward, Equiv.symm_apply_apply,
      EndFixed.fderiv_symm_fderiv hkd hkd'] using h
  · refine (pinchTime c hδ).injective ?_
    rw [show pinchTime c hδ (K s p) = _ from pinchTime_joined_of_le hδ hA hB (by linarith),
      pinchTime_eq_self hδ (le_abs.2 (Or.inr (by linarith)))]
    exact hAp
  · refine (pinchTime c hδ).injective ?_
    rw [show pinchTime c hδ (K s p) = _ from pinchTime_joined_of_lt hδ hA hB (by linarith),
      pinchTime_eq_self hδ (le_abs.2 (Or.inl (by linarith)))]
    exact hBp
  · refine (pinchTime c hδ).injective ?_
    rcases le_or_gt p.2 c with h | h
    · exact (pinchTime_joined_of_le hδ hA hB h).trans (hAp _)
    · exact (pinchTime_joined_of_lt hδ hA hB h).trans (hBp _)

/-- Two cobordisms that are cylinders on one link near a time are isotopic relative to the
boundary when seam families carry the parts below and above it onto each other, orientations
included. -/
theorem isIsotopicRelBoundary_of_halves {η : ℝ} (hη : 0 < η)
    (hband : Icc (c - η) (c + η) ⊆ Ioo (0 : ℝ) 1)
    (hTs : T.IsSliceAt c L) (hT's : T'.IsSliceAt c L)
    (hTc : ∀ x, ∀ t ∈ Icc (c - η) (c + η), (x, t) ∈ T.carrier ↔ x ∈ L.image)
    (hT'c : ∀ x, ∀ t ∈ Icc (c - η) (c + η), (x, t) ∈ T'.carrier ↔ x ∈ L.image)
    (hA : IsSeamFamily c A) (hB : IsSeamFamily c B)
    (hA0 : A 0 = Equiv.refl SpaceTime) (hB0 : B 0 = Equiv.refl SpaceTime)
    (hAend : ∀ s x, A s (x, 0) = (x, 0)) (hBend : ∀ s x, B s (x, 1) = (x, 1))
    (hAslab : ∀ s p, p.2 < c → (0 ≤ (A s p).2 ↔ 0 ≤ p.2))
    (hBslab : ∀ s p, c < p.2 → ((B s p).2 ≤ 1 ↔ p.2 ≤ 1))
    (hAmem : ∀ p, p.2 ≤ c → (A 1 p ∈ T'.carrier ↔ p ∈ T.carrier))
    (hBmem : ∀ p, c ≤ p.2 → (B 1 p ∈ T'.carrier ↔ p ∈ T.carrier))
    (hApos : ∀ p u v, p.2 < c → T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (A 1 p) (fderiv ℝ (A 1) p u) (fderiv ℝ (A 1) p v))
    (hBpos : ∀ p u v, c < p.2 → T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (B 1 p) (fderiv ℝ (B 1) p u) (fderiv ℝ (B 1) p v)) :
    T.IsIsotopicRelBoundary T' := by
  obtain ⟨K, hK, hK', hK0, hends, hslab, himg, hpos, -, -⟩ :=
    exists_joined_isotopy hη hband hTs hT's hTc hT'c hA hB hA0 hB0 hAend hBend hAslab hBslab
      hAmem hBmem hApos hBpos
  exact ⟨K, hK, hK', hK0, hends, hslab, himg, hpos⟩

end Canon.LinkCobordism
