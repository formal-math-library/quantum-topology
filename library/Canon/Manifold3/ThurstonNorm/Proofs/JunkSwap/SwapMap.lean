/-
The map obtained by swapping a part of a double sum.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Regions

/-!
# The swap map

Let `T` be an open and closed part of the double sum of a transverse pair `f`, `g`.  The swap map
has at one the pieces of the second sheet outside `T` and those of the first sheet inside, these
moved by a small shift.  It is smooth and crosses the first map transversally.

## Main definitions

* `Manifold3.JunkSwap.swapMap`

## Main results

* `Manifold3.JunkSwap.IsPart.swapMap_eq_one_iff_box`
* `Manifold3.JunkSwap.IsPart.swapMap_eq_one_iff_fst`
* `Manifold3.JunkSwap.IsPart.swapMap_eq_one_iff_snd`
* `Manifold3.JunkSwap.IsPart.isTransversePair_swapMap`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet angularSpeed realDifferential)

namespace Manifold3.JunkSwap

open Canon

/-! ### The exponential of a profile of two functions -/

section Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : ℝ × ℝ → ℝ} {a b : M → ℝ} {x : M}

/-- The exponential of a smooth profile of two smooth functions is smooth. -/
theorem contMDiffAt_exp_profile (hF : ContDiff ℝ ∞ F) (ha : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ a x)
    (hb : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ b x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (Circle.exp (2 * π * F (a y, b y)) : ℂ)) x := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Circle.exp (2 * π * F q) : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hF)).mul contDiff_const).cexp
  exact h.contDiffAt.comp_contMDiffAt (f := fun y => (a y, b y)) (ha.prodMk_space hb)

/-- The chain rule for the angular speed of the exponential of a profile. -/
theorem angularSpeed_exp_profile {g : M → Circle} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hF : HasFDerivAt F L (a x, b x)) (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a x)
    (hb : MDifferentiableAt I 𝓘(ℝ, ℝ) b x)
    (h : g =ᶠ[𝓝 x] fun y => Circle.exp (2 * π * F (a y, b y))) (X : E) :
    angularSpeed I g x X = L (1, 0) * (2 * π * realDifferential I a x X) +
      L (0, 1) * (2 * π * realDifferential I b x X) := by
  have hpair := ((ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt.comp x
    ha.hasMFDerivAt).add ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt.comp x
    hb.hasMFDerivAt)
  have hfun : (ContinuousLinearMap.inl ℝ ℝ ℝ) ∘ a + (ContinuousLinearMap.inr ℝ ℝ ℝ) ∘ b =
      fun y => (a y, b y) := by
    ext y <;> simp
  rw [hfun] at hpair
  have hθ := ((hF.hasMFDerivAt.comp x hpair).const_smul (2 * π))
  rw [Circle.angularSpeed_of_eventuallyEq_exp (θ := fun y => 2 * π * F (a y, b y))
    hθ.mdifferentiableAt h]
  have e : realDifferential I (fun y => 2 * π * F (a y, b y)) x X =
      2 * π * L ((realDifferential I a x X, 0) + (0, realDifferential I b x X)) :=
    DFunLike.congr_fun hθ.mfderiv X
  have hlin : ∀ s t : ℝ, L ((s, 0) + (0, t)) = s * L (1, 0) + t * L (0, 1) := fun s t => by
    rw [map_add, ← smul_eq_mul s, ← smul_eq_mul t, ← map_smul, ← map_smul]
    simp
  rw [e, hlin]
  ring

/-- The differential of a constant function vanishes. -/
theorem realDifferential_const (c : ℝ) (X : E) :
    realDifferential I (fun _ : M => c) x X = 0 :=
  DFunLike.congr_fun (hasMFDerivAt_const c x).mfderiv X

end Profile

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r w δ : ℝ}

/-- The value of the swap near the crossing. -/
def boxValue (f g : C(N, Circle)) (w δ : ℝ) (i j : Bool) (x : N) : Circle :=
  Circle.exp (2 * π * swapExponent w i j (phase f x - δ, phase g x))

/-- The value of the swap along the second sheet. -/
def fstValue (g : C(N, Circle)) (w : ℝ) (l : Bool) (x : N) : Circle :=
  if l then Circle.exp π else Circle.exp (2 * π * swapExponent w false false (0, phase g x))

/-- The value of the swap along the first sheet. -/
def sndValue (f : C(N, Circle)) (w δ : ℝ) (l : Bool) (x : N) : Circle :=
  if l then Circle.exp (2 * π * swapExponent w true true (phase f x - δ, 0)) else Circle.exp π

/-- The swap map. -/
def swapMap (D : CrossingFlows f g r) (T : Set N) (w δ : ℝ) : N → Circle :=
  pick D T w δ (boxValue f g w δ) (fstValue g w) (sndValue f w δ) (Circle.exp π)

namespace IsPart

variable {D : CrossingFlows f g r} {T : Set N} (h : IsPart D T w δ)

include h

/-- The three formulas of the swap and the constant agree where they overlap. -/
theorem isGlued_swap :
    IsGlued f g r w δ (boxValue f g w δ) (fstValue g w) (sndValue f w δ) (Circle.exp π) where
  box_fst i j x _ hu := by
    obtain ⟨h1, h2⟩ := h.shift_side hu
    rw [boxValue, exp_swapExponent_of_fst_off h.pos i j h1, fstValue]
    simp only [h2]
    rfl
  box_snd i j x _ hv := by
    rw [boxValue, exp_swapExponent_of_snd_off h.pos i j (by linarith [h.pos]), sndValue]
    rfl
  off_fst l x _ hv := by
    rw [fstValue, exp_swapExponent_of_snd_off h.pos false false (by linarith [h.pos])]
    simp
  off_snd l x hu _ := by
    rw [sndValue, exp_swapExponent_of_fst_off h.pos true true (h.shift_side hu).1]
    simp

/-- A phase of at most twice the width is less than `r`. -/
theorem abs_phase_lt_of_le {y : ℝ} (hy : y ≤ 2 * w) : y < r := by
  linarith [h.two_mul_lt, D.pos]

/-- Near the crossing the level of the swap is the curve of the labels. -/
theorem swapMap_eq_one_iff_box {x : N} (hx : x ∈ shiftBox f g r δ) :
    swapMap D T w δ x = 1 ↔ (phase f x - δ, phase g x) ∈
      swapCurve w (arcLabel D T false (D.foot x)) (arcLabel D T true (D.foot x)) := by
  rw [swapMap, pick, if_pos hx]
  exact exp_swapExponent_eq_one_iff h.pos _ _ _

/-- Along the second sheet the level of the swap is that sheet outside the part. -/
theorem swapMap_eq_one_iff_fst {x : N} (hu : 2 * w < |phase f x|) :
    swapMap D T w δ x = 1 ↔ g x = 1 ∧ sideLabel D T x = false := by
  rw [swapMap, h.isGlued_swap.pick_fst h hu, fstValue]
  cases sideLabel D T x
  · simp only [Bool.false_eq_true, if_false, and_true]
    exact (exp_swapExponent_eq_one_iff h.pos false false _).trans Circle.phase_eq_zero_iff
  · simp [Circle.exp_pi_ne_one]

/-- Along the first sheet the level of the swap is that sheet inside the part, shifted. -/
theorem swapMap_eq_one_iff_snd {x : N} (hv : 2 * w < |phase g x|) :
    swapMap D T w δ x = 1 ↔ phase f x = δ ∧ sideLabel D.symm T x = true := by
  rw [swapMap, h.isGlued_swap.pick_snd h hv, sndValue]
  cases sideLabel D.symm T x
  · simp [Circle.exp_pi_ne_one]
  · simp only [if_true, and_true]
    exact (exp_swapExponent_eq_one_iff h.pos true true _).trans sub_eq_zero

/-- A point where the swap map is one is in the box or on one of the two kept sheets. -/
theorem swapMap_eq_one_cases {x : N} (hx : swapMap D T w δ x = 1) :
    x ∈ shiftBox f g r δ ∨
      (2 * w < |phase f x| ∧ |phase g x| ≤ 2 * w ∧ g x = 1 ∧ sideLabel D T x = false) ∨
      (|phase f x| ≤ 2 * w ∧ 2 * w < |phase g x| ∧ phase f x = δ ∧
        sideLabel D.symm T x = true) := by
  rcases IsGlued.cases (f := f) (g := g) h.pos h.lt h.abs_shift x with
    hb | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl hb
  · exact Or.inr (Or.inl ⟨hu, hv, (h.swapMap_eq_one_iff_fst hu).1 hx⟩)
  · exact Or.inr (Or.inr ⟨hu, hv, (h.swapMap_eq_one_iff_snd hv).1 hx⟩)
  · rw [swapMap, h.isGlued_swap.pick_off h hu hv] at hx
    exact absurd hx Circle.exp_pi_ne_one

variable (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
  (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))

include hf hg

/-- The swap map is smooth. -/
theorem contMDiff_swapMap :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (swapMap D T w δ y : ℂ) := fun x => by
  have hG := h.isGlued_swap
  rcases IsGlued.cases (f := f) (g := g) h.pos h.lt h.abs_shift x with
    hb | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hb' := h.shiftBox_subset hb
    refine (contMDiffAt_exp_profile (contDiff_swapExponent (w := w)
        (arcLabel D T false (D.foot x)) (arcLabel D T true (D.foot x)))
      ((Circle.contMDiffAt_phase hf (D.abs_lt_half hb'.1)).sub (contMDiffAt_const (c := δ)))
      (Circle.contMDiffAt_phase hg (D.abs_lt_half hb'.2))).congr_of_eventuallyEq ?_
    filter_upwards [IsGlued.eventually_pick_box h hb] with y hy
    exact congrArg Subtype.val hy.2.2.2
  · have hvr := h.abs_phase_lt_of_le hv
    cases hl : sideLabel D T x
    · refine (contMDiffAt_exp_profile (contDiff_swapExponent (w := w) false false)
        (contMDiffAt_const (c := (0 : ℝ)))
        (Circle.contMDiffAt_phase hg (D.abs_lt_half hvr))).congr_of_eventuallyEq ?_
      filter_upwards [hG.eventually_pick_fst h hu hvr] with y hy
      rw [swapMap, hy.2, hl]
      rfl
    · refine (contMDiffAt_const (c := (Circle.exp π : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hG.eventually_pick_fst h hu hvr] with y hy
      rw [swapMap, hy.2, hl]
      rfl
  · have hur := h.abs_phase_lt_of_le hu
    cases hl : sideLabel D.symm T x
    · refine (contMDiffAt_const (c := (Circle.exp π : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hG.eventually_pick_snd h hur hv] with y hy
      rw [swapMap, hy.2, hl]
      rfl
    · refine (contMDiffAt_exp_profile (contDiff_swapExponent (w := w) true true)
        ((Circle.contMDiffAt_phase hf (D.abs_lt_half hur)).sub (contMDiffAt_const (c := δ)))
        (contMDiffAt_const (c := (0 : ℝ)))).congr_of_eventuallyEq ?_
      filter_upwards [hG.eventually_pick_snd h hur hv] with y hy
      rw [swapMap, hy.2, hl]
      rfl
  · refine (contMDiffAt_const (c := (Circle.exp π : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hG.eventually_pick_off h hu hv] with y hy
    rw [swapMap, hy.2]

/-- The swap map is continuous. -/
theorem continuous_swapMap : Continuous (swapMap D T w δ) :=
  continuous_induced_rng.2 (h.contMDiff_swapMap hf hg).continuous

/-- In the box the speeds along a vector are those of the two phases. -/
theorem angularSpeed_swapMap_box {x : N} (hx : x ∈ shiftBox f g r δ)
    {L : ℝ × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivAt (swapExponent w (arcLabel D T false (D.foot x))
      (arcLabel D T true (D.foot x))) L (phase f x - δ, phase g x))
    (X : EuclideanSpace ℝ (Fin 3)) :
    angularSpeed (𝓡∂ 3) (swapMap D T w δ) x X =
      L (1, 0) * angularSpeed (𝓡∂ 3) f x X + L (0, 1) * angularSpeed (𝓡∂ 3) g x X := by
  have hb' := h.shiftBox_subset hx
  have hdf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (phase f) x :=
    (Circle.contMDiffAt_phase hf (D.abs_lt_half hb'.1)).mdifferentiableAt (by simp)
  have hdg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (phase g) x :=
    (Circle.contMDiffAt_phase hg (D.abs_lt_half hb'.2)).mdifferentiableAt (by simp)
  have hev : swapMap D T w δ =ᶠ[𝓝 x] fun y => Circle.exp (2 * π * swapExponent w
      (arcLabel D T false (D.foot x)) (arcLabel D T true (D.foot x))
      (phase f y - δ, phase g y)) := by
    filter_upwards [IsGlued.eventually_pick_box h hx] with y hy
    exact hy.2.2.2
  rw [angularSpeed_exp_profile hL (hdf.sub mdifferentiableAt_const) hdg hev]
  have e : realDifferential (𝓡∂ 3) (phase f - fun _ => δ) x X =
      realDifferential (𝓡∂ 3) (phase f) x X :=
    DFunLike.congr_fun ((hdf.hasMFDerivAt.sub (hasMFDerivAt_const δ x)).mfderiv.trans
      (sub_zero _)) X
  rw [e, Circle.realDifferential_phase hf (D.abs_lt_half hb'.1),
    Circle.realDifferential_phase hg (D.abs_lt_half hb'.2)]
  field_simp

/-- The swap crosses the first map transversally. -/
theorem isTransversePair_swapMap :
    Circle.IsTransversePair f ⟨swapMap D T w δ, h.continuous_swapMap hf hg⟩ := by
  have hwr : w < r / 8 := h.lt
  have hcross : ∀ x, f x = 1 → swapMap D T w δ x = 1 → x ∈ shiftBox f g r δ := fun x hfx hx => by
    have hu : phase f x = 0 := Circle.phase_eq_zero_iff.2 hfx
    rcases h.swapMap_eq_one_cases hx with hb | ⟨hu', -⟩ | ⟨-, -, hu', -⟩
    · exact hb
    · rw [hu, abs_zero] at hu'; linarith [h.pos]
    · exact absurd (hu'.symm.trans hu) h.shift_ne
  -- along the field of `g` the level moves at a positive speed at a crossing
  have hbox : ∀ x, x ∈ shiftBox f g r δ → swapMap D T w δ x = 1 →
      ∃ L : ℝ × ℝ →L[ℝ] ℝ, (∀ X, angularSpeed (𝓡∂ 3) (swapMap D T w δ) x X =
          L (1, 0) * angularSpeed (𝓡∂ 3) f x X + L (0, 1) * angularSpeed (𝓡∂ 3) g x X) ∧
        L (1, 0) ≤ 0 ∧ 0 < L (0, 1) - L (1, 0) ∧ (f x = 1 → 0 < L (0, 1)) := fun x hb hx => by
    have hc := (h.swapMap_eq_one_iff_box hb).1 hx
    obtain ⟨L, hL, h1, -, h3, h4, -⟩ := exists_hasFDerivAt_swapExponent h.pos _ _ hc
    refine ⟨L, fun X => h.angularSpeed_swapMap_box hf hg hb hL X, h1, h3, fun hfx => ?_⟩
    have hu : phase f x = 0 := Circle.phase_eq_zero_iff.2 hfx
    have hne : phase f x - δ ≠ 0 := by simpa [hu] using h.shift_ne
    cases hij : arcLabel D T false (D.foot x) && arcLabel D T true (D.foot x)
    · exact (h4 hij).resolve_left hne
    · simp only [Bool.and_eq_true] at hij
      rw [hij.1, hij.2] at hc
      exact absurd hc hne
  refine ⟨hf, h.contMDiff_swapMap hf hg, fun x hfx => ?_, fun x hx => ?_⟩
  · have hu : phase f x = 0 := Circle.phase_eq_zero_iff.2 hfx
    have h1 := D.left.speed_fst x (by rw [hu, abs_zero]; exact D.pos)
    by_cases hx : swapMap D T w δ x = 1
    · obtain ⟨L, hL, hle, -, hpos⟩ := hbox x (hcross x hfx hx) hx
      have hb' := h.shiftBox_subset (hcross x hfx hx)
      have h2 := D.left.speed_snd x hb'
      have h3 := D.right.speed_fst x hb'.2
      have h4 := D.right.speed_snd x ⟨hb'.2, hb'.1⟩
      refine ⟨D.left.field x + (-L (1, 0) / L (0, 1)) • D.right.field x,
        fun hb => by simp [D.left.tangent x hb, D.right.tangent x hb], ?_, fun _ => ?_⟩
      · rw [Circle.angularSpeed_add, Circle.angularSpeed_smul, h1, h4]
        norm_num
      · show angularSpeed (𝓡∂ 3) (swapMap D T w δ) x _ = 0
        rw [hL, Circle.angularSpeed_add, Circle.angularSpeed_smul, Circle.angularSpeed_add,
          Circle.angularSpeed_smul, h1, h2, h3, h4]
        field_simp [(hpos hfx).ne']
        ring
    · exact ⟨D.left.field x, D.left.tangent x, by rw [h1]; exact one_pos, fun e => absurd e hx⟩
  · change swapMap D T w δ x = 1 at hx
    rcases h.swapMap_eq_one_cases hx with hb | ⟨hu, hv, hgx, hl⟩ | ⟨hu, hv, huδ, hl⟩
    · obtain ⟨L, hL, hle, hsum, hpos⟩ := hbox x hb hx
      have hb' := h.shiftBox_subset hb
      have h1 := D.left.speed_fst x hb'.1
      have h2 := D.left.speed_snd x hb'
      have h3 := D.right.speed_fst x hb'.2
      have h4 := D.right.speed_snd x ⟨hb'.2, hb'.1⟩
      by_cases hfx : f x = 1
      · refine ⟨D.right.field x, D.right.tangent x, ?_, fun _ => h4⟩
        show 0 < angularSpeed (𝓡∂ 3) (swapMap D T w δ) x _
        rw [hL, h3, h4]
        linarith [hpos hfx]
      · refine ⟨(-1 : ℝ) • D.left.field x + D.right.field x,
          fun hb => by simp [D.left.tangent x hb, D.right.tangent x hb], ?_,
          fun e => absurd e hfx⟩
        show 0 < angularSpeed (𝓡∂ 3) (swapMap D T w δ) x _
        rw [hL, Circle.angularSpeed_add, Circle.angularSpeed_smul, Circle.angularSpeed_add,
          Circle.angularSpeed_smul, h1, h2, h3, h4]
        linarith
    · have hvr := h.abs_phase_lt_of_le hv
      have hev : swapMap D T w δ =ᶠ[𝓝 x]
          fun y => Circle.exp (2 * π * swapExponent w false false (0, phase g y)) := by
        filter_upwards [h.isGlued_swap.eventually_pick_fst h hu hvr] with y hy
        rw [swapMap, hy.2, hl]
        rfl
      obtain ⟨L, hL, -, -, -, -, hpos⟩ := exists_hasFDerivAt_swapExponent h.pos false false
        (show ((0 : ℝ), phase g x) ∈ swapCurve w false false from
          Circle.phase_eq_zero_iff.2 hgx)
      refine ⟨D.right.field x, D.right.tangent x, ?_, fun e => ?_⟩
      · show 0 < angularSpeed (𝓡∂ 3) (swapMap D T w δ) x _
        rw [angularSpeed_exp_profile hL mdifferentiableAt_const
          ((Circle.contMDiffAt_phase hg (D.abs_lt_half hvr)).mdifferentiableAt (by simp)) hev,
          Circle.realDifferential_phase hg (D.abs_lt_half hvr), D.right.speed_fst x hvr,
          realDifferential_const, mul_zero, mul_zero, zero_add]
        exact mul_pos (hpos rfl) (by positivity)
      · rw [Circle.phase_eq_zero_iff.2 e, abs_zero] at hu
        linarith [h.pos]
    · have hur := h.abs_phase_lt_of_le hu
      have hev : swapMap D T w δ =ᶠ[𝓝 x]
          fun y => Circle.exp (2 * π * swapExponent w true true (phase f y - δ, 0)) := by
        filter_upwards [h.isGlued_swap.eventually_pick_snd h hur hv] with y hy
        rw [swapMap, hy.2, hl]
        rfl
      obtain ⟨L, hL, hle, -, hsum, -, -⟩ := exists_hasFDerivAt_swapExponent h.pos true true
        (show (phase f x - δ, (0 : ℝ)) ∈ swapCurve w true true from sub_eq_zero.2 huδ)
      have hdf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (phase f) x :=
        (Circle.contMDiffAt_phase hf (D.abs_lt_half hur)).mdifferentiableAt (by simp)
      refine ⟨(-1 : ℝ) • D.left.field x, fun hb => by simp [D.left.tangent x hb], ?_, fun e => ?_⟩
      · show 0 < angularSpeed (𝓡∂ 3) (swapMap D T w δ) x _
        rw [angularSpeed_exp_profile hL (hdf.sub mdifferentiableAt_const)
          mdifferentiableAt_const hev]
        have e : ∀ X, realDifferential (𝓡∂ 3) (phase f - fun _ => δ) x X =
            realDifferential (𝓡∂ 3) (phase f) x X := fun X =>
          DFunLike.congr_fun ((hdf.hasMFDerivAt.sub (hasMFDerivAt_const δ x)).mfderiv.trans
            (sub_zero _)) X
        rw [e, Circle.realDifferential_phase hf (D.abs_lt_half hur), Circle.angularSpeed_smul,
          D.left.speed_fst x hur, realDifferential_const]
        have h0 : L (0, 1) = 0 :=
          (hL.comp_hasDerivAt (f := fun t : ℝ => (phase f x - δ, t)) 0
            ((hasDerivAt_const (0 : ℝ) _).prodMk (hasDerivAt_id 0))).unique
            (hasDerivAt_const (0 : ℝ) (swapExponent w true true (phase f x - δ, 0)))
        rw [h0]
        have hlt : L (1, 0) < 0 := by linarith
        field_simp
        linarith
      · exact absurd (huδ.symm.trans (Circle.phase_eq_zero_iff.2 e)) h.shift_ne

end IsPart

end Manifold3.JunkSwap

end
