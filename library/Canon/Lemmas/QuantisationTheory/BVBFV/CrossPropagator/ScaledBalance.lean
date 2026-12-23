/-
The balanced singular part of the cross propagator is small at the corner.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.MotionValue
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.PushedEdge
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.QuadrantTrace

/-!
# The balance of a scaled pair

Let a form on two feet and two heights be, where the first height is negative and the second
positive, the composite of two germs over the seam, the edge between the two points in both orders
and a further form.  On velocities which scale a small pair the composite and the edges tend to
their flat forms, whose sum is zero when the multiples balance.  So the form differs from the
further one by a remainder small at the corner.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.straightPair`: feet and heights as two points.
* `QuantisationTheory.BVBFV.CrossPropagator.rootVelocity`: a pair at the root of its size.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.flatCross_add_flatDirect_eq_zero`: the flat balance.
* `QuantisationTheory.BVBFV.CrossPropagator.exists_balanced_limit`: the uniform limit.
* `QuantisationTheory.BVBFV.CrossPropagator.isCrossSmallRemainder_of_balance`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Function Filter AngularForm
open scoped Topology ContDiff NNReal RealInnerProductSpace
open QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation (SquashedCoordinates IsCrossSmallRemainder)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

/-- Two feet and two heights as two points of straight coordinates. -/
def straightPair (n : ℕ) : SquashedCoordinates (n + 1) →L[ℝ] Coord (n + 2) × Coord (n + 2) :=
  let pv := ContinuousLinearMap.fst ℝ (Coord (n + 1) × Coord (n + 1)) (ℝ × ℝ)
  let ph := ContinuousLinearMap.snd ℝ (Coord (n + 1) × Coord (n + 1)) (ℝ × ℝ)
  (seamInclusion.comp ((ContinuousLinearMap.fst ℝ _ _).comp pv) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ph).smulRight normalVector).prod
    (seamInclusion.comp ((ContinuousLinearMap.snd ℝ _ _).comp pv) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ph).smulRight normalVector)

theorem straightPair_apply (z : SquashedCoordinates (n + 1)) :
    straightPair n z = (seamInclusion z.1.1 + z.2.1 • normalVector,
      seamInclusion z.1.2 + z.2.2 • normalVector) :=
  rfl

variable {g : Coord N → ℝ} {εg : ℝ} (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ εg)
  (hrad : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) {G : Coord (n + 2) → Coord N} {ν : Coord N}
  {U : Set (Coord (n + 2))} (hF : IsSeamChart G ν (heightForm (n + 1)) U)
  (hGh : ∀ y, G y = G (seamInclusion (horizontal y))) {c c' ε : ℝ} {z₀ : Coord (n + 1)}
  {χ : Coord (n + 1) → ℝ}
  {k₁ k₂ : SeamPair (n + 1) → SeamPair (n + 1) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {Φ Ψ : PolarVector (n + 1) → PolarVector (n + 1) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  (hM : IsCornerModel χ k₁ k₂ Φ Ψ (seamGermFlat g G ν c) (seamGermFlat g G ν c')
    (seamGermMotion G ν U) (seamGermShear G ν U) ε z₀)
  {cd cd' : Coord (n + 2) → ℝ}

include hg hε hrad hF hGh hM in
/-- **The flat balance**: over a seam point the composite of the two germs and the edges in the
two orders cancel when the multiples balance. -/
theorem flatCross_add_flatDirect_eq_zero {w : Coord (n + 1)} (hw : w ∈ closedBall z₀ (ε / 4))
    (hwU : seamInclusion w ∈ U) (hχ : χ w = 1)
    (hbal : 16 * c * c' * (∫ θ : Coord (n + 1), universalEdge g (imageDeriv G ν (seamInclusion w))
        (imageDeriv G ν (seamInclusion w) (normalVector + seamInclusion θ))
        fun i => (0, imageDeriv G ν (seamInclusion w) (seamInclusion (seamFrame i)))) * (-1) ^ n +
      (cd (seamInclusion w) + (-1) ^ n * cd' (seamInclusion w)) = 0)
    {yA yB : Coord (n + 2)} (hA0 : 0 < yA 0) (hB0 : 0 < yB 0) (lam : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → Coord (n + 1) × Coord (n + 2) × Coord (n + 2)) :
    flatCross χ Φ Ψ w yA yB lam v +
      flatDirect (imageDeriv G ν) (fderiv ℝ (fderiv ℝ G)) (fieldPolar g U cd (imageDeriv G ν))
        (seamInclusion w) (mirror yA) yB
        (fun i => (seamInclusion (v i).1, mirror (v i).2.1, (v i).2.2)) +
      flatDirect (imageDeriv G ν) (fderiv ℝ (fderiv ℝ G)) (fieldPolar g U cd' (imageDeriv G ν))
        (seamInclusion w) yB (mirror yA)
        (fun i => (seamInclusion (v i).1, (v i).2.2, mirror (v i).2.1)) = 0 := by
  set A := imageDeriv G ν (seamInclusion w) with hAdef
  have hA : A ∈ immersive := hF.immersive _ hwU
  have horth : ∀ a, a 0 = 0 → ⟪A a, A normalVector⟫ = 0 := fun a ha => by
    have h0 : A normalVector = ν := by
      have h := fderiv_normalVector hF hGh (x := seamInclusion w) (by simpa using hwU)
      simp [hAdef, imageDeriv, seamDeriv, h, heightForm]
    rw [h0, real_inner_comm, hF.inner_seamDeriv hwU]
    exact ha
  set π : Coord (n + 1) → NormalMotions n N := fun b => seamGermMotion G ν U w b
  set Γ := germShear G ν w
  have hΓ0 : ∀ θ b, mirror (Γ θ b) = Γ θ b := fun θ b =>
    mirror_eq_self (germShear_mirror hF hGh hwU θ b).1
  have hne : mirror yA ≠ yB := fun h => by
    have h' := congrArg (fun x : Coord (n + 2) => x 0) h
    simp only [mirror_zero] at h'
    linarith
  set η : Fin (n + 1) → NormalMotions n N × Coord (n + 2) := fun i =>
    (π (v i).1, (v i).2.2 + Γ yB (v i).1 - mirror ((v i).2.1 + Γ yA (v i).1))
  set E := universalEdge g A (A (yB - mirror yA)) fun i => ((η i).1, A (η i).2)
  set I := ∫ θ : Coord (n + 1), universalEdge g A (A (normalVector + seamInclusion θ))
    fun i => (0, A (seamInclusion (seamFrame i)))
  have hcomp : flatCross χ Φ Ψ w yA yB lam v = 16 * c * c' * I * E := by
    rw [flatCross_eq_flatValue (hM.face _ hw).toIsFlatKernel (hM.face' _ hw).toIsFlatKernel
      (hM.flat _ hw) (hM.flat' _ hw) (hM.horizontal_shear _) (fun _ _ => rfl) χ hA0 hB0, hχ,
      one_mul]
    refine Eq.trans ?_ (flatValue_germFlat_motion hg hε hrad hA horth c c' (v := (yA, yB)) hA0 hB0
      (fun i => (π (v i).1, ((v i).2.1 + Γ yA (v i).1, (v i).2.2 + Γ yB (v i).1)))
      fun i z _ => seamGermMotion_apply_zero hF hwU _ z)
    simp only [seamGermShear, if_pos hwU]
    rfl
  have hedge : flatDirect (imageDeriv G ν) (fderiv ℝ (fderiv ℝ G))
      (fieldPolar g U cd (imageDeriv G ν)) (seamInclusion w) (mirror yA) yB
      (fun i => (seamInclusion (v i).1, mirror (v i).2.1, (v i).2.2)) =
        cd (seamInclusion w) * ((-1) ^ n * E) := by
    refine (hF.flatDirect_eq hg hε hwU hne _).trans (congrArg _ ?_)
    refine Eq.trans ?_ ((universalEdge_neg_motion hg hε hrad hA (mirror yA - yB)
      fun i => ((η i).1, -(η i).2)).trans ?_)
    · refine congrArg _ (funext fun i => Prod.ext rfl (congrArg A ?_))
      show mirror (v i).2.1 - (v i).2.2 + Γ (mirror yA - yB) (v i).1 = -(η i).2
      simp only [η, map_add, hΓ0, map_sub, sub_apply,
        (germShear_mirror hF hGh hwU yA (v i).1).2, Γ]
      abel
    · simp only [neg_sub, neg_neg, E]
  have hedge' : flatDirect (imageDeriv G ν) (fderiv ℝ (fderiv ℝ G))
      (fieldPolar g U cd' (imageDeriv G ν)) (seamInclusion w) yB (mirror yA)
      (fun i => (seamInclusion (v i).1, (v i).2.2, mirror (v i).2.1)) =
        cd' (seamInclusion w) * E := by
    refine (hF.flatDirect_eq hg hε hwU hne.symm _).trans (congrArg _ ?_)
    refine congrArg _ (funext fun i => Prod.ext rfl (congrArg A ?_))
    show (v i).2.2 - mirror (v i).2.1 + Γ (yB - mirror yA) (v i).1 = (η i).2
    simp only [η, map_add, hΓ0, map_sub, sub_apply,
      (germShear_mirror hF hGh hwU yA (v i).1).2, Γ]
    abel
  have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [hcomp, hedge, hedge']
  linear_combination ((-1) ^ n * E) * hbal -
    (16 * c * c' * I * E + cd' (seamInclusion w) * E) * hs

include hg hε hrad hF hGh hM in
/-- **Balanced, the composite and the edges tend to zero together**, uniformly on bounded pairs
and the velocities scaling them. -/
theorem exists_balanced_limit (hone : ∀ θ ∈ closedBall z₀ (ε / 8), χ θ = 1)
    (hcd : ContinuousOn cd U) (hcd' : ContinuousOn cd' U) {s : Set (Coord (n + 2))}
    (hs : IsCompact s) (hsv : Convex ℝ s) (hsU : s ⊆ U)
    (hbal : ∀ b ∈ closedBall z₀ (ε / 8), seamInclusion b ∈ U →
      16 * c * c' * (∫ θ : Coord (n + 1), universalEdge g (imageDeriv G ν (seamInclusion b))
        (imageDeriv G ν (seamInclusion b) (normalVector + seamInclusion θ))
        fun i => (0, imageDeriv G ν (seamInclusion b) (seamInclusion (seamFrame i)))) * (-1) ^ n +
      (cd (seamInclusion b) + (-1) ^ n * cd' (seamInclusion b)) = 0)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ (κ : ℝ → ℝ) (r₁ : ℝ), 0 < r₁ ∧ Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ w ∈ closedBall z₀ (ε / 8), seamInclusion w ∈ s →
        ∀ yA yB : Coord (n + 2), 0 < yA 0 → 0 < yB 0 → ‖yA‖ ≤ R → ‖yB‖ ≤ R →
        ∀ v : Fin (n + 1) → Coord (n + 1) × Coord (n + 2) × Coord (n + 2),
          (∀ i, ∃ lam, 0 ≤ lam ∧ IsPairScaled C yA yB lam (v i)) →
        ∀ r ∈ Ioc (0 : ℝ) r₁, seamInclusion w + r • mirror yA ∈ s →
          seamInclusion w + r • yB ∈ s →
          |(∫ θ, χ θ * physicalProduct k₁ k₂ (seamInclusion w + r • yA) (seamInclusion w + r • yB)
              θ fun i => (seamInclusion (v i).1 + r • (v i).2.1,
                seamInclusion (v i).1 + r • (v i).2.2)) +
            scaledDirect (seamMap G ν (heightForm (n + 1))) (imageDeriv G ν)
              (fieldAngular g U cd (imageDeriv G ν)) 1 0 (seamInclusion w + r • mirror yA)
              (seamInclusion w + r • yB) (fun i => (0, seamInclusion (v i).1 + r • mirror (v i).2.1,
                seamInclusion (v i).1 + r • (v i).2.2)) +
            scaledDirect (seamMap G ν (heightForm (n + 1))) (imageDeriv G ν)
              (fieldAngular g U cd' (imageDeriv G ν)) 1 0 (seamInclusion w + r • yB)
              (seamInclusion w + r • mirror yA) (fun i => (0, seamInclusion (v i).1 + r • (v i).2.2,
                seamInclusion (v i).1 + r • mirror (v i).2.1))| ≤ κ r := by
  obtain ⟨c₀, hc₀, hlow⟩ := hF.exists_direct_lower hs hsU
  obtain ⟨L₁, hΦ⟩ := hM.polar
  obtain ⟨L₂, hΨ⟩ := hM.polar'
  obtain ⟨Kχ, hχ⟩ := hM.lipschitz
  obtain ⟨_, κ, r₁, hr₁, hκ, hcross⟩ := exists_scaledPair_limit hΦ hΨ hM.law hM.law'
    (Nat.succ_pos n) hM.pos hχ hM.support hC hR
  obtain ⟨C₂, hC₂, htame⟩ := exists_isDirectTame_readOrder (n := n + 1) false C R
  obtain ⟨C₃, hC₃, htame'⟩ := exists_isDirectTame_readOrder (n := n + 1) true C R
  obtain ⟨_, κ', r₂, hr₂, hκ', hdir⟩ := (hF.isPairModel_direct hg hε hcd hsv hs
    hsU).exists_direct_limit hc₀ hlow hC₂ hR
  obtain ⟨_, κ'', r₃, hr₃, hκ'', hdir'⟩ := (hF.isPairModel_direct hg hε hcd' hsv hs
    hsU).exists_direct_limit hc₀ hlow hC₃ hR
  refine ⟨fun r => κ r + κ' r + κ'' r, min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃),
    by simpa using (hκ.add hκ').add hκ'', fun w hw hws yA yB hA hB hnA hnB v hv r hr hmA hmB => ?_⟩
  choose lam hlam hscaled using hv
  have hflat := flatCross_add_flatDirect_eq_zero hg hε hrad hF hGh hM
    (closedBall_subset_closedBall (by linarith [hM.pos]) hw) (hsU hws) (hone w hw)
    (hbal w hw (hsU hws)) hA hB lam v
  have hc1 := ((hcross w hw yA yB hA hB hnA hnB lam v hscaled).2) r
    ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have key : ∀ o, ((readOrder o (yA, yB)).1 = cond o yB (mirror yA) ∧
      (readOrder o (yA, yB)).2 = cond o (mirror yA) yB) ∧
      ∀ x : Coord (n + 2) × Coord (n + 2),
        readOrder o x = cond o (x.2, mirror x.1) (mirror x.1, x.2) := fun o => by
    cases o <;> simp [readOrder, mirrorFst, Prod.map]
  have hne : mirror yA ≠ yB := by
    simpa [(key false).2] using (readOrder_properties false (yA, yB)).2.1 hA hB
  have hd1 := ((hdir _ hws (mirror yA) yB (by rwa [norm_mirror]) hnB hne
    (fun i => (seamInclusion (v i).1, mirror (v i).2.1, (v i).2.2)) fun i => by
      simpa [(key false).2] using htame (yA, yB) hA hB hnA hnB _ (hlam i) _ _ (hscaled i)).2) r
    ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ hmA hmB
  have hd2 := ((hdir' _ hws yB (mirror yA) hnB (by rwa [norm_mirror]) hne.symm
    (fun i => (seamInclusion (v i).1, (v i).2.2, mirror (v i).2.1)) fun i => by
      simpa [(key true).2] using htame' (yA, yB) hA hB hnA hnB _ (hlam i) _ _ (hscaled i)).2) r
    ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ hmB hmA
  rw [← scaledDirect_one] at hd1 hd2
  rw [abs_le] at hc1 hd1 hd2 ⊢
  constructor <;> linarith

/-- A velocity of two feet and two heights, seen at the square root of the size of the pair. -/
def rootVelocity (r : ℝ) (x : SquashedCoordinates (n + 1)) :
    Coord (n + 1) × Coord (n + 2) × Coord (n + 2) :=
  (x.1.2, r⁻¹ • (seamInclusion (x.1.1 - x.1.2) + (-x.2.1) • normalVector),
    r⁻¹ • (x.2.2 • normalVector))

theorem straightPair_rootVelocity {r : ℝ} (hr : r ≠ 0) (x : SquashedCoordinates (n + 1)) :
    straightPair n x = (seamInclusion (rootVelocity r x).1 + r • mirror (rootVelocity r x).2.1,
      seamInclusion (rootVelocity r x).1 + r • (rootVelocity r x).2.2) := by
  have hneg : mirror (normalVector : Coord (n + 2)) = -normalVector := by
    ext i; induction i using Fin.cases <;> simp
  simp only [straightPair_apply, rootVelocity, map_add, map_smul, map_sub,
    mirror_eq_self (seamInclusion_zero _), hneg, smul_inv_smul₀ hr]
  refine Prod.ext ?_ rfl
  module

/-- At the square root of its size a pair has norm at most that root, and its velocities scaling
it by nonnegative multiples are bounded. -/
theorem rootVelocity_bounds {p : Coord (n + 1) × Coord (n + 1)} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hρ : r * r = ‖p.1 - p.2‖ + ‖((a, b, 0) : ℝ × ℝ × ℝ)‖) :
    (‖(rootVelocity r (p, (a, b))).2.1‖ ≤ r ∧ ‖(rootVelocity r (p, (a, b))).2.2‖ ≤ r) ∧
    ∀ {C lam : ℝ} {x : SquashedCoordinates (n + 1)}, 0 ≤ lam → ‖x.1‖ ≤ C → lam * r ≤ C →
      ‖x.1.1 - x.1.2 - lam • (p.1 - p.2)‖ ≤ C * (r * r) → |x.2.1 - lam * a| ≤ C * (r * r) →
      |x.2.2 - lam * b| ≤ C * (r * r) →
        IsPairScaled (2 * C) (rootVelocity r (p, (a, b))).2.1 (rootVelocity r (p, (a, b))).2.2 lam
          (rootVelocity r x) := by
  have habn : ‖((a, b, 0) : ℝ × ℝ × ℝ)‖ = max (-a) b := by
    simp [Prod.norm_def, Real.norm_eq_abs, abs_of_neg ha, abs_of_pos hb, hb.le]
  rw [habn] at hρ
  have hd := norm_nonneg (p.1 - p.2)
  have hma := le_max_left (-a) b
  have hmb := le_max_right (-a) b
  have hm' : max (-a) b ≤ -a + b := max_le (by linarith) (by linarith)
  set yA := (rootVelocity r (p, (a, b))).2.1 with hyA
  set yB := (rootVelocity r (p, (a, b))).2.2 with hyB
  have hhor : horizontal yA - horizontal yB = r⁻¹ • (p.1 - p.2) := by
    simp [hyA, hyB, rootVelocity]
  have hA0 : yA 0 = r⁻¹ * -a := by simp [hyA, rootVelocity]
  have hB0 : yB 0 = r⁻¹ * b := by simp [hyB, rootVelocity]
  have hinv := (inv_pos.2 hr).le
  have hsize : r * pairSize yA yB = max ‖p.1 - p.2‖ (-a + b) := by
    rw [pairSize, hhor, hA0, hB0, norm_smul, Real.norm_of_nonneg hinv, ← mul_add,
      ← mul_max_of_nonneg _ _ hinv, mul_inv_cancel_left₀ hr.ne']
  have hlow : r * r ≤ 2 * (r * pairSize yA yB) := by
    rw [hsize, hρ]
    linarith [le_max_left ‖p.1 - p.2‖ (-a + b), le_max_right ‖p.1 - p.2‖ (-a + b)]
  have hup : r * pairSize yA yB ≤ 2 * (r * r) := by
    rw [hsize, hρ]
    exact max_le (by linarith) (by linarith)
  refine ⟨⟨?_, ?_⟩, fun {C lam x} hlam hx hlr hxd hxa hxb => ?_⟩
  · rw [hyA, rootVelocity, norm_smul, Real.norm_of_nonneg hinv, inv_mul_le_iff₀ hr, hρ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_seamInclusion, norm_smul, norm_normalVector, mul_one,
      Real.norm_of_nonneg (neg_pos.2 ha).le]
    linarith
  · rw [hyB, rootVelocity, norm_smul, Real.norm_of_nonneg hinv, inv_mul_le_iff₀ hr, hρ, norm_smul,
      norm_normalVector, mul_one, Real.norm_of_nonneg hb.le]
    linarith
  have hC : 0 ≤ C := (norm_nonneg _).trans hx
  have hCr : C * (r * r) ≤ r * (2 * C * pairSize yA yB) := by
    nlinarith [mul_le_mul_of_nonneg_left hlow hC]
  refine ⟨(norm_snd_le x.1).trans (hx.trans (by linarith)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [rootVelocity, norm_smul, norm_smul, norm_normalVector, mul_one, Real.norm_eq_abs x.2.2,
      Real.norm_of_nonneg hinv, inv_mul_le_iff₀ hr]
    calc |x.2.2| ≤ |x.2.2 - lam * b| + lam * b := by
          simpa [abs_of_nonneg (mul_nonneg hlam hb.le)] using
            abs_add_le (x.2.2 - lam * b) (lam * b)
      _ ≤ C * (r * r) + lam * (r * r) :=
          add_le_add hxb (mul_le_mul_of_nonneg_left (by linarith) hlam)
      _ ≤ r * (2 * C) := by
          nlinarith [mul_le_mul_of_nonneg_left hr1 (mul_nonneg hC hr.le),
            mul_le_mul_of_nonneg_left hlr hr.le]
  · rw [abs_of_nonneg hlam]
    refine le_of_mul_le_mul_left (a := r) ?_ hr
    nlinarith [mul_le_mul_of_nonneg_left hup hlam, mul_le_mul_of_nonneg_left hlr hr.le]
  · rw [show horizontal (rootVelocity r x).2.1 - horizontal (rootVelocity r x).2.2 -
        lam • (horizontal yA - horizontal yB) =
        r⁻¹ • (x.1.1 - x.1.2 - lam • (p.1 - p.2)) by
      rw [hhor]
      simp only [rootVelocity, map_add, map_smul, horizontal_seamInclusion,
        horizontal_normalVector, smul_zero, add_zero, sub_zero]
      module, norm_smul, Real.norm_of_nonneg hinv, inv_mul_le_iff₀ hr]
    exact hxd.trans hCr
  · rw [show (rootVelocity r x).2.1 0 - lam * yA 0 = r⁻¹ * -(x.2.1 - lam * a) by
      rw [hA0]; simp [rootVelocity]; ring, abs_mul, abs_neg, abs_of_nonneg hinv,
      inv_mul_le_iff₀ hr]
    exact hxa.trans hCr
  · rw [show (rootVelocity r x).2.2 0 - lam * yB 0 = r⁻¹ * (x.2.2 - lam * b) by
      rw [hB0]; simp [rootVelocity]; ring, abs_mul, abs_of_nonneg hinv, inv_mul_le_iff₀ hr]
    exact hxb.trans hCr

include hg hε hrad hF hGh hM in
/-- **The balanced singular part is small at the corner**: where the form is the composite of two
germs, two edges and a further form, it differs from the further one by a remainder small at the
corner. -/
theorem isCrossSmallRemainder_of_balance (hone : ∀ θ ∈ closedBall z₀ (ε / 8), χ θ = 1)
    (hcd : ContinuousOn cd U) (hcd' : ContinuousOn cd' U) {r₀ : ℝ} (hr₀ε : r₀ ≤ ε / 16)
    (hr₀U : closedBall (seamInclusion z₀) (4 * r₀) ⊆ U)
    (hbal : ∀ b ∈ closedBall z₀ (ε / 8), seamInclusion b ∈ U →
      16 * c * c' * (∫ θ : Coord (n + 1), universalEdge g (imageDeriv G ν (seamInclusion b))
        (imageDeriv G ν (seamInclusion b) (normalVector + seamInclusion θ))
        fun i => (0, imageDeriv G ν (seamInclusion b) (seamInclusion (seamFrame i)))) * (-1) ^ n +
      (cd (seamInclusion b) + (-1) ^ n * cd' (seamInclusion b)) = 0)
    {f g₃ : SquashedCoordinates (n + 1) →
      (SquashedCoordinates (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hf : ∀ z ∈ closedBall (((z₀, z₀), 0) : SquashedCoordinates (n + 1)) r₀, z.2.1 < 0 →
      0 < z.2.2 → ∀ u, f z u =
        (∫ θ, χ θ * physicalProduct k₁ k₂ (mirrorFst (straightPair n z)).1
          (mirrorFst (straightPair n z)).2 θ fun i => mirrorFst (straightPair n (u i))) +
        scaledDirect (seamMap G ν (heightForm (n + 1))) (imageDeriv G ν)
            (fieldAngular g U cd (imageDeriv G ν)) 1 0 (straightPair n z).1 (straightPair n z).2
            (fun i => (0, straightPair n (u i))) +
          scaledDirect (seamMap G ν (heightForm (n + 1))) (imageDeriv G ν)
            (fieldAngular g U cd' (imageDeriv G ν)) 1 0 (straightPair n z).2 (straightPair n z).1
            (fun i => (0, (straightPair n (u i)).swap)) + g₃ z u) :
    IsCrossSmallRemainder (closedBall ((z₀, z₀), 0) r₀) f g₃ := by
  intro C e he
  obtain ⟨κ, r₁, hr₁, hκ, hlim⟩ := exists_balanced_limit hg hε hrad hF hGh hM hone hcd hcd'
    (isCompact_closedBall _ _) (convex_closedBall _ _) hr₀U hbal (C := 2 * |C|) (R := 1)
    (by positivity) zero_le_one
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (inter_mem (Ioc_mem_nhdsGT (lt_min hr₁ one_pos)) (hκ.eventually (Iic_mem_nhds he)))
  refine ⟨η ^ 2, pow_pos hη 2, fun p a b hz ha hb hρ u hu => ?_⟩
  set ρ := ‖p.1 - p.2‖ + ‖((a, b, 0) : ℝ × ℝ × ℝ)‖
  have hρ0 : 0 < ρ := add_pos_of_nonneg_of_pos (norm_nonneg _) (lt_of_lt_of_le (abs_pos.2 ha.ne)
    ((Real.norm_eq_abs a).symm.le.trans (norm_fst_le ((a, b, 0) : ℝ × ℝ × ℝ))))
  set r := √ρ
  have hr0 : 0 < r := Real.sqrt_pos.2 hρ0
  have hrr : r * r = ρ := Real.mul_self_sqrt hρ0.le
  obtain ⟨⟨-, hr⟩, hκr⟩ := hηs ⟨hr0, Real.sqrt_le_iff.2 ⟨hη.le, hρ⟩⟩
  obtain ⟨hr₁', hr1⟩ := le_min_iff.1 hr
  -- velocities scaling the pair by nonnegative multiples
  choose hu1 lam hlam hud huh using hu
  set sg : Fin (n + 1) → ℝ := fun i => if lam i < 0 then -1 else 1
  have hsg : ∀ i, |sg i| = 1 ∧ sg i * lam i = |lam i| := fun i => by
    simp only [sg]
    split_ifs with h
    · simp [abs_of_neg h]
    · simp [abs_of_nonneg (not_lt.1 h)]
  have habs : |f (p, (a, b)) u - g₃ (p, (a, b)) u| =
      |f (p, (a, b)) (fun i => sg i • u i) - g₃ (p, (a, b)) fun i => sg i • u i| := by
    rw [← ContinuousAlternatingMap.sub_apply, ← ContinuousAlternatingMap.sub_apply,
      show (f (p, (a, b)) - g₃ (p, (a, b))) (fun i => sg i • u i) =
        (∏ i, sg i) • (f (p, (a, b)) - g₃ (p, (a, b))) u from
        (f (p, (a, b)) - g₃ (p, (a, b))).toMultilinearMap.map_smul_univ sg u, smul_eq_mul,
      abs_mul, Finset.abs_prod, Finset.prod_congr rfl fun i _ => (hsg i).1, Finset.prod_const_one,
      one_mul]
  obtain ⟨⟨hnA, hnB⟩, hscaled⟩ := rootVelocity_bounds ha hb hr0 hr1 hrr
  have hC : C ≤ |C| := le_abs_self C
  have hv : ∀ i, ∃ μ, 0 ≤ μ ∧ IsPairScaled (2 * |C|) (rootVelocity r (p, (a, b))).2.1
      (rootVelocity r (p, (a, b))).2.2 μ (rootVelocity r (sg i • u i)) := fun i => by
    have hsmul : ∀ x : ℝ, |sg i * x| = |x| := fun x => by rw [abs_mul, (hsg i).1, one_mul]
    obtain ⟨hα, hβ⟩ : |(u i).2.1 - lam i * a| ≤ C * ρ ∧ |(u i).2.2 - lam i * b| ≤ C * ρ :=
      ⟨(norm_fst_le _).trans (huh i), (norm_fst_le _).trans ((norm_snd_le _).trans (huh i))⟩
    have hCr : C * ρ ≤ |C| * (r * r) := by
      rw [hrr]
      exact mul_le_mul_of_nonneg_right hC hρ0.le
    refine ⟨|lam i|, abs_nonneg _, hscaled (abs_nonneg _) ?_ ((hlam i).trans hC) ?_ ?_ ?_⟩
    · rw [Prod.smul_fst, norm_smul, Real.norm_eq_abs, (hsg i).1, one_mul]
      exact (hu1 i).trans hC
    · rw [← (hsg i).2, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, mul_smul, ← smul_sub,
        ← smul_sub, norm_smul, Real.norm_eq_abs, (hsg i).1, one_mul]
      exact (hud i).trans hCr
    · rw [← (hsg i).2, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_assoc, ← mul_sub, hsmul]
      exact hα.trans hCr
    · rw [← (hsg i).2, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_assoc, ← mul_sub, hsmul]
      exact hβ.trans hCr
  obtain ⟨⟨hp1, hp2⟩, hha, hhb⟩ :
      (dist p.1 z₀ ≤ r₀ ∧ dist p.2 z₀ ≤ r₀) ∧ |a| ≤ r₀ ∧ |b| ≤ r₀ := by
    simpa [mem_closedBall, Prod.dist_eq, and_assoc] using hz
  have hmem : ∀ {q : Coord (n + 1)} {t : ℝ}, dist q z₀ ≤ r₀ → |t| ≤ r₀ →
      seamInclusion q + t • normalVector ∈ closedBall (seamInclusion z₀) (4 * r₀) :=
    fun {q t} hq ht => by
      rw [mem_closedBall, dist_eq_norm, add_sub_right_comm, ← map_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_seamInclusion, norm_smul, norm_normalVector, mul_one, ← dist_eq_norm,
        Real.norm_eq_abs]
      linarith [dist_nonneg (x := q) (y := z₀)]
  have hpt := straightPair_rootVelocity hr0.ne' (p, (a, b))
  have hmA : seamInclusion p.2 + r • mirror (rootVelocity r (p, (a, b))).2.1 =
      seamInclusion p.1 + a • normalVector := (congrArg Prod.fst hpt).symm
  have hmB : seamInclusion p.2 + r • (rootVelocity r (p, (a, b))).2.2 =
      seamInclusion p.2 + b • normalVector := (congrArg Prod.snd hpt).symm
  have hA0 : 0 < (rootVelocity r (p, (a, b))).2.1 0 := by
    simpa [rootVelocity] using mul_pos (inv_pos.2 hr0) (neg_pos.2 ha)
  have hB0 : 0 < (rootVelocity r (p, (a, b))).2.2 0 := by
    simpa [rootVelocity] using mul_pos (inv_pos.2 hr0) hb
  have key := hlim p.2 (mem_closedBall.2 (hp2.trans (by linarith [hM.pos])))
    (by simpa using hmem (t := 0) hp2 (by simpa using dist_nonneg.trans hp2)) _ _ hA0 hB0
    (hnA.trans hr1) (hnB.trans hr1) _ hv r ⟨hr0, hr₁'⟩
    (by rw [hmA]; exact hmem hp1 hha) (by rw [hmB]; exact hmem hp2 hhb)
  have hm : ∀ x : SquashedCoordinates (n + 1), mirrorFst (straightPair n x) =
      (seamInclusion (rootVelocity r x).1 + r • (rootVelocity r x).2.1,
        seamInclusion (rootVelocity r x).1 + r • (rootVelocity r x).2.2) := fun x => by
    simp [straightPair_rootVelocity hr0.ne' x, mirrorFst, Prod.map, mirror_mirror,
      mirror_eq_self (seamInclusion_zero _)]
  rw [habs, hf _ hz ha hb, add_sub_cancel_right]
  simp only [hm]
  simp only [straightPair_rootVelocity hr0.ne', Prod.swap]
  exact key.trans hκr

end QuantisationTheory.BVBFV.CrossPropagator

end
