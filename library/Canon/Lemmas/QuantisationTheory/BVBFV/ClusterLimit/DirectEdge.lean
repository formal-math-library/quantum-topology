/-
The edge between the images of two points of a shrinking cluster, without heights.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ClusterFactors
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FactorKernel

/-!
# The direct edge of a shrinking cluster

The direct edge is a form in the difference of the images of two points, pulled back to pairs.  On
velocities which scale the separation up to a bounded multiple of itself it is bounded at two
points `w + r a`, `w + r b` and tends uniformly to a flat form, which is homogeneous.  For the
angular form of an immersion in straightened coordinates at a seam the flat form is the factor
without heights on a pair, after the motions of the normal vectors and the shear of the seam.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.scaledDirect`, `flatDirect`: the form at a radius, and flat.
* `QuantisationTheory.BVBFV.ClusterLimit.IsDirectTame`: velocities which scale a separation.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsPairModel.exists_direct_limit`
* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart.isPairModel_direct`
* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart.isPairPart_flatDirect`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter AngularForm
open scoped ContDiff Topology RealInnerProductSpace
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ} {G : E → F} {G' : E → E →L[ℝ] F} {G'' : E → E →L[ℝ] E →L[ℝ] F}
  {Pj : E → F →L[ℝ] F} {θ : E × F → (E × F) [⋀^Fin k]→L[ℝ] ℝ}
  {Θ : ℝ × (E × F) → (ℝ × (E × F)) [⋀^Fin k]→L[ℝ] ℝ} {s : Set E}

/-- The direct form at radius `r` on a pair. -/
def scaledDirect (G : E → F) (G' : E → E →L[ℝ] F) (θ : E × F → (E × F) [⋀^Fin k]→L[ℝ] ℝ)
    (r : ℝ) (w ya yb : E) : (E × E × E) [⋀^Fin k]→L[ℝ] ℝ :=
  let p₀ := ContinuousLinearMap.fst ℝ E (E × E)
  let pa := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let pb := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  (θ (w + r • yb, G (w + r • ya) - G (w + r • yb))).compContinuousLinearMap
    ((p₀ + r • pb).prod ((G' (w + r • ya)).comp (p₀ + r • pa) -
      (G' (w + r • yb)).comp (p₀ + r • pb)))

theorem scaledDirect_apply (r : ℝ) (w ya yb : E) (v : Fin k → E × E × E) :
    scaledDirect G G' θ r w ya yb v =
      θ (w + r • yb, G (w + r • ya) - G (w + r • yb)) fun i =>
        ((v i).1 + r • (v i).2.2, G' (w + r • ya) ((v i).1 + r • (v i).2.1) -
          G' (w + r • yb) ((v i).1 + r • (v i).2.2)) :=
  rfl

/-- The flat direct form on a pair. -/
def flatDirect (G' : E → E →L[ℝ] F) (G'' : E → E →L[ℝ] E →L[ℝ] F)
    (Θ : ℝ × (E × F) → (ℝ × (E × F)) [⋀^Fin k]→L[ℝ] ℝ) (w ya yb : E) :
    (E × E × E) [⋀^Fin k]→L[ℝ] ℝ :=
  let p₀ := ContinuousLinearMap.fst ℝ E (E × E)
  let pa := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let pb := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let m := ‖ya - yb‖
  (Θ (0, (w, m⁻¹ • G' w (ya - yb)))).compContinuousLinearMap
    ((0 : E × E × E →L[ℝ] ℝ).prod
      (p₀.prod (m⁻¹ • ((G'' w (ya - yb)).comp p₀ + (G' w).comp (pa - pb)))))

theorem flatDirect_apply (w ya yb : E) (v : Fin k → E × E × E) :
    flatDirect G' G'' Θ w ya yb v =
      Θ (0, (w, ‖ya - yb‖⁻¹ • G' w (ya - yb))) fun i => (0, ((v i).1,
        ‖ya - yb‖⁻¹ • (G'' w (ya - yb) (v i).1 + G' w ((v i).2.1 - (v i).2.2)))) :=
  rfl

/-- A velocity of base and relative positions which scales the separation up to `C` times
itself. -/
def IsDirectTame (C : ℝ) (ya yb : E) (v : E × E × E) : Prop :=
  ‖v.1‖ ≤ C ∧ ‖v.2.2‖ ≤ C ∧ ∃ lam : ℝ, 0 ≤ lam ∧ lam * ‖ya - yb‖ ≤ C ∧
    ‖v.2.1 - v.2.2 - lam • (ya - yb)‖ ≤ C * ‖ya - yb‖

/-- **The flat direct form is homogeneous**, radial velocities scaling with the positions. -/
theorem flatDirect_smul {c : ℝ} (hc : 0 < c) (w ya yb : E) (v : Fin k → E × E × E) :
    flatDirect G' G'' Θ w (c • ya) (c • yb) (fun i => ((v i).1, c • (v i).2.1, c • (v i).2.2)) =
      flatDirect G' G'' Θ w ya yb v := by
  have key : ∀ x : F, (c * ‖ya - yb‖)⁻¹ • c • x = ‖ya - yb‖⁻¹ • x := fun x => by
    rw [smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  simp only [flatDirect_apply, ← smul_sub, map_smul, norm_smul, Real.norm_of_nonneg hc.le,
    FunLike.coe_smul, Pi.smul_apply, ← smul_add, key]

/-- **The flat direct form is continuous** off the diagonal. -/
theorem IsPairModel.continuousOn_flatDirect (h : IsPairModel G G' G'' Pj θ Θ s)
    (hlow : ∀ w ∈ s, ∀ d, d ≠ 0 → Pj w (G' w d) ≠ 0) (v : Fin k → E × E × E) :
    ContinuousOn (fun p : E × E × E => flatDirect G' G'' Θ p.1 p.2.1 p.2.2 v)
      {p | p.1 ∈ s ∧ p.2.1 ≠ p.2.2} := by
  set T := {p : E × E × E | p.1 ∈ s ∧ p.2.1 ≠ p.2.2}
  have hG' : ContinuousOn (fun p : E × E × E => G' p.1) T := ContinuousOn.comp
    (g := G') (t := s) (fun x hx => (h.hasFDeriv' x hx).continuousWithinAt)
    continuous_fst.continuousOn fun p hp => hp.1
  have hG'' : ContinuousOn (fun p : E × E × E => G'' p.1) T :=
    h.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1
  have hd : ContinuousOn (fun p : E × E × E => p.2.1 - p.2.2) T := by fun_prop
  have hn : ContinuousOn (fun p : E × E × E => ‖p.2.1 - p.2.2‖⁻¹) T :=
    hd.norm.inv₀ fun p hp => norm_ne_zero_iff.2 (sub_ne_zero.2 hp.2)
  simp only [flatDirect_apply]
  have h1 : ContinuousOn (fun p : E × E × E =>
      ((0 : ℝ), (p.1, ‖p.2.1 - p.2.2‖⁻¹ • G' p.1 (p.2.1 - p.2.2)))) T :=
    continuousOn_const.prodMk (continuous_fst.continuousOn.prodMk (hn.smul (hG'.clm_apply hd)))
  refine continuous_eval.comp_continuousOn ((h.continuousOn_polar.comp h1 fun p hp =>
    ⟨hp.1, ?_⟩).prodMk (continuousOn_pi.2 fun i => continuousOn_const.prodMk
      (continuousOn_const.prodMk (hn.smul (((hG''.clm_apply hd).clm_apply continuousOn_const).add
        (hG'.clm_apply continuousOn_const))))))
  show Pj p.1 (‖p.2.1 - p.2.2‖⁻¹ • G' p.1 (p.2.1 - p.2.2)) ≠ 0
  rw [map_smul]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hp.2)))
    (hlow _ hp.1 _ (sub_ne_zero.2 hp.2))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **The direct form of a pair tends to its flat form**, uniformly on velocities which scale the
separation. -/
theorem IsPairModel.exists_direct_limit (h : IsPairModel G G' G'' Pj θ Θ s) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ w ∈ s, ∀ d, c * ‖d‖ ≤ ‖Pj w (G' w d)‖) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ (M : ℝ) (κ : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ w ∈ s, ∀ ya yb, ‖ya‖ ≤ R → ‖yb‖ ≤ R → ya ≠ yb →
        ∀ v : Fin k → E × E × E, (∀ i, IsDirectTame C ya yb (v i)) →
          |flatDirect G' G'' Θ w ya yb v| ≤ M ∧
          ∀ r ∈ Ioc (0 : ℝ) r₀, w + r • ya ∈ s → w + r • yb ∈ s →
            |scaledDirect G G' θ r w ya yb v - flatDirect G' G'' Θ w ya yb v| ≤ κ r := by
  obtain ⟨M, κ, r₀, hr₀, hκ, hpair⟩ := h.exists_pair_limit 0 (B := 2 * R) hC hR (by positivity) hc
  refine ⟨M, κ, r₀, hr₀, hκ, fun w hw ya yb hya hyb hne v hv => ?_⟩
  have hm : 0 < ‖ya - yb‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have key := hpair w hw ya yb hya hyb 0 ‖ya - yb‖ hm le_rfl
    ((norm_sub_le _ _).trans (by linarith)) (by rw [abs_zero]; positivity)
    (by simpa using hlow w hw (ya - yb))
    (fun i => ((v i).1, (v i).2.1, (v i).2.2, 0)) fun i => by
      obtain ⟨h1, h2, lam, hlam, hlm, hd⟩ := hv i
      exact ⟨h1, h2, lam, hlam, hlm, by rw [mul_zero, sub_zero, abs_zero]; positivity, hd⟩
  simpa [scaledDirect_apply, flatDirect_apply] using key

end Model

/-- **A tame velocity scales every separation.** -/
theorem exists_isDirectTame {n : ℕ} {J K X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : J → X →L[ℝ] ℝ} {D : K → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (base pa pb : X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) {a : K} (hD : D a = pa - pb)
    (C₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z σ, ∀ v : X × ℝ, IsSeamTame H D C₀ z σ v →
      IsDirectTame C (pa z) (pb z) (base v.1, pa v.1, pb v.1) := by
  obtain ⟨K₁, hK₁, hnorm⟩ := exists_norm_le_coordinateNorm (n := n)
  refine ⟨(‖base‖ + ‖pb‖ + K₁) * |C₀|, by positivity, fun z σ v hv => ?_⟩
  obtain ⟨h1, -, t, lam, hlam, ht, -, -, -, -, hDa⟩ := hv
  have hC₀ : 0 ≤ C₀ := (norm_nonneg v.1).trans h1
  rw [abs_of_nonneg hC₀]
  have hK0 : 0 ≤ K₁ := zero_le_one.trans hK₁
  have hb0 := norm_nonneg base
  have hp0 := norm_nonneg pb
  have hsum : ∀ {x : ℝ}, x ≤ ‖base‖ + ‖pb‖ + K₁ → x * C₀ ≤ (‖base‖ + ‖pb‖ + K₁) * C₀ :=
    fun hx => mul_le_mul_of_nonneg_right hx hC₀
  obtain ⟨hlow, hhigh⟩ := hDa a
  simp only [hD, sub_apply] at hlow hhigh
  refine ⟨((base.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 hb0)).trans
      (hsum (by linarith)),
    ((pb.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 hp0)).trans (hsum (by linarith)), ?_⟩
  rcases le_or_gt (coordinateNorm (pa z - pb z)) t with hle | hgt
  · refine ⟨lam, hlam, ?_, ?_⟩
    · refine ((mul_le_mul_of_nonneg_left (hnorm _) hlam).trans ?_).trans (hsum (x := K₁)
        (by linarith))
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hle hlam).trans ht) hK0
    · show ‖pa v.1 - pb v.1 - lam • (pa z - pb z)‖ ≤ _
      rw [hlow hle, sub_self, norm_zero]
      positivity
  · refine ⟨0, le_rfl, by rw [zero_mul]; positivity, ?_⟩
    show ‖pa v.1 - pb v.1 - (0 : ℝ) • (pa z - pb z)‖ ≤ _
    rw [zero_smul, sub_zero]
    refine ((hnorm _).trans (mul_le_mul_of_nonneg_left (hhigh hgt).1 hK0)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul (hsum (by linarith)) (coordinateNorm_le fun i => ?_) (norm_nonneg _)
      (by positivity)
    exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ i)

section Seam

variable {n N : ℕ} {G : Coord (n + 2) → Coord N} {ν : Coord N} {l : Coord (n + 2) →L[ℝ] ℝ}
  {U : Set (Coord (n + 2))} (hF : IsSeamChart G ν l U)

/-- The immersion in straightened coordinates. -/
def seamMap (G : Coord (n + 2) → Coord N) (ν : Coord N) (l : Coord (n + 2) →L[ℝ] ℝ)
    (x : Coord (n + 2)) : Coord N :=
  G x + l x • ν

variable {g : Coord N → ℝ} {ε : ℝ} (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
  {c : Coord (n + 2) → ℝ} {s : Set (Coord (n + 2))}

include hF hg hε in
/-- **The angular form of the immersion** satisfies the hypotheses on a pair. -/
theorem IsSeamChart.isPairModel_direct (hc : ContinuousOn c U) (hs : Convex ℝ s)
    (hsc : IsCompact s) (hsU : s ⊆ U) :
    IsPairModel (seamMap G ν l) (seamDeriv G ν l) (fderiv ℝ (fderiv ℝ G))
      (fun x => rangeProj (seamDeriv G ν l x)) (fieldAngular g U c (seamDeriv G ν l))
      (fieldPolar g U c (seamDeriv G ν l)) s := by
  have h := isPairModel_field hg hε hc hs hsc hsU hF.isOpen hF.contDiffOn_seamDeriv hF.immersive
    hF.contDiffOn
  exact
    { h with
      hasFDeriv := fun x hx => (h.hasFDeriv x hx).add (l.hasFDerivWithinAt.smul_const ν)
      hasFDeriv' := fun x hx => (h.hasFDeriv' x hx).add_const (l.smulRight ν) }

include hF in
/-- The differential of the immersion bounds vectors below. -/
theorem IsSeamChart.exists_direct_lower (hsc : IsCompact s) (hsU : s ⊆ U) :
    ∃ c', 0 < c' ∧ ∀ w ∈ s, ∀ d,
      c' * ‖d‖ ≤ ‖rangeProj (seamDeriv G ν l w) (seamDeriv G ν l w d)‖ := by
  obtain ⟨c', hc', hlow⟩ := hF.exists_seamDeriv_lower hsc hsU
  refine ⟨c', hc', fun w hw d => ?_⟩
  rw [rangeProj_apply_self (hF.immersive w (hsU hw))]
  exact hlow w hw d

/-- The universal form of a flat edge vanishes at the origin. -/
theorem universalEdge_zero {A : Coord (n + 2) →L[ℝ] Coord N} :
    universalEdge g A 0 = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ρ => ContinuousAlternatingMap.ext
    fun v => ?_)
  rw [radialKernel_apply]
  exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (n + 2)) rfl

include hF hg hε in
/-- **The flat direct form**: the universal form at the image of the separation, on the motions of
the normal vectors and the images of the sheared velocities. -/
theorem IsSeamChart.flatDirect_eq {w : Coord (n + 2)} (hw : w ∈ U) {ya yb : Coord (n + 2)}
    (hne : ya ≠ yb) (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2) × Coord (n + 2)) :
    flatDirect (seamDeriv G ν l) (fderiv ℝ (fderiv ℝ G)) (fieldPolar g U c (seamDeriv G ν l))
        w ya yb v =
      c w * universalEdge g (seamDeriv G ν l w) (seamDeriv G ν l w (ya - yb))
          fun i => (normalMotion U (seamDeriv G ν l) w (v i).1, seamDeriv G ν l w
            ((v i).2.1 - (v i).2.2 + seamShear (seamDeriv G ν l) G w (ya - yb) (v i).1)) := by
  set A := seamDeriv G ν l
  set d := ya - yb
  have hA : A w ∈ AngularForm.immersive := hF.immersive w hw
  have hm : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hu : rangeProj (A w) (A w d) ≠ 0 := by
    rw [rangeProj_apply_self hA, ne_eq, ← map_zero (A w), (injective_of_mem_immersive hA).eq_iff]
    exact sub_ne_zero.2 hne
  have hu' : rangeProj (A w) (‖d‖⁻¹ • A w d) ≠ 0 := by simpa [hm.ne'] using hu
  rw [flatDirect_apply, fieldPolar, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, polarLocal]
  congr 1
  refine (radialValue_thomValue_eq hg hε (δ := jetField U A 0 w) hA (by simp [jetField]) hu'
    _).trans ?_
  refine (universalEdge_congr hg hε hA hu' (fun i => ?_) fun i => ?_).trans
    (universalEdge_smul hg hε hA hu (inv_pos.2 hm) fun i =>
      (normalMotion U A w (v i).1, A w ((v i).2.1 - (v i).2.2 + seamShear A G w d (v i).1)))
  · rfl
  · show leftInv (A w) (‖d‖⁻¹ • (fderiv ℝ (fderiv ℝ G) w d (v i).1 +
      A w ((v i).2.1 - (v i).2.2))) = _
    have hshear : seamShear A G w d (v i).1 = leftInv (A w) (fderiv ℝ (fderiv ℝ G) w d (v i).1) :=
      rfl
    simp only [map_smul, map_add, leftInv_apply_self hA, hshear]
    abel_nf

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open Classical in
include hF hg hε in
/-- **The flat direct form of a collapsed pair is the kernel** without heights, after motions and
shear. -/
theorem IsSeamChart.isPairPart_flatDirect {e : Coord (n + 2)} {R : Z →L[ℝ] Z}
    {x : Z} {pu pv : Z →L[ℝ] Coord (n + 2)} {w : Coord (n + 2)} (hw : w ∈ U)
    {f : Z → (Z × ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hf : ∀ y, R y = y → ∀ u : Fin (n + 1) → Z, f (x + y) (fun i => (u i, 0)) =
      if pu y = pv y then 0 else flatDirect (seamDeriv G ν l) (fderiv ℝ (fderiv ℝ G))
        (fieldPolar g U c (seamDeriv G ν l)) w (pu y) (pv y)
        fun i => (pv (u i - R (u i)), pu (R (u i)), pv (R (u i)))) :
    IsPairPart R x ((pu - pv).prod (l.comp pv)) (baseMotion U (seamDeriv G ν l) w R pv)
      (baseShear (seamDeriv G ν l) G w R pv)
      (flatFactor g (seamDeriv G ν l w) 0 (seamDeriv G ν l w) 0 (c w) (pairFst e) (pairSnd e))
      f := by
  refine ⟨rfl, fun y hy u => ?_⟩
  rw [hf y hy u]
  set q := ((pu - pv).prod (l.comp pv)) y with hq
  have hfst : pairFst e q - pairSnd e q = pu y - pv y := pairFst_sub_pairSnd e q
  simp only [flatFactor, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, hfst, smul_zero,
    add_zero]
  by_cases hne : pu y = pv y
  · simp [hne, universalEdge_zero]
  rw [if_neg hne, hF.flatDirect_eq hg hε hw hne]
  refine congrArg (c w * ·) (congrArg _ (funext fun i => Prod.ext rfl ?_))
  simp [hq, pairFst_sub_pairSnd, flatVelocity_apply, baseShear]
  abel

end Seam

end QuantisationTheory.BVBFV.ClusterLimit

end
