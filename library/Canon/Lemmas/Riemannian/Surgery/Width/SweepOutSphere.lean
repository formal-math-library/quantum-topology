/-
The three-sphere swept out by two-spheres, and sweep-outs as maps of the three-sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.FirstVariation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The three-sphere as a sweep-out

The 3-sphere is swept out by the 2-spheres at constant angle from a pole, each read on the plane
by stereographic projection, with the angle flat at both ends.  It is the quotient of
`I × OnePoint ℂ` that collapses the two end slices, so a sweep-out in `K` is the same as a map of
the 3-sphere into `K`.

## Main definitions

* `Riemannian.Width.sweepPoint`, `Riemannian.Width.sweepMap`.

## Main results

* `Riemannian.Width.sweepMap_surjective`, `Riemannian.Width.sweepMap_eq_iff`.
* `Riemannian.Width.IsSweepOut.exists_sphereMap`, `Riemannian.Width.sphereMap_ext`.
-/

open Filter Set Topology Real
open scoped unitInterval ContDiff

noncomputable section

namespace Riemannian.Width

/-- The point of the unit 2-sphere over a point of the plane. -/
def sweepDir (z : ℂ) : Fin 3 → ℝ :=
  ![2 * z.re / (1 + Complex.normSq z), 2 * z.im / (1 + Complex.normSq z),
    (Complex.normSq z - 1) / (1 + Complex.normSq z)]

/-- The reflection that turns one hemisphere reading into the other. -/
def sweepFlip (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![w 0, -w 1, -w 2]

/-- The point at angle `a` from the pole in direction `w`. -/
def sweepVec (a : ℝ) (w : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![cos a, sin a * w 0, sin a * w 1, sin a * w 2]

/-- The angle from the pole at time `s`. -/
def sweepAngle (s : ℝ) : ℝ :=
  π * smoothTransition s

/-- The point of the 3-sphere at time `s` over `z`. -/
def sweepPoint (s : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  sweepVec (sweepAngle s) (sweepDir z)

theorem one_add_normSq_pos (z : ℂ) : 0 < 1 + Complex.normSq z := by
  linarith [Complex.normSq_nonneg z]

theorem sum_sq_sweepDir (z : ℂ) :
    sweepDir z 0 ^ 2 + sweepDir z 1 ^ 2 + sweepDir z 2 ^ 2 = 1 := by
  have h := one_add_normSq_pos z
  simp only [sweepDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (by positivity),
    Complex.normSq_apply]
  ring

theorem sweepDir_two_lt (z : ℂ) : sweepDir z 2 < 1 := by
  simp only [sweepDir, Matrix.cons_val]
  rw [div_lt_one (one_add_normSq_pos z)]
  linarith

theorem sweepDir_injective : Function.Injective sweepDir := by
  have hinv : ∀ z : ℂ, sweepDir z 0 / (1 - sweepDir z 2) = z.re ∧
      sweepDir z 1 / (1 - sweepDir z 2) = z.im := fun z => by
    have h := one_add_normSq_pos z
    simp only [sweepDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> field_simp <;> ring
  intro z z' h
  obtain ⟨h1, h2⟩ := hinv z
  obtain ⟨h1', h2'⟩ := hinv z'
  exact Complex.ext (by rw [← h1, ← h1', h]) (by rw [← h2, ← h2', h])

theorem exists_sweepDir_eq {w : Fin 3 → ℝ} (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) (h2 : w 2 ≠ 1) :
    ∃ z, sweepDir z = w := by
  have hlt : w 2 < 1 := lt_of_le_of_ne (by nlinarith) h2
  have hd : (0 : ℝ) < 1 - w 2 := by linarith
  refine ⟨⟨w 0 / (1 - w 2), w 1 / (1 - w 2)⟩, ?_⟩
  have hn : 1 + Complex.normSq ⟨w 0 / (1 - w 2), w 1 / (1 - w 2)⟩ = 2 / (1 - w 2) := by
    rw [Complex.normSq_mk]
    field_simp
    linarith
  have hn' : Complex.normSq ⟨w 0 / (1 - w 2), w 1 / (1 - w 2)⟩ - 1 = 2 * w 2 / (1 - w 2) := by
    rw [eq_sub_of_add_eq' hn]
    field_simp
    ring
  funext i
  simp only [sweepDir, hn, hn']
  fin_cases i <;> simp <;> field_simp

theorem sweepFlip_sweepDir_inv {z : ℂ} (hz : z ≠ 0) : sweepFlip (sweepDir z⁻¹) = sweepDir z := by
  have h := one_add_normSq_pos z
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  funext i
  fin_cases i <;>
    simp [sweepFlip, sweepDir, Complex.inv_re, Complex.inv_im] <;> field_simp <;> ring

theorem norm_sweepVec (a : ℝ) {w : Fin 3 → ℝ} (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) :
    ‖sweepVec a w‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [sweepVec, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination sin_sq_add_cos_sq a + sin a ^ 2 * hw

theorem sweepPoint_mem (s : ℝ) (z : ℂ) : sweepPoint s z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin
    4)) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_sweepVec _ (sum_sq_sweepDir z))

theorem sweepVec_zero (w : Fin 3 → ℝ) : sweepVec 0 w = sweepVec 0 0 := by
  simp [sweepVec]

theorem sweepVec_pi (w : Fin 3 → ℝ) : sweepVec π w = sweepVec π 0 := by
  simp [sweepVec]

theorem sweepPoint_of_nonpos {s : ℝ} (hs : s ≤ 0) (z : ℂ) : sweepPoint s z = sweepPoint 0 0 := by
  simp [sweepPoint, sweepAngle, smoothTransition.zero_of_nonpos hs, sweepVec_zero]

theorem sweepPoint_of_one_le {s : ℝ} (hs : 1 ≤ s) (z : ℂ) : sweepPoint s z = sweepPoint 1 0 := by
  rw [sweepPoint, sweepPoint, sweepAngle, sweepAngle, smoothTransition.one_of_one_le hs,
    smoothTransition.one, mul_one, sweepVec_pi, sweepVec_pi (sweepDir 0)]

theorem contDiff_sweepDir (i : Fin 3) : ContDiff ℝ ∞ fun z => sweepDir z i := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  have hd : ContDiff ℝ ∞ fun z : ℂ => 1 + Complex.normSq z := contDiff_const.add hn
  have hne : ∀ z : ℂ, 1 + Complex.normSq z ≠ 0 := fun z => (one_add_normSq_pos z).ne'
  fin_cases i <;> simp only [sweepDir, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exacts [(contDiff_const.mul hre).div hd hne, (contDiff_const.mul him).div hd hne,
    (hn.sub contDiff_const).div hd hne]

theorem contDiff_sweepVec {w : ℂ → Fin 3 → ℝ} (hw : ∀ i, ContDiff ℝ ∞ fun z => w z i) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => sweepVec (sweepAngle p.1) (w p.2) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => sweepAngle p.1 :=
    contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [sweepVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exacts [ha.cos, ha.sin.mul ((hw 0).comp contDiff_snd), ha.sin.mul ((hw 1).comp contDiff_snd),
    ha.sin.mul ((hw 2).comp contDiff_snd)]

theorem contDiff_sweepPoint : ContDiff ℝ ∞ (Function.uncurry sweepPoint) :=
  contDiff_sweepVec contDiff_sweepDir

theorem contDiff_sweepFlip_sweepDir (i : Fin 3) :
    ContDiff ℝ ∞ fun z => sweepFlip (sweepDir z) i := by
  fin_cases i <;> simp only [sweepFlip, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exacts [contDiff_sweepDir 0, (contDiff_sweepDir 1).neg, (contDiff_sweepDir 2).neg]

theorem sum_sq_sweepFlip (z : ℂ) : sweepFlip (sweepDir z) 0 ^ 2 + sweepFlip (sweepDir z) 1 ^ 2 +
    sweepFlip (sweepDir z) 2 ^ 2 = 1 := by
  simpa [sweepFlip] using sum_sq_sweepDir z

/-- The second half of the sweep-out of the 3-sphere. -/
theorem exists_sweepPoint_inv :
    ∃ v : ℝ → ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ (Function.uncurry v) ∧
      (∀ s z, v s z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧ ∀ s, ∀ z ≠ 0, sweepPoint s z
          = v s z⁻¹ :=
  ⟨fun s z => sweepVec (sweepAngle s) (sweepFlip (sweepDir z)),
    contDiff_sweepVec (w := fun z => sweepFlip (sweepDir z)) contDiff_sweepFlip_sweepDir,
    fun s z => mem_sphere_zero_iff_norm.2 (norm_sweepVec _ (sum_sq_sweepFlip z)),
    fun s z hz => by rw [sweepPoint, ← sweepFlip_sweepDir_inv hz]⟩

/-- Two halves of a family of maps of the sphere glue to a continuous map on the sphere. -/
theorem continuous_elim_of_inv {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {u v : A → ℂ → X} (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (huv : ∀ s, ∀ z ≠ 0, u s z = v s z⁻¹) :
    Continuous fun q : A × OnePoint ℂ => q.2.elim (v q.1 0) (u q.1) := by
  set φ : OnePoint ℂ → ℂ := fun p => p.elim 0 fun z => z⁻¹ with hφ
  refine continuous_iff_continuousAt.2 fun ⟨s, p⟩ => ?_
  cases p using OnePoint.rec with
  | infty =>
    have hφc : ContinuousAt φ OnePoint.infty := by
      rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact, ←
          Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have hc : ContinuousAt (fun q : A × OnePoint ℂ => Function.uncurry v (q.1, φ q.2)) (s,
        OnePoint.infty) :=
      hv.continuousAt.comp (continuousAt_fst.prodMk (hφc.comp' continuousAt_snd))
    refine hc.congr (Filter.eventually_of_mem ((isOpen_compl_singleton.preimage continuous_snd
      ).mem_nhds (show ((s, OnePoint.infty) : A × OnePoint ℂ).2 ∈ ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set
          _) by simp))
      fun q hq => ?_)
    obtain ⟨a, p⟩ := q
    cases p using OnePoint.rec with
    | infty => simp [φ]
    | coe z => simp [φ, huv a z fun h => hq (by simp [h])]
  | coe z =>
    have he : IsOpenEmbedding (Prod.map (id : A → A) ((↑) : ℂ → OnePoint ℂ)) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (he.continuousAt_iff (x := (s, z))).1 hu.continuousAt

/-- The 3-sphere as a quotient of the sphere times the unit interval. -/
def sweepMap : C(I × OnePoint ℂ, (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) where
  toFun q := q.2.elim ⟨sweepVec (sweepAngle q.1) (sweepFlip (sweepDir 0)),
    mem_sphere_zero_iff_norm.2 (norm_sweepVec _ (by simp [sweepFlip, sweepDir]))⟩
    fun z => ⟨sweepPoint q.1 z, sweepPoint_mem _ z⟩
  continuous_toFun :=
    continuous_elim_of_inv (u := fun (s : I) z => (⟨sweepPoint s z, sweepPoint_mem _ z⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (v := fun (s : I) z => ⟨sweepVec (sweepAngle s) (sweepFlip (sweepDir z)),
        mem_sphere_zero_iff_norm.2 (norm_sweepVec _ (sum_sq_sweepFlip z))⟩)
      (((contDiff_sweepPoint.continuous).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)
      (((contDiff_sweepVec (w := fun z => sweepFlip (sweepDir z))
          contDiff_sweepFlip_sweepDir).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)
      fun s z hz => Subtype.ext (by simp [sweepPoint, sweepFlip_sweepDir_inv hz])

@[simp]
theorem sweepMap_coe (s : I) (z : ℂ) :
    (sweepMap (s, (z : OnePoint ℂ)) : EuclideanSpace ℝ (Fin 4)) = sweepPoint s z :=
  rfl

/-- The direction over a point of the sphere. -/
def sweepDirExt (p : OnePoint ℂ) : Fin 3 → ℝ :=
  p.elim (sweepFlip (sweepDir 0)) sweepDir

theorem coe_sweepMap (q : I × OnePoint ℂ) :
    (sweepMap q : EuclideanSpace ℝ (Fin 4)) = sweepVec (sweepAngle q.1) (sweepDirExt q.2) := by
  obtain ⟨s, p⟩ := q
  cases p using OnePoint.rec <;> rfl

theorem sum_sq_sweepDirExt (p : OnePoint ℂ) :
    sweepDirExt p 0 ^ 2 + sweepDirExt p 1 ^ 2 + sweepDirExt p 2 ^ 2 = 1 := by
  cases p using OnePoint.rec with
  | infty => simp [sweepDirExt, sweepFlip, sweepDir]
  | coe z => exact sum_sq_sweepDir z

theorem sweepDirExt_injective : Function.Injective sweepDirExt := by
  have h2 : ∀ z : ℂ, sweepDirExt (z : OnePoint ℂ) ≠ sweepDirExt OnePoint.infty := fun z h => by
    have := congrFun h 2
    simp [sweepDirExt, sweepFlip] at this
    exact absurd this (by simpa [sweepDir] using (sweepDir_two_lt z).ne)
  intro p p' h
  cases p using OnePoint.rec <;> cases p' using OnePoint.rec
  · rfl
  · exact absurd h.symm (h2 _)
  · exact absurd h (h2 _)
  · exact congrArg _ (sweepDir_injective h)

theorem sweepMap_surjective : Function.Surjective sweepMap := by
  rintro ⟨x, hx⟩
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 hx
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  set a := arccos (x 0) with ha
  have hcos : cos a = x 0 := cos_arccos h0.1 h0.2
  obtain ⟨s, hs, hsa⟩ : a / π ∈ smoothTransition '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one smoothTransition.continuous.continuousOn ?_
    rw [smoothTransition.zero, smoothTransition.one]
    exact ⟨div_nonneg (arccos_nonneg _) pi_pos.le,
      (div_le_one pi_pos).2 (arccos_le_pi _)⟩
  have hangle : sweepAngle s = a := by
    rw [sweepAngle, hsa]
    field_simp
  have hsin : sin a ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [sin_sq, hcos]
    linarith
  obtain ⟨p, hp⟩ : ∃ p, sin a * sweepDirExt p 0 = x 1 ∧ sin a * sweepDirExt p 1 = x 2 ∧
      sin a * sweepDirExt p 2 = x 3 := by
    rcases eq_or_ne (sin a) 0 with h | h
    · refine ⟨OnePoint.infty, ?_⟩
      rw [h] at hsin
      refine ⟨?_, ?_, ?_⟩ <;> simp [h] <;> nlinarith
    · obtain ⟨p, hp⟩ : ∃ p, sweepDirExt p = ![x 1 / sin a, x 2 / sin a, x 3 / sin a] := by
        set w : Fin 3 → ℝ := ![x 1 / sin a, x 2 / sin a, x 3 / sin a] with hw
        have hw1 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
          simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp
          linarith
        by_cases h2 : w 2 = 1
        · refine ⟨OnePoint.infty, funext fun i => ?_⟩
          have h0' : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
          have h1' : w 1 = 0 := by nlinarith [sq_nonneg (w 0)]
          fin_cases i <;> simp [sweepDirExt, sweepFlip, sweepDir, h0', h1', h2]
        · obtain ⟨z, hz⟩ := exists_sweepDir_eq hw1 h2
          exact ⟨(z : OnePoint ℂ), hz⟩
      refine ⟨p, ?_⟩
      simp only [hp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
  refine ⟨(⟨s, hs⟩, p), Subtype.ext ?_⟩
  rw [coe_sweepMap, hangle]
  ext i
  fin_cases i <;> simp [sweepVec, hcos, hp.1, hp.2.1, hp.2.2]

private theorem injOn_smoothTransition : InjOn smoothTransition (Icc 0 1) := by
  refine StrictMonoOn.injOn fun x hx y hy hxy => ?_
  have hlt : expNegInvGlue x < expNegInvGlue y := by
    rcases hx.1.eq_or_lt with rfl | hx0
    · simpa using expNegInvGlue.pos_of_pos hxy
    · simp only [expNegInvGlue, if_neg (not_le.2 hx0), if_neg (not_le.2 (hx0.trans hxy))]
      exact Real.exp_lt_exp.2 (neg_lt_neg ((inv_lt_inv₀ (hx0.trans hxy) hx0).2 hxy))
  rw [smoothTransition, smoothTransition,
    div_lt_div_iff₀ (smoothTransition.pos_denom x) (smoothTransition.pos_denom y)]
  nlinarith [mul_le_mul_of_nonneg_left
      (expNegInvGlue.monotone (show 1 - y ≤ 1 - x by linarith)) (expNegInvGlue.nonneg x),
    mul_lt_mul_of_pos_right hlt (expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith [hy.2]))]

/-- The only identifications are inside an end slice. -/
theorem sweepMap_eq_iff {a b : I × OnePoint ℂ} (h : sweepMap a = sweepMap b) :
    a = b ∨ a.1 = b.1 ∧ ∀ p, sweepMap (a.1, p) = sweepMap a := by
  obtain ⟨s, p⟩ := a
  obtain ⟨t, p'⟩ := b
  have h' := congrArg (fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (x :
      EuclideanSpace ℝ (Fin 4))) h
  simp only [coe_sweepMap] at h'
  have hc : cos (sweepAngle s) = cos (sweepAngle t) := by
    simpa [sweepVec] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h'
  have hm : ∀ r : I, sweepAngle r ∈ Icc 0 π := fun r =>
    ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg _),
      mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)⟩
  have hst : s = t := by
    refine Subtype.ext (injOn_smoothTransition s.2 t.2 ?_)
    exact mul_left_cancel₀ pi_pos.ne' (injOn_cos (hm s) (hm t) hc)
  subst hst
  rcases eq_or_ne (sin (sweepAngle s)) 0 with h0 | h0
  · refine Or.inr ⟨rfl, fun r => Subtype.ext ?_⟩
    simp [coe_sweepMap, sweepVec, h0]
  · refine Or.inl (Prod.ext rfl (sweepDirExt_injective (funext fun i => ?_)))
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x i.succ) h'
    fin_cases i <;> simpa [sweepVec, h0] using this

variable {X : Type*} [TopologicalSpace X]

/-- Maps of the 3-sphere that agree along the sweep-out are equal. -/
theorem sphereMap_ext [T2Space X] {G G' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)}
    (h : ∀ (s : I) (z : ℂ), G (sweepMap (s, (z : OnePoint ℂ))) = G' (sweepMap (s, (z : OnePoint
        ℂ)))) :
    G = G' := by
  have hall : G.comp sweepMap = G'.comp sweepMap := by
    refine ContinuousMap.ext fun ⟨s, p⟩ => congrFun (DenseRange.equalizer
      (f := fun z : ℂ => (z : OnePoint ℂ)) OnePoint.denseRange_coe
      (g := fun p => (G.comp sweepMap) (s, p)) (h := fun p => (G'.comp sweepMap) (s, p))
      (by fun_prop) (by fun_prop) (funext fun z => h s z)) p
  refine ContinuousMap.ext fun x => ?_
  obtain ⟨q, rfl⟩ := sweepMap_surjective x
  exact DFunLike.congr_fun hall q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- A sweep-out in `K` is a map of the 3-sphere into `K`. -/
theorem IsSweepOut.exists_sphereMap (hK : IsClosed K) {u : ℝ → ℂ → E} (h : IsSweepOut K u) :
    ∃ G : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, K), ∀ (s : I) (z : ℂ), (G (sweepMap (s,
        (z : OnePoint ℂ))) : E) = u s z := by
  obtain ⟨hu, ⟨v, hv, huv⟩, hmem, h0, h1⟩ := h
  set F : I × OnePoint ℂ → E := fun q => q.2.elim (v q.1 0) (u q.1) with hF
  have hc : Continuous F :=
    continuous_elim_of_inv (u := fun (s : I) => u s) (v := fun (s : I) => v s)
      (hu.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (hv.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      fun s z hz => huv s z hz
  have hend : ∀ s : I, (∀ z, u s z = u s 0) → ∀ p, F (s, p) = u s 0 := fun s hs p => by
    have : (fun p => F (s, p)) = fun _ => u s 0 :=
      DenseRange.equalizer (f := fun z : ℂ => (z : OnePoint ℂ)) OnePoint.denseRange_coe
        (hc.comp (by fun_prop)) continuous_const (funext fun z => by simpa [hF] using hs z)
    exact congrFun this p
  have hfac : Function.FactorsThrough F sweepMap := fun a b hab => by
    rcases sweepMap_eq_iff hab with rfl | ⟨hs, hp⟩
    · rfl
    obtain ⟨s, p⟩ := a
    obtain ⟨t, p'⟩ := b
    obtain rfl : s = t := hs
    have hs01 : (s : ℝ) = 0 ∨ (s : ℝ) = 1 := by
      by_contra hne
      rw [not_or] at hne
      have hp0 := hp ((0 : ℂ) : OnePoint ℂ)
      have hp1 := hp ((1 : ℂ) : OnePoint ℂ)
      rcases sweepMap_eq_iff (hp0.trans hp1.symm) with h | ⟨-, -⟩
      · exact zero_ne_one (OnePoint.coe_injective (congrArg Prod.snd h))
      · have h' := congrArg (fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => (x :
          EuclideanSpace ℝ (Fin 4)) 1) (hp0.trans hp1.symm)
        simp [sweepPoint, sweepVec, sweepDir] at h'
        have hsin : 0 < sin (sweepAngle s) := by
          refine sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (smoothTransition.pos_of_pos
            (lt_of_le_of_ne s.2.1 (Ne.symm hne.1)))) ?_
          exact mul_lt_of_lt_one_right pi_pos
            (smoothTransition.lt_one_of_lt_one (lt_of_le_of_ne s.2.2 hne.2))
        linarith
    have hcst : ∀ z, u s z = u s 0 := fun z => by
      rcases hs01 with h | h <;> rw [h]
      · rw [h0 0 le_rfl z]
      · rw [h1 1 le_rfl z]
    rw [hend s hcst p, hend s hcst p']
  have hq : IsQuotientMap sweepMap := sweepMap.continuous.isClosedMap.isQuotientMap
    sweepMap.continuous sweepMap_surjective
  set G₀ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, E) := hq.lift ⟨F, hc⟩ hfac
  have hG : ∀ q, G₀ (sweepMap q) = F q := fun q => congrArg (fun φ : C(_, _) => φ q)
    (hq.lift_comp ⟨F, hc⟩ hfac)
  have hGK : ∀ x, G₀ x ∈ K := fun x => by
    obtain ⟨⟨s, p⟩, rfl⟩ := sweepMap_surjective x
    rw [hG]
    cases p using OnePoint.rec with
    | coe z => exact hmem s z
    | infty =>
      exact OnePoint.denseRange_coe.induction_on (p := fun p => F (s, p) ∈ K) OnePoint.infty
        (hK.preimage (hc.comp (continuous_const.prodMk continuous_id))) fun z => hmem s z
  exact ⟨⟨fun x => ⟨G₀ x, hGK x⟩, G₀.continuous.subtype_mk hGK⟩, fun s z => hG _⟩

end Riemannian.Width
