/-
The flat edge on motions of the normal vectors, as an integral over the normal space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.MotionKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel

/-!
# The edge on motions

For a bump which depends on the norm alone the flat edge at the image of `t` is, on motions
`(π, β)` of the normal vectors and the point, a constant times the integral over the normal
vectors `z` of the volume of `t` and the velocities `β - π z` over the power `N` of the norm of
`A t + z`: the bump is integrated along the range and the normal vectors are scaled along the ray.
With the normal of the seam orthogonal to it and horizontal motions, the germ of the image charge
is four times this integral up to a sign.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.normalVectors`: the normal space.
* `QuantisationTheory.BVBFV.CrossPropagator.motionForm`: the form under the integral.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_universalEdge_motion`: the edge.
* `QuantisationTheory.BVBFV.CrossPropagator.germFlat_motion`: the germ.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function Module AngularForm
open scoped ContDiff RealInnerProductSpace
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

/-- The normal vectors of an immersion: those without tangential part. -/
def normalVectors (A : Coord (n + 1) →L[ℝ] Coord N) : Submodule ℝ (Coord N) :=
  LinearMap.ker (rangeProj A).toLinearMap

/-- A velocity less the motion of the normal vector `z`. -/
def motionSlot (z : Coord N) :
    (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1) →L[ℝ] Coord (n + 1) :=
  ContinuousLinearMap.snd ℝ (Coord N →L[ℝ] Coord (n + 1)) (Coord (n + 1)) -
    ContinuousLinearMap.apply ℝ (Coord (n + 1)) z ∘L
      ContinuousLinearMap.fst ℝ (Coord N →L[ℝ] Coord (n + 1)) (Coord (n + 1))

/-- The form under the integral: the volume of `θ` and the moved velocities over a power of the
norm of the image of `θ` plus the normal vector. -/
def motionForm (A : Coord (n + 1) →L[ℝ] Coord N) (z : Coord N) (θ : Coord (n + 1)) :
    ((Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
  (‖A θ + z‖ ^ N)⁻¹ • (coneForm θ).compContinuousLinearMap (motionSlot z)

/-- Its value. -/
theorem motionForm_apply (A : Coord (n + 1) →L[ℝ] Coord N) (z : Coord N) (θ : Coord (n + 1))
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) :
    motionForm A z θ ξ = (‖A θ + z‖ ^ N)⁻¹ * coneForm θ fun i => (ξ i).2 - (ξ i).1 z :=
  rfl

/-- The form at the negatives. -/
theorem coneForm_neg_apply (θ : Coord (n + 1)) (η : Fin n → Coord (n + 1)) :
    coneForm (-θ) (fun i => -η i) = (-1) ^ (n + 1) * coneForm θ η := by
  have h := (coneForm θ).toMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ)) η
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_smul, one_smul,
    smul_eq_mul] at h
  rw [map_neg, ContinuousAlternatingMap.neg_apply,
    show coneForm θ (fun i => -η i) = (-1) ^ n * coneForm θ η from h, pow_succ]
  ring

/-- The form at the mirror images. -/
theorem coneForm_mirror (θ : Coord (n + 1)) (η : Fin n → Coord (n + 1)) :
    coneForm (mirror θ) (fun i => mirror (η i)) = -coneForm θ η := by
  rw [coneForm_apply, coneForm_apply]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => (Fin.cons θ η : Fin (n + 1) → Coord (n + 1)) j i with hM
  have h : (Matrix.of fun i j => (Fin.cons (mirror θ) (fun k => mirror (η k)) :
      Fin (n + 1) → Coord (n + 1)) j i) = M.updateRow 0 ((-1 : ℝ) • M 0) := by
    ext i j
    induction i using Fin.cases with
    | zero => induction j using Fin.cases <;> simp [hM]
    | succ i =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
      induction j using Fin.cases <;> simp [hM]
  rw [h, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]

variable {A : Coord (n + 1) →L[ℝ] Coord N}

/-- Membership in the normal space. -/
theorem mem_normalVectors {z : Coord N} : z ∈ normalVectors A ↔ rangeProj A z = 0 :=
  Iff.rfl

section Normal

variable (hA : A ∈ immersive)
include hA

/-- The tangential coordinates of a normal vector vanish. -/
theorem leftInv_normalVectors (z : normalVectors A) : leftInv A (z : Coord N) = 0 := by
  rw [← leftInv_rangeProj hA, mem_normalVectors.1 z.2, map_zero]

/-- A point of the range and a normal vector are orthogonal. -/
theorem norm_sq_add_normal (t : Coord (n + 1)) (z : normalVectors A) :
    ‖A t + (z : Coord N)‖ ^ 2 = ‖A t‖ ^ 2 + ‖(z : Coord N)‖ ^ 2 := by
  have h := inner_sub_rangeProj hA (z : Coord N) t
  rw [mem_normalVectors.1 z.2, sub_zero] at h
  rw [norm_add_sq_real, real_inner_comm, h, mul_zero, add_zero]

/-- A nonzero point of the range plus a normal vector is not zero. -/
theorem norm_add_normal_pos {t : Coord (n + 1)} (ht : t ≠ 0) (z : normalVectors A) :
    0 < ‖A t + (z : Coord N)‖ := by
  have h : 0 < ‖A t‖ :=
    norm_pos_iff.2 ((map_ne_zero_iff A (injective_of_mem_immersive hA)).2 ht)
  nlinarith [norm_sq_add_normal hA t z, norm_nonneg (A t + (z : Coord N)),
    sq_nonneg ‖(z : Coord N)‖]

/-- Coordinate space as range and normal space. -/
def normalSplit : (Coord (n + 1) × normalVectors A) ≃L[ℝ] Coord N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => A p.1 + p.2
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel
      map_smul' := fun c p => by simp
      invFun := fun x => (leftInv A x, ⟨x - rangeProj A x, mem_normalVectors.2 (by
        rw [map_sub, rangeProj_idem hA, sub_self])⟩)
      left_inv := fun p => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · simp [leftInv_apply_self hA, leftInv_normalVectors hA]
        · simp [rangeProj_apply_self hA, mem_normalVectors.1 p.2.2]
      right_inv := fun x => by
        simp only [← rangeProj_apply]
        abel }

/-- The splitting adds the image and the normal vector. -/
theorem normalSplit_apply (p : Coord (n + 1) × normalVectors A) :
    normalSplit hA p = A p.1 + p.2 :=
  rfl

/-- The dimension of the normal space. -/
theorem finrank_normalVectors : finrank ℝ (normalVectors A) + (n + 1) = N := by
  have h := (normalSplit hA).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  omega

/-- A product of lengths of degree `n` over the power is integrable over the normal space. -/
theorem integrable_motionForm {t : Coord (n + 1)} (ht : t ≠ 0)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) :
    Integrable fun z : normalVectors A => motionForm A (z : Coord N) t ξ := by
  obtain ⟨c, hc, hle⟩ := exists_mul_one_add_le
    (norm_pos_iff.2 ((map_ne_zero_iff A (injective_of_mem_immersive hA)).2 ht))
  have hdim := finrank_normalVectors hA
  have hr : (finrank ℝ (normalVectors A) : ℝ) < (N : ℝ) - n := by
    have : (finrank ℝ (normalVectors A) : ℝ) + (n + 1) = N := by exact_mod_cast hdim
    linarith
  refine ((integrable_one_add_norm (μ := (volume : Measure (normalVectors A))) hr).const_mul
    ((c ^ N)⁻¹ * (‖coneForm t‖ * ∏ i, (‖(ξ i).2‖ + ‖(ξ i).1‖)))).mono' ?_
    (ae_of_all _ fun z => ?_)
  · simp only [motionForm_apply]
    refine (Continuous.mul (Continuous.inv₀ (by fun_prop) fun z =>
      pow_ne_zero _ (norm_add_normal_pos hA ht z).ne') ?_).aestronglyMeasurable
    exact ((coneForm t).cont).comp (by fun_prop)
  set e := 1 + ‖(z : Coord N)‖
  have he : 0 < e := by positivity
  have h1 : c * e ≤ ‖A t + (z : Coord N)‖ := by
    refine le_of_sq_le_sq ((hle _ (norm_nonneg (z : Coord N))).trans_eq ?_) (norm_nonneg _)
    rw [norm_sq_add_normal hA t z]
    ring
  have hslot : ∀ i, ‖(ξ i).2 - (ξ i).1 (z : Coord N)‖ ≤ (‖(ξ i).2‖ + ‖(ξ i).1‖) * e := fun i => by
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl ((ξ i).1.le_opNorm _)).trans ?_)
    nlinarith [norm_nonneg (ξ i).2, norm_nonneg (ξ i).1, norm_nonneg (z : Coord N),
      mul_nonneg (norm_nonneg (ξ i).2) (norm_nonneg (z : Coord N))]
  rw [motionForm_apply, norm_mul, norm_inv, norm_pow, norm_norm]
  calc (‖A t + (z : Coord N)‖ ^ N)⁻¹ * ‖coneForm t fun i => (ξ i).2 - (ξ i).1 (z : Coord N)‖
      ≤ ((c * e) ^ N)⁻¹ * (‖coneForm t‖ * ∏ i, (‖(ξ i).2‖ + ‖(ξ i).1‖) * e) := by
        refine mul_le_mul ((inv_le_inv₀ (pow_pos (norm_add_normal_pos hA ht z) _)
          (by positivity)).2 (by gcongr)) ?_ (norm_nonneg _) (by positivity)
        exact ((coneForm t).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hslot i) (norm_nonneg _))
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          show -((N : ℝ) - n) = (n : ℝ) - N by ring, show e = 1 + ‖z‖ from rfl,
          Real.rpow_sub (by positivity), Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_inv]
        ring

omit hA in
/-- The integral of the form at the negatives. -/
theorem integral_motionForm_neg (t : Coord (n + 1))
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) :
    ∫ z : normalVectors A, motionForm A (z : Coord N) (-t) (fun i => ((ξ i).1, -(ξ i).2)) =
      (-1) ^ (n + 1) * ∫ z : normalVectors A, motionForm A (z : Coord N) t ξ := by
  rw [← integral_neg_eq_self, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [motionForm_apply, Submodule.coe_neg, map_neg, sub_neg_eq_add]
  rw [show (fun i => -(ξ i).2 + (ξ i).1 (z : Coord N)) =
      fun i => -((ξ i).2 - (ξ i).1 (z : Coord N)) from funext fun i => by abel,
    ← neg_add, norm_neg, ← map_neg coneForm, coneForm_neg_apply]
  ring

end Normal

section Edge

variable {g : Coord N → ℝ} {ε : ℝ} (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
  (hrad : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) (hA : A ∈ immersive)

/-- The radial integral of a function of the norm. -/
theorem integral_radial {f : Coord N → ℝ} (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {e : Coord N}
    (he : ‖e‖ = 1) {x : Coord N} (hx : x ≠ 0) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (N - 1) * f (ρ • x) =
      (‖x‖ ^ N)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (N - 1) * f (s • e) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hN : N - 1 + 1 = N := by
    rcases N with _ | M
    · exact absurd (Subsingleton.elim x 0) hx
    · omega
  calc ∫ ρ in Ioi (0 : ℝ), ρ ^ (N - 1) * f (ρ • x)
      = ∫ ρ in Ioi (0 : ℝ), (‖x‖ ^ (N - 1))⁻¹ *
          ((fun s => s ^ (N - 1) * f (s • e)) (ρ * ‖x‖)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
        rw [hf (ρ • x) ((ρ * ‖x‖) • e) (by
          simp [norm_smul, he, abs_of_pos hρ])]
        simp only [mul_pow]
        field_simp
    _ = (‖x‖ ^ (N - 1))⁻¹ * (‖x‖⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (N - 1) * f (s • e)) := by
        rw [integral_const_mul, integral_comp_mul_right_Ioi (fun s => s ^ (N - 1) * f (s • e)) 0 hr,
          zero_mul, smul_eq_mul]
    _ = _ := by
        rw [← mul_assoc, ← mul_inv, ← pow_succ, hN]

include hg hε hrad hA

/-- **The edge on motions**: a constant times the integral over the normal vectors. -/
theorem exists_universalEdge_motion : ∃ C : ℝ, ∀ (t : Coord (n + 1))
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)),
    universalEdge g A (A t) (fun i => ((ξ i).1, A (ξ i).2)) =
      C * ∫ z : normalVectors A, motionForm A (z : Coord N) t ξ := by
  obtain ⟨c, -, hc⟩ := exists_integral_comp_linearEquiv
    ((volume : Measure (Coord (n + 1))).prod (volume : Measure (normalVectors A)))
    (volume : Measure (Coord N)) (normalSplit hA)
  have hc0 : c ≠ 0 := fun h => by
    have := hc fun x => fibreBump (n + 1) (leftInv A x) * Real.exp (-‖x - rangeProj A x‖ ^ 2)
    simp only [normalSplit_apply, map_add, leftInv_apply_self hA, leftInv_normalVectors hA,
      rangeProj_apply_self hA, mem_normalVectors.1 (Subtype.prop _), add_zero, add_sub_cancel_left,
      h, zero_mul] at this
    rw [integral_prod_mul (fun y => fibreBump (n + 1) y)
      (fun z : normalVectors A => Real.exp (-‖(z : Coord N)‖ ^ 2)), integral_fibreBump,
      one_mul] at this
    have hpos := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := normalVectors A) one_pos
    simp only [neg_mul, one_mul, Submodule.coe_norm] at hpos
    rw [hpos] at this
    exact (Real.rpow_pos_of_pos (by positivity) _).ne' this
  set e : Coord N := ‖A normalVector‖⁻¹ • A normalVector
  have he : ‖e‖ = 1 := norm_smul_inv_norm ((map_ne_zero_iff A (injective_of_mem_immersive hA)).2
    fun h => by simpa using congrArg (fun v : Coord (n + 1) => v 0) h)
  refine ⟨c⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (N - 1) * g (s • e), fun t ξ => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : universalEdge g A (A 0) (fun i => ((ξ i).1, A (ξ i).2)) = 0 := by
      rw [map_zero, universalEdge, radialValue,
        show radialKernel (universalThom g A) 0 = 0 from funext fun ρ =>
          ContinuousAlternatingMap.ext fun v => by
            rw [radialKernel_apply]
            exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (n + 1)) rfl]
      simp
    rw [h0]
    simp [motionForm_apply]
  have hk : finrank ℝ (normalVectors A) + n = N - 1 := by
    have := finrank_normalVectors hA
    omega
  set P : normalVectors A → ℝ := fun z => coneForm t fun i => (ξ i).2 - (ξ i).1 (z : Coord N)
  have hkey : ∀ ρ ∈ Ioi (0 : ℝ), universalThom g A (ρ • A t)
      (Fin.cons ((0 : Coord N →L[ℝ] Coord (n + 1)), A t)
        fun i => ((ξ i).1, ρ • A (ξ i).2)) =
      c⁻¹ * ∫ z : normalVectors A, ρ ^ (N - 1) * g (ρ • (A t + (z : Coord N))) * P z := by
    intro ρ (hρ : 0 < ρ)
    set φ : normalVectors A → ℝ := fun z => g (ρ • A t + (z : Coord N)) *
      coneForm t fun i => ρ • (ξ i).2 - (ξ i).1 (z : Coord N)
    have hval : ∀ p : Coord (n + 1) × normalVectors A,
        universalIntegrand g A (ρ • A t) (normalSplit hA p)
          (Fin.cons ((0 : Coord N →L[ℝ] Coord (n + 1)), A t)
            fun i => ((ξ i).1, ρ • A (ξ i).2)) = fibreBump (n + 1) p.1 * φ p.2 := fun p => by
      have h1 : normalSplit hA p - rangeProj A (normalSplit hA p) = p.2 := by
        simp [normalSplit_apply, rangeProj_apply_self hA, mem_normalVectors.1 p.2.2]
      have h2 : leftInv A (normalSplit hA p) = p.1 := by
        simp [normalSplit_apply, leftInv_apply_self hA, leftInv_normalVectors hA]
      simp only [universalIntegrand, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, h1, h2, φ, mul_assoc]
      refine congrArg _ (congrArg _ (congrArg (detForm (stdBasis (n + 1))) (funext fun i => ?_)))
      refine Fin.cases ?_ (fun i => ?_) i <;>
        simp [universalSlot_apply, h1, leftInv_apply_self hA]
    rw [universalThom, apply_integral (integrable_universalIntegrand hg hε _),
      ← mul_right_inj' hc0, ← hc]
    simp only [hval]
    rw [integral_prod_mul, integral_fibreBump, one_mul, ← mul_assoc, mul_inv_cancel₀ hc0,
      one_mul]
    have hs : ∀ z : normalVectors A,
        ρ ^ (N - 1) * g (ρ • (A t + (z : Coord N))) * P z =
          ρ ^ finrank ℝ (normalVectors A) * φ (ρ • z) := fun z => by
      have h := (coneForm t).toMultilinearMap.map_smul_univ (fun _ => ρ)
        fun i => (ξ i).2 - (ξ i).1 (z : Coord N)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      simp only [φ, Submodule.coe_smul, map_smul, ← smul_sub, ← smul_add]
      rw [show (coneForm t fun i => ρ • ((ξ i).2 - (ξ i).1 (z : Coord N))) = ρ ^ n * P z from h,
        ← hk, pow_add]
      ring
    simp only [hs]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume φ ρ (hR := hρ.le),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul]
  rw [universalEdge_apply hg hε hA (by
      rw [rangeProj_apply_self hA]
      exact (map_ne_zero_iff A (injective_of_mem_immersive hA)).2 ht),
    setIntegral_congr_fun measurableSet_Ioi hkey, integral_const_mul, mul_assoc]
  refine congrArg _ ?_
  have hne : ∀ z : normalVectors A, A t + (z : Coord N) ≠ 0 := fun z =>
    norm_pos_iff.1 (norm_add_normal_pos hA ht z)
  have hPc : Continuous P := ((coneForm t).cont).comp (by fun_prop)
  have hgc := hg.continuous
  have hcont : Continuous (uncurry fun (ρ : ℝ) (z : normalVectors A) =>
      ρ ^ (N - 1) * g (ρ • (A t + (z : Coord N))) * P z) := by
    unfold uncurry
    fun_prop
  have hswap : Integrable (uncurry fun (ρ : ℝ) (z : normalVectors A) =>
      ρ ^ (N - 1) * g (ρ • (A t + (z : Coord N))) * P z)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (integrable_prod_iff' hcont.aestronglyMeasurable).2 ⟨ae_of_all _ fun z => ?_, ?_⟩
    · refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro
        (isCompact_closedBall 0 (ε / ‖A t + (z : Coord N)‖)) fun ρ hρ => ?_)).restrict
      · exact hcont.comp (continuous_id.prodMk continuous_const)
      · by_contra h
        refine hρ (mem_closedBall_zero_iff.2 ((le_div_iff₀ (norm_pos_iff.2 (hne z))).2 ?_))
        rw [← norm_smul]
        exact hε _ fun h0 => h (by simp only [uncurry_apply_pair, h0, mul_zero, zero_mul])
    · set κ := ∫ s in Ioi (0 : ℝ), s ^ (N - 1) * |g (s • e)|
      have he' : ∀ z : normalVectors A, ∫ ρ in Ioi (0 : ℝ),
          ‖ρ ^ (N - 1) * g (ρ • (A t + (z : Coord N))) * P z‖ =
            κ * ‖motionForm A (z : Coord N) t ξ‖ := fun z => by
        rw [setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) =>
          show ‖ρ ^ (N - 1) * g (ρ • (A t + (z : Coord N))) * P z‖ =
            ρ ^ (N - 1) * |g (ρ • (A t + (z : Coord N)))| * |P z| by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hρ.le _), Real.norm_eq_abs,
              Real.norm_eq_abs], integral_mul_const,
          integral_radial (f := fun x => |g x|) (fun x y h => congrArg _ (hrad x y h)) he (hne z),
          motionForm_apply, norm_mul, norm_inv, norm_pow, norm_norm, Real.norm_eq_abs]
        ring
      simp only [uncurry_apply_pair, he']
      exact (integrable_motionForm hA ht ξ).norm.const_mul κ
  rw [integral_integral_swap hswap, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only []
  rw [integral_mul_const, integral_radial hrad he (hne z), motionForm_apply]
  ring

/-- The edge at the negatives, on motions. -/
theorem universalEdge_motion_neg (t : Coord (n + 1))
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) :
    universalEdge g A (A (-t)) (fun i => ((ξ i).1, A (-(ξ i).2))) =
      (-1) ^ (n + 1) * universalEdge g A (A t) fun i => ((ξ i).1, A (ξ i).2) := by
  obtain ⟨C, hC⟩ := exists_universalEdge_motion hg hε hrad hA
  rw [hC (-t) fun i => ((ξ i).1, -(ξ i).2), hC, integral_motionForm_neg]
  ring

/-- **The germ on horizontal motions** is four times the edge, up to a sign. -/
theorem germFlat_motion (horth : ∀ a, a 0 = 0 → ⟪A a, A normalVector⟫ = 0)
    (θ : Coord (n + 1)) (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1))
    (hπ : ∀ i z, rangeProj A z = 0 → (ξ i).1 z 0 = 0) :
    germFlat g A ((-1) ^ (n + 1)) θ ξ =
      4 * (-1) ^ (n + 1) * universalEdge g A (A θ) fun i => ((ξ i).1, A (ξ i).2) := by
  have hsym : ∀ θ (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)),
      symmetricPolar g A ((-1) ^ (n + 1)) θ ξ =
        2 * (-1) ^ (n + 1) * universalEdge g A (A θ) fun i => ((ξ i).1, A (ξ i).2) :=
    fun θ ξ => by
      rw [symmetricPolar_apply]
      simp only [← map_neg]
      rw [universalEdge_motion_neg hg hε hrad hA]
      ring
  obtain ⟨C, hC⟩ := exists_universalEdge_motion hg hε hrad hA
  have hnorm : ∀ x, ‖A (mirror x)‖ = ‖A x‖ := fun x => by
    have h0 : (x - x 0 • (normalVector : Coord (n + 1))) 0 = 0 := by simp
    have h1 : ⟪A x, A normalVector⟫ = x 0 * ‖A normalVector‖ ^ 2 := by
      have h := horth _ h0
      rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        sub_eq_zero] at h
      exact h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), mirror_eq_sub, map_sub, map_smul,
      norm_sub_sq_real, inner_smul_right, h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hmir : universalEdge g A (A (mirror θ)) (fun i => ((ξ i).1, A (mirror (ξ i).2))) =
      -universalEdge g A (A θ) fun i => ((ξ i).1, A (ξ i).2) := by
    rw [hC (mirror θ) fun i => ((ξ i).1, mirror (ξ i).2), hC, ← mul_neg, ← integral_neg]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [motionForm_apply]
    have hn : ‖A (mirror θ) + (z : Coord N)‖ = ‖A θ + (z : Coord N)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_add_normal hA,
        norm_sq_add_normal hA, hnorm]
    rw [hn, show (fun i => mirror (ξ i).2 - (ξ i).1 (z : Coord N)) =
        fun i => mirror ((ξ i).2 - (ξ i).1 (z : Coord N)) from funext fun i => by
      rw [map_sub, mirror_eq_self (hπ i z z.2)], coneForm_mirror]
    ring
  rw [germFlat_apply, hsym, hsym, hmir]
  ring

end Edge

end QuantisationTheory.BVBFV.CrossPropagator

end
