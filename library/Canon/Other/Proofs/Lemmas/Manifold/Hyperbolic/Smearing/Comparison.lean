import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Average
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Bisection
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.GramBound
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.SmallSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Symmetry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.VolumeDegree

/-!
# Smearing: an equivariant map does not enlarge volume

For a smooth map of hyperbolic space equivariant from a group of finite covolume, with derivative
bounded in orthonormal frames, the average over a fundamental domain of the signed volumes of the
images of the translates of a straight simplex, made odd under reflection, is the integral of the
Jacobian times the signed volume of the simplex. As no straight simplex exceeds the greatest
volume, the integral of the Jacobian is at most the covolume in absolute value.

## Main results

* `Canon.UpperHalfSpace3.IsSmearable.abs_setIntegral_liftJacobian_le`
-/

noncomputable section

open MeasureTheory Measure Matrix Set Topology Filter
open scoped MatrixGroups ContDiff ENNReal

namespace Canon.UpperHalfSpace3

attribute [local instance] borelSpecialLinear

variable {f : UpperHalfSpace3 → UpperHalfSpace3} {D : Set UpperHalfSpace3}

/-- The signed volume of the image of a translate of a straight simplex. -/
def imageVolume (f : UpperHalfSpace3 → UpperHalfSpace3) (x : Fin 4 → Fin 4 → ℝ) (g : SL(2, ℂ)) : ℝ
    :=
  straightVolume fun k => coneLift f (congrCLM g (x k))

/-- The average over a set of points of the signed volume of the image of a simplex. -/
def averageVolume (f : UpperHalfSpace3 → UpperHalfSpace3) (D : Set UpperHalfSpace3)
    (x : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∫ g in {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ D}, imageVolume f x g ∂haar

/-- The average made odd under the reflection. -/
def oddVolume (f : UpperHalfSpace3 → UpperHalfSpace3) (D : Set UpperHalfSpace3)
    (x : Fin 4 → Fin 4 → ℝ) : ℝ :=
  averageVolume f D x - averageVolume f D fun k => flipLast (x k)

/-- Permuting the vertices multiplies the volume of the image by the sign. -/
theorem imageVolume_comp_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Fin 4 → ℝ) (g : SL(2, ℂ)) :
    imageVolume f (x ∘ σ) g = ((Equiv.Perm.sign σ : ℤ) : ℝ) * imageVolume f x g :=
  straightVolume_comp_perm σ fun k => coneLift f (congrCLM g (x k))

/-- Permuting the vertices multiplies the average by the sign. -/
theorem averageVolume_comp_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Fin 4 → ℝ) :
    averageVolume f D (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * averageVolume f D x := by
  simp only [averageVolume, imageVolume_comp_perm, integral_const_mul]

/-- Permuting the vertices multiplies the odd average by the sign. -/
theorem oddVolume_comp_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Fin 4 → ℝ) :
    oddVolume f D (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * oddVolume f D x := by
  rw [oddVolume, oddVolume, averageVolume_comp_perm,
    show (fun k => flipLast ((x ∘ σ) k)) = (fun k => flipLast (x k)) ∘ σ from rfl,
    averageVolume_comp_perm, mul_sub]

/-- The volume of the image is continuous in the translation. -/
theorem continuous_imageVolume (hfc : ContinuousOn (coneLift f) timelike) {x : Fin 4 → Fin 4 → ℝ}
    (hx : ∀ k, x k ∈ timelike) : Continuous (imageVolume f x) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  refine ContinuousAt.comp (g := straightVolume)
    (f := fun g k => coneLift f (congrCLM g (x k)))
    (continuousAt_straightVolume fun k => coneLift_mem f (congrCLM_mem g (hx k))) ?_
  refine continuousAt_pi.2 fun k => ?_
  exact ContinuousAt.comp (g := coneLift f) (f := fun g => congrCLM g (x k))
    (hfc.continuousAt (isOpen_timelike.mem_nhds (congrCLM_mem g (hx k))))
    (continuous_congrCLM.clm_apply continuous_const).continuousAt

/-- A bound of the signed volumes bounds the volume of the image. -/
theorem abs_imageVolume_le {S : ℝ}
    (hS : ∀ w : Fin 4 → Fin 4 → ℝ, (∀ k, w k ∈ timelike) → |straightVolume w| ≤ S) {x : Fin 4 →
        Fin 4 → ℝ}
    (hx : ∀ k, x k ∈ timelike) (g : SL(2, ℂ)) : |imageVolume f x g| ≤ S :=
  hS _ fun k => coneLift_mem f (congrCLM_mem g (hx k))

/-- A translated simplex is the simplex translated from the right. -/
theorem imageVolume_congr (h : SL(2, ℂ)) (x : Fin 4 → Fin 4 → ℝ) (g : SL(2, ℂ)) :
    imageVolume f (fun k => congrCLM h (x k)) g = imageVolume f x (g * h) := by
  simp only [imageVolume, congrCLM_apply, mulVec_mulVec, ← congrMatrix_mul,
    Matrix.SpecialLinearGroup.coe_mul]

/-- An equivariant element on the left keeps the volume of the image. -/
theorem imageVolume_mul_left {a b : SL(2, ℂ)} (h : ∀ p, f (a • p) = b • f p) {x : Fin 4 → Fin 4 → ℝ}
    (hx : ∀ k, x k ∈ timelike) (g : SL(2, ℂ)) :
    imageVolume f x (a * g) = imageVolume f x g := by
  have key : ∀ y ∈ timelike, coneLift f (congrCLM a y) = congrCLM b (coneLift f y) := fun y hy => by
    rw [coneLift, formInner_congrCLM a hy, rayPoint_congrCLM a hy, h, lorentzPoint_smul,
      congrCLM_apply, coneLift, mulVec_smul]
  rw [imageVolume, imageVolume, ← straightVolume_congr b fun k => coneLift f (congrCLM g (x k))]
  refine congrArg straightVolume (funext fun k => ?_)
  rw [← congrCLM_apply, ← key _ (congrCLM_mem g (hx k))]
  simp only [congrCLM_apply, mulVec_mulVec, ← congrMatrix_mul, Matrix.SpecialLinearGroup.coe_mul]

/-- Only the rays of the vertices matter for the volume of the image. -/
theorem imageVolume_smul {c : Fin 4 → ℝ} (hc : ∀ k, 0 < c k) {x : Fin 4 → Fin 4 → ℝ}
    (hx : ∀ k, x k ∈ timelike) (g : SL(2, ℂ)) :
    imageVolume f (fun k => c k • x k) g = imageVolume f x g := by
  rw [imageVolume, imageVolume,
    ← straightVolume_smul (w := fun k => coneLift f (congrCLM g (x k))) hc]
  congr 1
  funext k
  rw [map_smul, coneLift_smul f (congrCLM_mem g (hx k)) (hc k)]

/-- The reflection intertwines the congruences by conjugate matrices, as linear maps. -/
theorem flipLast_congrCLM (g : SL(2, ℂ)) (x : Fin 4 → ℝ) :
    flipLast (congrCLM g x) =
      congrCLM (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g) (flipLast x) :=
  flipLast_congrMatrix g x

/-- What is needed of a map to smear it. -/
structure IsSmearable (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (f : UpperHalfSpace3 →
    UpperHalfSpace3) (D : Set UpperHalfSpace3) : Prop where
  isFundamentalDomain : IsFundamentalDomain Γ D hyperbolicMeasure
  measurableSet : MeasurableSet D
  measure_ne_top : hyperbolicMeasure D ≠ ⊤
  lift : ∀ γ : Γ, ∃ a : SL(2, ℂ), toIsometryEquiv a = γ.1
  smooth : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (f (rayPoint x))) timelike
  equivariant : ∀ a : SL(2, ℂ), toIsometryEquiv a ∈ Γ → ∃ b : SL(2, ℂ), ∀ p, f (a • p) = b • f p
  distortion : ∃ ρ > (0 : ℝ), Metric.closedBall (lorentzPoint default) ρ ⊆ timelike ∧ ∃ L : ℝ,
    ∀ g h : SL(2, ℂ), h • (default : UpperHalfSpace3) = f (g • default) →
      ∀ x ∈ Metric.ball (lorentzPoint default) ρ, ‖fderiv ℝ (coneLift (inFrames f g h)) x‖ ≤ L

namespace IsSmearable

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} [Countable Γ] (H : IsSmearable Γ f D)
include H

omit [Countable Γ] in
/-- The volume of the image is integrable over the domain. -/
theorem integrableOn_imageVolume {x : Fin 4 → Fin 4 → ℝ} (hx : ∀ k, x k ∈ timelike) :
    IntegrableOn (imageVolume f x) {g | g • (default : UpperHalfSpace3) ∈ D} haar := by
  obtain ⟨S, -, hS⟩ := exists_abs_straightVolume_le
  exact Measure.integrableOn_of_bounded (M := S)
    (haar_orbit_preimage_ne_top _ H.measurableSet H.measure_ne_top)
    (continuous_imageVolume (contDiffOn_coneLift H.smooth).continuousOn hx).aestronglyMeasurable
    (Eventually.of_forall fun g =>
      abs_imageVolume_le (fun w hw => hS w fun k => isConeForm_of_timelike (hw k)) hx g)

/-- The average is invariant under the translations. -/
theorem averageVolume_congr (h : SL(2, ℂ)) {x : Fin 4 → Fin 4 → ℝ} (hx : ∀ k, x k ∈ timelike) :
    averageVolume f D (fun k => congrCLM h (x k)) = averageVolume f D x := by
  obtain ⟨S, -, hS⟩ := exists_abs_straightVolume_le
  simp only [averageVolume, imageVolume_congr]
  refine setIntegral_orbit_mul_right H.isFundamentalDomain H.measurableSet H.measure_ne_top H.lift
    (continuous_imageVolume (contDiffOn_coneLift H.smooth).continuousOn hx).measurable
    (fun g => abs_imageVolume_le (fun w hw => hS w fun k => isConeForm_of_timelike (hw k)) hx g)
    (fun a ha g => ?_) h
  obtain ⟨b, hb⟩ := H.equivariant a ha
  exact imageVolume_mul_left hb hx g

/-- The odd average is invariant under the translations. -/
theorem oddVolume_congr (h : SL(2, ℂ)) {x : Fin 4 → Fin 4 → ℝ} (hx : ∀ k, x k ∈ timelike) :
    oddVolume f D (fun k => congrCLM h (x k)) = oddVolume f D x := by
  simp only [oddVolume, flipLast_congrCLM]
  rw [H.averageVolume_congr h hx, H.averageVolume_congr _ fun k => flipLast_mem (hx k)]

/-- The odd average vanishes on flat simplices. -/
theorem oddVolume_eq_zero {x : Fin 4 → Fin 4 → ℝ} (hx : ∀ k, x k ∈ timelike)
    (hdet : (Matrix.of x).det = 0) : oddVolume f D x = 0 := by
  obtain ⟨a, ha⟩ := exists_congr_flipLast_eq hx hdet
  have e := H.averageVolume_congr a (x := fun k => flipLast (x k)) fun k => flipLast_mem (hx k)
  simp only [congrCLM_apply, ha] at e
  rw [oddVolume, ← e, sub_self]

omit [Countable Γ] in
/-- Among the faces of five forms the averages cancel. -/
theorem averageVolume_cocycle {w : Fin 5 → Fin 4 → ℝ} (hw : ∀ l, w l ∈ timelike) :
    ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * averageVolume f D (w ∘ i.succAbove) = 0 := by
  simp only [averageVolume, ← integral_const_mul]
  rw [← integral_finsetSum _ fun (i : Fin 5) _ =>
    (H.integrableOn_imageVolume (x := w ∘ i.succAbove) fun k => hw _).const_mul _]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun g => ?_)
  exact sum_straightVolume_succAbove (w := fun l => coneLift f (congrCLM g (w l)))
    fun l => isConeForm_of_timelike (coneLift_mem f (congrCLM_mem g (hw l)))

omit [Countable Γ] in
/-- Among the faces of five forms the odd averages cancel. -/
theorem oddVolume_cocycle {w : Fin 5 → Fin 4 → ℝ} (hw : ∀ l, w l ∈ timelike) :
    ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * oddVolume f D (w ∘ i.succAbove) = 0 := by
  simp only [oddVolume, mul_sub, Finset.sum_sub_distrib, H.averageVolume_cocycle hw]
  rw [zero_sub, neg_eq_zero]
  exact H.averageVolume_cocycle (w := fun l => flipLast (w l)) fun l => flipLast_mem (hw l)

omit [Countable Γ] H in
/-- Only the rays of the vertices matter for the odd average. -/
theorem oddVolume_smul {c : Fin 4 → ℝ} (hc : ∀ k, 0 < c k) {x : Fin 4 → Fin 4 → ℝ}
    (hx : ∀ k, x k ∈ timelike) :
    oddVolume f D (fun k => c k • x k) = oddVolume f D x := by
  have e := fun g => imageVolume_smul (f := f) hc (x := fun k => flipLast (x k))
    (fun k => flipLast_mem (hx k)) g
  simp only [oddVolume, averageVolume, map_smul, imageVolume_smul hc hx, e]

omit [Countable Γ] in
/-- In frames at a point and its image the lift is differentiable near the point, with bounded
derivative, fixes the point and has the Jacobian as determinant. -/
theorem exists_frameLift : ∃ ρ > (0 : ℝ), ∃ L : ℝ, 1 ≤ L ∧ ∀ g : SL(2, ℂ), ∃ W : (Fin 4 → ℝ) → Fin
    4 → ℝ,
    (∀ x ∈ Metric.ball (lorentzPoint default) ρ, DifferentiableAt ℝ W x ∧ ‖fderiv ℝ W x‖ ≤ L) ∧
        W (lorentzPoint default) = (lorentzPoint default) ∧
      fderiv ℝ W (lorentzPoint default) (lorentzPoint default) = (lorentzPoint default) ∧
          (fderiv ℝ W (lorentzPoint default)).det = liftJacobian f (g • default) ∧
      ∀ x : Fin 4 → Fin 4 → ℝ, (∀ k, x k ∈ timelike) →
        imageVolume f x g = straightVolume fun k => W (x k) := by
  obtain ⟨ρ, hρ, hball, L, hL⟩ := H.distortion
  have hd := contDiffOn_coneLift H.smooth
  refine ⟨ρ, hρ, max L 1, le_max_right _ _, fun g => ?_⟩
  obtain ⟨h, hh, -⟩ := exists_smul_swap (f (g • default))
  have hfix : inFrames f g h default = default := by
    show h⁻¹ • f (g • default) = default
    rw [← hh, inv_smul_smul]
  have hWd : ContDiffOn ℝ ∞ (coneLift (inFrames f g h)) timelike :=
    contDiffOn_coneLift
      (contDiffOn_smul_comp (f := fun p => f (g • p)) (contDiffOn_comp_smul (φ := fun p =>
          lorentzPoint (f p)) H.smooth g) h⁻¹)
  have hW0 : coneLift (inFrames f g h) (lorentzPoint default) = (lorentzPoint default) := by
    have e := coneLift_smul_lorentzPoint (inFrames f g h) one_pos default
    rwa [one_smul, one_smul, hfix] at e
  refine ⟨coneLift (inFrames f g h), fun x hx => ⟨?_, (hL g h hh x hx).trans (le_max_left _ _)⟩,
    hW0, ?_, (liftJacobian_smul_default hd g h).symm, fun x hx => ?_⟩
  · exact ((hWd.differentiableOn (by simp)).differentiableAt
      (isOpen_timelike.mem_nhds (hball (Metric.ball_subset_closedBall hx))))
  · rw [fderiv_coneLift_self (lorentzPoint_timelike _) ((hWd.differentiableOn
      (by simp)).differentiableAt (isOpen_timelike.mem_nhds (lorentzPoint_timelike _))), hW0]
  · rw [imageVolume, ← straightVolume_congr h⁻¹]
    refine congrArg straightVolume (funext fun k => ?_)
    simp only [coneLift_inFrames f g h (hx k), congrCLM_apply]

omit [Countable Γ] in
/-- The Jacobian of the map is bounded. -/
theorem exists_abs_liftJacobian_le : ∃ B : ℝ, ∀ p, |liftJacobian f p| ≤ B := by
  obtain ⟨ρ, hρ, L, -, hW⟩ := H.exists_frameLift
  obtain ⟨B, hB⟩ :=
      (isCompact_closedBall (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) L).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨B, fun p => ?_⟩
  obtain ⟨g, rfl, -⟩ := exists_smul_swap p
  obtain ⟨W, hWL, -, -, hdet, -⟩ := hW g
  rw [← hdet, ← Real.norm_eq_abs]
  exact hB _ (mem_closedBall_zero_iff.2 (hWL (lorentzPoint default) (Metric.mem_ball_self hρ)).2)

omit [Countable Γ] in
/-- On small simplices at the point the average is the integral of the Jacobian times the signed
volume, to third order. -/
theorem tendsto_averageVolume {u : ℕ → Fin 3 → Fin 4 → ℝ} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (averageVolume f D (stepTuple (lorentzPoint default) (ε n • u n)) -
      (∫ g in {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ D},
        liftJacobian f (g • default) ∂haar) *
        straightVolume (stepTuple (lorentzPoint default) (ε n • u n))) / ε n ^ 3) atTop (𝓝 0) := by
  set A := {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ D}
  have hA : (haar : Measure SL(2, ℂ)) A ≠ ⊤ :=
    haar_orbit_preimage_ne_top _ H.measurableSet H.measure_ne_top
  have : IsFiniteMeasure ((haar : Measure SL(2, ℂ)).restrict A) := isFiniteMeasure_restrict.2 hA
  obtain ⟨B, hB⟩ := H.exists_abs_liftJacobian_le
  have hJ : Continuous fun g : SL(2, ℂ) => liftJacobian f (g • default) :=
    (continuous_liftJacobian ((contDiffOn_coneLift H.smooth).of_le (by simp))).comp
      (continuous_orbitMap _)
  have hJi : IntegrableOn (fun g : SL(2, ℂ) => liftJacobian f (g • default)) A haar :=
    Measure.integrableOn_of_bounded hA hJ.aestronglyMeasurable
      (Eventually.of_forall fun g => hB _)
  obtain ⟨ρ, hρ, L, hL, hW⟩ := H.exists_frameLift
  obtain ⟨ε₀, hε₀, C, hC⟩ :=
    exists_abs_straightVolume_comp_le hρ ((norm_nonneg _).trans (hu 0)) (zero_le_one.trans hL)
  have hid : ∀ x ∈ Metric.ball (lorentzPoint default) ρ, DifferentiableAt ℝ (id :
      (Fin 4 → ℝ) → Fin 4 → ℝ) x ∧
      ‖fderiv ℝ (id : (Fin 4 → ℝ) → Fin 4 → ℝ) x‖ ≤ L := fun x _ => by
    rw [fderiv_id]
    exact ⟨differentiableAt_id, ContinuousLinearMap.norm_id_le.trans hL⟩
  obtain ⟨δ, hδ, hnear⟩ := exists_gramVolume_near one_pos
  have hsmall : Tendsto (fun n => ε n • u n) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n => ε n * M) (fun n => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hε n)]
      exact mul_le_mul_of_nonneg_left (hu n) (hε n).le) (by simpa using hε0.mul_const M)
  have hev : ∀ᶠ n in atTop, ε n < ε₀ ∧ ∀ k, stepTuple (lorentzPoint default) (ε n • u n) k ∈
      timelike :=
    (hε0.eventually (Iio_mem_nhds hε₀)).and
      (((NormedAddGroup.tendsto_nhds_zero.1 hsmall) δ hδ).mono fun n hn => (hnear _ hn).1)
  let G := fun (n : ℕ) (g : SL(2, ℂ)) =>
      (imageVolume f (stepTuple (lorentzPoint default) (ε n • u n)) g -
      liftJacobian f (g • default) * straightVolume (stepTuple (lorentzPoint default) (ε n • u n)))
          / ε n ^ 3
  have hG : Tendsto (fun n => ∫ g in A, G n g ∂haar) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := (haar : Measure SL(2, ℂ)).restrict A) (F := G) (f := fun _ => (0 : ℝ))
      (l := atTop) (fun _ => C + B * C) (hev.mono fun n hn => ?_) (hev.mono fun n hn => ?_)
      (integrable_const _) (Eventually.of_forall fun g => ?_)
    · simpa using h
    · exact (((continuous_imageVolume (contDiffOn_coneLift H.smooth).continuousOn hn.2).sub
        (hJ.mul continuous_const)).div_const _).aestronglyMeasurable
    · refine Eventually.of_forall fun g => ?_
      obtain ⟨W, hWL, hW0, -, -, hWv⟩ := hW g
      have h1 := hC W hWL hW0 (u n) (hu n) (ε n) ⟨hε n, hn.1⟩
      have h2 := hC id hid rfl (u n) (hu n) (ε n) ⟨hε n, hn.1⟩
      rw [← hWv _ hn.2] at h1
      simp only [id] at h2
      have h3 := mul_le_mul (hB (g • default)) h2 (abs_nonneg _) ((abs_nonneg _).trans (hB default))
      simp only [G]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hε n) 3),
        div_le_iff₀ (pow_pos (hε n) 3)]
      refine (abs_sub _ _).trans ((add_le_add h1 ((abs_mul _ _).le.trans h3)).trans (le_of_eq ?_))
      ring
    · obtain ⟨W, hWL, hW0, hWd, hdet, hWv⟩ := hW g
      refine (tendsto_straightVolume_comp_sub hρ hWL hW0 hWd hu hε hε0).congr'
        (hev.mono fun n hn => ?_)
      simp only [G]
      rw [hWv _ hn.2, hdet]
  refine hG.congr' (hev.mono fun n hn => ?_)
  simp only [G, averageVolume]
  rw [integral_div, integral_sub (H.integrableOn_imageVolume hn.2) (hJi.mul_const _),
    integral_mul_const]

omit [Countable Γ] in
/-- On small simplices at the point the odd average is twice the integral of the Jacobian times
the signed volume, to third order. -/
theorem tendsto_oddVolume {u : ℕ → Fin 3 → Fin 4 → ℝ} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (oddVolume f D (stepTuple (lorentzPoint default) (ε n • u n)) -
      2 * (∫ g in {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ D},
        liftJacobian f (g • default) ∂haar) *
        straightVolume (stepTuple (lorentzPoint default) (ε n • u n))) / ε n ^ 3) atTop (𝓝 0) := by
  have hflip : flipLast (lorentzPoint default) = (lorentzPoint default) := by
    rw [flipLast_apply, lorentzPoint_eq]
    funext k
    fin_cases k <;> simp [default]
  have hu' : ∀ n, ‖fun j => flipLast (u n j)‖ ≤ ‖(flipLast : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ))‖ * M :=
      fun n =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hu n)))).2
      fun j => (flipLast.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u n) j).trans (hu n)) (norm_nonneg _))
  obtain ⟨δ, hδ, hnear⟩ := exists_gramVolume_near one_pos
  have hsmall : Tendsto (fun n => ε n • u n) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n => ε n * M) (fun n => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hε n)]
      exact mul_le_mul_of_nonneg_left (hu n) (hε n).le) (by simpa using hε0.mul_const M)
  have h := (H.tendsto_averageVolume hu hε hε0).sub (H.tendsto_averageVolume hu' hε hε0)
  rw [sub_zero] at h
  refine h.congr' (((NormedAddGroup.tendsto_nhds_zero.1 hsmall) δ hδ).mono fun n hn => ?_)
  have hrefl : (fun k => flipLast (stepTuple (lorentzPoint default) (ε n • u n) k)) =
      stepTuple (lorentzPoint default) (ε n • fun j => flipLast (u n j)) := by
    rw [flipLast_stepTuple, hflip]
    congr 1
    funext j
    simp
  simp only [oddVolume]
  rw [← hrefl, straightVolume_flipLast (hnear _ hn).1]
  ring

/-- The odd average is twice the integral of the Jacobian times the signed volume. -/
theorem oddVolume_eq {x : Fin 4 → Fin 4 → ℝ} (hx : ∀ k, x k ∈ timelike) :
    oddVolume f D x = 2 * (∫ g in {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ D},
      liftJacobian f (g • default) ∂haar) * straightVolume x := by
  set r := ∫ g in {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ D},
    liftJacobian f (g • default) ∂haar
  set ψ : (Fin 4 → Fin 4 → ℝ) → ℝ := fun v => oddVolume f D v - 2 * r * straightVolume v
  set s := convexHull ℝ (range x)
  have hst : s ⊆ timelike :=
    convexHull_min (range_subset_iff.2 hx) convex_timelike
  have hperm' : ∀ (σ : Equiv.Perm (Fin 4)) v,
      ψ (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ v := fun σ v => by
    simp only [ψ, oddVolume_comp_perm, straightVolume_comp_perm]
    ring
  have hperm : ∀ (σ : Equiv.Perm (Fin 4)) v, |ψ (v ∘ σ)| = |ψ v| := fun σ v => by
    rw [hperm', abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hzero : ∀ v : Fin 4 → Fin 4 → ℝ, (∀ k, v k ∈ timelike) → (Matrix.of v).det = 0 → ψ v = 0 :=
    fun v hv hd => by
      simp [ψ, H.oddVolume_eq_zero hv hd,
        straightVolume_eq_det_mul fun k => isConeForm_of_timelike (hv k), hd]
  have hbis : ∀ a b p q : (Fin 4 → ℝ), a ∈ s → b ∈ s → p ∈ s → q ∈ s → |ψ ![a, p, q, b]| ≤
      |ψ ![a, p, q, midpoint ℝ a b]| + |ψ ![b, p, q, midpoint ℝ a b]| := by
    intro a b p q ha hb hp hq
    set m := midpoint ℝ a b with hmd
    have hm : m ∈ s := (convex_convexHull ℝ _).midpoint_mem ha hb
    set w : Fin 5 → Fin 4 → ℝ := ![a, p, q, m, b]
    have hw : ∀ l, w l ∈ timelike := fun l => hst (by fin_cases l; exacts [ha, hp, hq, hm, hb])
    have hcol : ∀ z : (Fin 4 → ℝ), (Matrix.of ![a, z, m, b]).det = 0 := fun z => by
      have e : m = (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b := by
        rw [hmd, midpoint_eq_smul_add, smul_add]; norm_num
      rw [← Matrix.exists_vecMul_eq_zero_iff]
      refine ⟨![2⁻¹, 0, -1, 2⁻¹], fun h => by simpa using congrFun h 2, ?_⟩
      funext l
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, e]
    have h : ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * ψ (w ∘ i.succAbove) = 0 := by
      simp only [ψ, mul_sub, Finset.sum_sub_distrib, H.oddVolume_cocycle hw, mul_left_comm _ (2 *
          r),
        ← Finset.mul_sum,
        sum_straightVolume_succAbove fun l => isConeForm_of_timelike (hw l), mul_zero, sub_zero]
    have w0 : w ∘ (0 : Fin 5).succAbove = ![p, q, m, b] := by funext k; fin_cases k <;> rfl
    have w1 : w ∘ (1 : Fin 5).succAbove = ![a, q, m, b] := by funext k; fin_cases k <;> rfl
    have w2 : w ∘ (2 : Fin 5).succAbove = ![a, p, m, b] := by funext k; fin_cases k <;> rfl
    have w3 : w ∘ (3 : Fin 5).succAbove = ![a, p, q, b] := by funext k; fin_cases k <;> rfl
    have w4 : w ∘ (4 : Fin 5).succAbove = ![a, p, q, m] := by funext k; fin_cases k <;> rfl
    have z1 := hzero _ (fun k => w1 ▸ hw _) (hcol q)
    have z2 := hzero _ (fun k => w2 ▸ hw _) (hcol p)
    simp only [Fin.sum_univ_five, w0, w1, w2, w3, w4, z1, z2, mul_zero, add_zero] at h
    norm_num at h
    have hb' : |ψ ![b, p, q, m]| = |ψ ![p, q, m, b]| := by
      rw [← hperm (finRotate 4).symm ![p, q, m, b]]
      congr 2
      funext k
      fin_cases k <;> rfl
    rw [hb', show ψ ![a, p, q, b] = ψ ![p, q, m, b] + ψ ![a, p, q, m] by linarith]
    linarith [abs_add_le (ψ ![p, q, m, b]) (ψ ![a, p, q, m])]
  set u : Fin 3 → Fin 4 → ℝ := ![x 1 - x 0, x 2 - x 1, x 3 - x 2]
  have hxu : stepTuple (x 0) u = x := by
    funext k
    fin_cases k <;> simp [stepTuple, u]
  suffices h : ψ (stepTuple (x 0) u) = 0 by
    rw [hxu] at h
    simpa [ψ, sub_eq_zero] using h
  refine eq_zero_of_bisection (convex_convexHull ℝ _) hperm hbis
    (fun i => by rw [hxu]; exact subset_convexHull ℝ _ (mem_range_self i)) fun η hη => ?_
  by_contra hcon
  push Not at hcon
  choose o v hv hmem hbig using hcon
  have ho : ∀ k, o k ∈ s := fun k => by simpa [stepTuple] using hmem k 0
  have hK : IsCompact s := (finite_range x).isCompact_convexHull (𝕜 := ℝ)
  have hR : IsCompact (rayPoint '' s) := hK.image_of_continuousOn (continuousOn_rayPoint.mono hst)
  obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ y ∈ s, m ≤ √(formInner y y) := by
    obtain ⟨y, hy, hy'⟩ := hK.exists_isMinOn ⟨x 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
      (contDiffOn_sqrt_formInner.continuousOn.mono hst)
    exact ⟨_, Real.sqrt_pos.2 (formInner_self_pos (hst hy)), fun z hz => hy' hz⟩
  obtain ⟨N, hN⟩ := (isCompact_orbit_preimage hR).exists_bound_of_continuousOn
    (continuous_congrCLM.comp continuous_inv).continuousOn
  have hg : ∀ k, ∃ g : SL(2, ℂ), g • (default : UpperHalfSpace3) = rayPoint (o k) := fun k =>
    ⟨_, (exists_smul_swap _).choose_spec.1⟩
  choose g hg using hg
  set c := fun k => √(formInner (o k) (o k))
  have hc : ∀ k, 0 < c k := fun k => Real.sqrt_pos.2 (formInner_self_pos (hst (ho k)))
  set w : ℕ → Fin 3 → Fin 4 → ℝ := fun k j => (c k)⁻¹ • congrCLM (g k)⁻¹ (v k j)
  have hvn : ∀ k, ‖v k‖ ≤ ‖u‖ := fun k => by
    obtain ⟨τ, δ, hδ, e⟩ := hv k
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rcases hδ j with h | h <;> simp [h, norm_le_pi_norm]
  have hw : ∀ k, ‖w k‖ ≤ m⁻¹ * (N * ‖u‖) := fun k => by
    have hNk : ‖congrCLM (g k)⁻¹‖ ≤ N := hN (g k) (by
      show g k • default ∈ rayPoint '' s
      rw [hg]
      exact mem_image_of_mem _ (ho k))
    have hN0 : 0 ≤ N := (norm_nonneg _).trans hNk
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    show ‖(c k)⁻¹ • congrCLM (g k)⁻¹ (v k j)‖ ≤ _
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hc k)]
    exact mul_le_mul (inv_anti₀ hm (hmin _ (ho k)))
        ((ContinuousLinearMap.le_of_opNorm_le _ hNk _).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans (hvn k)) hN0))
      (norm_nonneg _) (inv_nonneg.2 hm.le)
  have hnorm : ∀ k, ψ (stepTuple (o k) ((2⁻¹ : ℝ) ^ k • v k)) =
      ψ (stepTuple (lorentzPoint default) ((2⁻¹ : ℝ) ^ k • w k)) := by
    intro k
    have hcancel : ∀ y, congrCLM (g k) (congrCLM (g k)⁻¹ y) = y := fun y => by
      rw [congrCLM_apply, congrCLM_apply, mulVec_mulVec, ← congrMatrix_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        congrMatrix_one, one_mulVec]
    have ho' : o k = c k • congrCLM (g k) (lorentzPoint default) := by
      rw [congrCLM_apply, ← lorentzPoint_smul, hg]
      exact eq_smul_lorentzPoint (hst (ho k))
    have e : stepTuple (o k) ((2⁻¹ : ℝ) ^ k • v k) =
        fun i => c k • congrCLM (g k) (stepTuple (lorentzPoint default) ((2⁻¹ : ℝ) ^ k • w k) i) :=
            by
      funext i
      fin_cases i <;>
        simp [stepTuple, w, ho', map_add, map_smul, hcancel, smul_smul, mul_left_comm (c k),
          (hc k).ne']
    have ht : ∀ i, congrCLM (g k) (stepTuple (lorentzPoint default) ((2⁻¹ : ℝ) ^ k • w k) i) ∈
        timelike := fun i => by
      have h := smul_mem_timelike (hst (hmem k i)) (inv_pos.2 (hc k))
      rwa [e, inv_smul_smul₀ (hc k).ne'] at h
    have ht' : ∀ i, stepTuple (lorentzPoint default) ((2⁻¹ : ℝ) ^ k • w k) i ∈ timelike := fun i =>
        by
      have h := congrCLM_mem (g k)⁻¹ (ht i)
      rwa [congrCLM_apply, congrCLM_apply, mulVec_mulVec, ← congrMatrix_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        congrMatrix_one, one_mulVec] at h
    simp only [ψ, e]
    rw [oddVolume_smul (fun _ => hc k) ht, H.oddVolume_congr _ ht',
      straightVolume_smul fun _ => hc k]
    simp only [congrCLM_apply, straightVolume_congr]
  have hlim := H.tendsto_oddVolume hw (fun k => pow_pos (inv_pos.2 two_pos) k)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨k, hk⟩ := ((NormedAddGroup.tendsto_nhds_zero.1 hlim) η hη).exists
  refine lt_irrefl (η / 8 ^ k) ((hbig k).trans_le ?_)
  rw [hnorm k]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (pow_pos (inv_pos.2 (two_pos (α := ℝ))) k) 3),
    div_lt_iff₀ (by positivity), ← pow_mul, mul_comm k 3, pow_mul] at hk
  refine hk.le.trans (le_of_eq ?_)
  rw [show (2⁻¹ : ℝ) ^ 3 = 8⁻¹ by norm_num, inv_pow, div_eq_mul_inv]

/-- The integral of the Jacobian of an equivariant map with bounded distortion is at most the
covolume in absolute value. -/
theorem abs_setIntegral_liftJacobian_le :
    |∫ p in D, liftJacobian f p ∂hyperbolicMeasure| ≤ hyperbolicMeasure.real D := by
  obtain ⟨S₀, -, hS₀⟩ := exists_abs_straightVolume_le
  set T := (fun w => |straightVolume w|) '' {w : Fin 4 → Fin 4 → ℝ | ∀ k, w k ∈ timelike}
  have hbdd : BddAbove T := ⟨S₀, by
    rintro _ ⟨w, hw, rfl⟩
    exact hS₀ w fun k => isConeForm_of_timelike (hw k)⟩
  have hle : ∀ w : Fin 4 → Fin 4 → ℝ, (∀ k, w k ∈ timelike) → |straightVolume w| ≤ sSup T :=
    fun w hw => le_csSup hbdd ⟨w, hw, rfl⟩
  obtain ⟨w₀, hw₀, hne⟩ := exists_straightVolume_ne_zero
  have hS : 0 < sSup T := (abs_pos.2 hne).trans_le (hle w₀ hw₀)
  set A := {g : SL(2, ℂ) | g • (default : UpperHalfSpace3) ∈ D}
  set r := ∫ g in A, liftJacobian f (g • default) ∂haar with hr
  have hA : (haar : Measure SL(2, ℂ)) A ≠ ⊤ :=
    haar_orbit_preimage_ne_top _ H.measurableSet H.measure_ne_top
  have hmain : ∀ x : Fin 4 → Fin 4 → ℝ, (∀ k, x k ∈ timelike) →
      |r| * |straightVolume x| ≤ (haar : Measure SL(2, ℂ)).real A * sSup T := fun x hx => by
    have hb : ∀ y : Fin 4 → Fin 4 → ℝ, (∀ k, y k ∈ timelike) →
        |averageVolume f D y| ≤ sSup T * (haar : Measure SL(2, ℂ)).real A := fun y hy => by
      show ‖∫ g in A, imageVolume f y g ∂haar‖ ≤ _
      exact norm_setIntegral_le_of_norm_le_const hA.lt_top fun g _ => abs_imageVolume_le hle hy g
    have h2 := (abs_sub _ _).trans (add_le_add (hb x hx) (hb _ fun k => flipLast_mem (hx k)))
    rw [← oddVolume, H.oddVolume_eq hx, abs_mul, abs_mul, abs_two] at h2
    linarith
  have hrA : |r| ≤ (haar : Measure SL(2, ℂ)).real A := by
    by_contra hc
    push Not at hc
    have hr0 : 0 < |r| := measureReal_nonneg.trans_lt hc
    have : sSup T ≤ (haar : Measure SL(2, ℂ)).real A * sSup T / |r| :=
      csSup_le ⟨_, w₀, hw₀, rfl⟩ (by
        rintro _ ⟨x, hx, rfl⟩
        exact (le_div_iff₀' hr0).2 (hmain x hx))
    rw [le_div_iff₀ hr0] at this
    nlinarith
  obtain ⟨c, hc0, hct, hc⟩ := exists_map_orbit_eq_smul
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have e1 : r = c.toReal * ∫ p in D, liftJacobian f p ∂hyperbolicMeasure := by
    have h := setIntegral_map (μ := (haar : Measure SL(2, ℂ))) (f := liftJacobian f)
      H.measurableSet
        (continuous_liftJacobian
          ((contDiffOn_coneLift H.smooth).of_le (by simp))).aestronglyMeasurable
      (continuous_orbitMap (default : UpperHalfSpace3)).measurable.aemeasurable
    rw [hc, Measure.restrict_smul, integral_smul_measure, smul_eq_mul] at h
    exact h.symm
  have e2 : (haar : Measure SL(2, ℂ)).real A = c.toReal * hyperbolicMeasure.real D := by
    have := congrArg (fun μ => μ D) hc
    rw [Measure.map_apply (continuous_orbitMap _).measurable H.measurableSet,
      Measure.smul_apply, smul_eq_mul] at this
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal this
  rw [e1, e2, abs_mul, abs_of_pos hcr] at hrA
  exact le_of_mul_le_mul_left hrA hcr

end IsSmearable

end Canon.UpperHalfSpace3

end
