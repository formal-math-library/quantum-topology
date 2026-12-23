/-
Phases about a direction and the composition of conjugations.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase.Basic
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation

/-!
# Phases and compositions of conjugations

A change of the field inside its structure is given by a map to the unit quaternions, and moves
the one-form by `conjugationForm`.  These one-forms add under composition, and a phase `cos φ +
sin φ n` about the direction `n`, which keeps the field, moves the one-form by `2 dφ`.  So two
conjugations of the same pair of fields differ by such a phase, and patching them is a matter of
real functions.  The curl of the difference of two conjugate one-forms is the difference of the
curvatures.

## Main definitions

* `SeibergWitten.Cylinder.phaseQuat`: the phase about a unit vector.

## Main results

* `SeibergWitten.Cylinder.conjugationForm_mul`: composition.
* `SeibergWitten.Cylinder.conjugationForm_phaseQuat`: phases move by `2 dφ`.
* `SeibergWitten.Cylinder.commute_mul_star_of_conjugate`,
  `SeibergWitten.Cylinder.eq_phaseQuat_of_commute`: conjugators differ by phases.
* `SeibergWitten.Cylinder.frameCurl_conjugate_sub`: the curl of the difference.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

section Algebra

/-- The phase of angle `φ` about the vector `n`. -/
def phaseQuat (n : Fin 3 → ℝ) (φ : ℝ) : ℍ[ℝ] :=
  (Real.cos φ : ℍ[ℝ]) + Real.sin φ • imQ n

/-- The trivial phase. -/
@[simp] theorem phaseQuat_zero (n : Fin 3 → ℝ) : phaseQuat n 0 = 1 := by
  simp [phaseQuat]

/-- Phases about a unit vector add. -/
theorem phaseQuat_add {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ ψ : ℝ) :
    phaseQuat n (φ + ψ) = phaseQuat n φ * phaseQuat n ψ := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  ext <;> simp [phaseQuat, Real.cos_add, Real.sin_add, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · linear_combination Real.sin φ * Real.sin ψ * hn
  all_goals ring

/-- A phase about a unit vector has norm one. -/
theorem normSq_phaseQuat {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ) :
    normSq (phaseQuat n φ) = 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  simp [phaseQuat, Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination Real.sin φ ^ 2 * hn + Real.cos_sq_add_sin_sq φ

/-- A phase fixes its vector. -/
theorem star_phaseQuat_mul_imQ_mul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ) :
    star (phaseQuat n φ) * imQ n * phaseQuat n φ = imQ n := by
  have h : imQ n * phaseQuat n φ = phaseQuat n φ * imQ n := by
    simp [phaseQuat, mul_add, add_mul, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
  rw [mul_assoc, h, ← mul_assoc, Quaternion.star_mul_self, normSq_phaseQuat hn,
    Quaternion.coe_one, one_mul]

/-- A phase passes through a conjugation. -/
theorem phaseQuat_mul_of_conjugate {g : ℍ[ℝ]} (hg : normSq g = 1) {n n' : Fin 3 → ℝ}
    (h : imQ n' = star g * imQ n * g) (φ : ℝ) :
    phaseQuat n φ * g = g * phaseQuat n' φ := by
  have h1 : g * imQ n' = imQ n * g := by
    rw [h, ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hg, Quaternion.coe_one, one_mul]
  simp [phaseQuat, mul_add, add_mul, h1, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]

/-- The vector of a conjugated quaternion against another vector. -/
theorem imVec_mul_mul_star_dotProduct (g q : ℍ[ℝ]) (n : Fin 3 → ℝ) :
    imVec (g * q * star g) ⬝ᵥ n = imVec q ⬝ᵥ conjVec g n := by
  simp [conjVec, imVec, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The derivative of a phase against the phase. -/
theorem imVec_derivPhase_dotProduct {n m : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hm : n ⬝ᵥ m = 0)
    (φ d : ℝ) :
    imVec ((d • ((-Real.sin φ : ℍ[ℝ]) + Real.cos φ • imQ n) + Real.sin φ • imQ m) *
      star (phaseQuat n φ)) ⬝ᵥ n = d := by
  simp only [dotProduct, Fin.sum_univ_three] at hn hm
  simp [phaseQuat, imVec, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination (d * Real.cos φ ^ 2 + d * Real.sin φ ^ 2) * hn +
    (Real.sin φ * Real.cos φ) * hm + d * Real.cos_sq_add_sin_sq φ

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u u' : (x : M) → TangentSpace I x}

/-- The one-form of a conjugation only depends on the germ of the map. -/
theorem conjugationForm_congr {g g' : M → ℍ[ℝ]} {x : M} (h : g =ᶠ[𝓝 x] g') :
    conjugationForm he u g x = conjugationForm he u g' x := by
  funext i
  simp only [conjugationForm, mulFrameVec, h.eq_of_nhds]
  unfold frameDeriv
  rw [h.mfderiv_eq]
  rfl

/-- The one-form of a conjugation only depends on the direction at the point. -/
theorem conjugationForm_congr_direction {g : M → ℍ[ℝ]} {x : M}
    (h : direction he u x = direction he u' x) :
    conjugationForm he u g x = conjugationForm he u' g x := by
  funext i
  simp only [conjugationForm, h]

/-- **Composition**: the one-forms of conjugations add. -/
theorem conjugationForm_mul {g h : M → ℍ[ℝ]} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) h x) (hh1 : normSq (h x) = 1)
    (hu : imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) :
    conjugationForm he u (fun y => g y * h y) x =
      conjugationForm he u g x + conjugationForm he u' h x := by
  have hd : direction he u' x = conjVec (g x) (direction he u x) := by
    have h1 := congrArg imVec hu
    rwa [imVec_imQ] at h1
  funext i
  have hh2 : h x * star (h x) = 1 := by rw [Quaternion.self_mul_star, hh1, Quaternion.coe_one]
  have h2 : (g x * frameDeriv e i h x + frameDeriv e i g x * h x) * star (g x * h x) =
      frameDeriv e i g x * star (g x) + g x * (frameDeriv e i h x * star (h x)) * star (g x) := by
    rw [star_mul, add_mul, add_comm]
    congr 1
    · rw [mul_assoc, ← mul_assoc (h x), hh2, one_mul]
    · simp only [mul_assoc]
  simp only [conjugationForm, mulFrameVec, Pi.add_apply, frameDeriv_fun_mul e i hg hh, h2,
    imVec_add, add_dotProduct, imVec_mul_mul_star_dotProduct, ← hd]
  ring

/-- The derivative of a phase about the direction. -/
theorem frameDeriv_phaseQuat (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {φ : M → ℝ} {x : M} (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (i : Fin 3) :
    frameDeriv e i (fun y => phaseQuat (direction he u y) (φ y)) x =
      frameDeriv e i φ x • ((-Real.sin (φ x) : ℍ[ℝ]) + Real.cos (φ x) • imQ (direction he u x))
        + Real.sin (φ x) • imQ (frameDeriv e i (direction he u) x) := by
  have hm : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  have hN : frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) :=
    frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt (by simp))
  have hc : HasFDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℍ[ℝ]))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ((-Real.sin (φ x) : ℝ) : ℍ[ℝ])) (φ x) := by
    have h1 := ((Real.hasDerivAt_cos (φ x)).smul_const (1 : ℍ[ℝ])).hasFDerivAt
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_fderiv ?_
    · exact (Quaternion.coe_mul_eq_smul _ _).symm.trans (mul_one _) |>.symm
    · ext1
      simp [← Quaternion.coe_mul_eq_smul]
  have hs : HasFDerivAt Real.sin
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Real.cos (φ x))) (φ x) :=
    (Real.hasDerivAt_sin (φ x)).hasFDerivAt.congr_fderiv (by ext1; simp)
  have hcm : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => ((Real.cos (φ y) : ℝ) : ℍ[ℝ])) x :=
    hc.differentiableAt.comp_mdifferentiableAt hφ
  have hsm : MDifferentiableAt I 𝓘(ℝ) (fun y => Real.sin (φ y)) x :=
    hs.differentiableAt.comp_mdifferentiableAt hφ
  have e1 : frameDeriv e i (fun y => ((Real.cos (φ y) : ℝ) : ℍ[ℝ])) x =
      frameDeriv e i φ x • ((-Real.sin (φ x) : ℝ) : ℍ[ℝ]) := by
    unfold frameDeriv
    rw [show (fun y => ((Real.cos (φ y) : ℝ) : ℍ[ℝ])) =
      (fun t : ℝ => ((Real.cos t : ℝ) : ℍ[ℝ])) ∘ φ from rfl,
      mfderiv_comp x hc.hasMFDerivAt.mdifferentiableAt hφ, hc.hasMFDerivAt.mfderiv]
    rfl
  have e2 : frameDeriv e i (fun y => Real.sin (φ y)) x =
      frameDeriv e i φ x * Real.cos (φ x) := by
    unfold frameDeriv
    rw [show (fun y => Real.sin (φ y)) = Real.sin ∘ φ from rfl,
      mfderiv_comp x hs.hasMFDerivAt.mdifferentiableAt hφ, hs.hasMFDerivAt.mfderiv]
    rfl
  unfold phaseQuat
  rw [frameDeriv_fun_add e i (g := fun y => Real.sin (φ y) • imQ (direction he u y)) hcm
    (hsm.smul hm), e1,
    frameDeriv_fun_smul e i hsm hm, hN, e2]
  simp only [Quaternion.coe_neg, smul_add, smul_smul]
  abel

/-- **Phases** about the direction move the one-form by twice the differential. -/
theorem conjugationForm_phaseQuat (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {φ : M → ℝ} {x : M}
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) :
    conjugationForm he u (fun y => phaseQuat (direction he u y) (φ y)) x =
      fun i => 2 * frameDeriv e i φ x := by
  funext i
  simp only [conjugationForm, mulFrameVec, frameDeriv_phaseQuat hdir hφ i]
  rw [imVec_derivPhase_dotProduct (hn x)
    (direction_dotProduct_frameDeriv_of_unit hdir hn i x) (φ x) _]

/-- A quaternion which fixes a unit vector is a phase, whatever angle realises it. -/
theorem eq_phaseQuat_of_commute {p : ℍ[ℝ]} {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (h : imQ n * p = p * imQ n) {φ : ℝ} (hc : Real.cos φ = p.re)
    (hs : Real.sin φ = imVec p ⬝ᵥ n) : p = phaseQuat n φ := by
  rw [(eq_re_add_smul_imQ_of_commute hn h).1, phaseQuat, hc, hs]

/-- Two conjugators of the same directions differ by a quaternion which fixes the first. -/
theorem commute_mul_star_of_conjugate {g g' : ℍ[ℝ]} (hg : normSq g = 1) (hg' : normSq g' = 1)
    {n n' : Fin 3 → ℝ} (h : imQ n' = star g * imQ n * g) (h' : imQ n' = star g' * imQ n * g') :
    imQ n * (g' * star g) = g' * star g * imQ n ∧ normSq (g' * star g) = 1 ∧
      g' = g' * star g * g := by
  have hs : star g * g = 1 := by rw [Quaternion.star_mul_self, hg, Quaternion.coe_one]
  have hs' : g * star g = 1 := by rw [Quaternion.self_mul_star, hg, Quaternion.coe_one]
  have hk : g' * star g' = 1 := by rw [Quaternion.self_mul_star, hg', Quaternion.coe_one]
  refine ⟨?_, by rw [map_mul, hg', Quaternion.normSq_star, hg, one_mul], ?_⟩
  · have e1 : imQ n * g' = g' * imQ n' := by
      rw [h', ← mul_assoc, ← mul_assoc, hk, one_mul]
    have e2 : imQ n' * star g = star g * imQ n := by
      rw [h, mul_assoc, hs', mul_one]
    rw [← mul_assoc, e1, mul_assoc, e2, ← mul_assoc]
  · rw [mul_assoc, hs, mul_one]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The curl of the difference** of a conjugated one-form and another one is the difference of
the curvatures, where the conjugated direction is the direction of the other field. -/
theorem frameCurl_conjugate_sub {v : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1) {W : Set M} (hW : IsOpen W)
    (hv : ∀ x ∈ W, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    {a b : M → Fin 3 → ℝ} (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {x : M} (hx : x ∈ W) (k : Fin 3) :
    frameCurl he (fun i y => a y i + conjugationForm he u g y i - b y i) k x =
      curvature he u x (a x) (fun i => frameDeriv e i a x) (k + 1) (k + 2) -
        curvature he v x (b x) (fun i => frameDeriv e i b x) (k + 1) (k + 2) := by
  obtain ⟨w, -, -, hw⟩ := exists_field_direction (e := e)
    (v := fun y => conjVec (g y) (direction he u y))
    (by
      simp only [conjVec]
      exact imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hg)
          (imQCLM.contMDiff.comp hdir)) hg))
    (fun y => by rw [conjVec_dotProduct_conjVec, hg1, hn]; norm_num) he
  have hw' : ∀ y, imQ (direction he w y) = star (g y) * imQ (direction he u y) * g y := fun y => by
    rw [hw]
    exact imQ_conjVec _ _
  have hev : direction he w =ᶠ[𝓝 x] direction he v := by
    filter_upwards [hW.mem_nhds hx] with y hy
    have h1 := (hw' y).trans (hv y hy).symm
    simpa only [imVec_imQ] using congrArg imVec h1
  have hc : curvature he w x (a x + conjugationForm he u g x)
        (fun i => frameDeriv e i a x + frameDeriv e i (conjugationForm he u g) x)
        (k + 1) (k + 2) =
      curvature he u x (a x) (fun i => frameDeriv e i a x) (k + 1) (k + 2) := by
    have h1 := congrFun (congrArg Prod.snd (seibergWittenAt_conjugationJet hdir hn hg hg1 hw' 0 x
      ((0, a x), fun i => (0, frameDeriv e i a x)))) k
    have h0 : ∀ n v, quadratic n 0 v = 0 := fun n v => by
      simp [quadratic, spinorInner, clifford, Complex.ext_iff]
    simp only [seibergWittenAt, conjugationJet, zero_mul, h0] at h1
    linarith
  rw [← hc]
  have hθ := contMDiff_conjugationForm hdir hg
  have hd : ∀ i j, frameDeriv e i (fun y => a y j + conjugationForm he u g y j - b y j) x =
      frameDeriv e i a x j + frameDeriv e i (conjugationForm he u g) x j -
        frameDeriv e i b x j := fun i j => by
    have hproj : ∀ {f : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
        frameDeriv e i (fun y => f y j) x = frameDeriv e i f x j := fun hf =>
      frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
        (hf.mdifferentiableAt (by simp))
    have hF := ((contMDiff_pi_space.1 ((ha.add hθ).sub hb)) j).mdifferentiableAt (x := x)
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hG := ((contMDiff_pi_space.1 hb) j).mdifferentiableAt (x := x)
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h1 := frameDeriv_fun_add e i hF hG
    simp only [Pi.sub_apply, Pi.add_apply, sub_add_cancel] at h1
    rw [frameDeriv_fun_add e i (((contMDiff_pi_space.1 ha) j).mdifferentiableAt (by simp))
      (((contMDiff_pi_space.1 hθ) j).mdifferentiableAt (by simp)), hproj ha, hproj hθ,
      hproj hb] at h1
    linarith
  have hdd : ∀ i, frameDeriv e i (direction he w) x = frameDeriv e i (direction he v) x := by
    intro i
    unfold frameDeriv
    rw [hev.mfderiv_eq]
    rfl
  simp only [frameCurl, hd, curvature, hev.eq_of_nhds, hdd, Pi.add_apply, Fin.sum_univ_three]
  ring

end SeibergWitten.Cylinder
