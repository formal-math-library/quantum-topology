/-
Phases between two solutions of the Seiberg-Witten equations near a point.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxChart
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxMeasure
import Canon.Lemmas.SeibergWitten.LargeField.LineConnection

/-!
# Phases between two paths

A function of length one may take one path of forms and spinors nearly to another, near a point. In
coordinates this is a statement on sections and connections. Two such functions are near each other,
if the section is long at some point near by.

## Main definition

* `SeibergWitten.VortexPosition.IsPhaseAt`: these functions.

## Main results

* `SeibergWitten.VortexPosition.exists_isPhaseAt`: phases in coordinates.
* `SeibergWitten.VortexPosition.norm_sub_le_of_isPhaseAt`: two phases are near each other.
-/

open Complex EmbeddedContact Manifold Metric SeibergWitten.LargeField Set
open FurtherProofs.InstantonKnot (cylinderFrame)
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Half the difference of the one-forms of two paths, along the frame of `ℝ × Y`. -/
def halfDifference (z z' : ℝ → MonopoleFloer.Field Y) : Fin 4 → ℝ × Y → ℝ :=
  Fin.cons (α := fun _ => ℝ × Y → ℝ) 0 fun k p => ((z p.1).1 p.2 k - (z' p.1).1 p.2 k) / 2

/-- Near `p` the function `g` is a phase between the paths `z` and `z'`: it takes one to the other,
up to `δ` for the parts `φ` and `φ'` of the spinors and up to `δ ρ` for the one-forms. -/
structure IsPhaseAt (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (φ φ' : ℝ → Y → ℍ[ℝ]) (δ ρ : ℝ)
    (z z' : ℝ → MonopoleFloer.Field Y) (g : ℝ × Y → ℂ) (p : ℝ × Y) : Prop where
  contMDiffAt : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g p
  norm_eq_one : ‖g p‖ = 1
  norm_sub_le : ‖spinorSMul (direction he u p.2) (g p) (φ p.1 p.2) - φ' p.1 p.2‖ ≤ δ
  norm_frameDeriv_sub_le (k : Fin 4) :
    ‖frameDeriv (cylinderFrame e) k g p - halfDifference z z' k p * I * g p‖ ≤ δ * ρ

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]} {z z' : ℝ → MonopoleFloer.Field Y} {x : ℂ × ℂ}

/-- The connections of two paths in coordinates differ by half the difference of the one-forms. -/
theorem lineConnection_sub (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hx : Function.Injective (boxDeriv Φ x)) (hq : ‖q x‖ = 1) (k : Fin 4) :
    lineConnection he u (fun t => (z t).1) Φ q x (boxFrame he Φ x k) -
      lineConnection he u (fun t => (z' t).1) Φ q x (boxFrame he Φ x k) =
        halfDifference z z' k (Φ x) := by
  rw [lineConnection_apply, lineConnection_apply, ← inner_sub_right, boxDeriv_boxFrame he hx]
  refine Fin.cases ?_ (fun i => ?_) k
  · have h1 (j : Fin 3) : (he.toBasisAt (mem_univ (Φ x).2)).equivFun
        (cylinderFrame e 0 (Φ x)).2 j = 0 :=
      congrFun (map_zero (he.toBasisAt (mem_univ (Φ x).2)).equivFun) j
    simp [h1, halfDifference]
  · have h1 (j : Fin 3) : (he.toBasisAt (mem_univ (Φ x).2)).equivFun
        (cylinderFrame e i.succ (Φ x)).2 j = if i = j then 1 else 0 := by
      rw [← Module.Basis.equivFun_self (he.toBasisAt (mem_univ (Φ x).2)), he.toBasisAt_coe]
      rfl
    simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 : halfDifference z z' i.succ (Φ x) =
        ((z (Φ x).1).1 (Φ x).2 i - (z' (Φ x).1).1 (Φ x).2 i) / 2 := rfl
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, rightForm, rightForm,
      sub_sub_sub_cancel_left, ← sub_smul, mul_smul_comm, inner_neg_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_mul, hq, norm_imQ (hn _), h2]
    ring

/-- The part of a path along a field as a multiple of a unit spinor. -/
theorem spinorSMul_lineCoordinate (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hq : ‖q x‖ = 1 ∧ imQ (v (Φ x).2) * q x = q x * imQ (direction he u (Φ x).2)) :
    spinorSMul (direction he u (Φ x).2) (lineCoordinate he u v z Φ q x) (q x) =
      alphaPath he u v z (Φ x).1 (Φ x).2 := by
  rw [lineCoordinate, spinorInner_eq_spinorQuotient]
  exact spinorSMul_spinorQuotient (hn _) hq.2 (imQ_mul_alphaPart (hv1 _) (hn _)) hq.1

/-- **Phases in coordinates** as phases on `ℝ × Y`. The parts `φ` and `φ'` of the spinors are the
multiples `w` and `w'` of a unit spinor `q`. -/
theorem exists_isPhaseAt {X : Y → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V B : Set (ℂ × ℂ)} (hV : IsOpen V) (hΦ : IsBox X V Φ J)
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hB : IsOpen B) (hBV : B ⊆ V)
    {f w w' : ℂ × ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f B) {φ φ' : ℝ → Y → ℍ[ℝ]}
    (hφ : ∀ p ∈ B, ‖q p‖ = 1 ∧
      φ (Φ p).1 (Φ p).2 = spinorSMul (direction he u (Φ p).2) (w p) (q p) ∧
      φ' (Φ p).1 (Φ p).2 = spinorSMul (direction he u (Φ p).2) (w' p) (q p)) {C ε δ ρ : ℝ}
    (hε : ε ≤ δ) (hε0 : 0 ≤ ε) (hC : ε * C ≤ δ) (hρ : 0 ≤ ρ)
    (h : ∀ p ∈ B, (∀ k, ‖boxFrame he Φ p k‖ ≤ C) ∧ ‖f p‖ = 1 ∧ ‖f p * w p - w' p‖ ≤ ε ∧
      ∀ x, |lineConnection he u (fun t => (z t).1) Φ q p x - (conj (f p) * fderiv ℝ f p x).im -
        lineConnection he u (fun t => (z' t).1) Φ q p x| ≤ ε * ρ * ‖x‖) :
    ∃ g : ℝ × Y → ℂ, ∀ p ∈ B, IsPhaseAt he u φ φ' δ ρ z z' g (Φ p) := by
  obtain ⟨Θ, hΘs, hΘt, -, hΘΦ, hΘ, -⟩ := hΦ.exists_openPartialHomeomorph hV
  refine ⟨fun p => f (Θ p), fun p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h p hp
  have hpV := hBV hp
  have h5 : Θ (Φ p) = p := by
    rw [← hΘΦ]
    exact Θ.right_inv (hΘt ▸ hpV)
  have h6 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p => f (Θ p)) (Φ p) := by
    have h7 : ContDiffAt ℝ ∞ f (Θ (Φ p)) := by
      rw [h5]
      exact hf.contDiffAt (hB.mem_nhds hp)
    exact h7.contMDiffAt.comp (Φ p) (hΘ.contMDiffAt (Θ.open_source.mem_nhds
      (hΘs ▸ mem_image_of_mem Φ hpV)))
  refine ⟨h6, by rw [h5, h2], ?_, fun k => ?_⟩
  · have h8 : direction he u (Φ p).2 0 ^ 2 + direction he u (Φ p).2 1 ^ 2 +
        direction he u (Φ p).2 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn (Φ p).2
    rw [(hφ p hp).2.1, (hφ p hp).2.2, spinorSMul_spinorSMul h8, ← Cylinder.spinorSMul_sub_left,
      Cylinder.norm_spinorSMul_eq h8, (hφ p hp).1, mul_one, h5, mul_comm]
    exact h3.trans hε
  · have h7 : frameDeriv (cylinderFrame e) k (fun p => f (Θ p)) (Φ p) =
        fderiv ℝ f p (boxFrame he Φ p k) := by
      have h8 := mfderiv_comp p (h6.mdifferentiableAt (by simp))
        ((hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp))
      have h9 : (fun p => f (Θ p)) ∘ Φ =ᶠ[𝓝 p] f := by
        filter_upwards [hV.mem_nhds hpV] with p hp
        simp only [Function.comp_apply]
        rw [← hΘΦ, Θ.right_inv (hΘt ▸ hp)]
      rw [h9.mfderiv_eq, mfderiv_eq_fderiv] at h8
      refine Eq.symm ((congrArg (fun L => L (boxFrame he Φ p k)) h8).trans ?_)
      have h10 := (congrArg (fun L => L (boxFrame he Φ p k)) (hΦ.mfderiv_eq hV hpV)).trans
        (boxDeriv_boxFrame he (hΦ.injective_boxDeriv p hpV) k)
      exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => f (Θ p)) (Φ p)) h10
    have h8 := re_conj_mul_fderiv_eq_zero hB hf (fun p hp => (h p hp).2.1) hp (boxFrame he Φ p k)
    have h9 := h4 (boxFrame he Φ p k)
    rw [sub_right_comm, lineConnection_sub hn (hΦ.injective_boxDeriv p hpV) (hφ p hp).1] at h9
    rw [h7, h5]
    set D := fderiv ℝ f p (boxFrame he Φ p k)
    set m := halfDifference z z' k (Φ p)
    have h10 : conj (f p) * (D - m * I * f p) = ((conj (f p) * D).im - m : ℝ) * I := by
      have h11 : conj (f p) * f p = 1 := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq, h2, one_pow, ofReal_one]
      have h12 : conj (f p) * D = (conj (f p) * D).im * I := by
        apply Complex.ext
        · simpa using h8
        · simp
      rw [mul_sub, h12]
      push_cast
      simp
      linear_combination -m * I * h11
    have h11 := congrArg norm h10
    rw [norm_mul, RCLike.norm_conj, h2, one_mul, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_sub_comm] at h11
    rw [h11]
    refine h9.trans ((mul_le_mul_of_nonneg_left (h1 k) (by positivity)).trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hC hρ

/-- The gauge transform by a phase is near the other path, if the parts `β` are small. -/
theorem IsPhaseAt.norm_gaugeField_snd_sub_le {δ ρ t : ℝ} {y : Y} {g : ℝ × Y → ℂ}
    (h : IsPhaseAt he u (alphaPath he u v z) (alphaPath he u v z') δ ρ z z' g (t, y))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) :
    ‖(MonopoleFloer.gaugeField he u (fun y => g (t, y)) (z t)).2 y - (z' t).2 y‖ ≤
      δ + ‖betaPath he u v z t y‖ + ‖betaPath he u v z' t y‖ := by
  have h1 := h.norm_sub_le
  have h2 : (MonopoleFloer.gaugeField he u (fun y => g (t, y)) (z t)).2 y - (z' t).2 y =
      (spinorSMul (direction he u y) (g (t, y)) (alphaPath he u v z t y) -
        alphaPath he u v z' t y) +
      spinorSMul (direction he u y) (g (t, y)) (betaPath he u v z t y) -
        betaPath he u v z' t y := by
    rw [← alphaPath_add_betaPath (he := he) (u := u) (v := v) (z := z') t y]
    show spinorSMul (direction he u y) (g (t, y)) ((z t).2 y) - _ = _
    rw [← alphaPath_add_betaPath (he := he) (u := u) (v := v) (z := z) t y, spinorSMul_add]
    abel
  have h3 : ‖spinorSMul (direction he u y) (g (t, y)) (betaPath he u v z t y)‖ =
      ‖betaPath he u v z t y‖ := by
    rw [Cylinder.norm_spinorSMul_eq (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y),
      h.norm_eq_one, one_mul]
  rw [h2]
  refine (_root_.norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
  rw [h3]
  exact add_le_add_left h1 _

section General

variable {φ φ' : ℝ → Y → ℍ[ℝ]} {δ ρ : ℝ}

/-- **The gauge transform by a phase** is near the other path. -/
theorem IsPhaseAt.norm_gaugeField_fst_sub_le {t : ℝ} {y : Y} {g : ℝ × Y → ℂ}
    (h : IsPhaseAt he u φ φ' δ ρ z z' g (t, y)) :
    ‖deriv (fun s => g (s, y)) t‖ ≤ δ * ρ ∧
      ‖(MonopoleFloer.gaugeField he u (fun y => g (t, y)) (z t)).1 y - (z' t).1 y‖ ≤
        2 * (δ * ρ) := by
  have h0 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) g (t, y) :=
    h.contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · have h1 := h.norm_frameDeriv_sub_le 0
    rw [FurtherProofs.InstantonKnot.frameDeriv_cylinderFrame_zero h0] at h1
    simpa [halfDifference] using h1
  · refine (pi_norm_le_iff_of_nonneg (by
      linarith [(norm_nonneg _).trans (h.norm_frameDeriv_sub_le 0)])).2 fun k => ?_
    have h1 := h.norm_frameDeriv_sub_le k.succ
    rw [FurtherProofs.InstantonKnot.frameDeriv_cylinderFrame_succ h0] at h1
    have h2 : halfDifference z z' k.succ (t, y) = ((z t).1 y k - (z' t).1 y k) / 2 := rfl
    rw [h2] at h1
    have h3 : g (t, y) ≠ 0 := norm_ne_zero_iff.1 (h.norm_eq_one ▸ one_ne_zero)
    have h4 : ((MonopoleFloer.gaugeField he u (fun y => g (t, y)) (z t)).1 y - (z' t).1 y) k =
        -2 * ((g (t, y))⁻¹ * (frameDeriv e k (fun y => g (t, y)) y -
          (((z t).1 y k - (z' t).1 y k) / 2 : ℝ) * I * g (t, y))).im := by
      have h5 : (MonopoleFloer.gaugeField he u (fun y => g (t, y)) (z t)).1 y k =
          (z t).1 y k - 2 * ((g (t, y))⁻¹ * frameDeriv e k (fun y => g (t, y)) y).im := rfl
      rw [mul_sub, mul_comm _ (g (t, y)), inv_mul_cancel_left₀ h3, sub_im, im_ofReal_mul,
        I_im, Pi.sub_apply, h5]
      ring
    rw [h4, norm_mul, norm_neg, Real.norm_two]
    refine mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans ?_) zero_le_two
    rwa [norm_mul, norm_inv, h.norm_eq_one, inv_one, one_mul]

/-- The derivative of the quotient of two phases is small. -/
theorem IsPhaseAt.norm_frameDeriv_conj_mul_le {g g' : ℝ × Y → ℂ} {p : ℝ × Y}
    (h : IsPhaseAt he u φ φ' δ ρ z z' g p) (h' : IsPhaseAt he u φ φ' δ ρ z z' g' p) (k : Fin 4) :
    ‖frameDeriv (cylinderFrame e) k (fun p => conj (g' p) * g p) p‖ ≤ 2 * (δ * ρ) := by
  have h1 := h'.contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => conj (g' p)) p :=
    conjCLE.differentiable.differentiableAt.comp_mdifferentiableAt h1
  have h3 : frameDeriv (cylinderFrame e) k (fun p => conj (g' p)) p =
      conj (frameDeriv (cylinderFrame e) k g' p) :=
    frameDeriv_clm_apply _ k (conjCLE : ℂ →L[ℝ] ℂ) h1
  set m := halfDifference z z' k p
  have h4 : frameDeriv (cylinderFrame e) k (fun p => conj (g' p) * g p) p =
      conj (g' p) * (frameDeriv (cylinderFrame e) k g p - m * I * g p) +
        conj (frameDeriv (cylinderFrame e) k g' p - m * I * g' p) * g p := by
    rw [frameDeriv_fun_mul _ k h2 (h.contMDiffAt.mdifferentiableAt (by simp)), h3]
    simp
    ring
  rw [h4, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, RCLike.norm_conj, h'.norm_eq_one, one_mul]
    exact h.norm_frameDeriv_sub_le k
  · rw [norm_mul, RCLike.norm_conj, h.norm_eq_one, mul_one]
    exact h'.norm_frameDeriv_sub_le k

/-- **Two phases** are near each other where the spinor is long. -/
theorem IsPhaseAt.norm_sub_mul_norm_le {g g' : ℝ × Y → ℂ} {p : ℝ × Y}
    (h : IsPhaseAt he u φ φ' δ ρ z z' g p) (h' : IsPhaseAt he u φ φ' δ ρ z z' g' p)
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) :
    ‖g p - g' p‖ * ‖φ p.1 p.2‖ ≤ 2 * δ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub
    (spinorSMul (direction he u p.2) (g p) (φ p.1 p.2)) (φ' p.1 p.2)
    (spinorSMul (direction he u p.2) (g' p) (φ p.1 p.2))
  rw [← Cylinder.spinorSMul_sub_left, Cylinder.norm_spinorSMul_eq
    (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn p.2),
    norm_sub_rev _ (spinorSMul _ _ _)] at h1
  linarith [h.norm_sub_le, h'.norm_sub_le]

/-- **Two phases** are near each other, if the spinor is long at a point near by. -/
theorem norm_sub_le_of_isPhaseAt
    {X : Y → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hΦ : IsBox X V Φ J)
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {a c R : ℝ} {y : ℂ × ℂ}
    (hR : ball x R ⊆ V) (hc : ∀ p ∈ ball x R, ∀ i, ‖boxForms he Φ p i‖ ≤ c) {g g' : ℝ × Y → ℂ}
    (hg : ∀ p ∈ ball x R, IsPhaseAt he u φ φ' δ ρ z z' g (Φ p) ∧
      IsPhaseAt he u φ φ' δ ρ z z' g' (Φ p))
    (hy : y ∈ ball x R) (ha : 0 < a) (hφ : a ≤ ‖φ (Φ y).1 (Φ y).2‖) :
    ‖g (Φ x) - g' (Φ x)‖ ≤ 2 * δ / a + 8 * c * (δ * ρ) * R := by
  have hx : x ∈ ball x R := mem_ball_self ((dist_nonneg).trans_lt hy)
  have h1 (p) (hp : p ∈ ball x R) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ)
      (fun p => conj (g' p) * g p) (Φ p) :=
    (conjCLE.differentiable.differentiableAt.comp_mdifferentiableAt
      ((hg p hp).2.contMDiffAt.mdifferentiableAt (by simp))).mul
        ((hg p hp).1.contMDiffAt.mdifferentiableAt (by simp))
  have h2 (p) (hp : p ∈ ball x R) : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p :=
    (hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds (hR hp))).mdifferentiableAt (by simp)
  have h3 (p) (hp : p ∈ ball x R) := ((h1 p hp).comp p (h2 p hp)).differentiableAt
  have h4 (p) (hp : p ∈ ball x R) :
      ‖fderiv ℝ ((fun p => conj (g' p) * g p) ∘ Φ) p‖ ≤ 8 * c * (δ * ρ) := by
    have h5 : 0 ≤ c := (norm_nonneg _).trans (hc p hp 0)
    have h6 : 0 ≤ δ * ρ := (norm_nonneg _).trans ((hg p hp).1.norm_frameDeriv_sub_le 0)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h7 : fderiv ℝ ((fun p => conj (g' p) * g p) ∘ Φ) p w = ∑ i, boxForms he Φ p i w •
        frameDeriv (cylinderFrame e) i (fun p => conj (g' p) * g p) (Φ p) := by
      have h8 := mfderiv_comp p (h1 p hp) (h2 p hp)
      rw [mfderiv_eq_fderiv] at h8
      refine (congrArg (fun L => L w) h8).trans ?_
      have h9 := (congrArg (fun L => L w) (hΦ.mfderiv_eq hV (hR hp))).trans (boxDeriv_eq_sum he w)
      refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => conj (g' p) * g p) (Φ p))
        h9).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _))
    rw [h7]
    refine (norm_sum_le_of_le (f := _) _ fun i _ => ?_).trans_eq
      (b := ∑ _i : Fin 4, c * ‖w‖ * (2 * (δ * ρ))) ?_
    · rw [norm_smul]
      exact mul_le_mul ((boxForms he Φ p i).le_of_opNorm_le (hc p hp i) w)
        ((hg p hp).1.norm_frameDeriv_conj_mul_le (hg p hp).2 i) (norm_nonneg _) (by positivity)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
      ring
  have h5 := (convex_ball x R).norm_image_sub_le_of_norm_fderiv_le h3 h4 hy hx
  have h6 (p) (hp : p ∈ ball x R) :
      ‖conj (g' (Φ p)) * g (Φ p) - 1‖ = ‖g (Φ p) - g' (Φ p)‖ := by
    have h7 : conj (g' (Φ p)) * g (Φ p) - 1 = conj (g' (Φ p)) * (g (Φ p) - g' (Φ p)) := by
      rw [mul_sub, mul_comm _ (g' (Φ p)), mul_conj, normSq_eq_norm_sq, (hg p hp).2.norm_eq_one,
        one_pow, ofReal_one]
    rw [h7, norm_mul, RCLike.norm_conj, (hg p hp).2.norm_eq_one, one_mul]
  have h7 : ‖g (Φ y) - g' (Φ y)‖ ≤ 2 * δ / a := (le_div_iff₀ ha).2
    ((mul_le_mul_of_nonneg_left hφ (norm_nonneg _)).trans
      ((hg y hy).1.norm_sub_mul_norm_le (hg y hy).2 hn))
  rw [← h6 y hy] at h7
  rw [← h6 x hx]
  have h8 : 0 ≤ c := (norm_nonneg _).trans (hc x hx 0)
  have h9 : 0 ≤ δ * ρ := (norm_nonneg _).trans ((hg x hx).1.norm_frameDeriv_sub_le 0)
  have h10 : ‖x - y‖ ≤ R := by
    rw [← dist_eq_norm, dist_comm]
    exact (mem_ball.1 hy).le
  have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 8 * c * (δ * ρ) by positivity)
  simp only [Function.comp_apply] at h5
  linarith [norm_sub_le_norm_sub_add_norm_sub (conj (g' (Φ x)) * g (Φ x))
    (conj (g' (Φ y)) * g (Φ y)) 1]

end General

end SeibergWitten.VortexPosition
