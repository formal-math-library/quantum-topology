/-
The linearised Seiberg-Witten equations on slow fields, in a frame.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FastValue
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowPart

/-!
# Slow fields in the frame of a flat vortex

In the frame of a flat vortex the slow variations and the slow values are those with first component
only. On them the symbols of the linearised equations along the vortex, and those of the formal
adjoint, do not contribute to the second component of the values.

## Main results

* `SeibergWitten.VortexSurface.IsFlatFrame.slowHalf_halfIsometry`: the slow part of a field.
* `SeibergWitten.VortexSurface.IsFlatFrame.norm_snd_sum_pathSymbol_le`: the equations in a normal
  plane.
-/

open Complex Manifold SeibergWitten.LargeField MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

namespace IsFlatFrame

variable {v n m : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]} (h : IsFlatFrame v n τ ν w) (hm1 : m ⬝ᵥ m = 1)
  (hm : ν * imQ m = imQ v * ν)
include h hm

/-- The planes of a frame. -/
theorem mul_plane : τ * imQ m = -(imQ v * τ) := by
  obtain ⟨-, -, h3, h4, -⟩ := h.rules
  have h5 : ν * star τ * ν = -τ := by
    have := h3 τ
    rwa [← h.normal_eq] at this
  rw [← neg_inj, ← neg_mul, ← h5, mul_assoc (ν * star τ), hm, ← neg_inj, ← h4, h5]
  noncomm_ring

/-- The conjugate base vector and the planes of a frame. -/
theorem plane_mul_star (q : ℍ[ℝ]) : imQ m * (star τ * q) = -(star τ * (imQ v * q)) := by
  have h1 (a : Fin 3 → ℝ) : star (imQ a) = -imQ a := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 := congrArg star (h.mul_plane hm)
  rw [star_mul, star_neg, star_mul, h1, h1, neg_mul, mul_neg, neg_neg, neg_eq_iff_eq_neg] at h2
  rw [← mul_assoc, h2, neg_mul, mul_assoc]

include hm1 in
/-- The frame as a frame for the planes. -/
theorem isPlaneFrame : IsPlaneFrame v m ν τ :=
  ⟨h.direction, hm1, h.norm_normal, h.norm_base, hm.symm, by rw [h.mul_plane hm, neg_neg]⟩

/-- The slow part of a value, in a frame. -/
theorem slowValue_flatCopair (x y : EuclideanSpace ℂ (Fin 2)) :
    slowValue v m n (flatCopair v n τ ν w x y) = flatCopair v n τ ν w 0 y := by
  obtain ⟨-, -, -, h4, h5, -⟩ := h.rules
  have h10 := h.plane_mul_star hm
  have h12 : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self h.spinorDirection
  have h13 : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self h.direction
  refine pair_ext ?_ ?_
  · show betaPart v v (lineValue v (x 0) - ν * star τ * lineValue v (y 0)) =
      lineValue v 0 - ν * star τ * lineValue v (y 0)
    have h14 (a : ℂ) : imQ v * (lineValue v a * imQ v) = -lineValue v a := by
      rw [lineValue_mul_imQ, ← mul_assoc, h13, neg_one_mul]
    generalize ν * star τ = j at *
    simp only [betaPart, mul_sub, sub_mul, h4, mul_assoc, neg_mul, h14, mul_neg,
      show lineValue v 0 = 0 by simp [lineValue]]
    module
  · show betaPart m n (star τ * (w * lineValue n (y 1) - ν * star τ * (w * lineValue n (x 1)))) =
      star τ * (w * lineValue n (y 1) - ν * star τ * (w * lineValue n 0))
    have h14 (a : ℂ) : imQ n * (lineValue n a * imQ n) = -lineValue n a := by
      rw [lineValue_mul_imQ, ← mul_assoc, h12, neg_one_mul]
    generalize ν * star τ = j at *
    simp only [betaPart, h10, mul_sub, sub_mul, h4, h5, neg_mul, mul_assoc, h14, mul_neg,
      show lineValue n 0 = 0 by simp [lineValue], mul_zero]
    module

/-- The slow part of a variation, in a frame. -/
theorem slowPart_flatPair (x y : EuclideanSpace ℂ (Fin 2)) :
    slowPart v m n (flatPair v n τ ν w x y) = flatPair v n τ ν w x 0 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := h.rules
  have h10 := h.plane_mul_star hm
  have h12 : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self h.spinorDirection
  have h13 : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self h.direction
  refine pair_ext ?_ ?_
  · show alphaPart m v (star τ * (lineValue v (y 0) - ν * star τ * lineValue v (x 0))) =
      star τ * (lineValue v 0 - ν * star τ * lineValue v (x 0))
    have h14 (a : ℂ) : imQ v * (lineValue v a * imQ v) = -lineValue v a := by
      rw [lineValue_mul_imQ, ← mul_assoc, h13, neg_one_mul]
    generalize ν * star τ = j at *
    simp only [alphaPart, mul_sub, sub_mul, h10, h4, neg_mul, mul_assoc, h14, mul_neg, neg_neg,
      show lineValue v 0 = 0 by simp [lineValue], mul_zero]
    module
  · show alphaPart v n (w * lineValue n (x 1) - ν * star τ * (w * lineValue n (y 1))) =
      w * lineValue n (x 1) - ν * star τ * (w * lineValue n 0)
    have h14 (a : ℂ) : imQ n * (lineValue n a * imQ n) = -lineValue n a := by
      rw [lineValue_mul_imQ, ← mul_assoc, h12, neg_one_mul]
    generalize ν * star τ = j at *
    simp only [alphaPart, mul_sub, sub_mul, h4, h5, neg_mul, mul_assoc, h14, mul_neg, neg_neg,
      show lineValue n 0 = 0 by simp [lineValue], mul_zero]
    module

variable {s : ℝ} (hs : s = 1 ∨ s = -1)
include hs

/-- The slow part of a field, in a frame. -/
theorem slowHalf_halfIsometry
    (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    slowHalf s v m n (h.halfIsometry s a) = h.halfIsometry s (WithLp.toLp 2 (a.fst, 0)) := by
  rcases hs with rfl | rfl
  · rw [(h.halfIsometry_apply _).1, (h.halfIsometry_apply _).1]
    exact (if_pos one_pos).trans (h.slowPart_flatPair hm _ _)
  · rw [(h.halfIsometry_apply _).2, (h.halfIsometry_apply _).2]
    exact (if_neg (by norm_num)).trans (h.slowValue_flatCopair hm _ _)

/-- The fast part of a field, in a frame. -/
theorem norm_snd_halfIsometry_symm_le (U : SpinorPair) :
    ‖((h.halfIsometry s).symm U).snd‖ ≤ ‖U - slowHalf s v m n U‖ := by
  obtain ⟨a, rfl⟩ := (h.halfIsometry s).surjective U
  have h1 : a - WithLp.toLp 2 (a.fst, 0) = WithLp.toLp 2 (0, a.snd) :=
    WithLp.ofLp_injective 2 (Prod.ext (sub_self _) (sub_zero _))
  rw [LinearIsometryEquiv.symm_apply_apply, h.slowHalf_halfIsometry hm hs, ← map_sub,
    LinearIsometryEquiv.norm_map, h1, WithLp.norm_toLp_snd]

/-- The symbols of the equations along the base, on slow fields. -/
theorem norm_snd_pathSymbol_le (W : SpinorPair) :
    ‖((h.halfIsometry (-s)).symm (pathSymbol s τ W)).snd‖ ≤ ‖W - slowHalf s v m n W‖ ∧
      ‖((h.halfIsometry (-s)).symm (pathSymbol s (imQ v * τ) W)).snd‖ ≤
        ‖W - slowHalf s v m n W‖ := by
  have h0 := h.norm_snd_halfIsometry_symm_le hm hs W
  obtain ⟨a, rfl⟩ := (h.halfIsometry s).surjective W
  rw [LinearIsometryEquiv.symm_apply_apply] at h0
  have h1 {a b : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))} {W : SpinorPair}
      (hW : W = h.halfIsometry (-s) b) (hb : ‖b.snd‖ = ‖a.snd‖) {r : ℝ} (ha : ‖a.snd‖ ≤ r) :
      ‖((h.halfIsometry (-s)).symm W).snd‖ ≤ r := by
    rw [hW, LinearIsometryEquiv.symm_apply_apply, hb]
    exact ha
  have h2 : ‖-(I • a.snd)‖ = ‖a.snd‖ := by rw [norm_neg, norm_smul, norm_I, one_mul]
  rcases hs with rfl | rfl
  · refine ⟨h1 (b := a) ?_ rfl h0, h1 (b := WithLp.toLp 2 (I • a.fst, -(I • a.snd))) ?_ h2 h0⟩
    · rw [(h.halfIsometry_apply _).1, (h.halfIsometry_apply _).2]
      exact h.pathSymbol_base _ _
    · rw [(h.halfIsometry_apply _).1, (h.halfIsometry_apply _).2]
      exact h.pathSymbol_base_I _ _
  · rw [neg_neg] at *
    refine ⟨h1 (b := WithLp.toLp 2 (-a.fst, -a.snd)) ?_ (norm_neg a.snd) h0,
      h1 (b := WithLp.toLp 2 (I • a.fst, -(I • a.snd))) ?_ h2 h0⟩
    · rw [(h.halfIsometry_apply _).1, (h.halfIsometry_apply _).2]
      exact h.adjointSymbol_base _ _
    · rw [(h.halfIsometry_apply _).1, (h.halfIsometry_apply _).2]
      exact h.adjointSymbol_base_I _ _

include hm1 in
/-- **The linearised equations and their formal adjoint on nearly slow fields**, in one normal
plane. -/
theorem norm_snd_sum_pathSymbol_le (D : ℍ[ℝ] →ₗ[ℝ] SpinorPair) (Z : SpinorPair) :
    ‖((h.halfIsometry (-s)).symm (pathSymbol s ν (D ν) +
      pathSymbol s (imQ v * ν) (D (imQ v * ν)) + Z)).snd‖ ≤
      ‖∑ k, pathSymbol s (unit k) (D (unit k)) + Z‖ + ‖D τ - slowHalf s v m n (D τ)‖ +
        ‖D (imQ v * τ) - slowHalf s v m n (D (imQ v * τ))‖ := by
  have h1 : ∑ k, pathSymbol s (unit k) (D (unit k)) = pathSymbol s ν (D ν) +
      pathSymbol s (imQ v * ν) (D (imQ v * ν)) + pathSymbol s τ (D τ) +
        pathSymbol s (imQ v * τ) (D (imQ v * τ)) :=
    (h.isPlaneFrame hm1 hm).sum_unit (((symbolBilin s).toLinearMap₁₂).compl₂ D)
  have h2 : pathSymbol s ν (D ν) + pathSymbol s (imQ v * ν) (D (imQ v * ν)) + Z =
      ∑ k, pathSymbol s (unit k) (D (unit k)) + Z - pathSymbol s τ (D τ) -
        pathSymbol s (imQ v * τ) (D (imQ v * τ)) := by
    rw [h1]
    abel
  rw [h2, map_sub, map_sub, WithLp.sub_snd, WithLp.sub_snd]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_
    (h.norm_snd_pathSymbol_le hm hs _).1)) (h.norm_snd_pathSymbol_le hm hs _).2)
  exact (WithLp.norm_snd_le _ _).trans_eq ((h.halfIsometry (-s)).symm.norm_map _)

end IsFlatFrame

/-- The terms of order zero of the linearised equations for nearby fields. -/
theorem norm_fieldTerm_sub_le {s : ℝ} (hs : s = 1 ∨ s = -1) {n n' : Fin 3 → ℝ} (hn' : n' ⬝ᵥ n' = 1)
    (a a' φ φ' : ℍ[ℝ]) (V : SpinorPair) :
    ‖fieldTerm s n a φ V - fieldTerm s n' a' φ' V‖ ≤
      (‖φ - φ'‖ + ‖a - a'‖ + (‖φ‖ + ‖a‖) * ‖imQ n - imQ n'‖) * ‖V‖ := by
  have h1 : ∃ L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ], ∀ a, L a = a.im - ((s * a.re : ℝ) : ℍ[ℝ]) ∧ ‖L a‖ = ‖a‖ := by
    rcases hs with rfl | rfl
    · refine ⟨-starQuaternionCLM.toLinearMap, fun a => ⟨?_, ?_⟩⟩
      · ext <;> simp [starQuaternionCLM]
      · simp [starQuaternionCLM]
    · refine ⟨.id, fun a => ⟨?_, rfl⟩⟩
      ext <;> simp
  obtain ⟨L, hL⟩ := h1
  have h2 : fieldTerm s n a φ V - fieldTerm s n' a' φ' V =
      massTerm ((φ - φ') * imQ n' + φ * (imQ n - imQ n')) V +
        WithLp.toLp 2 (0, (1 / 2 : ℝ) • (L (a - a') * V.snd * imQ n' +
          L a * V.snd * (imQ n - imQ n'))) := by
    rw [fieldTerm, fieldTerm, ← (hL a).1, ← (hL a').1, massTerm_apply, massTerm_apply,
      massTerm_apply]
    refine pair_ext ?_ ?_
    · simp [mul_sub, sub_mul]
    · simp [mul_sub, sub_mul]
      module
  have h3 := WithLp.norm_snd_le _ V
  have h4 := norm_nonneg V
  have h5 : ‖(φ - φ') * imQ n' + φ * (imQ n - imQ n')‖ ≤ ‖φ - φ'‖ + ‖φ‖ * ‖imQ n - imQ n'‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_imQ hn', mul_one]
  have h6 : ‖L (a - a') * V.snd * imQ n' + L a * V.snd * (imQ n - imQ n')‖ ≤
      (‖a - a'‖ + ‖a‖ * ‖imQ n - imQ n'‖) * ‖V‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hn', mul_one, (hL _).2, (hL _).2]
    have h7 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (a - a'))
    have h8 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (norm_nonneg a) (norm_nonneg (imQ n - imQ n')))
    linarith
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_massTerm, WithLp.norm_toLp_snd, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h7 := mul_le_mul_of_nonneg_right h5 h4
  have h8 := norm_nonneg (L (a - a') * V.snd * imQ n' + L a * V.snd * (imQ n - imQ n'))
  linarith

/-- The norm of a pair is not larger than the sum of those of its entries. -/
theorem norm_toLp_pair_le (a b : ℍ[ℝ]) : ‖(WithLp.toLp 2 (a, b) : SpinorPair)‖ ≤ ‖a‖ + ‖b‖ := by
  have h1 : (WithLp.toLp 2 (a, b) : SpinorPair) = WithLp.toLp 2 (a, 0) + WithLp.toLp 2 (0, b) := by
    rw [← WithLp.toLp_add]
    simp
  rw [h1]
  refine (norm_add_le _ _).trans_eq ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- The components of a quaternion for opposite units. -/
theorem betaPart_neg (a b : Fin 3 → ℝ) (q : ℍ[ℝ]) : betaPart (-a) b q = alphaPart a b q := by
  rw [alphaPart, betaPart, ← imQCLM_apply (-a), map_neg, imQCLM_apply, neg_mul, neg_mul,
    sub_eq_add_neg]

/-- The components of a quaternion for nearby units. -/
theorem norm_betaPart_sub_le {a b a' b' : Fin 3 → ℝ} (hb : b ⬝ᵥ b = 1) (ha' : a' ⬝ᵥ a' = 1)
    (q : ℍ[ℝ]) : ‖betaPart a b q - betaPart a' b' q‖ ≤
        1 / 2 * ((‖imQ a - imQ a'‖ + ‖imQ b - imQ b'‖) * ‖q‖) ∧
      ‖alphaPart a b q - alphaPart a' b' q‖ ≤
        1 / 2 * ((‖imQ a - imQ a'‖ + ‖imQ b - imQ b'‖) * ‖q‖) := by
  have h1 : ‖imQ a * q * imQ b - imQ a' * q * imQ b'‖ ≤
      (‖imQ a - imQ a'‖ + ‖imQ b - imQ b'‖) * ‖q‖ := by
    have h2 : imQ a * q * imQ b - imQ a' * q * imQ b' =
        (imQ a - imQ a') * q * imQ b + imQ a' * q * (imQ b - imQ b') := by
      rw [sub_mul, sub_mul, mul_sub]
      abel
    rw [h2]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hb, norm_imQ ha']
    ring
  rw [betaPart, betaPart, alphaPart, alphaPart, ← smul_sub, ← smul_sub, add_sub_add_left_eq_sub,
    sub_sub_sub_cancel_left, norm_smul, norm_smul, norm_sub_rev (imQ a' * q * imQ b'),
    Real.norm_of_nonneg (by norm_num)]
  exact ⟨mul_le_mul_of_nonneg_left h1 (by norm_num), mul_le_mul_of_nonneg_left h1 (by norm_num)⟩

/-- Slow parts for nearby directions. -/
theorem norm_slowHalf_sub_slowHalf_le {s : ℝ} {v m n v' m' n' : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hv' : v' ⬝ᵥ v' = 1) (hm' : m' ⬝ᵥ m' = 1) (hn : n ⬝ᵥ n = 1) (V : SpinorPair) :
    ‖slowHalf s v m n V - slowHalf s v' m' n' V‖ ≤
      (‖imQ v - imQ v'‖ + ‖imQ m - imQ m'‖ + ‖imQ n - imQ n'‖) * ‖V‖ := by
  have h3 := WithLp.norm_fst_le _ V
  have h4 := WithLp.norm_snd_le _ V
  have h5 := norm_nonneg (imQ v - imQ v')
  have h6 := norm_nonneg (imQ m - imQ m')
  have h7 := norm_nonneg (imQ n - imQ n')
  have h8 := mul_le_mul_of_nonneg_left h3 h5
  have h9 := mul_le_mul_of_nonneg_left h3 h6
  have h10 := mul_le_mul_of_nonneg_left h4 h5
  have h11 := mul_le_mul_of_nonneg_left h4 h6
  have h12 := mul_le_mul_of_nonneg_left h4 h7
  have h13 := mul_nonneg h6 (norm_nonneg V)
  have h14 := mul_nonneg h7 (norm_nonneg V)
  unfold slowHalf
  split_ifs
  · refine (norm_toLp_pair_le (alphaPart m v V.fst - alphaPart m' v' V.fst)
      (alphaPart v n V.snd - alphaPart v' n' V.snd)).trans ((add_le_add
        (norm_betaPart_sub_le hv hm' _).2 (norm_betaPart_sub_le hn hv' _).2).trans ?_)
    linarith
  · refine (norm_toLp_pair_le (betaPart v v V.fst - betaPart v' v' V.fst)
      (betaPart m n V.snd - betaPart m' n' V.snd)).trans ((add_le_add
        (norm_betaPart_sub_le hv hv' _).1 (norm_betaPart_sub_le hn hm' _).1).trans ?_)
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivatives of slow fields are nearly slow. -/
theorem norm_pathDeriv_sub_slowHalf_le {s : ℝ} {v m n : ℝ → Y → Fin 3 → ℝ} {V : ℝ → Y → SpinorPair}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => n p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hn1 : ∀ t y, n t y ⬝ᵥ n t y = 1)
    (h : ∀ t y, slowHalf s (v t y) (m t y) (n t y) (V t y) = V t y) (t : ℝ) (y : Y) (k : ℍ[ℝ]) :
    ‖pathDeriv e V t y k - slowHalf s (v t y) (m t y) (n t y) (pathDeriv e V t y k)‖ ≤
      (2 * ‖pathDeriv e v t y k‖ + ‖pathDeriv e m t y k‖ + ‖pathDeriv e n t y k‖) * ‖V t y‖ := by
  have h3 (L : SpinorPair →L[ℝ] ℍ[ℝ]) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => L (V p.1 p.2)) ∧
        L (pathDeriv e V t y k) = pathDeriv e (fun t y => L (V t y)) t y k := by
    refine ⟨L.contMDiff.comp hV, ?_⟩
    have h4 := pathDeriv_comp (e := e) (t := t) (y := y) (g := L)
      (hV.mdifferentiableAt (by simp)) (ContinuousLinearMap.differentiableAt _) k
    rw [h4, ContinuousLinearMap.fderiv]
  obtain ⟨h4, h5⟩ := h3 (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ])
  obtain ⟨h6, h7⟩ := h3 (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ])
  change (pathDeriv e V t y k).fst = pathDeriv e (fun t y => (V t y).fst) t y k at h5
  change (pathDeriv e V t y k).snd = pathDeriv e (fun t y => (V t y).snd) t y k at h7
  have h8 {a b : ℝ → Y → Fin 3 → ℝ} {q : ℝ → Y → ℍ[ℝ]}
      (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
      (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b p.1 p.2)
      (hb1 : ∀ t y, b t y ⬝ᵥ b t y = 1)
      (hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => q p.1 p.2)
      (h : ∀ t y, betaPart (a t y) (b t y) (q t y) = q t y) :
      ‖pathDeriv e q t y k - betaPart (a t y) (b t y) (pathDeriv e q t y k)‖ ≤
        (‖pathDeriv e a t y k‖ + ‖pathDeriv e b t y k‖) * ‖q t y‖ := by
    rw [sub_eq_of_eq_add (alphaPart_add_betaPart (a t y) (b t y) _).symm]
    refine norm_alphaPart_pathDeriv_le ha hb hq (fun t y => ?_) (hb1 t y) k
    have h9 : imQ (a t y) * q t y * imQ (b t y) = q t y := by
      have h10 := congrArg ((2 : ℝ) • ·) (h t y)
      simp only [betaPart, smul_smul, two_smul] at h10
      rw [mul_one_div_cancel two_ne_zero, one_smul] at h10
      exact add_left_cancel h10
    nth_rw 2 [← h9]
    rw [mul_assoc _ (imQ (b t y)), imQ_mul_self_of_dotProduct_self (hb1 t y), mul_neg_one, neg_neg]
  have h9 {a b : ℝ → Y → Fin 3 → ℝ} {q : ℝ → Y → ℍ[ℝ]}
      (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
      (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b p.1 p.2)
      (hb1 : ∀ t y, b t y ⬝ᵥ b t y = 1)
      (hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => q p.1 p.2)
      (h : ∀ t y, alphaPart (a t y) (b t y) (q t y) = q t y) :
      ‖pathDeriv e q t y k - alphaPart (a t y) (b t y) (pathDeriv e q t y k)‖ ≤
        (‖pathDeriv e a t y k‖ + ‖pathDeriv e b t y k‖) * ‖q t y‖ := by
    have h11 := pathDeriv_comp (e := e) (t := t) (y := y)
      (g := -ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (ha.mdifferentiableAt (by simp))
      (ContinuousLinearMap.differentiableAt _) k
    rw [ContinuousLinearMap.fderiv] at h11
    have h12 := h8 (a := fun t y => -a t y) ha.neg hb hb1 hq fun t y =>
      (betaPart_neg _ _ _).trans (h t y)
    rwa [betaPart_neg, show pathDeriv e (fun t y => -a t y) t y k = _ from h11, neg_apply,
      norm_neg] at h12
  have h11 := WithLp.norm_fst_le _ (V t y)
  have h12 := WithLp.norm_snd_le _ (V t y)
  have h13 := norm_nonneg (pathDeriv e v t y k)
  have h14 := norm_nonneg (pathDeriv e m t y k)
  have h15 := norm_nonneg (pathDeriv e n t y k)
  unfold slowHalf at h ⊢
  split_ifs at h ⊢
  · have h16 := h9 hm hv hv1 h4 fun t y => congrArg WithLp.fst (h t y)
    have h17 := h9 hv hn hn1 h6 fun t y => congrArg WithLp.snd (h t y)
    rw [← h5] at h16
    rw [← h7] at h17
    refine (norm_toLp_pair_le ((pathDeriv e V t y k).fst - alphaPart (m t y) (v t y)
      (pathDeriv e V t y k).fst) ((pathDeriv e V t y k).snd - alphaPart (v t y) (n t y)
        (pathDeriv e V t y k).snd)).trans ((add_le_add
          (h16.trans (mul_le_mul_of_nonneg_left h11 (by positivity)))
          (h17.trans (mul_le_mul_of_nonneg_left h12 (by positivity)))).trans_eq ?_)
    ring
  · have h16 := h8 hv hv hv1 h4 fun t y => congrArg WithLp.fst (h t y)
    have h17 := h8 hm hn hn1 h6 fun t y => congrArg WithLp.snd (h t y)
    rw [← h5] at h16
    rw [← h7] at h17
    refine (norm_toLp_pair_le ((pathDeriv e V t y k).fst - betaPart (v t y) (v t y)
      (pathDeriv e V t y k).fst) ((pathDeriv e V t y k).snd - betaPart (m t y) (n t y)
        (pathDeriv e V t y k).snd)).trans ((add_le_add
          (h16.trans (mul_le_mul_of_nonneg_left h11 (by positivity)))
          (h17.trans (mul_le_mul_of_nonneg_left h12 (by positivity)))).trans_eq ?_)
    ring

end SeibergWitten.VortexSurface
