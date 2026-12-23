import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Manifold.Surgery.FullTwist
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Twists inside a vertical cylinder

The twist is a diffeomorphism of the complement of the wall of the cylinder, with inverse the
opposite twist, so it carries links and framings that miss the wall to links and framings.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon

@[simp] lemma rotateVertical_apply_zero (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotateVertical θ p 0 = cos θ * p 0 - sin θ * p 1 := by simp [rotateVertical]

@[simp] lemma rotateVertical_apply_one (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotateVertical θ p 1 = sin θ * p 0 + cos θ * p 1 := by simp [rotateVertical]

@[simp] lemma rotateVertical_apply_two (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    : rotateVertical θ p 2 = p 2 := by
  simp [rotateVertical]

lemma rotateVertical_radius (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotateVertical θ p 0 ^ 2 + rotateVertical θ p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * sin_sq_add_cos_sq θ

lemma rotateVertical_rotateVertical (α β : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotateVertical α (rotateVertical β p) = rotateVertical (α + β) p := by
  ext i
  fin_cases i <;> simp [rotateVertical, cos_add, sin_add] <;> ring

@[simp] lemma rotateVertical_int_mul_two_pi (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotateVertical (k * (2 * π)) p = p := by
  have hs : sin (k * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
    exact sin_int_mul_pi _
  ext i
  fin_cases i <;> simp [rotateVertical, cos_int_mul_two_pi, hs]

@[simp] lemma rotateVertical_zero (p : EuclideanSpace ℝ (Fin 3)) : rotateVertical 0 p = p := by
  simpa using rotateVertical_int_mul_two_pi 0 p

lemma fullTwist_apply_two (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : fullTwist k p 2 = p 2 := by
  unfold fullTwist; split <;> simp

lemma fullTwist_radius (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    fullTwist k p 0 ^ 2 + fullTwist k p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  unfold fullTwist
  split
  · exact rotateVertical_radius _ p
  · rfl

lemma fullTwist_of_one_le_radius (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (h
    : 1 ≤ p 0 ^ 2 + p 1 ^ 2) :
    fullTwist k p = p := if_neg h.not_gt

lemma fullTwist_of_one_le_abs (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ |p 2|)
    : fullTwist k p = p := by
  unfold fullTwist
  split
  · rcases le_abs'.1 h with h | h
    · simp [smoothTransition.zero_of_nonpos (by linarith : (p 2 + 1) / 2 ≤ 0)]
    · rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ (p 2 + 1) / 2),
        show 2 * π * k * 1 = k * (2 * π) by ring, rotateVertical_int_mul_two_pi]
  · rfl

lemma fullTwist_fullTwist (j k : ℤ) (p : EuclideanSpace ℝ (Fin 3))
    : fullTwist j (fullTwist k p) = fullTwist (j + k) p := by
  by_cases h : p 0 ^ 2 + p 1 ^ 2 < 1
  · simp only [fullTwist, if_pos h, rotateVertical_radius, rotateVertical_apply_two,
      rotateVertical_rotateVertical]
    push_cast; ring_nf
  · simp [fullTwist, h]

@[simp] lemma fullTwist_zero (p : EuclideanSpace ℝ (Fin 3)) : fullTwist 0 p = p := by
  unfold fullTwist; split <;> simp

lemma fullTwist_mem_twistWall_iff (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    fullTwist k p ∈ twistWall ↔ p ∈ twistWall := by
  simp [twistWall, fullTwist_radius, fullTwist_apply_two]

lemma contDiff_rotateVertical {f : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => rotateVertical (f p) p := by
  refine contDiff_euclidean.2 fun j => ?_
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : (EuclideanSpace ℝ (Fin 3)) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  fin_cases j <;> simp
  · exact ((contDiff_cos.comp hf).mul (h 0)).sub ((contDiff_sin.comp hf).mul (h 1))
  · exact ((contDiff_sin.comp hf).mul (h 0)).add ((contDiff_cos.comp hf).mul (h 1))
  · exact h 2

lemma contDiffAt_fullTwist (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ twistWall) :
    ContDiffAt ℝ ∞ (fullTwist k) p := by
  have hr : Continuous fun q : (EuclideanSpace ℝ (Fin 3)) => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
  rcases lt_trichotomy (p 0 ^ 2 + p 1 ^ 2) 1 with h | h | h
  · have hs : ContDiff ℝ ∞ fun q
      : (EuclideanSpace ℝ (Fin 3)) => 2 * π * k * smoothTransition ((q 2 + 1) / 2) :=
      contDiff_const.mul (smoothTransition.contDiff.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const).div_const 2))
    refine (contDiff_rotateVertical hs).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hr.continuousAt.eventually_lt continuousAt_const h] with q hq
    exact if_pos hq
  · have hz : 1 < |p 2| := lt_of_not_ge fun hz => hp ⟨h, hz⟩
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun q
          : (EuclideanSpace ℝ (Fin 3)) => |q 2|).continuousAt hz] with q hq
    exact fullTwist_of_one_le_abs k hq.le
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hr.continuousAt h] with q hq
    exact fullTwist_of_one_le_radius k hq.le


lemma fderiv_fullTwist_injective (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ twistWall) :
    Function.Injective (fderiv ℝ (fullTwist k) p) := by
  have h : (fullTwist (-k)) ∘ (fullTwist k) = id := funext fun q => by
    simp [Function.comp, fullTwist_fullTwist]
  have hc := fderiv_comp p
    ((contDiffAt_fullTwist (-k) ((fullTwist_mem_twistWall_iff k p).not.2 hp)).differentiableAt
      (by simp)) ((contDiffAt_fullTwist k hp).differentiableAt (by simp))
  rw [h, fderiv_id] at hc
  exact Function.LeftInverse.injective fun v => (DFunLike.congr_fun hc v).symm

lemma fullTwist_injective (k : ℤ) : Function.Injective (fullTwist k) :=
  Function.LeftInverse.injective (g := fullTwist (-k)) fun p => by simp [fullTwist_fullTwist]

lemma contDiff_fullTwist_comp (k : ℤ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hw : ∀ t, γ t ∉ twistWall) : ContDiff ℝ ∞ (fullTwist k ∘ γ) :=
  contDiff_iff_contDiffAt.2 fun t => (contDiffAt_fullTwist k (hw t)).comp t hγ.contDiffAt

lemma contDiff_fderiv_fullTwist_comp (k : ℤ)
    {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ
    : ContDiff ℝ ∞ γ)
    (hv : ContDiff ℝ ∞ v) (hw : ∀ t, γ t ∉ twistWall) :
    ContDiff ℝ ∞ fun t => fderiv ℝ (fullTwist k) (γ t) (v t) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (((contDiffAt_fullTwist k (hw t)).fderiv_right (m := ∞) (by simp)).comp t
      hγ.contDiffAt).clm_apply hv.contDiffAt

lemma deriv_fullTwist_comp (k : ℤ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hw : ∀ t, γ t ∉ twistWall) (t : ℝ) :
    deriv (fullTwist k ∘ γ) t = fderiv ℝ (fullTwist k) (γ t) (deriv γ t) :=
  fderiv_comp_deriv t ((contDiffAt_fullTwist k (hw t)).differentiableAt (by simp))
    (hγ.differentiable (by simp) t)

/-- A link that misses the wall, carried along by `k` full twists. -/
def Link.fullTwisted (L : Link) (k : ℤ) (hw : ∀ i t, L.curve i t ∉ twistWall) : Link where
  numComponents := L.numComponents
  curve i := fullTwist k ∘ L.curve i
  smooth i := contDiff_fullTwist_comp k (L.smooth i) (hw i)
  periodic i := (L.periodic i).comp _
  deriv_ne_zero i t := by
    rw [deriv_fullTwist_comp k (L.smooth i) (hw i) t]
    exact fun h => L.deriv_ne_zero i t (fderiv_fullTwist_injective k (hw i t) (by simpa using h))
  eq_imp i j s t h := L.eq_imp i j s t (fullTwist_injective k h)

lemma fullTwist_apply_axis (k : ℤ) (z : ℝ) : fullTwist k !₂[0, 0, z] = !₂[0, 0, z] := by
  ext i
  unfold fullTwist
  fin_cases i <;> simp [rotateVertical]

lemma fullTwist_half (k : ℤ) (hk : Odd k) {r : ℝ} (hr : r ^ 2 < 1) :
    fullTwist k !₂[r, 0, 0] = !₂[-r, 0, 0] := by
  have h : smoothTransition ((1 : ℝ) / 2) = 1 / 2 := by
    have : (1:ℝ) - 1/2 = 1/2 := by norm_num
    rw [smoothTransition, this]
    field_simp [(expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ) < 1/2)).ne']
    ring
  obtain ⟨m, rfl⟩ := hk
  ext i
  rw [one_div] at h
  fin_cases i <;> simp [fullTwist, rotateVertical, hr, h] <;>
    rw [show 2 * π * (2 * (m : ℝ) + 1) * 2⁻¹ = π + m * (2 * π) by ring]
  · simp [cos_add_int_mul_two_pi]
  · simp [sin_add_int_mul_two_pi]

lemma fullTwist_eventuallyEq_id (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)} (hp : 2 < ‖p‖) :
    fullTwist k =ᶠ[nhds p] id := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  by_cases h : 1 ≤ q 0 ^ 2 + q 1 ^ 2
  · exact fullTwist_of_one_le_radius k h
  · refine fullTwist_of_one_le_abs k ?_
    by_contra h2
    have hn : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs]
    have : q 2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (le_of_not_ge h2)
    nlinarith

namespace SpatialFramedLink

/-- The components other than `e none`, carried along by `k` full twists. -/
def fullTwisted (A : SpatialFramedLink) (k : ℤ) (n : ℕ) (e : Option (Fin n) ≃ Fin A.numComponents)
    (hw : ∀ i t, A.curve (e (some i)) t ∉ twistWall) : SpatialFramedLink where
  numComponents := n
  curve i t := fullTwist k (A.curve (e (some i)) t)
  smooth i := contDiff_fullTwist_comp k (A.smooth _) (hw i)
  periodic i t := congrArg (fullTwist k) (A.periodic _ t)
  deriv_ne_zero i t h := A.deriv_ne_zero (e (some i)) t <|
    fderiv_fullTwist_injective k (hw i t) <| by
      rw [← deriv_fullTwist_comp k (A.smooth _) (hw i) t, map_zero]
      exact h
  eq_imp i j s t h :=
    have h' := A.eq_imp _ _ s t (fullTwist_injective k h)
    ⟨Option.some_injective _ (e.injective h'.1), h'.2⟩
  framing i t := fderiv ℝ (fullTwist k) (A.curve (e (some i)) t) (A.framing (e (some i)) t)
  isFraming i :=
    ⟨contDiff_fderiv_fullTwist_comp k (A.smooth _) (A.isFraming _).smooth (hw i),
      fun t => by simp [A.periodic _ t, (A.isFraming _).periodic t],
      fun t c h => (A.isFraming _).ne_smul_deriv t c <|
        fderiv_fullTwist_injective k (hw i t) <| by
          rw [map_smul, ← deriv_fullTwist_comp k (A.smooth _) (hw i) t]
          exact h⟩

lemma fullTwisted_curve (A : SpatialFramedLink) (k : ℤ) (n : ℕ)
    (e : Option (Fin n) ≃ Fin A.numComponents) (hw : ∀ i t, A.curve (e (some i)) t ∉ twistWall)
    (i : Fin n) (t : ℝ) :
    (fullTwisted A k n e hw).curve i t = fullTwist k (A.curve (e (some i)) t) := rfl

lemma fullTwisted_framing (A : SpatialFramedLink) (k : ℤ) (n : ℕ)
    (e : Option (Fin n) ≃ Fin A.numComponents) (hw : ∀ i t, A.curve (e (some i)) t ∉ twistWall)
    (i : Fin n) (t : ℝ) : (fullTwisted A k n e hw).framing i t =
      fderiv ℝ (fullTwist k) (A.curve (e (some i)) t) (A.framing (e (some i)) t) := rfl

end SpatialFramedLink

end Canon
