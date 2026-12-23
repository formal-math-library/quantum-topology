/-
The velocities at a transverse hit of a moving curve.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Lemmas.Skein.Transparency.HitSet
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The velocities at a hit

Let `G : ℝ × ℝ → M` be a moving curve, the first variable along the curve and the second one
time.  Where `G` is transverse to a fixed curve, the velocities of the fixed curve, of the moving
curve and of the motion are linearly independent.

## Main results

* `Skein.Transparency.velocities_independent`: transversality in terms of three velocities.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Transparency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a time slice of a moving curve is its differential at the vector `(1, 0)`. -/
theorem velocity_slice_left {G : ℝ × ℝ → M} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) (θ u : ℝ) :
    KCF.velocity I (fun x => G (x, u)) θ =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I G (θ, u) : ℝ × ℝ →L[ℝ] E) (1, 0) := by
  have hj : HasFDerivAt (fun x : ℝ => (x, u))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const u θ)
  have h := ((hG (θ, u)).mdifferentiableAt (by simp)).hasMFDerivAt.comp θ hj.hasMFDerivAt
  rw [KCF.velocity, show (fun x => G (x, u)) = G ∘ fun x : ℝ => (x, u) from rfl, h.mfderiv]
  rfl

/-- The velocity of the track of one point of a moving curve is the differential of the moving
curve at the vector `(0, 1)`. -/
theorem velocity_slice_right {G : ℝ × ℝ → M} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) (θ u : ℝ) :
    KCF.velocity I (fun x => G (θ, x)) u =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I G (θ, u) : ℝ × ℝ →L[ℝ] E) (0, 1) := by
  have hj : HasFDerivAt (fun x : ℝ => (θ, x))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) u :=
    (hasFDerivAt_const θ u).prodMk (hasFDerivAt_id u)
  have h := ((hG (θ, u)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u hj.hasMFDerivAt
  rw [KCF.velocity, show (fun x => G (θ, x)) = G ∘ fun x : ℝ => (θ, x) from rfl, h.mfderiv]
  rfl

/-- **Transversality by velocities.**  Where the images of the differentials of a moving curve
and of a fixed curve span the tangent space, the velocities of the fixed curve, of the moving
curve and of the motion are linearly independent. -/
theorem velocities_independent (hE : Module.finrank ℝ E = 3) {G : ℝ × ℝ → M} {c : ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) {θ u s : ℝ}
    (htr : LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I G (θ, u) : ℝ × ℝ →L[ℝ] E).toLinearMap ⊔
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ) I c s : ℝ →L[ℝ] E).toLinearMap = ⊤) (x y z : ℝ)
    (h : x • KCF.velocity I c s + y • KCF.velocity I (fun t => G (t, u)) θ +
      z • KCF.velocity I (fun v => G (θ, v)) u = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [velocity_slice_left hG, velocity_slice_right hG, KCF.velocity] at h
  set A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I G (θ, u)
  set B : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I c s
  have hinj := injective_coprod_neg_of_sup_range_eq_top hE A B htr
  have hyz : A (y, z) = y • A (1, 0) + z • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; simp
  have hx : B (-x) = -(x • B 1) := by rw [← map_smul, ← map_neg]; simp
  have h0 : (A.coprod (-B)) ((y, z), -x) = (A.coprod (-B)) 0 := by
    rw [map_zero, ContinuousLinearMap.coprod_apply, hyz]
    show y • A (1, 0) + z • A (0, 1) + -(B (-x)) = 0
    rw [hx, neg_neg, ← h, add_comm (y • A (1, 0) + z • A (0, 1)), ← add_assoc]
    rfl
  have h1 := hinj h0
  simp only [Prod.mk_eq_zero, neg_eq_zero] at h1
  exact ⟨h1.2, h1.1.1, h1.1.2⟩

end Skein.Transparency
