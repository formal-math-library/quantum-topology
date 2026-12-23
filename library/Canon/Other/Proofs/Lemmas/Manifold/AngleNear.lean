import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# A smooth angle near a compact set

A continuous angle on a compact set of a smooth map with values on the circle near the set is the
restriction of a smooth angle on a neighbourhood.

## Main results

* `Canon.exists_contMDiff_angle_near`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A continuous angle on a compact set of a smooth map to the plane with values on the circle
near the set extends to a smooth one near the set. -/
theorem exists_contMDiff_angle_near {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {O K : Set N}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) (hn : ∀ x ∈ O, ‖φ x‖ = 1) {θ₀ : N → ℝ}
    (hθ₀ : ContinuousOn θ₀ K) (hθ₀φ : ∀ x ∈ K, (Circle.exp (θ₀ x) : ℂ) = φ x) :
    ∃ (θ : N → ℝ) (U : Set N), IsOpen U ∧ U ⊆ O ∧ K ⊆ U ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧
      EqOn θ θ₀ K ∧ ∀ x ∈ U, (Circle.exp (θ x) : ℂ) = φ x := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨fun x : K => θ₀ x, continuousOn_iff_continuous_domRestrict.1 hθ₀⟩
  obtain ⟨a, ha, -⟩ := L.continuous.exists_contMDiff_approx (𝓡 3) ⊤
    (ε := fun _ => (1 : ℝ)) continuous_const fun _ => one_pos
  have hclose : ∀ x ∈ K, |a x - θ₀ x| < 1 := fun x hx => by
    have h := ha x
    rwa [Real.dist_eq, show L x = θ₀ x from congrArg (fun f : C(K, ℝ) => f ⟨x, hx⟩) hL] at h
  let w : N → ℂ := fun x => φ x * (Circle.exp (-a x) : ℂ)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w := by
    refine contDiff_mul.contMDiff.comp (hφ.prodMk_space
      ((show ContDiff ℝ ∞ fun t : ℝ => (Circle.exp (-t) : ℂ) by
        simp only [Circle.coe_exp]
        exact ((Complex.ofRealCLM.contDiff.comp contDiff_neg).mul contDiff_const).cexp
          ).contMDiff.comp a.contMDiff))
  set V : Set N := O ∩ {x | 0 < (w x).re}
  have hV : IsOpen V := hO.inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hw.continuous))
  have hwK : ∀ x ∈ K, w x = (Circle.exp (θ₀ x - a x) : ℂ) := fun x hx => by
    show φ x * _ = _
    rw [← hθ₀φ x hx, ← Circle.coe_mul, ← Circle.exp_add, sub_eq_add_neg]
  have hKV : K ⊆ V := fun x hx => ⟨hKO hx, by
    rw [mem_ofPred, hwK x hx, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    refine Real.cos_pos_of_mem_Ioo ?_
    have h := abs_lt.1 (hclose x hx)
    constructor <;> linarith [Real.two_le_pi]⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hV.isClosed_compl hK.isClosed (disjoint_left.2 fun x hx hx' => hx (hKV hx'))
  let θ : N → ℝ := fun x => χ x * (a x + (Complex.log (w x)).im)
  obtain ⟨U₁, hU₁, hKU₁, hU₁χ⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨θ, V ∩ U₁, hV.inter hU₁, fun x hx => hx.1.1, subset_inter hKV hKU₁,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ V
    · have hlog : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (Complex.log (w y)).im) x :=
        ((Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log
          (Complex.mem_slitPlane_iff.2 (.inl hx.2))).restrict_scalars ℝ)).contMDiffAt).comp x
          hw.contMDiffAt
      exact χ.contMDiff.contMDiffAt.mul (a.contMDiff.contMDiffAt.add hlog)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [mem_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
      simp [θ, show χ y = 0 from hy]
  · have h := abs_lt.1 (hclose x hx)
    have hpi := Real.two_le_pi
    show χ x * (a x + (Complex.log (w x)).im) = θ₀ x
    rw [show χ x = 1 from hU₁χ (hKU₁ hx), one_mul, Complex.log_im, hwK x hx,
      Circle.arg_exp (by linarith) (by linarith)]
    ring
  · show (Circle.exp (χ x * (a x + (Complex.log (w x)).im)) : ℂ) = φ x
    let u : Circle := ⟨w x, mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, hn x hx.1.1, Circle.norm_coe, mul_one])⟩
    rw [show χ x = 1 from hU₁χ hx.2, one_mul, Circle.exp_add, Circle.coe_mul, Complex.log_im,
      show Circle.exp (Complex.arg (w x)) = u from Circle.exp_arg u]
    show _ * (φ x * (Circle.exp (-a x) : ℂ)) = φ x
    rw [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, mul_one]

end Canon

end
