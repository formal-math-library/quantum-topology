/-
Flows of compact manifolds with boundary that follow moving points.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Suspend
import Canon.Lemmas.FurtherTheorems.FibredClass.TangentFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flows that follow moving points

Let points of a compact manifold with boundary move in such a way that near each point of the
manifold they are all moved by one smooth family of maps.  Then one flow of the manifold moves them
all.  If the local families turn a function with complex values at unit speed, so does the flow.

## Main definitions and results

* `Links5.FollowsNear n γ f y`: near `y` the points `γ` are moved by a smooth family of maps.
* `Links5.exists_flow_of_followsNear`: the flow.
-/

open Set Filter Topology Manifold FurtherTheorems.FibredClass
open scoped ContDiff

noncomputable section

namespace Links5

variable {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] {ι : Type*}

variable (n) in
/-- Near the point `y` the moving points `γ i` are moved by one smooth family of maps, which starts
at the identity and turns the function `f` at unit speed. -/
def FollowsNear (γ : ι → ℝ → N) (f : N → ℂ) (y : N) : Prop :=
  ∃ G : ℝ → N → N, ∀ᶠ z in 𝓝 y,
    ContMDiffAt (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × N => G p.1 p.2) (0, z) ∧ G 0 z = z ∧
    (∀ᶠ v : ℝ in 𝓝 0, f (G v z) = Complex.exp (v * Complex.I) * f z) ∧
    ∀ i u, γ i u = z → ∀ᶠ v in 𝓝 0, γ i (u + v) = G v z

/-- A curve that agrees near a time with another one near the time zero has the same velocity. -/
theorem hasMFDerivAt_of_eventually_eq {c G : ℝ → N} {u : ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ) (𝓡∂ n) G 0) (h : ∀ᶠ v in 𝓝 0, c (u + v) = G v) :
    HasMFDerivAt 𝓘(ℝ) (𝓡∂ n) c u ((1 : ℝ →L[ℝ] ℝ).smulRight
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ) (𝓡∂ n) G 0 (1 : ℝ))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => r - u) u (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id u).sub_const u).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡∂ n) G (u - u)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ) (𝓡∂ n) G 0 (1 : ℝ))) := by
    rw [sub_self]
    exact hG.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm)
  refine (HasMFDerivAt.comp (f := fun r : ℝ => r - u) u h2 h1).congr_of_eventuallyEq ?_
  have h3 : Tendsto (fun r : ℝ => r - u) (𝓝 u) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' u 0 (sub_self u)
  filter_upwards [h3.eventually h] with r hr
  rw [Function.comp_apply, ← hr, add_sub_cancel]

variable [IsManifold (𝓡∂ n) ∞ N] {γ : ι → ℝ → N} {f : N → ℂ}

/-- **A flow that follows moving points.**  If near each point of a compact manifold with boundary
the moving points are moved by a smooth family of maps that turns `f` at unit speed, then a flow of
the manifold moves them all and turns `f` at unit speed. -/
theorem exists_flow_of_followsNear [T2Space N] [CompactSpace N]
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ f) (h : ∀ y, FollowsNear n γ f y) :
    ∃ Θ : ℝ → N → N, ContMDiff (𝓘(ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun p : ℝ × N => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ (t : ℝ) x, f (Θ t x) = Complex.exp (t * Complex.I) * f x) ∧
      ∀ i u t, Θ t (γ i u) = γ i (u + t) := by
  -- the velocities that the field may have
  let T : (y : N) → Set (TangentSpace (𝓡∂ n) y) := fun y =>
    {w | ((𝓡∂ n).IsBoundaryPoint y → @id (EuclideanSpace ℝ (Fin n)) w 0 = 0) ∧
      mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) f y w = Complex.I * f y ∧
      ∀ i u, γ i u = y → HasMFDerivAt 𝓘(ℝ) (𝓡∂ n) (γ i) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (show EuclideanSpace ℝ (Fin n) from w))}
  have hT : ∀ y, Convex ℝ (T y) := by
    rintro y w ⟨h1, h2, h3⟩ w' ⟨h1', h2', h3'⟩ a b - - hab
    refine ⟨fun hy => ?_, ?_, fun i u hu => ?_⟩
    · change a * @id (EuclideanSpace ℝ (Fin n)) w 0 + b * @id (EuclideanSpace ℝ (Fin n)) w' 0 = 0
      rw [h1 hy, h1' hy, mul_zero, mul_zero, add_zero]
    · rw [map_add, map_smul, map_smul, h2, h2']
      exact (add_smul a b (Complex.I * f y)).symm.trans (by rw [hab, one_smul])
    · have h := DFunLike.congr_fun (hasMFDerivAt_unique (h3 i u hu) (h3' i u hu)) (1 : ℝ)
      obtain rfl : w = w' := (one_smul ℝ (@id (EuclideanSpace ℝ (Fin n)) w)).symm.trans
        (h.trans (one_smul ℝ (@id (EuclideanSpace ℝ (Fin n)) w')))
      rw [← add_smul, hab, one_smul]
      exact h3 i u hu
  have hloc : ∀ y₀, ∃ U ∈ 𝓝 y₀, ∃ s : (y : N) → TangentSpace (𝓡∂ n) y,
      ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle (𝓡∂ n) N)) U ∧
        ∀ y ∈ U, s y ∈ T y := fun y₀ => by
    obtain ⟨G, hG⟩ := h y₀
    refine ⟨_, eventually_eventually_nhds.2 hG, fun y => (show EuclideanSpace ℝ (Fin n) from
      mfderiv 𝓘(ℝ) (𝓡∂ n) (fun t => G t y) 0 (1 : ℝ)), fun y hy =>
      (FurtherProofs.ContactClass.contMDiffAt_velocity hy.self_of_nhds.1
        (hy.mono fun z hz => hz.2.1)).contMDiffWithinAt, fun y hy => ?_⟩
    obtain ⟨hs, h0, hfy, hγ⟩ := hy.self_of_nhds
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ n) (fun t => G t y) 0 :=
      (hs.comp (0 : ℝ) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    refine ⟨fun hb => mfderiv_apply_zero_of_isBoundaryPoint hd (by rwa [h0]), ?_,
      fun i u hu => hasMFDerivAt_of_eventually_eq hd (hγ i u hu)⟩
    have h1 := ((hf (G 0 y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
      hd.hasMFDerivAt
    have h2 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.mul_const
      (f y)).congr_of_eventuallyEq (f₁ := f ∘ fun t => G t y) hfy
    have h3 := hasMFDerivAt_unique h1 h2.hasFDerivAt.hasMFDerivAt
    have h4 : ∀ (z : N) (w : EuclideanSpace ℝ (Fin n)), z = y →
        (mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) f z w : ℂ) = mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) f y w := by
      rintro _ w rfl
      rfl
    refine (h4 _ _ h0).symm.trans ((DFunLike.congr_fun h3 (1 : ℝ)).trans ?_)
    refine (one_smul ℝ _).trans ?_
    simp only [id, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one, one_mul]
    rfl
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ n) (n := (⊤ : ℕ∞))
    (TangentSpace (𝓡∂ n)) T hT hloc
  obtain ⟨Θ, hΘ, hΘ0, hΘi, hΘa⟩ := exists_contMDiff_flow_of_tangent (v := s) s.contMDiff
    fun x => (hs x).1
  refine ⟨Θ, hΘ, hΘ0, hΘa, fun t x => ?_, fun i u t => ?_⟩
  · have hd : ∀ t : ℝ, HasDerivAt (fun t => f (Θ t x)) (Complex.I * f (Θ t x)) t := fun t => by
      have h1 := (((hf (Θ t x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        (hΘi x t)).hasFDerivAt
      refine hasDerivAt_iff_hasFDerivAt.2 (h1.congr_fderiv (ContinuousLinearMap.ext_ring ?_))
      have h2 := (hs (Θ t x)).2.1
      refine (congrArg (mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) f (Θ t x)) (one_smul ℝ (s (Θ t x)))).trans
        (h2.trans ?_)
      exact (one_smul ℝ (Complex.I * f (Θ t x))).symm
    have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(t * Complex.I)) * f (Θ t x)) 0 t :=
      fun t => by
        refine (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).fun_neg.cexp.fun_mul
          (hd t)).congr_deriv ?_
        simp only [id, Complex.ofReal_one]
        ring
    have h1 := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt)
      (fun t => (hc t).deriv) t 0
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hΘ0] at h1
    rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · have hi : IsMIntegralCurve (γ i) s := fun u => (hs _).2.2 i u rfl
    have h1 := eqOn_Ioo_of_isMIntegralCurveOn (s.contMDiff.of_le (by simp)) (t₀ := 0)
      (a := -(|t| + 1)) (b := |t| + 1) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      ((hΘi (γ i u)).isMIntegralCurveOn _) ((hi.comp_add u).isMIntegralCurveOn _)
      (by simp [hΘ0])
    rw [add_comm]
    exact h1 (abs_lt.1 (lt_add_one _))

end Links5
