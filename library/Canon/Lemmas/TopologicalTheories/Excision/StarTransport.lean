import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# The inverse of an isomorphism of bundles is its adjoint

* `FarTopology.Excision.FrameHolonomy.mul_star_of_isRotation`: the inverse of a rotation is its
  adjoint.
* `FarTopology.Excision.FrameHolonomy.isRotation_star`: the adjoint of a rotation is a rotation.
* `FarTopology.Excision.FrameHolonomy.carries_inverse`: the algebra of the change of a connection
  under the inverse of a change of frames.
* `FarTopology.Excision.FrameHolonomy.isBundleIso_star`: the inverse of an isomorphism of bundles.
* `FarTopology.Excision.FrameHolonomy.carries_star`: it carries the second connection back to the
  first.
-/

noncomputable section

namespace FarTopology.Excision.FrameHolonomy

open scoped ContDiff Topology
open Set Filter
open InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- The inverse of a rotation is its adjoint. -/
theorem mul_star_of_isRotation {h : End3} (hh : IsRotation h) : h * star h = 1 := by
  refine ContinuousLinearMap.coe_injective ?_
  exact mul_eq_one_comm.1 (congrArg ContinuousLinearMap.toLinearMap hh.1)

/-- The adjoint of a rotation is a rotation. -/
theorem isRotation_star {h : End3} (hh : IsRotation h) : IsRotation (star h) := by
  have e : star (star h) = h := star_star h
  refine ⟨by rw [e, mul_star_of_isRotation hh], ?_⟩
  have e : LinearMap.det ((star h * h : End3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 := by
    rw [hh.1]
    exact LinearMap.det_id
  rw [ContinuousLinearMap.toLinearMap_mul, map_mul] at e
  simpa [ContinuousLinearMap.det, hh.2] using e

/-- The algebra of the change of a connection under the inverse of a change of frames. -/
theorem carries_inverse {R : Type*} [Ring R] {σ t b b' d : R} (h : σ * (t * b - b' * t) + d * t = 0)
    (hts : t * σ = 1) (hst : σ * t = 1) : b * σ = σ * b' - d := by
  have hd : d = -(σ * (t * b - b' * t)) * σ := by
    rw [← eq_neg_of_add_eq_zero_right h, mul_assoc, hts, mul_one]
  rw [hd, mul_sub, ← mul_assoc σ t b, hst, one_mul, neg_mul, sub_mul, mul_assoc σ, mul_assoc b',
    hts, mul_one]
  abel

variable {P Q : BifoldBundle A} {τ : FrameZeroForm A} {B B' : FrameOneForm A}

/-- The inverse of an isomorphism of bundles. -/
theorem isBundleIso_star (hi : P.IsBundleIso Q τ) :
    Q.IsBundleIso P fun i x => star (τ i x) := by
  refine ⟨fun i => (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (hi.1 i),
    fun i x hx => isRotation_star (hi.2.1 i x hx), fun i j x y hx hy h => ?_⟩
  have e := hi.2.2 i j x y hx hy h
  calc P.transition i j x y * star (τ i x)
      = star (τ j y) * τ j y * P.transition i j x y * star (τ i x) := by
        rw [(hi.2.1 j y hy.1).1, one_mul]
    _ = star (τ j y) * (Q.transition i j x y * τ i x) * star (τ i x) := by
        rw [e]; simp only [mul_assoc]
    _ = star (τ j y) * Q.transition i j x y := by
        rw [mul_assoc, mul_assoc, mul_star_of_isRotation (hi.2.1 i x hx.1), mul_one]

private theorem fderiv_mul_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : W → V →L[ℝ] V} {x : W}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : W) :
    f x * fderiv ℝ g x v + fderiv ℝ f x v * g x = fderiv ℝ (fun y => f y * g y) x v :=
  (DFunLike.congr_fun (hf.hasFDerivAt.clm_comp hg.hasFDerivAt).fderiv v).symm

/-- It carries the second connection back to the first. -/
theorem carries_star (hi : P.IsBundleIso Q τ) (hB : Carries τ B B') :
    Carries (fun i x => star (τ i x)) B' B := by
  intro i x hx μ
  have hn : A.domain i ∈ 𝓝 x := (A.isOpen_domain i).mem_nhds hx
  have hd : DifferentiableAt ℝ (τ i) x :=
    ((hi.1 i).contDiffAt hn).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun y => star (τ i y)) x :=
    (starL' ℝ : End3 ≃L[ℝ] End3).differentiableAt.comp x hd
  have h0 : pderiv μ (fun y => star (τ i y) * τ i y) x = 0 := by
    have e : (fun y => star (τ i y) * τ i y) =ᶠ[𝓝 x] fun _ => (1 : End3) :=
      eventually_of_mem hn fun y hy => (hi.2.1 i y hy).1
    exact DFunLike.congr_fun (e.fderiv_eq.trans (fderiv_const_apply _)) _
  have h1 : star (τ i x) * pderiv μ (τ i) x + pderiv μ (fun y => star (τ i y)) x * τ i x = 0 :=
    (fderiv_mul_apply hs hd _).trans h0
  have hr := hi.2.1 i x hx
  rw [show pderiv μ (τ i) x = τ i x * B i x μ - B' i x μ * τ i x by rw [hB i x hx μ]; abel] at h1
  exact carries_inverse h1 (mul_star_of_isRotation hr) hr.1

end FarTopology.Excision.FrameHolonomy

end
