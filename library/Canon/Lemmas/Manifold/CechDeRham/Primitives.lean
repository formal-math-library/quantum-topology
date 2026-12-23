/-
Primitives of closed forms near a point of a retract.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Manifold.CechDeRham.Retract
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Primitives near a point

A form on a retract that is closed on the retraction of a ball has, near the centre, a primitive
that is defined and smooth everywhere: the primitive of the pulled-back form on the ball, cut off
and restricted.  A function with vanishing differential there is constant.

## Main results

* `CechDeRham.Retract.exists_primitive`: the primitive.
* `CechDeRham.Retract.exists_potential`: the case of degree one, with a function.
* `CechDeRham.Retract.apply_eq_of_differential_eq_zero`: the constancy.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham.Retract

open Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (R : Retract n M)

/-- The retraction is smooth near the points of a small ball round a point of the image. -/
theorem eventually_contMDiffAt_proj {p : M} {s : ℝ} (hs : s ≤ R.radius)
    {z : EuclideanSpace ℝ (Fin R.dim)} (hz : z ∈ ball (R.emb p) s) :
    ∀ᶠ z' in 𝓝 z, ContMDiffAt (𝓡 R.dim) (𝓡 n) ∞ R.proj z' := by
  have hsub : ball (R.emb p) s ⊆ thickening R.radius (range R.emb) := fun w hw =>
    mem_thickening_iff.2 ⟨_, mem_range_self p, (mem_ball.1 hw).trans_le hs⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact R.smooth_proj.contMDiffAt (isOpen_thickening.mem_nhds (hsub hw))

variable [IsManifold (𝓡 n) ∞ M]

/-- **A form closed on the retraction of a ball has a global form as primitive near the
centre.** -/
theorem exists_primitive {k : ℕ} {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (p : M) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R.radius)
    (hd : ∀ z ∈ ball (R.emb p) s, extDeriv (𝓡 n) α (R.proj z) = 0) :
    ∃ θ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) θ ∧
      ∀ x, R.emb x ∈ ball (R.emb p) (s / 2) → extDeriv (𝓡 n) θ x = α x := by
  set c := R.emb p
  set β : EuclideanSpace ℝ (Fin R.dim) → EuclideanSpace ℝ (Fin R.dim) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    Manifold.pullback (𝓡 R.dim) (𝓡 n) R.proj α with hβ
  have hψs : ∀ z ∈ ball c s, ∀ᶠ z' in 𝓝 z, ContMDiffAt (𝓡 R.dim) (𝓡 n) ∞ R.proj z' :=
    fun z hz => R.eventually_contMDiffAt_proj hsR hz
  have hβs : ContDiffOn ℝ ∞ β (ball c s) := fun z hz => by
    have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓡 R.dim) (hψs z hz)
      (hα.contDiffWithinAt (R.proj z))
    rw [Manifold.formInChart_modelSpace] at h1
    simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe_symm] at h1
    exact h1.mono (subset_univ _)
  have hβd : ∀ z ∈ ball c s, _root_.extDeriv β z = 0 := fun z hz => by
    rw [← Manifold.extDeriv_self β]
    refine (Manifold.extDeriv_pullback_apply (hψs z hz)
      (hα.differentiableWithinAt (R.proj z))).trans ?_
    ext v
    rw [Manifold.pullback_apply, hd z hz]
    rfl
  obtain ⟨θ₁, hθ₁, hθ₁d⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex isOpen_ball
    ((convex_ball c s).starConvex (mem_ball_self hs)) hβs hβd
  let b : ContDiffBump c := ⟨s / 2, 3 * s / 4, by linarith, by linarith⟩
  set θ₂ : EuclideanSpace ℝ (Fin R.dim) → EuclideanSpace ℝ (Fin R.dim) [⋀^Fin k]→L[ℝ] ℝ :=
    fun z => b z • θ₁ z with hθ₂
  have hθ₂s : ContDiff ℝ ∞ θ₂ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ ball c s
    · exact b.contDiff.contDiffAt.smul (hθ₁.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hz' : z ∈ (closedBall c (3 * s / 4))ᶜ := fun h =>
        hz (closedBall_subset_ball (by linarith) h)
      refine ((contDiff_const (c := (0 : EuclideanSpace ℝ (Fin R.dim) [⋀^Fin k]→L[ℝ] ℝ))
        ).contDiffAt (x := z)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz'] with w hw
      have : b w = 0 := b.zero_of_le_dist (by
        simpa [mem_closedBall, b] using (not_le.1 fun h => hw (mem_closedBall.2 h)).le)
      rw [hθ₂]
      simp only [this]
      exact zero_smul ℝ (θ₁ w)
  have hθ₂f : IsSmoothForm (𝓡 R.dim) (M := EuclideanSpace ℝ (Fin R.dim)) θ₂ :=
    (Manifold.isSmoothForm_self_iff θ₂).2 hθ₂s
  refine ⟨Manifold.pullback (𝓡 n) (𝓡 R.dim) R.emb θ₂, hθ₂f.pullback R.smooth_emb, fun x hx => ?_⟩
  have heq : θ₂ =ᶠ[𝓝 (R.emb x)] θ₁ := by
    filter_upwards [isOpen_ball.mem_nhds hx] with w hw
    rw [hθ₂]
    simp only [b.one_of_mem_closedBall (ball_subset_closedBall hw)]
    exact one_smul ℝ (θ₁ w)
  rw [Manifold.extDeriv_pullback hθ₂f R.smooth_emb]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, Manifold.extDeriv_self θ₂, heq.extDeriv_eq,
    hθ₁d _ (ball_subset_ball (by linarith) hx), hβ]
  refine (Manifold.pullback_apply R.proj α _ _).trans ?_
  have hid : R.proj ∘ R.emb = id := funext R.proj_emb
  have hcomp : mfderiv (𝓡 n) (𝓡 n) (R.proj ∘ R.emb) x =
      (mfderiv (𝓡 R.dim) (𝓡 n) R.proj (R.emb x)).comp (mfderiv (𝓡 n) (𝓡 R.dim) R.emb x) :=
    mfderiv_comp x ((hψs _ (ball_subset_ball (by linarith) hx)).self_of_nhds.mdifferentiableAt
      (by simp)) (R.smooth_emb.mdifferentiable (by simp) x)
  rw [hid, mfderiv_id] at hcomp
  have key : ∀ y : M, y = x → ∀ w : Fin (k + 1) → EuclideanSpace ℝ (Fin n), α y w = α x w := by
    rintro y rfl w
    rfl
  refine (key _ (R.proj_emb x) _).trans
    (congrArg (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin n) => α x w) (funext fun l => ?_))
  exact (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] EuclideanSpace ℝ (Fin n) => L (v l))
    hcomp).symm

/-- **A one-form closed on the retraction of a ball is a differential near the centre.** -/
theorem exists_potential {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (p : M) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R.radius)
    (hd : ∀ z ∈ ball (R.emb p) s, extDeriv (𝓡 n) α (R.proj z) = 0) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ x, R.emb x ∈ ball (R.emb p) (s / 2) → differential (𝓡 n) f x = α x := by
  obtain ⟨θ, hθ, hθd⟩ := R.exists_primitive hα p hs hsR hd
  have h : functionForm (𝓡 n) (fun x => θ x ![]) = θ := funext fun x =>
    ContinuousAlternatingMap.ext fun v => by
      rw [Subsingleton.elim v ![]]
      rfl
  refine ⟨fun x => θ x ![], (isSmoothForm_constOfIsEmpty_iff _).1 ?_, fun x hx => ?_⟩
  · rw [← h] at hθ
    exact hθ
  · rw [differential, h]
    exact hθd x hx

/-- **A function with vanishing differential on the retraction of a ball is constant near the
centre.** -/
theorem apply_eq_of_differential_eq_zero {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {p : M}
    {s : ℝ} (hsR : s ≤ R.radius)
    (hd : ∀ z ∈ ball (R.emb p) s, differential (𝓡 n) f (R.proj z) = 0) {x : M}
    (hx : R.emb x ∈ ball (R.emb p) s) : f x = f p := by
  have hs : 0 < s := nonempty_ball.1 ⟨_, hx⟩
  have hmd : ∀ z ∈ ball (R.emb p) s,
      HasMFDerivAt (𝓡 R.dim) 𝓘(ℝ, ℝ) (f ∘ R.proj) z 0 := by
    intro z hz
    have hfz := (hf.mdifferentiable (by simp) (R.proj z)).hasMFDerivAt
    have h0 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (R.proj z) = 0 := by
      ext v
      rw [← differential_apply (hf.mdifferentiable (by simp) _) v, hd z hz]
      rfl
    have := hfz.comp z
      (((R.eventually_contMDiffAt_proj hsR hz).self_of_nhds.mdifferentiableAt
        (by simp)).hasMFDerivAt)
    rw [h0, ContinuousLinearMap.zero_comp] at this
    exact this
  have hd' : ∀ z ∈ ball (R.emb p) s, HasFDerivWithinAt (f ∘ R.proj) (0 : EuclideanSpace ℝ
      (Fin R.dim) →L[ℝ] ℝ) (ball (R.emb p) s) z := fun z hz =>
    (hasMFDerivAt_iff_hasFDerivAt.1 (hmd z hz)).hasFDerivWithinAt
  have := (convex_ball (R.emb p) s).norm_image_sub_le_of_norm_hasFDerivWithin_le hd'
    (C := 0) (fun z _ => by simp) (mem_ball_self hs) hx
  simpa [sub_eq_zero, R.proj_emb] using this

end CechDeRham.Retract
