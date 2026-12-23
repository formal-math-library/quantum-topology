/-
The curvature of a bifold connection is a two-form, over every atlas.
-/
import Canon.Lemmas.GaugeAnalysis.WebCovariance
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebGradientExists

/-!
# The curvature of a bifold connection

The curvature of a connection of a bifold bundle is a two-form with values in the adjoint bundle.
This is a computation at one point of a change of charts: it needs no metric, no orientation and no
condition on the domains of the charts.  So the gradient of the perturbed Chern-Simons functional is
a one-form over every oriented atlas.

## Main definitions

* `Supplements.curvAt`: the curvature of the components of a connection.

## Main results

* `Supplements.curvAt_mul`, `Supplements.curvAt_comp`: changes of frames and of variables.
* `Supplements.isTwoForm_curvature`: the curvature is a two-form.
* `Supplements.isOneForm_vectorField`: the gradient is a one-form.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- The components of the curvature of the components `f` of a connection. -/
def curvAt (f : Coord n → Fin n → End3) (r : Coord n) (μ ν : Fin n) : End3 :=
  pderiv μ (fun y => f y ν) r - pderiv ν (fun y => f y μ) r + (f r μ * f r ν - f r ν * f r μ)

/-- The curvature under a change of frames. -/
theorem curvAt_mul {h : Coord n → End3} {f b : Coord n → Fin n → End3} {r : Coord n}
    (hh : ContDiffAt ℝ ∞ h r) (hf : ∀ μ, DifferentiableAt ℝ (fun y => f y μ) r)
    (hb : ∀ μ, DifferentiableAt ℝ (fun y => b y μ) r)
    (he : ∀ᶠ y in 𝓝 r, ∀ μ, b y μ * h y = h y * f y μ - pderiv μ h y) (μ ν : Fin n) :
    curvAt b r μ ν * h r = h r * curvAt f r μ ν := by
  have dh : DifferentiableAt ℝ h r := hh.differentiableAt (by simp)
  have dph : ∀ μ, DifferentiableAt ℝ (pderiv μ h) r := fun μ =>
    DifferentiableAt.clm_apply ((hh.fderiv_right (m := (1 : WithTop ℕ∞))
      (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero) (differentiableAt_const _)
  have key : ∀ μ ν, pderiv μ (fun y => b y ν) r * h r + b r ν * pderiv μ h r =
      pderiv μ h r * f r ν + h r * pderiv μ (fun y => f y ν) r - pderiv μ (pderiv ν h) r :=
    fun μ ν => by
    rw [← pderiv_mul_end (hb ν) dh μ, ← pderiv_mul_end dh (hf ν) μ,
      pderiv_congr (he.mono fun y hy => hy ν)]
    have dp : DifferentiableAt ℝ (fun y => h y * f y ν) r := dh.mul (hf ν)
    show fderiv ℝ (fun y => h y * f y ν - pderiv ν h y) r _ = _
    rw [fderiv_fun_sub dp (dph ν)]
    rfl
  have k1 := eq_sub_iff_add_eq.2 (key μ ν)
  have k2 := eq_sub_iff_add_eq.2 (key ν μ)
  have e := he.self_of_nhds
  have k : ∀ μ ν, b r μ * b r ν * h r =
      h r * f r μ * f r ν - pderiv μ h r * f r ν - b r μ * pderiv ν h r := fun μ ν => by
    rw [mul_assoc, e ν, mul_sub, ← mul_assoc, e μ, sub_mul]
  simp only [curvAt, add_mul, sub_mul, mul_add, mul_sub, k1, k2, k, mul_assoc,
    pderiv_comm hh μ ν]
  abel

/-- The curvature under a change of variables. -/
theorem curvAt_comp {ψ : Coord n → Coord n} {F : Coord n → Fin n → End3} {r : Coord n}
    (hψ : ContDiffAt ℝ ∞ ψ r) (hF : ∀ μ, DifferentiableAt ℝ (fun y => F y μ) (ψ r))
    (μ ν : Fin n) :
    curvAt (fun y μ => ∑ α, jacobian ψ y α μ • F (ψ y) α) r μ ν =
      ∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • curvAt F (ψ r) α β := by
  have dψ : DifferentiableAt ℝ ψ r := hψ.differentiableAt (by simp)
  have dJ : ∀ α μ, DifferentiableAt ℝ (fun y => jacobian ψ y α μ) r := fun α μ =>
    (contDiffAt_jacobian hψ α μ).differentiableAt (by simp)
  have dF : ∀ α, DifferentiableAt ℝ (fun y => F (ψ y) α) r := fun α => (hF α).comp r dψ
  have key : ∀ μ ν, pderiv μ (fun y => ∑ α, jacobian ψ y α ν • F (ψ y) α) r =
      ∑ β, (pderiv μ (fun y => jacobian ψ y β ν) r • F (ψ r) β +
        jacobian ψ r β ν • ∑ α, jacobian ψ r α μ • pderiv α (fun y => F y β) (ψ r)) := fun μ ν => by
    rw [pderiv_sum fun α => (dJ α ν).fun_smul (dF α)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv_smul (dJ β ν) (dF β), pderiv_comp (hF β) dψ]
  simp only [curvAt, key, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, smul_add,
    smul_sub_end3, Finset.sum_sub_distrib, pderiv_jacobian_comm hψ _ ν μ]
  have hc : ∀ μ ν, ∀ G : Fin n → Fin n → End3,
      ∑ α, ∑ β, (jacobian ψ r α ν * jacobian ψ r β μ) • G β α =
        ∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • G α β := fun μ ν G => by
    rw [Finset.sum_comm]
    simp only [mul_comm (jacobian ψ r _ ν)]
  have hm : ∀ μ ν, (∑ α, jacobian ψ r α μ • F (ψ r) α) * ∑ β, jacobian ψ r β ν • F (ψ r) β =
      ∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • (F (ψ r) α * F (ψ r) β) := fun μ ν => by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_end3, mul_smul_end3, smul_smul]
    exact hc μ ν fun α β => F (ψ r) α * F (ψ r) β
  rw [add_sub_add_left_eq_sub, hm, hm, hc μ ν fun β α => pderiv β (fun y => F y α) (ψ r),
    hc μ ν fun β α => F (ψ r) α * F (ψ r) β]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- **The curvature of a connection is a two-form** with values in the adjoint bundle. -/
theorem isTwoForm_curvature {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) :
    P.IsTwoForm fun i => (A.domain i).indicator (curvature B i) := by
  classical
  have hd : ∀ (i : A.Index) {x : Coord n}, x ∈ A.domain i → ∀ μ,
      DifferentiableAt ℝ (fun y => B i y μ) x := fun i x hx μ =>
    ((hB.1 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  have hs : ∀ (i : A.Index) (x : Coord n) (μ ν : Fin n),
      star (curvature B i x μ ν) = -curvature B i x μ ν := fun i x μ ν => by
    have h (μ ν : Fin n) := star_pderiv (μ := μ) (fun y => hB.2.2.1 i y ν) x
    rw [curvature, star_add_end3, star_sub_end3, star_sub_end3, h, h, star_mul, star_mul, hB.2.2.1,
      hB.2.2.1, neg_mul_neg_end3, neg_mul_neg_end3]
    abel
  have hval : ∀ (i : A.Index) {x : Coord n}, x ∈ A.domain i → ∀ μ ν,
      (A.domain i).indicator (curvature B i) x μ ν = curvature B i x μ ν := fun i x hx μ ν => by
    rw [indicator_of_mem hx]
  refine ⟨fun i μ ν => ?_, fun i x hx => indicator_of_notMem hx _, fun i x μ ν => ?_,
    fun i x μ ν => ?_, fun i j U ψ hl r hr hf μ ν => ?_⟩
  · have hp (μ ν : Fin n) : ContDiffOn ℝ ∞ (pderiv μ fun y => B i y ν) (A.domain i) :=
      ((hB.1 i ν).fderiv_of_isOpen (A.isOpen_domain i) le_rfl).clm_apply contDiffOn_const
    exact (((hp μ ν).sub (hp ν μ)).add (((hB.1 i μ).mul (hB.1 i ν)).sub
      ((hB.1 i ν).mul (hB.1 i μ)))).congr fun x hx => hval i hx μ ν
  · by_cases hx : x ∈ A.domain i
    · simp only [hval i hx, hs]
    · simp [indicator_of_notMem hx, star_zero_end3]
  · by_cases hx : x ∈ A.domain i
    · simp only [hval i hx, curvature]
      abel
    · simp [indicator_of_notMem hx]
  · obtain ⟨h, hh, he⟩ := exists_frameChange P hl hr hf
    have hψ := hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)
    simp only [hval i (hl.2.1 hr), hval j (hl.2.2.1 hr), ← he.self_of_nhds.2.2]
    refine (congrArg (· * h r) (curvAt_comp hψ (hd j (hl.2.2.1 hr)) μ ν).symm).trans
      (curvAt_mul hh (hd i (hl.2.1 hr)) (fun μ => ?_) (he.eventually_nhds.mono fun y hy μ =>
        connection_law hB hl hy μ) μ ν)
    exact DifferentiableAt.fun_sum fun α _ => ((contDiffAt_jacobian hψ α μ).differentiableAt
      (by simp)).fun_smul ((hd j (hl.2.2.1 hr) α).comp r (hψ.differentiableAt (by simp)))

variable [IsManifold I ∞ M] [T2Space M] {U w : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {B : FrameOneForm A}

/-- **The gradient of the perturbed Chern-Simons functional is a one-form.** -/
theorem isOneForm_vectorField (g : BifoldMetric A) (ho : A.IsOriented) (π : Perturbation A U w)
    (L : SpinLift P (U \ (S ∪ w))) (hB : P.IsConnection B) :
    P.IsOneForm fun i => (A.domain i).indicator (vectorField g π L B i) := by
  have h := isOneForm_gradient π g L hB
  convert isOneForm_add (isOneForm_starTwo g ho (isTwoForm_curvature hB)) h using 1
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · simp [indicator_of_mem hx, vectorField, starTwo]
  · simp [indicator_of_notMem hx, h.2.1 i x hx]

end Supplements
