/-
Holomorphic frames of sub bundles of a trivial bundle over a chart atlas.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Frames of sub bundles and coefficients in them

A projective frame over a chart atlas gives in every chart `r + 1` holomorphic vectors of `ℂ^m`,
linearly independent at every point, that span the same subspace at the same point of two charts.
The coefficients of a holomorphic vector of the span in the frame are holomorphic: near a point
they are found by a constant left inverse of the frame at that point.

* `HodgeRiemann.ChartAtlas.ProjectiveFrame`: the frames.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.coeff`: the coefficients of a vector of the span.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.contDiffAt_coeff`: they are holomorphic.
-/

open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Frames of a sub bundle of rank `r + 1` of the trivial bundle `ℂ^m` over a chart atlas. -/
structure ProjectiveFrame (X : ChartAtlas ι d) (m : Type) [Fintype m] (r : ℕ) where
  /-- The vectors of the frame in a chart. -/
  vec : ι → (Fin d → ℂ) → Fin (r + 1) → m → ℂ
  contDiff_vec : ∀ σ k, ContDiff ℂ ∞ fun z => vec σ z k
  independent : ∀ σ z, LinearIndependent ℂ (vec σ z)
  mem_span : ∀ σ τ, ∀ z ∈ X.dom σ τ, ∀ k,
    vec σ z k ∈ Submodule.span ℂ (Set.range (vec τ (X.trans σ τ z)))

namespace ProjectiveFrame

variable {X : ChartAtlas ι d} {m : Type} [Fintype m] {r : ℕ} (F : ProjectiveFrame X m r)

/-- The vector with given coefficients in the frame. -/
def combine (σ : ι) (z : Fin d → ℂ) : (Fin (r + 1) → ℂ) →ₗ[ℂ] (m → ℂ) :=
  Fintype.linearCombination ℂ (F.vec σ z)

theorem combine_apply (σ : ι) (z : Fin d → ℂ) (c : Fin (r + 1) → ℂ) :
    F.combine σ z c = ∑ k, c k • F.vec σ z k :=
  Fintype.linearCombination_apply ℂ _ _

theorem injective_combine (σ : ι) (z : Fin d → ℂ) : Function.Injective (F.combine σ z) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, combine_apply] at hc
  exact funext (Fintype.linearIndependent_iff.1 (F.independent σ z) c hc)

/-- The coefficients of a vector of the span in the frame. -/
def coeff (σ : ι) (z : Fin d → ℂ) (v : m → ℂ) : Fin (r + 1) → ℂ :=
  Function.invFun (F.combine σ z) v

@[simp]
theorem coeff_combine (σ : ι) (z : Fin d → ℂ) (c : Fin (r + 1) → ℂ) :
    F.coeff σ z (F.combine σ z c) = c :=
  Function.leftInverse_invFun (F.injective_combine σ z) c

theorem combine_coeff {σ : ι} {z : Fin d → ℂ} {v : m → ℂ}
    (hv : v ∈ LinearMap.range (F.combine σ z)) : F.combine σ z (F.coeff σ z v) = v :=
  Function.invFun_eq hv

/-- The frame of a chart lies in the span of the frame of every other chart at the same point. -/
theorem range_combine_le {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    LinearMap.range (F.combine σ z) ≤ LinearMap.range (F.combine τ (X.trans σ τ z)) := by
  rintro _ ⟨c, rfl⟩
  rw [combine, combine, Fintype.range_linearCombination, Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (F.mem_span σ τ z hz k)

theorem contDiffAt_combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : ι}
    {g : E → Fin d → ℂ} {c : E → Fin (r + 1) → ℂ} {x : E} (hg : ContDiffAt ℂ ∞ g x)
    (hc : ContDiffAt ℂ ∞ c x) : ContDiffAt ℂ ∞ (fun y => F.combine σ (g y) (c y)) x := by
  simp only [combine_apply]
  exact ContDiffAt.sum fun k _ =>
    ((contDiffAt_pi.1 hc) k).smul ((F.contDiff_vec σ k).contDiffAt.comp x hg)

/-- The coefficients of a holomorphic vector of the span are holomorphic. -/
theorem contDiffAt_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : ι}
    {g : E → Fin d → ℂ} {v : E → m → ℂ} {x : E} (hg : ContDiffAt ℂ ∞ g x)
    (hv : ContDiffAt ℂ ∞ v x) (hr : ∀ᶠ y in 𝓝 x, v y ∈ LinearMap.range (F.combine σ (g y))) :
    ContDiffAt ℂ ∞ (fun y => F.coeff σ (g y) (v y)) x := by
  classical
  obtain ⟨L₀, hL₀⟩ := (F.combine σ (g x)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (F.injective_combine σ (g x)))
  let P : (m → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) := LinearMap.toContinuousLinearMap L₀
  let T : E → (Fin (r + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) := fun y =>
    ∑ k, (ContinuousLinearMap.proj k).smulRight (P (F.vec σ (g y) k))
  have hT : ∀ y c, T y c = L₀ (F.combine σ (g y) c) := fun y c => by
    simp [T, P, combine_apply]
  have hTs : ContDiffAt ℂ ∞ T x := ContDiffAt.sum fun k _ =>
    contDiffAt_const.smulRight (P.contDiff.contDiffAt.comp x
      ((F.contDiff_vec σ k).contDiffAt.comp x hg))
  have hT1 : T x = 1 := ContinuousLinearMap.ext fun c => by
    rw [hT]
    exact LinearMap.congr_fun hL₀ c
  have hU : ∀ᶠ y in 𝓝 x, IsUnit (T y) :=
    hTs.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by rw [hT1]; exact isUnit_one))
  refine (((contDiffAt_ringInverse ℂ hU.self_of_nhds.unit).comp x hTs).clm_apply
    (P.contDiff.contDiffAt.comp x hv)).congr_of_eventuallyEq ?_
  filter_upwards [hU, hr] with y hy hvy
  show F.coeff σ (g y) (v y) = Ring.inverse (T y) (P (v y))
  obtain ⟨c, hc⟩ := hvy
  rw [← hc, coeff_combine, show P (F.combine σ (g y) c) = T y c from (hT y c).symm,
    ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hy, one_apply_eq_self]

end ProjectiveFrame

end HodgeRiemann.ChartAtlas
