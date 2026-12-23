/-
A continuous function on a bifold that is smooth off the singular set and has a corner there.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.BumpFunction
import Canon.InstantonFloer.Webs.Bifold

/-!
# A function with a corner at a singular point

At a singular point of a bifold the distance from the axes that the local group changes is a
continuous function on the underlying manifold.  It is smooth at the free points of every chart and
has a corner at the singular point in each of them.

## Main results

* `StatementNotions.ConicalBifold.exists_corner`: a continuous function with values in `[0, 1]`,
  smooth at the free points, that no chart makes differentiable at a given singular point.
-/

noncomputable section

namespace StatementNotions.ConicalBifold

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

variable {n : ℕ}

/-- The distance of `x` from zero across the axes in `J`. -/
def acrossNorm (J : Finset (Fin n)) (x : Coord n) : ℝ :=
  √(∑ k ∈ J, x k ^ 2)

theorem continuous_acrossNorm (J : Finset (Fin n)) : Continuous (acrossNorm J) := by
  unfold acrossNorm
  fun_prop

theorem acrossNorm_signAct (J : Finset (Fin n)) (s : Fin n → ℤˣ) (x : Coord n) :
    acrossNorm J (signAct s x) = acrossNorm J x := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
  rcases Int.units_eq_one_or (s k) with h | h <;> simp [signAct, h]

theorem contDiffAt_acrossNorm {J : Finset (Fin n)} {x : Coord n} (h : ∃ k ∈ J, x k ≠ 0) :
    ContDiffAt ℝ ∞ (acrossNorm J) x := by
  obtain ⟨k, hk, hx⟩ := h
  refine ContDiffAt.sqrt (by fun_prop) (ne_of_gt ?_)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, hk, by positivity⟩

/-- The distance across the axes has a corner where all of them vanish. -/
theorem not_differentiableAt_acrossNorm {J : Finset (Fin n)} {x : Coord n} (hJ : J.Nonempty)
    (hx : ∀ k ∈ J, x k = 0) : ¬ DifferentiableAt ℝ (acrossNorm J) x := fun h => by
  obtain ⟨k, hk⟩ := hJ
  let γ : ℝ → Coord n := fun t => x + t • EuclideanSpace.single k (1 : ℝ)
  have hγ : DifferentiableAt ℝ γ 0 := by fun_prop
  have h0 : γ 0 = x := by simp [γ]
  have e : acrossNorm J ∘ γ = abs := by
    funext t
    rw [Function.comp_apply, acrossNorm, ← Real.sqrt_sq_eq_abs,
      Finset.sum_eq_single_of_mem k hk fun j hj hjk => by simp [γ, hx j hj, hjk]]
    simp [γ, hx k hk]
  exact not_differentiableAt_abs_zero (e ▸ (h0.symm ▸ h).comp 0 hγ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {S : Set M}

/-- **A corner at a singular point.**  About each singular point of a bifold there is a continuous
function on the manifold that is smooth at the free points of all charts, while no chart makes it
differentiable at the point. -/
theorem exists_corner (A : BifoldAtlas n I M S) {p : M} (hp : p ∈ S) :
    ∃ h : M → ℝ, Continuous h ∧ (∀ q, 0 ≤ h q ∧ h q ≤ 1) ∧
      (∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x → ContDiffAt ℝ ∞ (h ∘ A.chart i) x) ∧
        ∀ i, ∀ x ∈ A.domain i, A.chart i x = p → ¬ DifferentiableAt ℝ (h ∘ A.chart i) x := by
  obtain ⟨i₀, x₀, hx₀, rfl⟩ := A.exists_chart p
  have hfree := (A.chart_mem_iff i₀ x₀ hx₀).1 hp
  simp only [IsFree, not_forall] at hfree
  obtain ⟨s, hs, hfix, h1⟩ := hfree
  let J : Finset (Fin n) := {k ∈ A.axes i₀ | x₀ k = 0}
  have hsJ : ∀ k, s k ≠ 1 → k ∈ J := fun k hk => by
    have hk' : s k = -1 := (Int.units_eq_one_or (s k)).resolve_left hk
    refine Finset.mem_filter.2 ⟨by_contra fun h => hk (hs.1 k h), ?_⟩
    have := congrArg (fun v : Coord n => v k) hfix
    simp [signAct, hk'] at this
    linarith
  have hJ : J.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h1
    exact ⟨k, hsJ k hk⟩
  have hJfree : ∀ y, IsFree (A.axes i₀) y → ∃ k ∈ J, y k ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    refine h1 (hy s hs ?_)
    ext k
    by_cases hk : s k = 1
    · simp [signAct, hk]
    · simp [signAct, hc k (hsJ k hk)]
  -- the distance as a function on the image of the chart
  let N : M → ℝ := fun q => acrossNorm J (Function.invFunOn (A.chart i₀) (A.domain i₀) q)
  have hN : ∀ x ∈ A.domain i₀, N (A.chart i₀ x) = acrossNorm J x := fun x hx => by
    obtain ⟨t, -, e⟩ := (A.chart_eq_iff i₀ x hx _ (Function.invFunOn_mem ⟨x, hx, rfl⟩)).1
      (Function.invFunOn_eq ⟨x, hx, rfl⟩).symm
    change acrossNorm J (Function.invFunOn _ _ _) = _
    rw [e, acrossNorm_signAct]
  let D : Set (Coord n) := A.domain i₀ ∩ {x | acrossNorm J x < 1}
  have hD : IsOpen D := (A.isOpen_domain i₀).inter
    (isOpen_lt (continuous_acrossNorm J) continuous_const)
  have h0 : acrossNorm J x₀ = 0 := by
    rw [acrossNorm, Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.1 hk).2],
      Real.sqrt_zero]
  have hV : A.chart i₀ '' D ∈ 𝓝 (A.chart i₀ x₀) :=
    (A.isOpen_image i₀ D hD inter_subset_left).mem_nhds
      ⟨x₀, ⟨hx₀, by simp [h0]⟩, rfl⟩
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (A.chart i₀ x₀)).mem_iff.1 hV
  have hz : ∀ q ∉ A.chart i₀ '' D, ∀ᶠ r in 𝓝 q, β r * N r = 0 := fun q hq => by
    filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds fun h => hq (hβ h)] with r hr
    rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]
  refine ⟨fun q => β q * N q, continuous_iff_continuousAt.2 fun q => ?_, fun q => ?_,
    fun i x hx hf => ?_, fun i x hx e hd => ?_⟩
  · by_cases hq : q ∈ A.chart i₀ '' D
    · obtain ⟨x, hx, rfl⟩ := hq
      refine β.continuous.continuousAt.mul fun W hW => ?_
      rw [hN x hx.1] at hW
      obtain ⟨W', hW', hO, hxW⟩ := mem_nhds_iff.1 ((continuous_acrossNorm J).continuousAt hW)
      rw [mem_map]
      refine mem_of_superset ((A.isOpen_image i₀ (A.domain i₀ ∩ W')
        ((A.isOpen_domain i₀).inter hO) inter_subset_left).mem_nhds ⟨x, ⟨hx.1, hxW⟩, rfl⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      change N (A.chart i₀ y) ∈ W
      rw [hN y hy.1]
      exact hW' hy.2
    · exact (continuousAt_const (y := (0 : ℝ))).congr ((hz q hq).mono fun r hr => hr.symm)
  · by_cases hq : q ∈ A.chart i₀ '' D
    · obtain ⟨x, hx, rfl⟩ := hq
      have hx1 : acrossNorm J x < 1 := hx.2
      have hx0 : 0 ≤ acrossNorm J x := Real.sqrt_nonneg _
      beta_reduce
      rw [hN x hx.1]
      exact ⟨mul_nonneg β.nonneg hx0, mul_le_one₀ β.le_one hx0 hx1.le⟩
    · beta_reduce
      rw [(hz q hq).self_of_nhds]
      exact ⟨le_rfl, zero_le_one⟩
  · by_cases hq : A.chart i x ∈ A.chart i₀ '' D
    · obtain ⟨y, hy, e⟩ := hq
      obtain ⟨U, ψ, hU, hxU, hUd, rfl, hm, hψ, hc⟩ := A.exists_lift i i₀ x hx y hy.1 e.symm
      have hyf : IsFree (A.axes i₀) (ψ x) := by
        by_contra hn
        exact (A.chart_mem_iff i x hx).1 (e ▸ (A.chart_mem_iff i₀ _ hy.1).2 hn) hf
      have h1 : ContDiffAt ℝ ∞ (β ∘ A.chart i) x :=
        (β.contMDiff.contMDiffAt.comp x (A.contMDiffAt_chart i x hx hf)).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (acrossNorm J ∘ ψ) x :=
        (contDiffAt_acrossNorm (hJfree _ hyf)).comp x (hψ.contDiffAt (hU.mem_nhds hxU))
      refine (h1.mul h2).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hxU] with r hr
      change β (A.chart i r) * N (A.chart i r) = β (A.chart i r) * acrossNorm J (ψ r)
      rw [← hc r hr, hN _ (hm hr)]
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).eventually
          (hz _ hq))
  · obtain ⟨U, ψ, hU, hxU, hUd, rfl, hm, hψ, hc⟩ := A.exists_lift i₀ i x₀ hx₀ x hx e.symm
    refine not_differentiableAt_acrossNorm hJ (fun k hk => (Finset.mem_filter.1 hk).2)
      ((hd.comp x₀ ((hψ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))).congr_of_eventuallyEq ?_)
    have hc0 : ContinuousAt (A.chart i₀) x₀ :=
      (A.continuousOn_chart i₀).continuousAt ((A.isOpen_domain i₀).mem_nhds hx₀)
    filter_upwards [hU.mem_nhds hxU, hc0.eventually β.eventuallyEq_one] with r hr hr1
    change _ = β (A.chart i (ψ r)) * N (A.chart i (ψ r))
    rw [hc r hr, hN r (hUd hr), hr1, Pi.one_apply, one_mul]

end StatementNotions.ConicalBifold

end
