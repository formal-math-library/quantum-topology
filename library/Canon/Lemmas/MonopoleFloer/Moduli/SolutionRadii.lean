/-
The radii of the solutions in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RadialFlow
import Canon.Lemmas.MonopoleFloer.Limits.Windows
import Canon.Lemmas.MonopoleFloer.Push.RigidClock

/-!
# The radii of solutions

The equation of the blown-up gradient in Coulomb gauge may be written with a radius which keeps its
sign along the solutions, or, for trajectories in the boundary of the blow-up, with a radius that
is zero along all bounded solutions.

## Main result

* `MonopoleFloer.exists_isCoulombFlow_radius`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsRadialFlow innerTerm)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace SemilinearFlow

variable {ι H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {U : Set H}
  {N : P → H → H} {Λ : P → H → ℝ} {ρ : H → ℝ} {E : H → H}

/-- The rates and the radii along a path are continuous. -/
private theorem IsRadialFlow.continuous_comp (h : IsRadialFlow b lam J U N Λ ρ E) (ε : P)
    {y : ℝ → H} (hy : Continuous y) (hyU : ∀ t, y t ∈ U) :
    Continuous fun t => (N ε (y t), Λ ε (y t), ρ (y t), E (y t)) :=
  h.contDiffOn.continuousOn.comp_continuous (continuous_const.prodMk hy) fun t => ⟨mem_univ ε, hyU t⟩

/-- The radius keeps its sign along a solution. -/
theorem IsRadialFlow.exists_eq_mul (h : IsRadialFlow b lam J U N Λ ρ E) {ε : P} {y : ℝ → H}
    (hy : Continuous y) (hyU : ∀ t, y t ∈ U) (hs : IsSolution b lam (fun t => -N ε (y t)) y)
    (t : ℝ) : ∃ c > 0, ρ (y t) = c * ρ (y 0) := by
  have h1 := h.hasDerivAt ε (f := fun _ => 0) (g := fun _ => 0) continuous_const continuous_const hy
    hyU (by simpa using hs)
  have h2 (t : ℝ) := ((h.continuous_comp ε hy hyU).snd.fst.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h3 (t : ℝ) := (h1 t).mul (h2 t).exp
  have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt)
    (fun t => (h3 t).deriv.trans (by ring)) t 0
  refine ⟨_, Real.exp_pos (-∫ s in 0..t, Λ ε (y s)), ?_⟩
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one, Pi.mul_apply] at h4
  rw [← h4, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Where the radius decays by itself it is zero along bounded solutions. -/
theorem IsRadialFlow.eq_zero_of_innerTerm (h : IsRadialFlow b lam J U N Λ ρ E) {ε : P} {y : ℝ → H}
    (hy : Continuous y) (hyU : ∀ t, y t ∈ U)
    (hs : IsSolution b lam (fun t => -innerTerm N Λ ρ E ε (y t)) y) {C : ℝ}
    (hC : ∀ t, |ρ (y t)| ≤ C) (t : ℝ) : ρ (y t) = 0 := by
  have h0 := h.continuous_comp ε hy hyU
  have h1 := h.hasDerivAt ε (f := fun t => (1 - Λ ε (y t)) * ρ (y t)) (g := fun _ => 0)
    ((continuous_const.sub h0.snd.fst).mul h0.snd.snd.fst) continuous_const hy hyU
      (by simpa [innerTerm] using hs)
  have h2 (t : ℝ) := (h1 t).mul (Real.hasDerivAt_exp t)
  have h3 (s : ℝ) := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
    (fun t => (h2 t).deriv.trans (by ring)) s t
  simp only [Pi.mul_apply] at h3
  have h4 : Tendsto (fun s => C * Real.exp s) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul C
  have h5 : |ρ (y t) * Real.exp t| ≤ 0 := ge_of_tendsto' h4 fun s => by
    rw [← h3 s, abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (hC s) (Real.exp_pos s).le
  exact (mul_eq_zero.1 (abs_nonpos_iff.1 h5)).resolve_right (Real.exp_ne_zero t)

end SemilinearFlow

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **The radii of solutions** keep their signs, or, if the equation is the one for the boundary of
the blow-up, they are zero. -/
theorem exists_isCoulombFlow_radius
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {s : ℝ} (hs : s = 1 ∨ s = 0) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair)))
      (lam : ι → ℝ) (J : _) (N : ℕ → ℝ → _),
      IsCoulombFlow hT b lam J s (fun _ : ℝ => q) N ∧
      ∀ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
        IsSolution b lam (fun t => -N 1 0 (z t)) z → (∀ t, J (z t) ≠ 0) → ∀ t,
          (∃ c > 0, orderRadius hT J 3 (z t) = c * orderRadius hT J 3 (z 0)) ∧
            (s = 1 ∨ orderRadius hT J 3 (z t) = 0) := by
  obtain ⟨Q, -⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  obtain ⟨Λ, hΛ, hG, -⟩ := hF.exists_isRadialFlow hu hu0 hq Q
  have h0 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  obtain rfl | rfl := hs
  · have h1 := hF.const ℝ 0
    simp only [h0] at h1
    exact ⟨ι, b, lam, J, fun n _ => N n 0, h1, fun z hz hzJ t =>
      ⟨(hΛ 1).exists_eq_mul z.continuous hzJ hz t, .inl rfl⟩⟩
  · have h1 := hG.const ℝ 0
    simp only [h0] at h1
    refine ⟨ι, b, lam, J, _, h1, fun z hz hzJ t => ?_⟩
    have h2 := (hΛ 1).eq_zero_of_innerTerm (C := ‖J ∘L hT.inclusion ^ 3‖ * ‖z‖ + 1) z.continuous hzJ
      hz fun t => ?_
    · exact ⟨⟨1, one_pos, by rw [h2, h2, mul_zero]⟩, .inr (h2 t)⟩
    · refine (abs_sub _ _).trans ?_
      rw [abs_norm, abs_one]
      exact add_le_add_left ((J ∘L hT.inclusion ^ 3).le_opNorm_of_le (z.norm_coe_le_norm t)) 1

end MonopoleFloer
