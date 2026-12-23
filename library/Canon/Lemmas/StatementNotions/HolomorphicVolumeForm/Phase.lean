import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Geometry.Conifold.RelativeHomology
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Logarithms along solid tori in the resolved conifold

The resolved conifold is simply connected, so a nowhere vanishing continuous function on it has a
periodic continuous logarithm along every solid torus.
-/

open ConifoldTransition Real
open scoped ContDiff

noncomputable section

namespace StatementNotions.HolomorphicVolumeForm

/-- A nowhere vanishing continuous function on a simply connected space has a continuous
logarithm. -/
theorem exists_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → ℂ} (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ L : A → ℂ, Continuous L ∧ ∀ a, Complex.exp (L a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(A, ℂ)) (a₀ := a₀) (e₀ := Complex.log (f a₀)) (Complex.exp_log (h0 a₀)) h0
  exact ⟨L, L.continuous, fun a => congrFun hL a⟩

/-- Two continuous logarithms of one function on a connected space differ by a constant. -/
theorem sub_eq_sub_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {L M : A → ℂ}
    (hL : Continuous L) (hM : Continuous M) (h : ∀ a, Complex.exp (L a) = Complex.exp (M a))
    (a b : A) : L a - M a = L b - M b :=
  Complex.eq_of_continuous_of_forall_exists_int_mul (hL.fun_sub hM) (fun t => Complex.exp_eq_one_iff.1 <| by
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]) a b

/-- **A nowhere vanishing continuous function on the resolved conifold has a periodic logarithm along
every solid torus.** -/
theorem exists_periodic_log {g : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → ℂ}
    (hg : ContinuousOn g resolvedConifold) (hg0 : ∀ x ∈ resolvedConifold, g x ≠ 0)
    {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hi : Continuous i)
    (hX : ∀ x, i x ∈ resolvedConifold) (hp : ∀ t v, i (t + 2 * π, v) = i (t, v)) :
    ∃ L : ℝ × ℂ → ℂ, Continuous L ∧ (∀ t v, L (t + 2 * π, v) = L (t, v)) ∧
      ∀ x, Complex.exp (L x) = g (i x) := by
  -- the logarithm on the zero section
  have : SimplyConnectedSpace ↥zeroSection := by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    exact zeroSectionHomeomorphSphere.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace ↥zeroSection := by
    have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    exact zeroSectionHomeomorphSphere.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨M, hM, hMg⟩ := exists_log (A := ↥zeroSection) (f := fun x => g x.1)
    (hg.comp_continuous continuous_subtype_val fun x => x.2.1) fun x => hg0 _ x.2.1
  -- the logarithm along the torus shrunk to the zero section
  have hH : ∀ p : ℝ × ℝ × ℂ, ((i p.2).1, p.1 • (i p.2).2) ∈ resolvedConifold := fun p =>
    scale_mem_resolvedConifold (hX p.2) p.1
  obtain ⟨L, hL, hLg⟩ := exists_log (A := ℝ × ℝ × ℂ) (f := fun p => g ((i p.2).1, p.1 • (i p.2).2))
    (hg.comp_continuous (by fun_prop) hH) fun p => hg0 _ (hH p)
  have hzero : ∀ x y : ℝ × ℂ, L (0, x) - M ⟨((i x).1, 0), origin_mem_zeroSection (hX x)⟩ =
      L (0, y) - M ⟨((i y).1, 0), origin_mem_zeroSection (hX y)⟩ :=
    sub_eq_sub_of_exp_eq (by fun_prop) (hM.comp (by fun_prop)) fun x => by
      rw [hLg, hMg]
      simp
  have hjump : ∀ p q : ℝ × ℝ × ℂ, L (p.1, p.2.1 + 2 * π, p.2.2) - L p =
      L (q.1, q.2.1 + 2 * π, q.2.2) - L q :=
    sub_eq_sub_of_exp_eq (by fun_prop) hL fun p => by rw [hLg, hLg, hp]
  refine ⟨fun x => L (1, x), by fun_prop, fun t v => ?_, fun x => by simp [hLg]⟩
  have h1 := hjump (1, t, v) (0, t, v)
  have h2 := hzero (t + 2 * π, v) (t, v)
  simp only [hp] at h2
  linear_combination h1 + h2

/-- Multiplying by an exponential adds to the phase. -/
theorem exp_mul_eq_norm_mul_exp {a L : ℂ} {θ : ℝ} (h : a = (‖a‖ : ℂ) * Complex.exp (θ * Complex.I)) :
    Complex.exp L * a =
      (‖Complex.exp L * a‖ : ℂ) * Complex.exp ((θ + L.im : ℝ) * Complex.I) := by
  conv_lhs => rw [h, ← Complex.re_add_im L, Complex.exp_add]
  rw [norm_mul, Complex.norm_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  ring

end StatementNotions.HolomorphicVolumeForm
