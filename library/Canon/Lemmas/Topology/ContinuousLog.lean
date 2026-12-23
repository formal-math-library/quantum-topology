import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous logarithms along homotopies

The complex exponential is a covering map onto the punctured plane, so continuous logarithms of
non-vanishing functions can be continued along homotopies and along paths.
-/

namespace Complex

/-- A non-vanishing continuous function `G` on `[0, 1] × A` has a continuous logarithm extending
any given continuous logarithm of its restriction to `{0} × A`: the homotopy lifting property of
the exponential map. -/
theorem exists_continuous_log_homotopy {A : Type*} [TopologicalSpace A]
    {G : unitInterval × A → ℂ} (hG : Continuous G) (hG0 : ∀ p, G p ≠ 0) {u : A → ℂ}
    (hu : Continuous u) (hu0 : ∀ a, Complex.exp (u a) = G (0, a)) :
    ∃ U : unitInterval × A → ℂ, Continuous U ∧ (∀ p, Complex.exp (U p) = G p) ∧
      ∀ a, U (0, a) = u a := by
  let H : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨G p, hG0 p⟩, hG.subtype_mk _⟩
  have H0 : ∀ a, H (0, a) = (⟨_, (u a).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) :=
    fun a => Subtype.ext (hu0 a).symm
  refine ⟨Complex.isCoveringMap_exp.liftHomotopy H ⟨u, hu⟩ H0, ContinuousMap.continuous _,
    fun p => ?_, fun a => Complex.isCoveringMap_exp.liftHomotopy_zero H ⟨u, hu⟩ H0 a⟩
  have h := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H ⟨u, hu⟩ H0) p
  exact congrArg Subtype.val h

/-- A non-vanishing continuous function on `[0, 1]` has a continuous logarithm with any
prescribed admissible value at `0`. -/
theorem exists_continuous_log_path {g : unitInterval → ℂ} (hg : Continuous g)
    (hg0 : ∀ s, g s ≠ 0) {u : ℂ} (hu : Complex.exp u = g 0) :
    ∃ U : unitInterval → ℂ, Continuous U ∧ (∀ s, Complex.exp (U s) = g s) ∧ U 0 = u := by
  obtain ⟨U, hU, hexp, h0⟩ := exists_continuous_log_homotopy (A := Unit)
    (G := fun p => g p.1) (hg.comp continuous_fst) (fun p => hg0 p.1) (u := fun _ => u)
    continuous_const (fun _ => hu)
  exact ⟨fun s => U (s, ()), hU.comp (continuous_id.prodMk continuous_const),
    fun s => hexp (s, ()), h0 ()⟩

end Complex
