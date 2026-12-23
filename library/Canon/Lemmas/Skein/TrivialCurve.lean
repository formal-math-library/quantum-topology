/-
A curve that a continuous map to the circle carries injectively bounds no disk.
-/
import Canon.Lemmas.Topology.CircleMaps
import Canon.Skein.Surface.SimpleDiagram
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves that bound no disk

A closed curve in a space `F` is trivial, `Surface.BoundsDisk`, when it is the boundary circle of a
closed disk embedded in `F`.  A continuous map from the disk to the circle lifts to the real
line, and no continuous map from the circle to the line is injective
(`Circle.not_injective_of_continuous`).  So a curve on which some
continuous map `F → S¹` is injective bounds no disk: `not_isTrivialCurve_of_injOn`.  The core of
an annulus `S¹ × [0, 1]` is such a curve, for the projection to `S¹`.
-/

open Set Topology

/-- A curve on which a continuous map to the circle is injective is not the boundary of an
embedded disk.  The map, composed with the disk, would lift to the real line, and the lift
would be injective on the boundary circle of the disk. -/
theorem not_isTrivialCurve_of_injOn {F : Type*} [TopologicalSpace F] (p : C(F, Circle))
    {C : Set F} (hp : InjOn p C) : ¬ Surface.BoundsDisk C := by
  rintro ⟨e, he, rfl⟩
  have hm : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hball : ∀ z : ℂ, (max 1 ‖z‖)⁻¹ • z ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hm z),
      inv_mul_le_iff₀ (hm z), mul_one]
    exact le_max_right _ _
  have hcont : Continuous fun z : ℂ => (max 1 ‖z‖)⁻¹ • z :=
    ((continuous_const.max continuous_norm).inv₀ fun z => (hm z).ne').smul continuous_id
  let r : C(ℂ, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨_, hball z⟩, hcont.subtype_mk hball⟩
  let f : C(ℂ, Circle) :=
    ⟨fun z => p (e (r z)), p.continuous.comp (he.continuous.comp r.continuous)⟩
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (f 0)
  obtain ⟨G, -, hG⟩ :=
    (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 t₀ ht₀).exists
  have hr : ∀ θ : Circle, ((r θ : Metric.closedBall (0 : ℂ) 1) : ℂ) = θ := fun θ => by
    show (max 1 ‖(θ : ℂ)‖)⁻¹ • (θ : ℂ) = θ
    simp [Circle.norm_coe]
  have hmem : ∀ θ : Circle, e (r θ) ∈ e '' {z | ‖(z : ℂ)‖ = 1} := fun θ =>
    ⟨r θ, by rw [mem_ofPred_eq, hr, Circle.norm_coe], rfl⟩
  refine Circle.not_injective_of_continuous (f := fun θ : Circle => G θ)
    (G.continuous.comp continuous_subtype_val) fun θ θ' h => ?_
  have hf : f θ = f θ' :=
    calc f θ = Circle.exp (G θ) := (congrFun hG θ).symm
      _ = Circle.exp (G θ') := by rw [show G θ = G θ' from h]
      _ = f θ' := congrFun hG θ'
  have h1 : r θ = r θ' := he.injective (hp (hmem θ) (hmem θ') hf)
  exact Circle.ext (by rw [← hr θ, ← hr θ', h1])
