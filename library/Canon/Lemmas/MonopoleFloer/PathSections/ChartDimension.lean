/-
The dimension of a chart of a moduli space is the number of its parameters.
-/
import Canon.Lemmas.MonopoleFloer.PathSections.Charts

/-!
# The dimension of charts

The number of parameters of a chart is the dimension of the moduli space at all its trajectories.

## Main result

* `MonopoleFloer.IsTrajectoryChart.hasDimensionWithin`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace MonopoleFloer

/-- The velocity of a smooth family of paths is linear in the direction. -/
theorem IsSmoothPathFamily.exists_linearMap {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {k : ℕ} {Γ : (Fin k → ℝ) → ℝ → BlownUp Y}
    (hΓ : IsSmoothPathFamily Γ) (x : Fin k → ℝ) :
    ∃ L : (Fin k → ℝ) →ₗ[ℝ] ℝ → Tangent Y, ∀ v, L v = familyVelocity Γ x v := by
  have hc (t : ℝ) : ContDiff ℝ ∞ fun x : Fin k → ℝ => (x, t) := contDiff_id.prodMk contDiff_const
  have hc' (t : ℝ) (y : Y) :=
    (hc t).contMDiff.prodMk (contMDiff_const (c := y) (I' := 𝓡 3) (n := ∞))
  have h1 (t : ℝ) (y : Y) (i : Fin 3) : ContDiff ℝ ∞ fun x => (Γ x t).form y i :=
    contDiff_pi.1 (hΓ.1.1.comp (hc' t y)).contDiff i
  have h2 (t : ℝ) : ContDiff ℝ ∞ fun x => (Γ x t).radius := hΓ.2.comp (hc t)
  have h3 (t : ℝ) (y : Y) : ContDiff ℝ ∞ fun x => (Γ x t).spinor y :=
    (hΓ.1.2.comp (hc' t y)).contDiff
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (Fin k → ℝ) → V}
      (hf : ContDiff ℝ ∞ f) (v : Fin k → ℝ) :
      fderiv ℝ f x v = deriv (fun s : ℝ => f (x + s • v)) 0 :=
    (hf.differentiable (by simp) x).lineDeriv_eq_fderiv.symm
  let L (t : ℝ) (v : Fin k → ℝ) : Tangent Y := (fun y i => fderiv ℝ (fun x => (Γ x t).form y i) x v,
    fderiv ℝ (fun x => (Γ x t).radius) x v, fun y => fderiv ℝ (fun x => (Γ x t).spinor y) x v)
  exact ⟨{ toFun := fun v t => L t v
           map_add' := fun v w => by
            simp only [L, map_add]
            rfl
           map_smul' := fun r v => by
            simp only [L, map_smul]
            rfl },
    fun v => funext fun t => Prod.ext (funext₂ fun y i => key (h1 t y i) v)
      (Prod.ext (key (h2 t) v) (funext fun y => key (h3 t y) v))⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a b : CriticalClass he u q}
  {T : Set (ℝ → Tangent Y)} {k : ℕ} {F : (Fin k → ℝ) → ℝ → BlownUp Y}

/-- **The number of parameters of a chart is the dimension.** -/
theorem IsTrajectoryChart.hasDimensionWithin (h : IsTrajectoryChart he u q a b T F)
    (s : Fin k → ℝ) : HasDimensionWithin he u q T (F s) k := by
  obtain ⟨L, hL⟩ := h.isSmoothPathFamily.exists_linearMap s
  refine ⟨fun i => familyVelocity F s fun j => if i = j then 1 else 0, fun i =>
    h.familyVelocity_mem s _, fun w hwT hw hw0 => (existsUnique_congr fun x => ?_).1
      (h.existsUnique s ⟨hwT, hw, hw0⟩)⟩
  refine exists_congr fun f => and_congr_right fun _ => forall_congr' fun t => ?_
  rw [← hL, L.pi_apply_eq_sum_univ]
  simp [hL, sub_eq_iff_eq_add']

end MonopoleFloer
