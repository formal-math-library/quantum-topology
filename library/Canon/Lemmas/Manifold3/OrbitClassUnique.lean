/-
Closed orbits of a one-form.
-/
import Canon.Lemmas.Manifold3.ReebReturn
import Canon.Lemmas.SingularHomology.LoopHomotopy
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The homology class of a closed orbit

A closed orbit of a one-form is determined by its image, up to the time at which it starts.  So it
has one homology class.

## Main results

* `Manifold3.IsReebOrbit.exists_eq_add`: two closed orbits with the same image.
* `Manifold3.IsReebOrbit.hasOrbitClass_iff`: the class of a closed orbit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold3

section Reparametrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- If `f` and `f ∘ g` have derivative one and `g` is continuous, then `g` has derivative one. -/
private theorem hasDerivAt_of_comp {f g : ℝ → ℝ} {t : ℝ} (hf : HasDerivAt f 1 (g t))
    (hfg : HasDerivAt (f ∘ g) 1 t) (hg : ContinuousAt g t) : HasDerivAt g 1 t := by
  have h1 : (fun s => g s - g t) =O[𝓝 t] fun s => f (g s) - f (g t) :=
    (HasDerivAtFilter.isTheta_sub hf one_ne_zero).isBigO_symm.comp_tendsto
      (Tendsto.prodMk hg tendsto_const_pure)
  have h2 : (fun s => f (g s) - f (g t)) =O[𝓝 t] fun s => s - t := hfg.isBigO_sub
  have h3 := ((hasDerivAt_iff_isLittleO.1 hf).comp_tendsto hg).trans_isBigO (h1.trans h2)
  refine hasDerivAt_iff_isLittleO.2 (((hasDerivAt_iff_isLittleO.1 hfg).sub h3).congr_left
    fun s => ?_)
  simp

/-- A closed curve as a map of the circle. -/
private theorem exists_lift [T2Space M] {γ β : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T)
    (hβ : Continuous β) (h : range β ⊆ range γ) : ∃ θ : ℝ → ℝ, Continuous θ ∧ β = γ ∘ θ := by
  have : Fact (0 < T) := ⟨hγ.1⟩
  let Γ : AddCircle T → M := hγ.2.2.1.lift
  have hΓ : Continuous Γ := hγ.2.1.1.continuous.quotient_lift _
  have hi : Injective Γ := fun x y h => by
    obtain ⟨x, hx, rfl⟩ := (AddCircle.coe_image_Ico_eq T 0).ge (mem_univ x)
    obtain ⟨y, hy, rfl⟩ := (AddCircle.coe_image_Ico_eq T 0).ge (mem_univ y)
    rw [zero_add] at hx hy
    rw [hγ.2.2.2 hx hy h]
  have hE := hΓ.isClosedEmbedding hi
  have h1 (t : ℝ) : ∃ x : AddCircle T, Γ x = β t := by
    obtain ⟨s, hs⟩ := h (mem_range_self t)
    exact ⟨s, hs⟩
  choose b hb using h1
  have hbc : Continuous b := hE.isInducing.continuous_iff.2 (by
    convert hβ using 1
    exact funext hb)
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (b 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := (AddCircle.isCoveringMap_coe T).existsUnique_continuousMap_lifts
    ⟨b, hbc⟩ 0 s hs
  refine ⟨θ, θ.continuous, funext fun t => ?_⟩
  rw [← hb, ← show (θ t : AddCircle T) = b t from congrFun hθ t]
  rfl

/-- In a chart, the form has the value one on the velocity of a trajectory. -/
private theorem hasDerivAt_trajectory {β : ℝ → M} (hβ : IsReebTrajectory α β) {t : ℝ} {x : M}
    (hx : β t = x) : HasDerivAt (fun s => (ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm (α x) (extChartAt (𝓡 3) x (β s))) 1 t := by
  subst hx
  have h1 : HasFDerivAt (fun s => extChartAt (𝓡 3) (β t) (β s)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β t) t :=
    hasFDerivWithinAt_univ.1 ((hβ.1 t).hasMFDerivAt.2.mono fun s _ => ⟨s, rfl⟩)
  have h2 := (((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
    (0 : Fin 1)).symm (α (β t))).hasFDerivAt.comp t h1).hasDerivAt
  exact h2.congr_deriv (hβ.2 t).1

/-- **Two closed orbits with the same image** differ by the time at which they start. -/
theorem IsReebOrbit.exists_eq_add [T2Space M] {γ β : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T)
    (hβ : IsReebTrajectory α β) (h : range β ⊆ range γ) : ∃ c, ∀ t, β t = γ (t + c) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_lift hγ hβ.1.continuous h
  have h1 (t : ℝ) : HasDerivAt θ 1 t := hasDerivAt_of_comp
    (hasDerivAt_trajectory hγ.2.1 rfl) (hasDerivAt_trajectory hβ rfl) hθ.continuousAt
  refine ⟨θ 0, fun t => ?_⟩
  have h2 := is_const_of_deriv_eq_zero (f := fun t => θ t - t)
    (fun t => ((h1 t).sub (hasDerivAt_id t)).differentiableAt)
    (fun t => (((h1 t).sub (hasDerivAt_id t)).deriv).trans (sub_self 1)) t 0
  exact congrArg γ (by simpa [sub_eq_iff_eq_add'] using h2)

end Reparametrisation

open AlgebraicTopology

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The homology class of a closed orbit** is that of any of its parametrisations. -/
theorem IsReebOrbit.hasOrbitClass_iff {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit a γ T)
    {σ : C(stdSimplex ℝ (Fin 2), M)} (hσ : ∀ s, σ s = γ (T * (s : Fin 2 → ℝ) 1)) {h} :
    HasOrbitClass a (range γ) h ↔
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 σ) = h := by
  refine ⟨fun ⟨β, S, τ, hβ, hr, hτ, hh⟩ => Eq.trans ?_ hh, fun hh => ⟨γ, T, σ, hγ, rfl, hσ, hh⟩⟩
  obtain ⟨c, hc⟩ := hγ.exists_eq_add hβ.2.1 hr.le
  have h1 : Periodic γ S := fun t => by
    simpa [hc, add_right_comm, add_assoc] using hβ.2.2.1 (t - c)
  have h2 : Periodic β T := fun t => by
    rw [hc, hc, add_right_comm, hγ.2.2.1]
  obtain rfl : T = S := le_antisymm (Reeb.period_le hγ hβ.1 h1) (Reeb.period_le hβ hγ.1 h2)
  refine FurtherTheory.ChargeChern.cycleClass_eq_of_homotopy
    (g := fun p => γ (T / (2 * Real.pi) * p.2 + p.1 * c)) (hγ.2.1.1.continuous.comp (by fun_prop))
    (fun r t => ?_) (fun s => ?_) fun s => ?_
  · have h3 := h1 (T / (2 * Real.pi) * t + r * c)
    simp only at h3 ⊢
    rw [← h3]
    congr 1
    field_simp
    ring
  · rw [hσ]
    congr 1
    simp
    field_simp
  · rw [hτ, hc]
    congr 1
    simp
    field_simp

end Manifold3
