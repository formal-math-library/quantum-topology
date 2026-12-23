/-
The closed flat four-torus as a cobordism between the manifolds with no points.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ClosedCobordism
import Canon.Lemmas.TopologicalTheories.Excision.FourTorus
import Canon.Lemmas.GaugeAnalysis.WebConnection

/-!
# The four-torus as a cobordism without ends

The flat four-torus is a cobordism from the manifold with no points to itself.  On it the
perturbation of the equation vanishes, the product connection is an instanton, the connection
`sin (2π x₀) J dx₁` is none, and the linearised operator at the product connection is `(-d*, d⁺)`,
which is complex linear with the 2-form doubled, so that every deformed operator has the same
values.

## Main results

* `FarTopology.Excision.FourTorus.torusCobordism`: the cobordism.
* `FarTopology.Excision.FourTorus.isInstanton_product`,
  `FarTopology.Excision.FourTorus.not_isInstanton_wave`: an instanton and a connection that is
  none.
* `FarTopology.Excision.FourTorus.linearised_wave`, `FarTopology.Excision.FourTorus.deformed_wave`:
  values of the operators.
-/

noncomputable section

namespace FarTopology.Excision.FourTorus

open scoped Manifold ContDiff
open Set
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.EmptyModel
open FlatChart

/-- The torus as a cobordism without ends. -/
abbrev torusCobordism : CobordismData (emptyData (⊥ : AddSubgroup (signClasses NoPoints)))
    (emptyData (⊥ : AddSubgroup (signClasses NoPoints))) noEnd noEnd (∅ : Set Torus) ∅
    (⊥ : AddSubgroup (signClasses Torus)) where
  atlas := torusAtlas
  isConical := nofun
  isOriented i j U ψ hl r hr := by simp [jacobian_lift hl hr]
  isConvex _ := convex_ball _ _
  metric := torusMetric
  leftEnd := emptyEnd _ ⟨_, .inl rfl⟩
  rightEnd := emptyEnd _ ⟨_, .inr rfl⟩
  isEndPair := ⟨by simp [noEnd_image], by simpa [noEnd_image] using isCompact_univ,
    fun _ _ => by simp [noEnd_image], fun _ _ => by simp [noEnd_image]⟩
  isSurface := ⟨isClosed_empty, fun _ hm => hm.1.elim, fun _ hm => hm.1.elim⟩
  meetsInCurves := ⟨fun _ _ y => (no_point y).elim, fun _ _ y => (no_point y).elim⟩
  classes_left _ _ := ⟨0, zero_mem _, fun x => (no_point x).elim⟩
  surjective_left _ _ := ⟨0, zero_mem _, fun x => (no_point x).elim⟩
  classes_right _ _ := ⟨0, zero_mem _, fun x => (no_point x).elim⟩
  surjective_right _ _ := ⟨0, zero_mem _, fun x => (no_point x).elim⟩
  leftTerm := emptyTerm
  rightTerm := emptyTerm
  isInvariant_left _ _ _ _ := by simp [emptyTerm, Perturbation.eval]
  isInvariant_right _ _ _ _ := by simp [emptyTerm, Perturbation.eval]
  complexField := torusField
  hasField_left i := i.elim
  hasField_right i := i.elim

/-- Space without ends is no cobordism: the part between the ends is not compact. -/
theorem isEmpty_data_space :
    IsEmpty (CobordismData (emptyData (⊥ : AddSubgroup (signClasses NoPoints)))
      (emptyData (⊥ : AddSubgroup (signClasses NoPoints))) noEnd noEnd (∅ : Set (Coord 4)) ∅
      (⊥ : AddSubgroup (signClasses (Coord 4)))) :=
  ⟨fun X => noncompact_univ (Coord 4) (by simpa [noEnd_image] using X.isEndPair.2.1)⟩

variable (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints))

/-- The manifold of the empty link has no points. -/
theorem isEmpty_emptyLink : IsEmpty EmptyLink.emptyLink.Y := ⟨no_point⟩

attribute [local instance] isEmpty_emptyLink

/-- The product connection is an instanton. -/
theorem isInstanton_product : torusCobordism.IsInstanton α β (waveConnection 1 0) := by
  refine ⟨⟨fun i => i.elim, fun p => p.1.elim, fun p => p.1.elim, 1, one_pos, fun i => i.elim⟩,
    ⟨fun i => i.elim, fun p => p.1.elim, fun p => p.1.elim, 1, one_pos, fun i => i.elim⟩,
    fun i z _ μ ν => ?_⟩
  rw [ClosedCobordism.perturb_eq_zero]
  simp [waveConnection, waveForm_zero, selfDual, curvature, pderiv]

/-- The connection `sin (2π x₀) J dx₁` is none. -/
theorem not_isInstanton_wave : ¬ torusCobordism.IsInstanton α β (waveConnection 1 1) := by
  rintro ⟨-, -, h⟩
  have key : ∀ i : torusAtlas.Index, ∀ z ∈ torusAtlas.domain i,
      (2 : ℝ)⁻¹ * (2 * Real.pi * Real.cos (2 * Real.pi * z 0)) = 0 ∨ generator = 0 := by
    intro i z hz
    have := h i z hz 0 1
    rw [ClosedCobordism.perturb_eq_zero,
      (selfDual_flat (i := i) (z := z) rfl _ fun a b => by
        simp [curvature, sub_eq_add_neg]; abel).1] at this
    simp only [curvature, waveConnection, pderiv_waveForm _ _ hz] at this
    simp [waveForm, hz, smul_smul] at this
    exact (smul_eq_zero (R := ℝ) (M := End3)).1 this
  rcases key (0 : Coord 4) 0 (Metric.mem_ball_self (by norm_num)) with h | h
  · norm_num [Real.pi_ne_zero] at h
  · exact generator_ne_zero h

/-- The wave forms are smooth 1-forms. -/
theorem isOneForm_waveForm (k : Fin 4) (a : ℝ) : torusBundle.IsOneForm (waveForm k a) := by
  have h := GaugeAnalysis.isOneForm_sub (isConnection_waveForm k a) (isConnection_waveForm k 0)
  rwa [waveForm_zero, sub_zero] at h

/-- The linearised operator at the product connection without perturbation is `(-d*, d⁺)`: on
`sin (2π x₀) J dx₀` the function is the derivative, and on `sin (2π x₀) J dx₁` the component
`dx₀ ∧ dx₁` of the self-dual form is half of it. -/
theorem linearised_wave {i : torusAtlas.Index} {z : Coord 4} (hz : z ∈ torusAtlas.domain i) :
    (torusCobordism.linearised α β (waveConnection 1 0) (waveForm 0 1)).1 i z =
        (2 * Real.pi * Real.cos (2 * Real.pi * z 0)) • generator ∧
      (torusCobordism.linearised α β (waveConnection 1 0) (waveForm 1 1)).2 i z 0 1 =
        (Real.pi * Real.cos (2 * Real.pi * z 0)) • generator := by
  have hc : (waveConnection 1 0).form i z = 0 := by simp [waveConnection, waveForm_zero]
  have h := fun k => ClosedCobordism.linearised_flat torusCobordism α β (waveConnection 1 0) hz
    (fun _ => rfl) hc (.of_isOneForm (isOneForm_waveForm k 1))
  refine ⟨(h 0).1.trans ?_, (h 1).2.trans ?_⟩
  · simp [pderiv_waveForm _ _ hz]
  · simp [pderiv_waveForm _ _ hz, smul_smul, mul_assoc]

/-- The linearised operator of the torus, with the 2-form doubled, commutes with the complex
structures, so the deformed operator has the same value whatever the switch. -/
theorem deformed_wave (s : Torus → ℝ) {i : torusAtlas.Index} {z : Coord 4}
    (hz : z ∈ torusAtlas.domain i) :
    (torusCobordism.deformed α β (waveConnection 1 0) s (waveForm 0 1)).1 i z =
        (2 * Real.pi * Real.cos (2 * Real.pi * z 0)) • generator ∧
      (torusCobordism.deformed α β (waveConnection 1 0) s (waveForm 1 1)).2 i z 0 1 =
        (2 * Real.pi * Real.cos (2 * Real.pi * z 0)) • generator := by
  have hc : (waveConnection 1 0).form i z = 0 := by simp [waveConnection, waveForm_zero]
  have h := fun k => ClosedCobordism.deformed_flat torusCobordism α β (waveConnection 1 0) hz
    (fun _ => rfl) hc (fun _ => rfl) s (isOneForm_waveForm k 1)
  refine ⟨(h 0).1.trans (linearised_wave α β hz).1, (h 1).2.trans ?_⟩
  rw [(linearised_wave α β hz).2, smul_smul, ← mul_assoc]

end FarTopology.Excision.FourTorus

end
