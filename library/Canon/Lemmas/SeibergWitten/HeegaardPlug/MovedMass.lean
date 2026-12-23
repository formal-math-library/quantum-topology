/-
The mass of a sequence of solutions with moved times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.MovedPath

/-!
# The mass of a moved sequence

The mass of a sequence of solutions is bounded near a point if it is for moved times.

## Main results

* `EmbeddedContact.discDensity_raise`: densities of two-forms on moved discs.
* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyAt.shift`: the fields of a moved sequence.
* `SeibergWitten.HeegaardPlug.PathSequence.IsBoundedAt.of_shift`: the mass of a moved sequence.
-/

open EmbeddedContact Filter Manifold Set Topology
open FarFloer.Taubes (curveDeriv)
open scoped ContDiff Manifold

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The density of a two-form on a moved disc. -/
theorem EmbeddedContact.discDensity_raise
    (τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) (D : ℂ → ℝ × M) (a : ℝ) (w : ℂ) :
    discDensity (fun p => τ (raise a p)) D w = discDensity τ (fun w => raise a (D w)) w := by
  have h1 : curveDeriv (planeMap ∅ D) w = curveDeriv (planeMap ∅ fun w => raise a (D w)) w :=
    congrArg₂ ContinuousLinearMap.prod
      (mfderiv_eq_fderiv.trans ((fderiv_add_const a).symm.trans mfderiv_eq_fderiv.symm)) rfl
  rw [discDensity, discDensity, h1]

namespace SeibergWitten.HeegaardPlug.PathSequence

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o}

theorem mem_smallSet_shift {d : ℕ → ℝ} {n : ℕ} {p : ℝ × M} :
    p ∈ (P.shift d).smallSet n ↔ raise (d n) p ∈ P.smallSet n := Iff.rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {D : ℝ} {x : M}

/-- Near a steady point a moved sequence is steady. -/
theorem IsSteadyAt.shift (h : P.IsSteadyAt D x) (a : ℝ) : (P.shift fun _ => a).IsSteadyAt D x where
  exists_eq := h.exists_eq
  exists_isPathOn := by
    obtain ⟨U, hU, h1⟩ := h.exists_isPathOn
    refine ⟨U, hU, fun S => ?_⟩
    filter_upwards [h1 (|a| + max S 1), P.tendsto_strength.eventually_ge_atTop 0] with n hn hr
    exact (hn.comp_add_const hr le_rfl (by simp)).mono hr le_rfl subset_rfl (le_max_left S 1)
      (by simp)

/-- **The mass** of a sequence is bounded near a point if it is for moved times. -/
theorem IsBoundedAt.of_shift {a : ℝ} (h : (P.shift fun _ => a).IsBoundedAt x)
    (hs : P.IsSteadyAt D x) : P.IsBoundedAt x := by
  intro S
  obtain ⟨V, hV, h1⟩ := (hs.shift a).exists_isPathOn
  obtain ⟨U, hU, C, hC⟩ := h (|-a| + max S 0)
  refine ⟨U, hU, C, ?_⟩
  obtain ⟨N, O, hO, hx⟩ := hs.exists_isSteadyOn
  filter_upwards [hC, h1 1, hO.eventually_mass_le hx, P.tendsto_strength.eventually_ge_atTop 0]
    with n hn hp hm hr
  have h3 := LargeField.mass_comp_add_const_le (U := U) (P.contMDiff_direction_field n)
    (P.field n).contMDiff (hp.isPathAt 0 (by simp) x (mem_of_mem_nhds hV)).smooth hr (a := -a)
    le_rfl (le_max_right S 0)
  refine ((hm S (max S 0) U U subset_rfl (le_max_left S 0) (le_max_right S 0)).trans
    (Eq.trans_le ?_ h3)).trans hn
  exact congrArg (fun z => LargeField.mass _ _ _ _ z _ _)
    (funext fun t => (congrArg (P.path n) (neg_add_cancel_right t a)).symm)

end SeibergWitten.HeegaardPlug.PathSequence
