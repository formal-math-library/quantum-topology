/-
The derivatives of the unit field of a solvable surface at the points of the surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStart
import Canon.Lemmas.SeibergWitten.VortexSurface.DirectionDeriv

/-!
# The unit field along a solvable surface

The moving field along a solvable surface has length one there. So its direction changes at most as
fast as the field. We need this at the zeros of the sections from which the solutions are found.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.norm_fieldDeriv_unit_le`
-/

open Manifold SeibergWitten.VortexSurface Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ ε₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {f : ℂ → ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
  {z : ℝ → ℝ → MonopoleFloer.Field M}

/-- **At the zeros of the section**, off the tube of the short orbit, we are on the surface, and the
unit field changes at most as fast as the moving field. -/
theorem AlignedField.SolvableSurface.norm_fieldDeriv_unit_le (s : R.LineStart f ε₁ x₁ x₂ z)
    {p : ℝ × M} (hp : p ∈ simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (s.S + s.l) s.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier})
    (h0 : s.σ p.1 p.2 = 0) (hT : p.2 ∉ R.tube.image R.tube.radius) : p ∈ R.surface ∧
      (∀ i, ‖imQ (fieldDeriv he (R.unit p.1) p.2 i)‖ ≤
        ‖imQ (fieldDeriv he (R.field p.1).field p.2 i)‖) ∧
      ‖imQ (deriv (fun t => R.unit t p.2) p.1)‖ ≤
        ‖imQ (deriv (fun t => (R.field t).field p.2) p.1)‖ := by
  have hV : p.2 ∉ R.ends := fun h => hp.2 (R.hasSurface.subset_interior h)
  have h1 : R.σ p.1 p.2 = 0 := by
    obtain ⟨C, d, hd, h1⟩ := s.isPositiveMultiple
    obtain ⟨r, hr, -, h2, -⟩ := h1 p hp
    have hr0 := hd.trans_le hr
    rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le] at h2
    have h3 : r * ‖R.σ p.1 p.2‖ ≤ 0 := by linarith
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 hr0)
  have h2 : R.length p.1 p.2 = 1 := by
    obtain ⟨C, h2⟩ := R.hasSurface.exists_abs_sub_le
    have h3 := h2 p.1 p.2 hV
    rw [h1, norm_zero, zero_pow two_ne_zero, mul_zero] at h3
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)
  have h3 : ∀ᶠ y in 𝓝 p.2, ∀ t, (R.field t).field y = R.length t y • R.unit t y := by
    filter_upwards [R.hasSurface.isClosed.isOpen_compl.mem_nhds hV] with y hy t
    exact (R.isFilled t).field_eq y hy
  have h4 : (R.field p.1).field p.2 ⬝ᵥ (R.field p.1).field p.2 = 1 := by
    rw [h3.self_of_nhds, h2, one_smul, R.hasSurface.dotProduct_self]
  have hl := R.hasSurface.isSteady_length.contMDiff
  have hv := R.hasSurface.isSteady_field.contMDiff
  refine ⟨?_, fun i => norm_fieldDeriv_le_of_smul (m := R.length p.1) ?_ ?_ (.of_forall
    fun y => R.hasSurface.dotProduct_self p.1 y) (h3.mono fun y hy => hy p.1) h4 i,
    norm_deriv_le_of_smul (m := fun t => R.length t p.2) ?_ ?_ (.of_forall
      fun t => R.hasSurface.dotProduct_self t p.2) (.of_forall fun t => h3.self_of_nhds t) h4⟩
  · obtain h5 | ⟨i, t, -, h5⟩ :=
      (R.hasSurface.isMovingSectionAt p hV).eventually_eq_zero_iff.self_of_nhds.1 h1
    · exact h5
    · exact (hT (h5 ▸ ⟨(t, 0), by simpa using R.tube.radius_pos, rfl⟩)).elim
  · exact (hl.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) p.2
  · exact (hv.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) p.2
  · exact ((hl.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) p.1
  · exact ((hv.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) p.1

end SeibergWitten.HeegaardPlug
