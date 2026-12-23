/-
Two-forms on the compactified space of pairs and on the pairs of points.
-/
import Canon.Lemmas.Manifold.DifferentialForm.DenseExtension
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.PairSpace.Distinct
import Canon.Lemmas.Manifold.PullbackCongr

/-!
# Forms on the compactified space of pairs

A smooth form on the compactified space of pairs which over the pairs of distinct finite points is
the pull-back of a form determines that form: it is smooth there, and closed if and only if the form
on the whole space is.

## Main results

* `Manifold.PairSpace.isSmoothFormOn_of_pullback`: the form is smooth.
* `Manifold.PairSpace.extDeriv_eq_zero_iff`: closed forms correspond.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {k : ℕ}
  {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ}

namespace PairSpace

variable (he : IsEndParametrisation o e)
  {θ : (c : PairSpace he) → TangentSpace pairModel c [⋀^Fin k]→L[ℝ] ℝ}

/-- Near a pair of distinct finite points the form on pairs of points is a pull-back of the form on
the compactified space. -/
theorem exists_eq_pullback (heq : ∀ c, blowDown he c ∈ finitePairs e →
      θ c = pullback pairModel I₂ (blowDown he) η c) {z : M × M} (hz : z ∈ finitePairs e) :
    ∃ (U : Set (M × M)) (ℓ : M × M → PairSpace he), IsOpen U ∧ z ∈ U ∧ U ⊆ finitePairs e ∧
      (∀ y ∈ U, ContMDiffAt I₂ pairModel ∞ ℓ y) ∧ ∀ y ∈ U, η y = pullback I₂ pairModel ℓ θ y := by
  obtain ⟨ℓ, hℓ⟩ := exists_blowDown_inverse he hz
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1
    (hℓ.and ((isOpen_finitePairs e).mem_nhds hz))
  refine ⟨U, ℓ, hUo, hzU, fun y hy => (hU y hy).2, fun y hy => (hU y hy).1.1, fun y hy => ?_⟩
  have h1 : blowDown he (ℓ y) ∈ finitePairs e := by
    rw [(hU y hy).1.2]
    exact (hU y hy).2
  have h2 : blowDown he ∘ ℓ =ᶠ[𝓝 y] fun x => x :=
    eventually_of_mem (hUo.mem_nhds hy) fun x hx => (hU x hx).1.2
  rw [pullback_apply_congr (heq _ h1), pullback_pullback_apply
    ((hU y hy).1.1.mdifferentiableAt (by simp)) ((contMDiff_blowDown he _).mdifferentiableAt
      (by simp)), pullback_congr h2 η, pullback_id_at]

/-- **The form on pairs of points is smooth** if the one on the compactified space is. -/
theorem isSmoothFormOn_of_pullback (hθ : IsSmoothForm pairModel θ)
    (heq : ∀ c, blowDown he c ∈ finitePairs e →
      θ c = pullback pairModel I₂ (blowDown he) η c) : IsSmoothFormOn I₂ (finitePairs e) η := by
  intro z hz
  obtain ⟨U, ℓ, hU, hzU, -, hℓ, h⟩ := exists_eq_pullback he heq hz
  exact ((hθ.isSmoothFormOn univ).pullback hU hℓ (mapsTo_univ _ _)).congr hU h z hzU

/-- **Closed forms** on the compactified space are those closed over the pairs of distinct finite
points. -/
theorem extDeriv_eq_zero_iff (hθ : IsSmoothForm pairModel θ)
    (heq : ∀ c, blowDown he c ∈ finitePairs e →
      θ c = pullback pairModel I₂ (blowDown he) η c) :
    (∀ c, extDeriv pairModel θ c = 0) ↔ ∀ z ∈ finitePairs e, extDeriv I₂ η z = 0 := by
  have hD := isOpen_finitePairs e
  refine ⟨fun h z hz => ?_, fun h c => ?_⟩
  · obtain ⟨U, ℓ, hU, hzU, -, hℓ, hη⟩ := exists_eq_pullback he heq hz
    rw [extDeriv_congr_of_eqOn hU hη hzU,
      (hθ.isSmoothFormOn univ).extDeriv_pullback hU hℓ (mapsTo_univ _ _) hzU]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, h]
    rfl
  · have hs := isSmoothFormOn_of_pullback he hθ heq
    have hO := hD.preimage (contMDiff_blowDown he).continuous
    refine ((hθ.isSmoothFormOn univ).extDeriv isOpen_univ).eq_of_dense isOpen_univ
      (isSmoothFormOn_zero (U := univ)) (dense_blowDown_preimage he) (fun y hy => ?_) (mem_univ c)
    rw [extDeriv_congr_of_eqOn hO heq hy.2,
      hs.extDeriv_pullback hO (fun x _ => contMDiff_blowDown he x) (fun x hx => hx) hy.2]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, h _ hy.2]
    rfl

end PairSpace

end Manifold
