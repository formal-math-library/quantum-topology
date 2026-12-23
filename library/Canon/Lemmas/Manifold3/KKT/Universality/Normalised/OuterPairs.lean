/-
Decompositions at old pairs and the end field on the result of a surgery.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedExtension
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PushDecomposition

/-!
# Old pairs and the end field of the result

The map of pairs of points off the cores carries any local decomposition of a form into the solid
angle of a direction map plus a form.  The end field of the result is the end field of the
manifold at old points and vanishes on the new solid tori of radius at most one.

## Main results

* `Manifold3.ParallelGluing.exists_pairDecomposition`: decompositions at old pairs.
* `Manifold3.ParallelGluing.invertedEndField_map`,
  `Manifold3.ParallelGluing.invertedEndField_closedTorus`: the end field.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)
  {e : E₃ → M} {r : ℝ} {H : M × M → E₃}

/-- **Decompositions at old pairs**: the map of pairs carries one over. -/
theorem exists_pairDecomposition {α γ : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    {V : Set (M × M)} (hV : IsOpen V) (hVc : V ⊆ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ)
    (hγ : IsSmoothFormOn I₂ V γ) :
    ∃ (W : Set (N × N)) (β : (q : N × N) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
      W = Prod.map G.map G.map '' V ∧ IsOpen W ∧ IsSmoothFormOn I₂ W β ∧
      (∀ x y, (x, y) ∈ V → ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ H (x, y) →
        α (x, y) = directionAngle I₂ H (x, y) + γ (x, y) →
        G.pushPairs α (G.map x, G.map y) =
          directionAngle I₂ (G.pushDirection e r H) (G.map x, G.map y) + β (G.map x, G.map y)) ∧
      ∀ x y, (x, y) ∈ V → ∀ a b a' b' : E₃,
        β (G.map x, G.map y)
            ![(mfderiv (𝓡 3) (𝓡 3) G.map x a, mfderiv (𝓡 3) (𝓡 3) G.map y b),
              (mfderiv (𝓡 3) (𝓡 3) G.map x a', mfderiv (𝓡 3) (𝓡 3) G.map y b')] =
          γ (x, y) ![(a, b), (a', b')] := by
  refine ⟨_, G.pushPairs γ, rfl, G.isOpen_image_prodMap_map hV hVc,
    G.isSmoothFormOn_pushPairs hV hVc hγ, fun x y hxy hD he => ?_,
    fun x y hxy a b a' b' => G.pushPairs_pair (hVc hxy).1 (hVc hxy).2 a b a' b'⟩
  refine eqOn_image_of_pullback_eqOn (D := {(x, y)})
    (η' := directionAngle I₂ (G.pushDirection e r H) + G.pushPairs γ)
    (fun z hz => G.isLocalDiffeomorphAt_prodMap_map (hVc ((show z = (x, y) from hz) ▸ hxy)))
    (fun z hz => ?_) ⟨(x, y), rfl, rfl⟩
  obtain rfl : z = (x, y) := hz
  have hc := hVc hxy
  rw [G.pullback_pushPairs hc, he]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := congrArg (fun L : TangentSpace I₂ (x, y) [⋀^Fin 2]→L[ℝ] ℝ => L v)
    (G.pullback_directionAngle_pushDirection (e := e) (r := r) hc hD)
  have h2 := congrArg (fun L : TangentSpace I₂ (x, y) [⋀^Fin 2]→L[ℝ] ℝ => L v)
    (G.pullback_pushPairs (α := γ) hc)
  simp only [pullback_apply] at h1 h2
  rw [pullback_apply, ContinuousAlternatingMap.add_apply, ← h1, ← h2]
  exact ContinuousAlternatingMap.add_apply _ _ _

/-- The image of a parametrisation avoiding the cores avoids the new solid tori which are images
of old ones it avoids. -/
theorem map_end_notMem_closedTorus {c : ι} (hc : c ∈ I)
    (hec : ∀ w, e w ∉ coresOn κ I) (heI : ∀ (θ : ℝ) (z : ℂ), ‖z‖ ≤ 1 → ∀ w, κ c (θ, z) ≠ e w)
    {a : ℝ} (ha : a ≤ 1) (w : E₃) : G.map (e w) ∉ G.closedTorus c a := by
  rintro ⟨⟨t, z⟩, hz, he⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · exact G.tube_notMem c hc t ⟨e w, hec w, he.symm⟩
  · obtain ⟨u, θ, -, -, hu, hnm, h⟩ := G.exists_old_eq hc t hz0
    refine heI θ _ ?_ w (G.injOn_map hnm (hec w) (h.symm.trans he))
    rw [Complex.norm_exp, hu]
    simpa [Real.exp_log (norm_pos_iff.2 hz0)] using (show ‖z‖ ≤ a from hz).trans ha

variable {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {σ : (p : N) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- At an old point the end field of the result is that of the manifold. -/
theorem invertedEndField_map (hM : IsStandardAtInfinity oM e r τ)
    (hN : IsStandardAtInfinity oN (G.map ∘ e) r σ) (hec : ∀ w, e w ∉ coresOn κ I) {x : M}
    (hx : x ∉ coresOn κ I) : invertedEndField (G.map ∘ e) r (G.map x) = invertedEndField e r x := by
  by_cases h : x ∈ e '' Metric.ball 0 1
  · obtain ⟨w, hw, rfl⟩ := h
    rw [invertedEndField, invertedEndField, hM.1.endExtension_apply _ hw]
    exact hN.1.endExtension_apply _ hw
  · rw [invertedEndField, invertedEndField, endExtension, endExtension, if_neg h, if_neg]
    rintro ⟨w, hw, he⟩
    exact h ⟨w, hw, G.injOn_map (hec w) hx he⟩

/-- On the new solid tori of radius at most one the end field vanishes. -/
theorem invertedEndField_closedTorus {c : ι} (hc : c ∈ I) (hec : ∀ w, e w ∉ coresOn κ I)
    (heI : ∀ (θ : ℝ) (z : ℂ), ‖z‖ ≤ 1 → ∀ w, κ c (θ, z) ≠ e w) {y : N}
    (hy : y ∈ G.closedTorus c 1) : invertedEndField (G.map ∘ e) r y = 0 := by
  rw [invertedEndField, endExtension, if_neg]
  rintro ⟨w, -, rfl⟩
  exact G.map_end_notMem_closedTorus hc hec heI le_rfl w hy

end Manifold3.ParallelGluing

end
