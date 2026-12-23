/-
Local coordinates in which a framed function has at most one critical point.
-/
import Canon.Lemmas.Manifold.FramedFunctionPullback
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published5.BordFramedFunction

/-!
# Smaller local coordinates

The local coordinates of a framed function on an embedded manifold can be chosen so small that the
function has no critical point in them, except perhaps the point itself.

## Main results

* `Links5.HeightFraming.exists_isFramedCoordinateSystem`: the small coordinates.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Links5.HeightFraming

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  {S : Set V} {f : S → ℝ} {b : S} {v : ℕ → V} {φ : EuclideanSpace ℝ (Fin m) → V}
  {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}

/-- Coordinates composed with a diffeomorphism onto an open set. -/
theorem isFramedCoordinateSystem_comap (h : Published5.IsFramedCoordinateSystem f b v φ G)
    (Φ : PartialDiffeomorph (𝓡 m) (𝓡 m) (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ∞)
    (hΦ : Φ.source = univ) (hΦ0 : Φ 0 = 0) :
    Published5.IsFramedCoordinateSystem f b v (φ ∘ Φ) (G.comap Φ hΦ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hφ : ContDiff ℝ ∞ φ := h1.contMDiff.contDiff
  have hΦs : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 (hΦ ▸ Φ.contMDiffOn))
  have hd : ∀ x, fderiv ℝ (φ ∘ Φ) x = (fderiv ℝ φ (Φ x)).comp (fderiv ℝ Φ x) := fun x =>
    fderiv_comp x (hφ.differentiable (by simp) _) (hΦs.differentiable (by simp) _)
  have hemb : Topology.IsOpenEmbedding Φ := Φ.toOpenPartialHomeomorph.isOpenEmbedding hΦ
  refine ⟨⟨isImmersion_of_injective_mfderiv (by simp) (hφ.comp hΦs).contMDiff fun x => ?_,
    h1.isEmbedding.comp hemb.isEmbedding⟩, by rw [comp_apply, hΦ0, h2], ?_, fun x => h4 _, ?_⟩
  · have h6 : Injective (fderiv ℝ φ (Φ x)) := by
      have h7 := h1.isImmersion.injective_mfderiv (by simp) (Φ x)
      rwa [mfderiv_eq_fderiv] at h7
    have h7 : Injective (fderiv ℝ Φ x) :=
      (bijective_fderiv_partialDiffeomorph (hΦ ▸ mem_univ x)).1
    rw [mfderiv_eq_fderiv, hd]
    exact h6.comp h7
  · have h6 : ∀ᶠ u in 𝓝 (b : V), u ∈ range φ → u ∈ range (φ ∘ Φ) := by
      have h7 : range Φ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
        hemb.isOpen_range.mem_nhds ⟨0, hΦ0⟩
      rw [h1.isEmbedding.isInducing.nhds_eq_comap 0, h2] at h7
      obtain ⟨U, hU, hUφ⟩ := h7
      filter_upwards [hU] with u hu ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := hUφ (show φ x ∈ U from hx ▸ hu)
      exact ⟨y, hx⟩
    filter_upwards [h3, h6] with u hu hu'
    exact ⟨fun h => hu' (hu.1 h), fun ⟨x, hx⟩ => hu.2 ⟨Φ x, hx⟩⟩
  · refine h5.trans (funext fun i => ?_)
    have h6 : fderiv ℝ φ (Φ 0) (fderiv ℝ Φ 0 ((G.comap Φ hΦ).framingVector 0 i)) =
        fderiv ℝ φ 0 (G.framingVector 0 i) := by
      rw [G.fderiv_framingVector_comap Φ hΦ, hΦ0]
    rw [hd]
    exact h6.symm

/-- **Small coordinates**: the function has no critical point but perhaps the origin. -/
theorem exists_isFramedCoordinateSystem (h : Published5.IsFramedCoordinateSystem f b v φ G) :
    ∃ (Φ : PartialDiffeomorph (𝓡 m) (𝓡 m) (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ∞)
      (hΦ : Φ.source = univ), Published5.IsFramedCoordinateSystem f b v (φ ∘ Φ) (G.comap Φ hΦ) ∧
        ∀ x, ¬ IsRegularPoint (𝓡 m) 𝓘(ℝ) (G.comap Φ hΦ).toFun x → x = 0 := by
  obtain ⟨Φ, hΦ, h0, hx⟩ := G.exists_comap 0
  exact ⟨Φ, hΦ, isFramedCoordinateSystem_comap h Φ hΦ h0, hx⟩

end Links5.HeightFraming
