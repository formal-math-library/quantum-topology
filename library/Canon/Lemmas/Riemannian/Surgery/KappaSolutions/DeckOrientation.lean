/-
Linear deck maps of orientable three-manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Linear deck maps keep the orientation

Let `D` be a local diffeomorphism of a connected open subset of space into an orientable manifold.
A linear automorphism that keeps the subset and commutes with `D` has positive determinant.

* `Manifold.det_pos_of_comp_eq`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

open Riemannian.Coord (Space)

/-- A linear automorphism that commutes with a local diffeomorphism of a connected open set into
an orientable three-manifold has positive determinant. -/
theorem det_pos_of_comp_eq (ho : IsOrientableB (𝓡 3) M) {S : Set (Space 3)} (hSo : IsOpen S)
    (hS : IsPreconnected S) {D : Space 3 → M} (hone : ∀ x ∈ S, ContMDiffAt (𝓡 3) (𝓡 3) 1 D x)
    (hbij : ∀ x ∈ S, Bijective (mfderiv (𝓡 3) (𝓡 3) D x)) (A : Space 3 ≃L[ℝ] Space 3)
    (hAS : ∀ x ∈ S, A x ∈ S) (hDA : ∀ x ∈ S, D (A x) = D x) {x : Space 3} (hx : x ∈ S) :
    0 < LinearMap.det (A.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) := by
  obtain ⟨o₀⟩ := ho
  let oE : Orientation (𝓡 3) (Space 3) := Orientation.ofModel (𝓡 3)
    (Module.finBasis ℝ (Space 3)).orientation
  -- an orientation of `M` that `D` preserves
  obtain ⟨o, ho⟩ : ∃ o : Orientation (𝓡 3) M, ∀ x ∈ S, oE.PreservesAt o D x := by
    have hor : ∀ x ∈ S, oE.PreservesAt o₀ D x ∨ oE.PreservesAt (-o₀) D x := fun x hx =>
      Orientation.preservesAt_or_neg oE o₀ (hbij x hx)
    by_contra hcon
    simp only [not_exists, not_forall] at hcon
    obtain ⟨x, hx, hx'⟩ := hcon o₀
    obtain ⟨x', hx'', hx'''⟩ := hcon (-o₀)
    have hopen : ∀ o, IsOpen {x | x ∈ S ∧ oE.PreservesAt o D x} := fun o =>
      isOpen_iff_mem_nhds.2 fun x hx =>
        inter_mem (hSo.mem_nhds hx.1) (hx.2.eventually (hone x hx.1))
    obtain ⟨w, -, hw, hw'⟩ := hS _ _ (hopen o₀) (hopen (-o₀))
      (fun x hx => (hor x hx).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩)
      ⟨x', hx'', hx'', (hor x' hx'').resolve_right hx'''⟩
      ⟨x, hx, hx, (hor x hx).resolve_left hx'⟩
    exact hw.2.not_neg hw'.2
  have hAs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ A x :=
    (A : Space 3 →L[ℝ] Space 3).contDiff.contMDiff.contMDiffAt
  have hdA : ∀ v : Space 3, mfderiv (𝓡 3) (𝓡 3) A x v = A v := fun v => by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : Space 3 →L[ℝ] Space 3 => L v) (A : Space 3 →L[ℝ] Space 3).fderiv
  have hAbij : Bijective (mfderiv (𝓡 3) (𝓡 3) A x) := by
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) A x) = ⇑A from funext hdA]
    exact A.bijective
  rcases Orientation.preservesAt_or_neg oE oE hAbij with h | h
  · obtain ⟨B, hB, hBo⟩ := h
    let B' : Space 3 ≃ₗ[ℝ] Space 3 := B
    have hB' : B' = A.toLinearEquiv := LinearEquiv.ext fun v => (hB v).trans (hdA v)
    rw [← hB']
    refine (_root_.Orientation.map_eq_iff_det_pos (Module.finBasis ℝ (Space 3)).orientation B'
      (Fintype.card_fin _)).1 ?_
    have key : ∀ (m : ℕ) (hm : m = m) (X : _root_.Orientation ℝ (Space 3) (Fin m)),
        _root_.Orientation.reindex ℝ (Space 3) (finCongr hm) X = X := fun m hm X => by simp
    exact (key _ B'.finrank_eq _).symm.trans hBo
  · exfalso
    have h1 : (-oE).PreservesAt (-o) D (A x) :=
      Orientation.preservesAt_neg_neg_iff.2 (ho _ (hAS x hx))
    have h2 := (h1.comp h ((hone _ (hAS x hx)).mdifferentiableAt (by simp))
      (hAs.mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (eventually_of_mem (hSo.mem_nhds hx) hDA)
    exact (ho x hx).not_neg h2

end Manifold
