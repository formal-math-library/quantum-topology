/-
Decompositions of a form near the single points of the diagonal make one.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.LocalPropagator

/-!
# Decompositions near the diagonal

If near each point of a part of the diagonal a form is, off it, the solid angle of a direction
map plus a smooth form vanishing on it, then there is one neighbourhood of that part with one
such smooth form, as the pairs of distinct points are dense.

## Main results

* `Manifold.exists_diagonalDecomposition`: local decompositions near the diagonal make one.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- **Decompositions near the diagonal are local.** -/
theorem exists_diagonalDecomposition {D : Set M}
    {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃}
    (hloc : ∀ x ∈ D, ∃ (V : Set (M × M))
      (γ : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
      IsOpen V ∧ (x, x) ∈ V ∧ (∀ q ∈ V, ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G q) ∧
      IsSmoothFormOn I₂ V γ ∧ (∀ q ∈ V, q.1 ≠ q.2 → η q = directionAngle I₂ G q + γ q) ∧
      ∀ y, (y, y) ∈ V → pullback (𝓡 3) I₂ (fun y : M => (y, y)) γ y = 0) :
    ∃ (N : Set (M × M)) (γ : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ),
      IsOpen N ∧ (∀ x ∈ D, (x, x) ∈ N) ∧ (∀ q ∈ N, ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G q) ∧
      IsSmoothFormOn I₂ N γ ∧ (∀ q ∈ N, q.1 ≠ q.2 → η q = directionAngle I₂ G q + γ q) ∧
      ∀ y, (y, y) ∈ N → pullback (𝓡 3) I₂ (fun y : M => (y, y)) γ y = 0 := by
  classical
  choose V b hV hxV hG hb hηb hbd using hloc
  set γ : (q : M × M) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    if hq : q.1 = q.2 ∧ ∃ x, ∃ hx : x ∈ D, q ∈ V x hx then
      b hq.2.choose hq.2.choose_spec.choose q else η q - directionAngle I₂ G q
  have hdense : ∀ x : M, Dense {q : M × M | q.1 = q.2}ᶜ := fun x =>
    (dense_finitePairs fun _ : E₃ => x).mono fun q hq => hq.1
  have hnear : ∀ x hx, ∀ q ∈ V x hx, γ q = b x hx q := by
    intro x hx q hq
    by_cases hd : q.1 = q.2
    · have hex : q.1 = q.2 ∧ ∃ y, ∃ hy : y ∈ D, q ∈ V y hy := ⟨hd, x, hx, hq⟩
      simp only [γ, dif_pos hex]
      refine IsSmoothFormOn.eqOn_of_dense
        (U := V hex.2.choose hex.2.choose_spec.choose ∩ V x hx) (K := {q : M × M | q.1 = q.2})
        ((hb _ _).mono inter_subset_left) ((hb x hx).mono inter_subset_right)
        ((hV _ _).inter (hV x hx)) (hdense x) (fun z hz => ?_)
        ⟨hex.2.choose_spec.choose_spec, hq⟩
      exact add_left_cancel (((hηb _ _ z hz.1.1 hz.2).symm).trans (hηb x hx z hz.1.2 hz.2))
    · simp only [γ, dif_neg (fun h : q.1 = q.2 ∧ _ => hd h.1), hηb x hx q hq hd,
        add_sub_cancel_left]
  refine ⟨⋃ (x) (hx : x ∈ D), V x hx, γ, isOpen_iUnion fun x => isOpen_iUnion fun hx => hV x hx,
    fun x hx => mem_iUnion₂.2 ⟨x, hx, hxV x hx⟩, fun q hq => ?_, fun q hq => ?_,
    fun q hq hne => ?_, fun y hy => ?_⟩ <;>
    obtain ⟨x, hx, hq'⟩ := mem_iUnion₂.1 ‹_ ∈ ⋃ (x) (hx : x ∈ D), V x hx›
  · exact hG x hx q hq'
  · exact ((hb x hx).congr (hV x hx) (hnear x hx)) q hq'
  · rw [hnear x hx q hq', hηb x hx q hq' hne]
  · refine Eq.trans (ContinuousAlternatingMap.ext fun v => ?_) (hbd x hx y hq')
    rw [pullback_apply, pullback_apply, hnear x hx (y, y) hq']

end Manifold

end
