/-
Positive orderings of a triangulation carried along a diffeomorphism.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Triangulation.PositiveOrdering
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Positive orderings under diffeomorphisms

An orientation-preserving diffeomorphism of manifolds over a homeomorphism of the triangulated
spaces carries the positive orderings of a triangulation to those of the transported one.

## Main results

* `ShortProofs.TuraevViroExtended.isPositiveOrderingOver_mapHomeomorph_iff`: the transported
  triangulation has the same positive orderings.
* `ShortProofs.TuraevViroExtended.isSmoothlyOrientable_mapHomeomorph`: and stays compatible with
  the oriented manifold.
-/

open scoped Manifold ContDiff
open Manifold Module

noncomputable section

namespace ShortProofs.TuraevViroExtended

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-- A map which preserves orientation at a point of a manifold of positive dimension is
differentiable there, because its derivative is not zero. -/
theorem mdifferentiableAt_of_preservesAt [Nontrivial E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : M → M'} {x : M} (h : o.PreservesAt o' f x) :
    MDifferentiableAt I I' f x := by
  by_contra hf
  obtain ⟨A, hA, -⟩ := h
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  refine hv (A.injective (a₁ := v) (a₂ := 0) ?_)
  rw [map_zero, hA, mfderiv_zero_of_not_mdifferentiableAt hf]
  rfl

/-- A map preserving two orientations preserves the two opposite ones. -/
theorem preserves_orientBy {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}
    (h : o.Preserves o' f) : (-o).Preserves (-o') f :=
  fun x => (h x).neg_neg

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I 1 N]

/-- An orientation-preserving diffeomorphism over a homeomorphism of the triangulated spaces
carries positive orderings to positive orderings. -/
theorem isPositiveOrderingOver_mapHomeomorph {o : Orientation I M} {o' : Orientation I N}
    {π : M → X} {π' : N → Y} (T : TriangulationB X) (e : X ≃ₜ Y) (ψ : M ≃ₘ^∞⟮I, I⟯ N)
    (hψ : o.Preserves o' ψ) (hπ : ∀ p, π' (ψ p) = e (π p)) {d : ℕ} [NeZero d]
    {s : Fin (d + 1) → Fin T.numVertices} (h : T.IsPositiveOrderingOver o π s) :
    (T.mapHomeomorph e).IsPositiveOrderingOver o' π' s := by
  obtain ⟨hinj, hs, F, hF, hFp⟩ := h
  refine ⟨hinj, hs, ψ ∘ F, fun t => ?_, fun t => ?_⟩
  · exact ((hπ (F t)).trans (congrArg e (hF t)) :)
  · exact (hψ (F t)).comp (hFp t) (ψ.mdifferentiable (by simp) _)
      (mdifferentiableAt_of_preservesAt (hFp t))

/-- The transported triangulation has exactly the positive orderings of the given one. -/
theorem isPositiveOrderingOver_mapHomeomorph_iff {o : Orientation I M} {o' : Orientation I N}
    {π : M → X} {π' : N → Y} (T : TriangulationB X) (e : X ≃ₜ Y) (ψ : M ≃ₘ^∞⟮I, I⟯ N)
    (hψ : o.Preserves o' ψ) (hπ : ∀ p, π' (ψ p) = e (π p)) {d : ℕ} [NeZero d]
    (s : Fin (d + 1) → Fin T.numVertices) :
    (T.mapHomeomorph e).IsPositiveOrderingOver o' π' s ↔ T.IsPositiveOrderingOver o π s := by
  refine ⟨fun h => ?_, isPositiveOrderingOver_mapHomeomorph T e ψ hψ hπ⟩
  have hψ' : o'.Preserves o ψ.symm :=
    hψ.of_inverse ψ.apply_symm_apply (ψ.mdifferentiable (by simp)) (ψ.symm.mdifferentiable (by simp))
  have hπ' : ∀ p, π (ψ.symm p) = e.symm (π' p) := fun p => by
    rw [← ψ.apply_symm_apply p, hπ, e.symm_apply_apply, ψ.symm_apply_apply]
  have h' := isPositiveOrderingOver_mapHomeomorph (T.mapHomeomorph e) e.symm ψ.symm hψ' hπ' h
  obtain ⟨hinj, hs, F, hF, hFp⟩ := h'
  exact ⟨hinj, hs, F, fun t => (hF t).trans (e.symm_apply_apply _), hFp⟩

/-- The transported triangulation is again compatible with the oriented manifold. -/
theorem isSmoothlyOrientable_mapHomeomorph {o : Orientation I M} {o' : Orientation I N}
    {π : M → X} {π' : N → Y} (T : TriangulationB X) (e : X ≃ₜ Y) (ψ : M ≃ₘ^∞⟮I, I⟯ N)
    (hψ : o.Preserves o' ψ) (hπ : ∀ p, π' (ψ p) = e (π p)) {d : ℕ} [NeZero d]
    (h : T.IsSmoothlyOrientable o π d) : (T.mapHomeomorph e).IsSmoothlyOrientable o' π' d :=
  fun s hs => ⟨(h s hs).1, fun hc =>
    let ⟨v, hv, hp⟩ := (h s hs).2 hc
    ⟨v, hv, isPositiveOrderingOver_mapHomeomorph T e ψ hψ hπ hp⟩⟩

end ShortProofs.TuraevViroExtended
