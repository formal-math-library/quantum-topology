/-
The normal form of a propagator at pairs of leaves of a realisation.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Realisation

/-!
# Propagators at pairs of members of a realisation

For a realisation of a trivalent graph, read in the planar charts of its members, a propagator can
be changed at pairs of points of two members only, so that at pairs of points of two members near
compact parts of the charts it is the contraction of the graph with covectors which restrict to
given leaf forms.

## Main results

* `Manifold3.KKT.NormalForm.exists_leafPairForm`: the propagator.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Manifold Clasper

/-- The model space. -/
private abbrev Space₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Space₃ M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : Space₃ → M} {r : ℝ}
  {τ : (p : M) → Space₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty} {S : Fin m → GraphClasper o (∅ : Set M)}
  {ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
    Fin (S v).numEdges × Bool}
  {χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M}
  {node : ∀ v, Fin (S v).numNodes} {leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves}
  {ψ : Fin m × Fin 3 → Space₃ → M}

/-- **The propagator in normal form at pairs of members.** -/
theorem exists_leafPairForm (hη : IsPropagator o e r τ η)
    (hat : ∀ v, IsAtlas o ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends v)
      (fun _ => false) (χ v))
    (hslot : ∀ v i n, (ends v (Sum.inl (leafAt v i))).1 = (ends v (Sum.inr (Sum.inr (n, i)))).1)
    (hdisj : Set.Pairwise (D.tailSlots : Set (Fin m × Fin 3))
      (fun h h' => Disjoint (range (ψ h)) (range (ψ h'))))
    (hψ : ∀ h ∈ D.tailSlots, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ h) ∧
      Function.Injective (ψ h) ∧ (Manifold.Orientation.euclidean 3).Preserves o (ψ h) ∧
      ∀ t : ℝ,
        χ h.1 (Sum.inl (leafAt h.1 h.2)) (0, Complex.exp (t * Complex.I)) =
          ψ h (hopfCircle false 1 t) ∧
        χ (D.slotPair h).1 (Sum.inl (leafAt (D.slotPair h).1 (D.slotPair h).2))
            (0, Complex.exp (t * Complex.I)) =
          ψ h (hopfCircle true 1 t))
    {Φ : Fin m → ℝ × ℂ → M}
    (hΦ : ∀ v, Φ v = planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v))
    (he : ∀ v, ∀ p ∈ planeModel, Φ v p ≠ e 0)
    (hdisjΦ : ∀ v w, v ≠ w → Disjoint (Φ v '' planeModel) (Φ w '' planeModel))
    {θ : Fin m → Fin 3 → ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ} (hθ : ∀ v, IsLeafForms (θ v))
    {α : Fin m → M → Fin 3 → Space₃ →ₗ[ℝ] ℝ}
    (hα : ∀ v, ∀ p ∈ planeModel, ∀ k u,
      α v (Φ v p) k (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Φ v) p u) = θ v k p u)
    {K : Set (ℝ × ℂ)} (hK : IsCompact K) (hKW : K ⊆ planeModel) :
    ∃ (Ξ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ) (O : Set (ℝ × ℂ)),
      IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) univ Ξ ∧
      pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap Ξ = -Ξ ∧
      IsPropagator o e r τ (η - extDeriv ((𝓡 3).prod (𝓡 3)) Ξ) ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ planeModel ∧
      (∀ p : M × M, (∀ v w, v ≠ w → ¬ (p.1 ∈ Φ v '' planeModel ∧ p.2 ∈ Φ w '' planeModel)) →
        Ξ p = 0 ∧ extDeriv ((𝓡 3).prod (𝓡 3)) Ξ p = 0) ∧
      ∀ v w, v ≠ w → ∀ x ∈ Φ v '' O, ∀ y ∈ Φ w '' O, ∀ a b : Space₃ × Space₃,
        (η - extDeriv ((𝓡 3).prod (𝓡 3)) Ξ) (x, y) ![a, b] = ∑ k, ∑ l, if D.slotPair (v, k) = (w, l) then
          α v x k a.1 * α w y l b.2 - α v x k b.1 * α w y l a.2 else 0 := by
  obtain rfl : Φ = fun v => planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v) := funext hΦ
  have hbij : ∀ v, ∀ p ∈ planeModel, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v)) p) := fun v p hp =>
    bijective_mfderiv_planeMap (hat v) (fun i => hslot v i (node v)) hp
  obtain ⟨Ξ, O, hs, ha, hη', hO, hKO, hOW, heq, hform⟩ :=
    exists_normalForm_realisation hη hat hslot hdisj hψ hdisjΦ he hθ hK hKW
  refine ⟨Ξ, O, hs, ha, hη', hO, hKO, hOW, heq, ?_⟩
  rintro v w hvw _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ ⟨A₁, A₂⟩ ⟨B₁, B₂⟩
  obtain ⟨a₁, ha₁⟩ := (hbij v p (hOW hp)).2 A₁
  obtain ⟨a₂, ha₂⟩ := (hbij w q (hOW hq)).2 A₂
  obtain ⟨b₁, hb₁⟩ := (hbij v p (hOW hp)).2 B₁
  obtain ⟨b₂, hb₂⟩ := (hbij w q (hOW hq)).2 B₂
  subst ha₁ ha₂ hb₁ hb₂
  refine (hform v w hvw p hp q hq (a₁, a₂) (b₁, b₂)).trans ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hα v p (hOW hp), hα v p (hOW hp), hα w q (hOW hq), hα w q (hOW hq)]

end Manifold3.KKT.NormalForm

end
