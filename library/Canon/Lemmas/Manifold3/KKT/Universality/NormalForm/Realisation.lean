/-
The normal form of a propagator on a realisation of a trivalent graph.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Linking

/-!
# The normal form on a realisation

For a realisation of a trivalent graph whose planar charts are disjoint and avoid the point at
infinity, a propagator can be changed at pairs of points of two charts only, so that near compact
parts of two charts it is the sum of the products of the leaf forms over the edges between them.

## Main results

* `Manifold3.KKT.NormalForm.exists_normalForm_realisation`: the propagator.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Manifold Clasper

/-- The model space. -/
private abbrev Space₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
  {S : Fin m → GraphClasper o (∅ : Set M)}
  {ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
    Fin (S v).numEdges × Bool}
  {χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M}
  {leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves} {ψ : Fin m × Fin 3 → Space₃ → M}
  {node : ∀ v, Fin (S v).numNodes}
  {e : Space₃ → M} {r : ℝ} {τ : (p : M) → Space₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {θ : Fin m → Fin 3 → ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ} {K : Set (ℝ × ℂ)}

/-- **The normal form on a realisation**: near compact parts of the planar charts of two Y-graphs
the changed propagator is the sum over the edges between them of the products of the leaf forms,
with coefficient one. -/
theorem exists_normalForm_realisation [T2Space M] (hη : IsPropagator o e r τ η)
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
    (hcharts : ∀ v w, v ≠ w →
      Disjoint (planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v) '' planeModel)
        (planeMap (ends w) (fun _ => false) (χ w) (node w) (leafAt w) '' planeModel))
    (he : ∀ v, ∀ p ∈ planeModel,
      planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v) p ≠ e 0)
    (hθ : ∀ v, IsLeafForms (θ v)) (hK : IsCompact K) (hKW : K ⊆ planeModel) :
    ∃ (Ξ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ)
      (O : Set (ℝ × ℂ)), IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) univ Ξ ∧
      pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap Ξ = -Ξ ∧
      IsPropagator o e r τ (η - extDeriv ((𝓡 3).prod (𝓡 3)) Ξ) ∧
      IsOpen O ∧ K ⊆ O ∧ O ⊆ planeModel ∧
      (∀ p : M × M, (∀ v w, v ≠ w →
        ¬ (p.1 ∈ planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v) '' planeModel ∧
          p.2 ∈ planeMap (ends w) (fun _ => false) (χ w) (node w) (leafAt w) '' planeModel)) →
        Ξ p = 0 ∧ extDeriv ((𝓡 3).prod (𝓡 3)) Ξ p = 0) ∧
      ∀ i j, i ≠ j → ∀ x ∈ O, ∀ y ∈ O, ∀ a b : (ℝ × ℂ) × (ℝ × ℂ),
        (η - extDeriv ((𝓡 3).prod (𝓡 3)) Ξ) (planeMap (ends i) (fun _ => false) (χ i) (node i) (leafAt i) x,
            planeMap (ends j) (fun _ => false) (χ j) (node j) (leafAt j) y)
          ![(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
              (planeMap (ends i) (fun _ => false) (χ i) (node i) (leafAt i)) x a.1,
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
              (planeMap (ends j) (fun _ => false) (χ j) (node j) (leafAt j)) y a.2),
            (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
              (planeMap (ends i) (fun _ => false) (χ i) (node i) (leafAt i)) x b.1,
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
              (planeMap (ends j) (fun _ => false) (χ j) (node j) (leafAt j)) y b.2)] =
          ∑ k, ∑ l, if D.slotPair (i, k) = (j, l) then
            θ i k x a.1 * θ j l y b.2 - θ i k x b.1 * θ j l y a.2 else 0 := by
  set Φ : Fin m → ℝ × ℂ → M := fun v =>
    planeMap (ends v) (fun _ => false) (χ v) (node v) (leafAt v) with hΦ
  have hs : ∀ v, ∀ p ∈ planeModel, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Φ v) p := fun v p hp =>
    contMDiffAt_planeMap (hat v) (fun i => hslot v i (node v)) hp
  obtain ⟨Ξ, O, hs', ha', hη', hO, hKO, hOW, hoff, hval⟩ := exists_normalForm (Φ := Φ) hη hs
    (fun v => injOn_planeMap (hat v) fun i => hslot v i (node v))
    (fun v p hp => bijective_mfderiv_planeMap (hat v) (fun i => hslot v i (node v)) hp)
    hcharts he hθ hK hKW
  refine ⟨Ξ, O, hs', ha', hη', hO, hKO, hOW, hoff, fun i j hij x hx y hy a b => ?_⟩
  have h := congrArg (fun φ : TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (x, y) [⋀^Fin 2]→L[ℝ] ℝ =>
    φ ![a, b]) (hval i j hij (x, y) ⟨hx, hy⟩)
  simp only [leafIntegral_planeMap hη hat hslot hdisj hψ he hij, hΦ] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [Manifold.pullback_apply]
    erw [(hasMFDerivAt_prodMap ((hs i x (hOW hx)).mdifferentiableAt (by simp))
      ((hs j y (hOW hy)).mdifferentiableAt (by simp))).mfderiv]
    exact congrArg ((η - extDeriv ((𝓡 3).prod (𝓡 3)) Ξ) (Φ i x, Φ j y)) (funext fun k => by fin_cases k <;> rfl)
  · simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    erw [pairForm_apply]
    split_ifs <;> simp

end Manifold3.KKT.NormalForm

end
