/-
Link diagrams on a surface: graph pictures of pairwise disjoint graphs.
-/
import Canon.Lemmas.SurfaceDiagram.GraphPictureCongr
import Canon.Lemmas.Cluster.TransversalZeros

/-!
# Graph pictures of pairwise disjoint graphs

Two link diagrams which in a window of a plane chart are unions of pairwise disjoint graphs,
with the same graphs near the two sides of the window, and which agree outside the window, are
isotopic: the graphs lie in the same order, so one family is moved to the other inside the
window.

## Main results

* `Skein.SurfaceDiagram.sign_sub_eq_of_forall_ne`: two families of continuous functions without
  common values over an interval, which agree at its right end, are ordered in the same way.
* `Skein.SurfaceDiagram.IsGraphPicture.isotopic_of_forall_ne`: two diagrams with graph pictures
  of pairwise disjoint graphs in one window which agree near its sides and outside it are
  isotopic.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}

/-- Two pairs of continuous functions, each without common values over the interval
`|x - c| ≤ r₁`, which agree at its right end, are ordered in the same way over the interval. -/
theorem sign_sub_eq_of_forall_ne {φ φ' ψ ψ' : ℝ → ℝ} {c r₁ : ℝ} (hφ : Continuous φ)
    (hφ' : Continuous φ') (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (hne : ∀ x, |x - c| ≤ r₁ → φ x ≠ φ' x) (hne' : ∀ x, |x - c| ≤ r₁ → ψ x ≠ ψ' x)
    (hend : φ (c + r₁) = ψ (c + r₁)) (hend' : φ' (c + r₁) = ψ' (c + r₁)) {x : ℝ}
    (hx : |x - c| ≤ r₁) :
    SignType.sign (φ x - φ' x) = SignType.sign (ψ x - ψ' x) := by
  have hr₁ : 0 ≤ r₁ := (abs_nonneg _).trans hx
  have hmem : ∀ w ∈ uIcc x (c + r₁), |w - c| ≤ r₁ := by
    intro w hw
    rw [uIcc_of_le (by linarith [(abs_le.1 hx).2])] at hw
    exact abs_le.2 ⟨by linarith [(abs_le.1 hx).1, hw.1], by linarith [hw.2]⟩
  have h1 : SignType.sign (φ x - φ' x) = SignType.sign (φ (c + r₁) - φ' (c + r₁)) :=
    TransversalZeros.sign_eq_of_forall_ne_zero (h := fun w => φ w - φ' w)
      (hφ.sub hφ').continuousOn fun w hw => sub_ne_zero.2 (hne w (hmem w hw))
  have h2 : SignType.sign (ψ x - ψ' x) = SignType.sign (ψ (c + r₁) - ψ' (c + r₁)) :=
    TransversalZeros.sign_eq_of_forall_ne_zero (h := fun w => ψ w - ψ' w)
      (hψ.sub hψ').continuousOn fun w hw => sub_ne_zero.2 (hne' w (hmem w hw))
  rw [h1, h2, hend, hend']

/-- **Pictures of pairwise disjoint graphs are isotopic.**  Let `D` and `D'` be graph pictures,
in the same window of a smooth chart, of graphs `f i` and of graphs `g i` which agree near the
two sides of the window, such that over the window no two of the `f i` and no two of the `g i`
have a common value.  If `D` and `D'` agree outside the open window, they are isotopic. -/
theorem IsGraphPicture.isotopic_of_forall_ne [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f g : Fin n → ℝ → ℝ} {δ δ' : Fin n → Fin n → ℝ → ℝ} {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hD' : IsGraphPicture e z₀ r₁ r₂ g δ' D')
    (hoff : AgreeOff e z₀ r₁ r₂ D D') {r : ℝ} (hr : r < r₁)
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f i x = g i x)
    (hf : ∀ i j, i ≠ j → ∀ x, |x - z₀ 0| ≤ r₁ → f i x ≠ f j x)
    (hg : ∀ i j, i ≠ j → ∀ x, |x - z₀ 0| ≤ r₁ → g i x ≠ g j x) : D.IsotopicB D' := by
  have hsign : ∀ i j x, |x - z₀ 0| ≤ r₁ →
      SignType.sign (f i x - f j x) = SignType.sign (g i x - g j x) := by
    intro i j x hx
    rcases eq_or_ne i j with rfl | hij
    · rw [sub_self, sub_self]
    · have hr₁ : 0 ≤ r₁ := (abs_nonneg _).trans hx
      have hend : ∀ k, f k (z₀ 0 + r₁) = g k (z₀ 0 + r₁) := fun k =>
        hside k _ (by rw [add_sub_cancel_left, abs_of_nonneg hr₁]; exact hr.le)
          (by rw [add_sub_cancel_left, abs_of_nonneg hr₁])
      exact sign_sub_eq_of_forall_ne (hD.contDiff i).continuous (hD.contDiff j).continuous
        (hD'.contDiff i).continuous (hD'.contDiff j).continuous (hf i j hij) (hg i j hij)
        (hend i) (hend j) hx
  obtain ⟨D₁, hiso, hD₁, hoff₁⟩ := hD.exists_isotopic_of_sign_eq hB he hW hD'.contDiff
    hD'.abs_sub_lt hr hside hsign (fun i j x hx hij h => absurd h (hf i j hij x hx))
    (fun i j i' j' x hx hij _ h _ => absurd h (hf i j hij x hx))
  have hD₁' : IsGraphPicture e z₀ r₁ r₂ g δ' D₁ :=
    hD₁.congr hW hD'.contDiff (fun _ _ _ => rfl)
      fun i j hij x hx h => absurd h (hg i j hij.ne x hx.le)
  have heq : D₁ = D' := hD₁'.eq_of_agreeOff he hW hD' (hoff₁.symm.trans hoff)
  rw [← heq]
  exact hiso

end SurfaceDiagram

end Skein
