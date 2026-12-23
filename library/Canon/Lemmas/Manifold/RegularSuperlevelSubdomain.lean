/-
Regular superlevel sets of manifolds are manifolds with boundary.
-/
import Canon.Lemmas.Manifold.Subdomain
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Regular superlevel sets

Let `H` be a smooth function on a manifold `M` without boundary whose differential is not zero
at the points where `H` is zero.  Then the set `K` where `H` is nonnegative is a manifold with
boundary for which the inclusion is smooth with bijective differentials, a map into `K` is smooth
as soon as it is so into `M`, and the boundary is the zero set of `H`.

## Main results

* `Manifold.exists_subdomainChart_superlevel`: the flattening charts.
* `Manifold.exists_manifold_superlevel`: the manifold with boundary.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
  {H : M → ℝ} {K : Set M}

/-- **A regular superlevel set is flattened by charts**, and in these the zeros of the function
are the points on the edge. -/
theorem exists_subdomainChart_superlevel (hH : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ H)
    (hK : ∀ x, x ∈ K ↔ 0 ≤ H x)
    (hreg : ∀ x, H x = 0 → Surjective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x)) {p : M} (hp : H p = 0) :
    ∃ c : SubdomainChart (m + 1) K, p ∈ c.toFlat.source ∧
      ∀ x ∈ c.toFlat.source, c.toFlat x 0 = H x := by
  obtain ⟨P, e, hpe, -, -, hev, he, hei⟩ := exists_submersionChart hH (hreg p hp)
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - finrank ℝ ℝ = m := by simp
  revert P e
  generalize finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - finrank ℝ ℝ = k at hk
  intro P e hpe hev he hei
  let C : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin k)) ℝ).trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        ((EuclideanSpace.equiv (Fin k) ℝ).trans
          (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (finCongr hk))))).trans
      ((Fin.consEquivL ℝ fun _ : Fin (m + 1) => ℝ).trans
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm)
  have hC : ∀ q, C q 0 = q.2 := fun q => rfl
  have hCe : ∀ x ∈ e.source, C (e x) 0 = H x := fun x hx => by
    rw [hC, hev x hx]
    rfl
  refine ⟨⟨e.trans C.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_, ?_⟩, ⟨hpe, trivial⟩,
    fun x hx => hCe x hx.1⟩
  · exact C.contDiff.contMDiff.comp_contMDiffOn (he.mono fun x hx => hx.1)
  · exact hei.comp C.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy.2
  · intro x hx
    show x ∈ K ↔ 0 ≤ C (e x) 0
    rw [hCe x hx.1, hK]

/-- **A regular superlevel set is a manifold with boundary** the zero set of the function. -/
theorem exists_manifold_superlevel (hH : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ H)
    (hK : ∀ x, x ∈ K ↔ 0 ≤ H x)
    (hreg : ∀ x, H x = 0 → Surjective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x)) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) K) (_ : IsManifold (𝓡∂ (m + 1)) ∞ K),
      ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ (Subtype.val : K → M) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) (Subtype.val : K → M) x)) ∧
      (𝓡∂ (m + 1)).boundary K = {x : K | H x = 0} ∧
      ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        (f : X → K), ContMDiff (𝓡 n) (𝓡 (m + 1)) ∞ ((Subtype.val : K → M) ∘ f) →
          ContMDiff (𝓡 n) (𝓡∂ (m + 1)) ∞ f := by
  have hi : ∀ x : M, 0 < H x → x ∈ interior K := fun x hx =>
    mem_interior.2 ⟨{y | 0 < H y}, fun y hy => (hK y).2 (le_of_lt hy),
      isOpen_lt continuous_const hH.continuous, hx⟩
  have hc : ∀ x : K, ∃ c : SubdomainChart (m + 1) K, (x : M) ∈ c.toFlat.source := fun x => by
    rcases ((hK x).1 x.2).lt_or_eq with h | h
    · exact SubdomainChart.exists_of_mem_interior (hi x h)
    · exact (exists_subdomainChart_superlevel hH hK hreg h.symm).imp fun c hc => hc.1
  let _ := SubdomainChart.chartedSpace hc
  refine ⟨SubdomainChart.chartedSpace hc, SubdomainChart.isManifold hc,
    SubdomainChart.contMDiff_val hc, SubdomainChart.bijective_mfderiv_val hc, ?_, ?_⟩
  · ext x
    show (𝓡∂ (m + 1)).IsBoundaryPoint x ↔ H x = 0
    rcases ((hK x).1 x.2).lt_or_eq with h | h
    · refine iff_of_false (fun hb => ?_) h.ne'
      exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1
        (SubdomainChart.isInteriorPoint_of_mem_interior hc (hi x h)) hb
    · obtain ⟨c, hcx, hc0⟩ := exists_subdomainChart_superlevel hH hK hreg h.symm
      rw [SubdomainChart.isBoundaryPoint_iff hc c x hcx, hc0 _ hcx]
  · intro n X _ _ f hf x
    exact SubdomainChart.contMDiffWithinAt_of_comp_val hc (hf x)

end Manifold

end
