import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PositiveCanonical
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SubcomplexChains

/-!
# Cellular chains of cycles made of simplices congruent to cells

When singular simplices agree with signed cells up to boundaries in their skeleton and chains
below, an integral cycle made of them is represented by the cellular chain of its coefficients
times the signs and the orientations of the cells.

## Main results

* `Canon.CellularChainComplex.representsChain_of_cellCongr`
-/

noncomputable section

open Topology Set

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- An integral chain of a set gives a real chain of that set. -/
theorem coeffChain_mem_chainsSupportedIn {R : Type} [CommRing R] {n : ℕ} {A : Set X}
    {c : singularChains X n} (hc : c ∈ chainsWithin A n) :
    coeffChain R n c ∈ chainsSupportedIn R n A := by
  refine chainsOf_le (H := AddSubgroup.comap (coeffChain R n)
    (chainsSupportedIn R n A).toAddSubgroup) (fun σ hσ => ?_) hc
  show coeffChain R n σ.toChain ∈ chainsSupportedIn R n A
  rw [coeffChain, evalChain_toChain]
  exact Submodule.subset_span ⟨σ, hσ, rfl⟩

namespace CellularChainComplex

variable [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] {x : X}
  {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

/-- An integral cycle made of simplices congruent to signed cells is represented by its
coefficients times the signs and orientations, and that cellular chain is a cycle. -/
theorem representsChain_of_cellCongr {i : ℕ} (σ : Cell X i → SingularSimplex X i)
    (hσ : ∀ a, range (σ a) ⊆ (RelCWComplex.skeletonLT (univ : Set X) (i + 1 : ℕ) : Set X))
    (m : Cell X i → ℤ) (hm : ∀ a, CellCongr (σ a).toChain
      (m a • SingularSimplex.toChain ((cellMap i a).comp (simplexToCube i))))
    (y : Cell X i → ℤ) {z : singularChains X i}
    (hz : z = ∑ j, y (K.order i j) • (σ (K.order i j)).toChain) (hz0 : IsSingularCycle z) :
    K.RepresentsChain i
        (fun j => ((y (K.order i j) * m (K.order i j) * K.orientation i j : ℤ) : ℝ)) z ∧
      (fun j => ((y (K.order i j) * m (K.order i j) * K.orientation i j : ℤ) : ℝ)) ∈
        K.realComplex.cycles i := by
  set v : Fin (K.complex.rank i) → ℝ :=
    fun j => ((y (K.order i j) * m (K.order i j) * K.orientation i j : ℤ) : ℝ)
  choose w hw hwσ using hm
  have hzmem : z ∈ chainsWithin
      (RelCWComplex.skeletonLT (univ : Set X) (i + 1 : ℕ) : Set X) i := by
    rw [hz]
    exact sum_mem fun j _ => zsmul_mem (toChain_mem_chainsOf (hσ _)) _
  have hd : ((singularChainsOver ℝ X).d i (i - 1)).hom (coeffChain ℝ i z) = 0 :=
    (d_coeffChain_pred ℝ z).trans ((congrArg _ hz0).trans (map_zero _))
  have hreal : K.realChain i v = coeffChain ℝ i (∑ j, (y (K.order i j) * m (K.order i j)) •
      SingularSimplex.toChain ((cellMap i (K.order i j)).comp (simplexToCube i))) := by
    rw [map_sum, realChain]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, coeffChain, evalChain_toChain, ← Int.cast_smul_eq_zsmul ℝ]
    congr 1
    simp only [v, Int.cast_mul, mul_assoc, orientation_mul_self, mul_one]
  have hrel : coeffChain ℝ i z - K.realChain i v - ((singularChainsOver ℝ X).d (i + 1) i).hom
      (coeffChain ℝ (i + 1) (∑ j, y (K.order i j) • w (K.order i j))) ∈
      chainsSupportedIn ℝ i (RelCWComplex.skeletonLT (univ : Set X) (i : ℕ) : Set X) := by
    rw [hreal, d_coeffChain, ← map_sub, ← map_sub]
    refine coeffChain_mem_chainsSupportedIn ?_
    rw [hz, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [map_zsmul, mul_zsmul, ← zsmul_sub, ← zsmul_sub]
    exact zsmul_mem (hwσ _) _
  obtain ⟨c, hc⟩ := ChainHomology.exists_iCycles_eq (singularChainsOver ℝ X) i hd
  refine ⟨⟨_, ⟨c, rfl, ?_, coeffChain ℝ (i + 1) (∑ j, y (K.order i j) • w (K.order i j)), ?_,
    ?_⟩, c, hc, rfl⟩, Represents.mem_cycles hd hrel⟩
  · rw [hc]
    exact coeffChain_mem_chainsSupportedIn hzmem
  · exact coeffChain_mem_chainsSupportedIn (sum_mem fun j _ => zsmul_mem (hw _) _)
  · rw [hc]
    exact hrel

end CellularChainComplex

end Canon

end
