import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LiftCongr

/-!
# The differential of the real cellular complex

The augmentation takes the differential of a cellular complex of a covering to the incidence
numbers of the oriented cells, so the real cellular complex has these as differential.

## Main results

* `Canon.CellularChainComplex.realComplex_d_apply`
-/

noncomputable section

open Set Topology

namespace Canon.CellularChainComplex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x : X} {P : MaximalAbelianCover X x}
  (K : CellularChainComplex P)

/-- The real differential is given by the incidence numbers of the oriented cells. -/
theorem realComplex_d_apply (i : ℕ) (v : K.realComplex.Chains (i + 1))
    (k : Fin (K.complex.rank i)) :
    K.realComplex.d i v k = ∑ j : Fin (K.complex.rank (i + 1)),
      (((K.orientation i k : ℤ) * (K.orientation (i + 1) j : ℤ) *
        cellIncidence (K.order (i + 1) j) (K.order i k) : ℤ) : ℝ) * v j := by
  show ∑ j : Fin (K.complex.rank (i + 1)), _ * v j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← K.lift_differential i k j]
  have h : (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1) =
      (Algebra.ofId ℤ ℝ).comp (MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X x)) 1) :=
    MonoidAlgebra.algHom_ext (fun g => by simp) (Subsingleton.elim _ _)
  exact DFunLike.congr_fun h (K.complex.differential i k j)

end Canon.CellularChainComplex

end
