/-
Seeds without coefficients for all exchange matrices.
-/
import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.Cluster.SemifieldGroupRing

/-!
# Seeds without coefficients

Every skew-symmetrizable matrix is the exchange matrix of a seed with trivial coefficients.

## Main results

* `StatementNotions.initialSeed y B hB`: the seed whose cluster is made of the variables of the field
  of rational functions, with coefficients `y` and matrix `B`.
* `StatementNotions.exists_seed_of_subsingleton`: seeds with trivial coefficients.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra MvPolynomial

attribute [local instance] CoefficientSemifield.isDomain_groupRing

/-- The seed whose cluster is made of the variables of the field of rational functions. -/
def initialSeed {P : Type*} [CoefficientSemifield P] {ι : Type*} (y : ι → P) (B : Matrix ι ι ℤ)
    (hB : B.IsSkewSymmetrizable) : SemifieldSeed P (AmbientField P ι) ι where
  x := AmbientField.var
  y := y
  B := B
  algebraicIndependent := (algebraicIndependent_X ι (MonoidAlgebra ℤ P)).map'
    (f := IsScalarTower.toAlgHom (MonoidAlgebra ℤ P) (MvPolynomial ι (MonoidAlgebra ℤ P))
      (AmbientField P ι))
    (IsFractionRing.injective (MvPolynomial ι (MonoidAlgebra ℤ P)) (AmbientField P ι))
  generates := by
    refine eq_top_iff.2 fun z _ => ?_
    set K := Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) (AmbientField P ι)) ∪
      Set.range (AmbientField.var : ι → AmbientField P ι))
    have h : ∀ p : MvPolynomial ι (MonoidAlgebra ℤ P), algebraMap _ (AmbientField P ι) p ∈ K := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => exact Subfield.subset_closure (.inl ⟨a, rfl⟩)
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Subfield.subset_closure (.inr ⟨i, rfl⟩))
    obtain ⟨a, b, -, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial ι (MonoidAlgebra ℤ P)) z
    exact div_mem (h a) (h b)
  skewSymmetrizable := hB

/-- Every skew-symmetrizable matrix is the matrix of a seed with trivial coefficients. -/
theorem exists_seed_of_subsingleton {ι : Type} {B : Matrix ι ι ℤ} (hB : B.IsSkewSymmetrizable) :
    ∃ (P : Type) (_ : CoefficientSemifield P) (_ : Subsingleton P) (F : Type) (_ : Field F)
      (_ : Algebra (MonoidAlgebra ℤ P) F) (S : SemifieldSeed P F ι), S.B = B :=
  ⟨TropicalSemifield (Fin 0), inferInstance, inferInstance, _, inferInstance, inferInstance,
    initialSeed 1 B hB, rfl⟩

end StatementNotions
