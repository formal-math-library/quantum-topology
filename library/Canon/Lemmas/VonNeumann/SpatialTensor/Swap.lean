/-
Exchange of the factors of a spatial tensor product.
-/
import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra

/-!
# Exchange of the factors of a spatial tensor product

The unitary that exchanges the factors of a tensor product of Hilbert spaces carries `M ⊗̄ N`
onto `N ⊗̄ M`, taking `x ⊗ 1` to `1 ⊗ x`.

## Main definitions

* `VonNeumannAlgebra.exchangeHom`: the exchange, as a normal homomorphism.

## Main results

* `VonNeumannAlgebra.exchangeHom_eq_leftFactor_iff`,
  `VonNeumannAlgebra.exchangeHom_eq_rightFactor_iff`: the factors are exchanged.
-/

universe u


noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)

/-- The exchange of the factors, as a normal homomorphism. -/
def exchangeHom : NormalStarAlgHom (spatialTensor M N) (spatialTensor N M) :=
  .ofRep (conjRep (spatialTensor M N) (comm H K)) (isNormalMap_conjRep _ _)
    fun x => mem_spatialTensor_swap_iff.2 x.2

variable {M N}

/-- The exchange takes `x ⊗ 1` to `1 ⊗ x`. -/
theorem exchangeHom_leftFactor (x : M.toStarSubalgebra) :
    exchangeHom M N (leftFactor N x) = rightFactor N x := by
  refine Subtype.ext ?_
  show (comm H K).conjStarAlgEquiv (leftAmp x.1) = rightAmp x.1
  rw [leftAmp_eq_map, rightAmp_eq_map, conj_comm_map]

/-- The exchange takes `1 ⊗ y` to `y ⊗ 1`. -/
theorem exchangeHom_rightFactor (y : N.toStarSubalgebra) :
    exchangeHom M N (rightFactor M y) = leftFactor M y := by
  refine Subtype.ext ?_
  show (comm H K).conjStarAlgEquiv (rightAmp y.1) = leftAmp y.1
  rw [leftAmp_eq_map, rightAmp_eq_map, conj_comm_map]

variable (M N)

/-- The exchange is bijective. -/
theorem bijective_exchangeHom : Function.Bijective (exchangeHom M N).toStarAlgHom := by
  refine ⟨fun x y h => Subtype.ext (EquivLike.injective (comm H K).conjStarAlgEquiv
    (congrArg Subtype.val h)), fun w => ?_⟩
  obtain ⟨T, hT⟩ := EquivLike.surjective (comm H K).conjStarAlgEquiv w.1
  exact ⟨⟨T, mem_spatialTensor_swap_iff.1 (hT ▸ w.2)⟩, Subtype.ext hT⟩

variable {M N}

/-- What the exchange takes to the first factor lies in the second. -/
theorem exchangeHom_eq_leftFactor_iff {w : (spatialTensor M N).toStarSubalgebra}
    {y : N.toStarSubalgebra} : exchangeHom M N w = leftFactor M y ↔ w = rightFactor M y :=
  ⟨fun h => (bijective_exchangeHom M N).1 (h.trans (exchangeHom_rightFactor y).symm),
    fun h => h ▸ exchangeHom_rightFactor y⟩

/-- What the exchange takes to the second factor lies in the first. -/
theorem exchangeHom_eq_rightFactor_iff {w : (spatialTensor M N).toStarSubalgebra}
    {x : M.toStarSubalgebra} : exchangeHom M N w = rightFactor N x ↔ w = leftFactor N x :=
  ⟨fun h => (bijective_exchangeHom M N).1 (h.trans (exchangeHom_leftFactor x).symm),
    fun h => h ▸ exchangeHom_leftFactor x⟩

end VonNeumannAlgebra
