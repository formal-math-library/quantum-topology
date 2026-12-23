/-
The representation of the vector comodule of `O_q(SL_n)` is a tilting module.
-/
import Canon.Lemmas.VerlindeSL.TiltingModules.Pullback
import Canon.Lemmas.VerlindeSL.TiltingModules.VectorModule
import Canon.QuantumGroup.OqSL.VectorComodule

/-!
# The representation of the vector comodule

* `VerlindeSL.toRepVector`: the representation of the restricted quantum group of type `A_n` on the
  vector comodule of `O_q(SL_(n+1))` is the vector representation.
* `VerlindeSL.isTilting_toRep_vectorComodule`: it is a tilting module, for every `n` and every `q`.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

open scoped TensorProduct

noncomputable section

namespace VerlindeSL

variable (q : ℂˣ) (n : ℕ)

/-- The representation of the vector comodule is the vector representation. -/
def toRepVector : (toRep q n).obj (OqSL.vectorComodule q (n + 1)) ≅ vectorModule n q :=
  Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl ℂ (Fin (n + 1) → ℂ)) fun u =>
    (Pi.basisFun ℂ (Fin (n + 1))).ext fun j => by
      change FDComod.act (TypeAVector.pairing q u) (OqSL.vectorComodule q (n + 1))
        (Pi.basisFun ℂ _ j) = TypeAVector.restrictedAction n ℂ q u (Pi.basisFun ℂ _ j)
      rw [FDComod.act_apply, Pi.basisFun_apply, OqSL.vectorComodule_coact, OqSL.vectorCoact_single,
        map_sum, map_sum]
      funext i
      simp [TypeAVector.pairing_apply, TypeAVector.coord_apply, Pi.single_apply]

/-- The representation of the vector comodule is a tilting module: for `SL_1` the vector comodule is
the unit comodule. -/
theorem isTilting_toRep_vectorComodule :
    isTilting (CartanDatum.typeA n) q ((toRep q n).obj (OqSL.vectorComodule q (n + 1))) := by
  rcases n with _ | n
  · have := isMonoidal_inverseImage_isTilting q 0
    have := isStableUnderRetracts_inverseImage_isTilting q 0
    have hx : (OqSL.x 0 0 : (OqSL ℂ q 1).1) = 1 := by
      have h := OqSL.qdet_x (R := ℂ) (q := q) (n := 1)
      simpa [qdet, inversions_id] using h
    refine ((isTilting (CartanDatum.typeA 0) q).inverseImage (toRep q 0)).prop_of_iso
      (FDComod.isoOfLinearEquiv (M := 𝟙_ (FDComod ℂ (OqSL ℂ q 1).1))
        (N := OqSL.vectorComodule q 1) (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm ?_)
      (ObjectProperty.prop_unit _)
    refine LinearMap.ext_ring ?_
    change OqSL.vectorCoact q 1 ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1) =
      (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1 ⊗ₜ[ℂ] (1 : (OqSL ℂ q 1).1)
    have h1 : (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1 = Pi.single 0 1 := by
      ext i
      simp [Subsingleton.elim i 0]
    rw [h1, OqSL.vectorCoact_single, Fin.sum_univ_one, hx]
  · exact isTilting_of_iso _ q (toRepVector q (n + 1)).symm
      (isIndecomposableTilting_vectorModule (by omega) q).1

end VerlindeSL
