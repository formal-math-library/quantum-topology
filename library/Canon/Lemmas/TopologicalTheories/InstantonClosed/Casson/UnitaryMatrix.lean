/-
Unit quaternions as matrices of SU(2), with the twist powers.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerTransport

/-!
# Unit quaternions as special unitary matrices

The homomorphism by which holonomies of connections in a frame, which are unit quaternions, are
read as elements of `SU(2)`, and the twist powers in terms of the exponential of quaternions.

* `FarTopology.InstantonClosed.Casson.unitaryMatrix`: the homomorphism.
* `FarTopology.InstantonClosed.Casson.unitaryMatrix_injective`: it is injective.
* `FarTopology.InstantonClosed.Casson.unitaryMatrix_surjective`: it is surjective.
* `FarTopology.InstantonClosed.Casson.unitaryMatrix_eq_twistPower`: exponentials as twist powers.
-/

open Matrix InstantonFloer.Closed
open scoped Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Casson

/-- The matrix in `SU(2)` of a unit quaternion. -/
def unitaryMatrix : unitary ℍ[ℝ] →* specialUnitaryGroup (Fin 2) ℂ where
  toFun q :=
    ⟨Quaternion.toMatrix q,
      Quaternion.toMatrix_mem_specialUnitaryGroup (CStarRing.norm_coe_unitary q)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by simp)

/-- The entries of the matrix. -/
@[simp]
theorem coe_unitaryMatrix (q : unitary ℍ[ℝ]) :
    (unitaryMatrix q : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix q :=
  rfl

/-- The matrix determines the quaternion. -/
theorem unitaryMatrix_injective : Function.Injective unitaryMatrix := fun _ _ h =>
  Subtype.ext (Quaternion.toMatrix_injective (congrArg Subtype.val h))

/-- Every element of `SU(2)` is the matrix of a unit quaternion. -/
theorem unitaryMatrix_surjective : Function.Surjective unitaryMatrix := fun U => by
  have hn := Quaternion.norm_ofMatrixCLM U.2
  refine ⟨⟨Quaternion.ofMatrixCLM U.1, Unitary.mem_iff.2 ⟨?_, ?_⟩⟩,
    Subtype.ext (Quaternion.toMatrix_ofMatrixCLM U.2)⟩
  · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn]; simp
  · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn]; simp

/-- A unit quaternion that is the exponential of the imaginary part of another one times `t` is
the twist power of it. -/
theorem unitaryMatrix_eq_twistPower {p q : unitary ℍ[ℝ]} {t : ℝ}
    (h : (p : ℍ[ℝ]) = NormedSpace.exp (t • imPart (q : ℍ[ℝ]))) :
    unitaryMatrix p = SU2Rep.twistPower t (unitaryMatrix q) :=
  Subtype.ext ((congrArg (⇑Quaternion.toMatrix) h).trans (twistPower_toMatrix t _).symm)

end FarTopology.InstantonClosed.Casson

end
