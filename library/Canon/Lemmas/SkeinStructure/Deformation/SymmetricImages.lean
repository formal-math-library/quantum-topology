/-
Images of symmetric elements keep the symmetric polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Extremal
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords

/-!
# Words in `τ₊`, `τ₋` and symmetric polynomials

The automorphisms of a word fix the `T_i`, so the image of a symmetric function of the `Y`
commutes with them and carries symmetric polynomials to symmetric polynomials.

## Main results

* `SkeinStructure.Deformation.simpleSwap_polynomialRep`: operators commuting with the `T_i`.
* `SkeinStructure.Deformation.simpleSwap_polynomialRep_word_yLaurent`: the images.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v c : Kˣ}

/-- An element that commutes with the `T_i` keeps the symmetric polynomials. -/
theorem simpleSwap_polynomialRep {a : ScaledAlgebra n q e v}
    (ha : ∀ i, Commute ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) a) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) (i : Fin n) :
    simpleSwap i (scaledRep n q e v a f) = scaledRep n q e v a f := by
  refine simpleSwap_eq_of_heckeUnit (v := v) ?_
  have hT : ∀ g, scaledRep n q e v ((tUnit (i : ℕ) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) g =
      (heckeUnit (n := n) v i).val g :=
    fun g => LinearMap.congr_fun (congrArg Units.val ((polynomialRep_units n q e v).2.2 i)) g
  rw [← hT, ← Module.End.mul_apply, ← map_mul, (ha i).eq, map_mul, Module.End.mul_apply, hT,
    heckeUnit_of_symmetric hf i.2, map_smul]

/-- The image of a symmetric function of the `Y` keeps the symmetric polynomials. -/
theorem simpleSwap_polynomialRep_word_yLaurent (g : FreeGroup (Fin 2)) {b f : Laurent K n}
    (hb : ∀ i, simpleSwap i b = b) (hf : ∀ i, simpleSwap i f = f) (i : Fin n) :
    simpleSwap i (scaledRep n q e v (scalarTauWord n q e v c g (yLaurent b)) f) =
      scaledRep n q e v (scalarTauWord n q e v c g (yLaurent b)) f := by
  refine simpleSwap_polynomialRep (fun j => ?_) hf i
  have h := (commute_tUnit_yLaurent (q := q) (e := e) (v := v) hb j).map
    (scalarTauWord n q e v c g)
  rwa [scalarTauWord_tUnit] at h

end SkeinStructure.Deformation
