import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Lemmas.QuantumGroup.LusztigForm

/-!
# The skew derivations of the negative half of a quantum group

`Canon.NegativeHalf.skewDerivation i` is Kashiwara's operator `e'_i` on the algebra presented by the
quantum Serre relations. It is induced by Lusztig's map `QuantumGroup.LusztigFree.der i` on the free
algebra, the official version.

## Main results

* `Published3.Links.skewDerivation_mk`: on the class of an element `x` of the free algebra the skew
  derivation is the class of `der i x`.
* `Published3.Links.ofOther_skewDerivation`: under the isomorphism with Lusztig's algebra it is the
  map that `der i` induces there.
-/

open QuantumGroup

namespace Published3.Links

variable {I : Type*} (C : CartanDatum I)

/-- The operator `Canon.NegativeHalf.skewDerivation i` on the class of an element `x` of the free
algebra is the class of `QuantumGroup.LusztigFree.der C i x`. -/
theorem skewDerivation_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    Canon.NegativeHalf.skewDerivation i (Canon.NegativeHalf.mk C.toOther x) =
      Canon.NegativeHalf.mk C.toOther (LusztigFree.der C i x) := by
  classical
  induction x using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => simp [LusztigFree.word_nil]
    | cons j w ih =>
      have hj : Canon.NegativeHalf.mk C.toOther (FreeAlgebra.ι (RatFunc ℚ) j) =
        Canon.NegativeHalf.theta j := rfl
      rw [LusztigFree.word_cons, map_mul, hj, Canon.NegativeHalf.skewDerivation_mul, ih,
        LusztigFree.der_ι_mul, map_add, map_smul, map_mul, hj,
        Canon.NegativeHalf.skewDerivation_theta, Canon.NegativeHalf.twist_theta, smul_mul_assoc]
      congr 1
      · split_ifs <;> simp
      · rw [Units.val_zpow_eq_zpow_val]
        rfl
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

/-- Under the isomorphism of the algebra presented by the quantum Serre relations with Lusztig's
algebra `f`, the skew derivation is the map induced by `QuantumGroup.LusztigFree.der`. -/
theorem ofOther_skewDerivation (i : I) (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C (Canon.NegativeHalf.skewDerivation i x) =
      LusztigAlgebraB.der C i (LusztigAlgebraB.ofOther C x) := by
  obtain ⟨a, rfl⟩ := Canon.NegativeHalf.mk_surjective x
  have h : ∀ b, LusztigAlgebraB.ofOther C (Canon.NegativeHalf.mk C.toOther b) =
      LusztigAlgebraB.mk C b := fun b =>
    DFunLike.congr_fun (f := (LusztigAlgebraB.ofOther C).toAlgHom.comp
      (Canon.NegativeHalf.mk C.toOther)) (g := LusztigAlgebraB.mk C)
      (FreeAlgebra.hom_ext (funext fun j => LusztigAlgebraB.ofOther_theta C j)) b
  rw [skewDerivation_mk, h, h, LusztigAlgebraB.der_mk]

end Published3.Links
