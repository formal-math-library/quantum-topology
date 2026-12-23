import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekTransfer
import Canon.Lemmas.MainEquivalence.Contraction.ConstantModule
import Canon.Lemmas.MainEquivalence.Contraction.PolynomialCoordinates

/-!
# The transfer module of polynomials

The operators from an algebra `S` to an algebra of polynomials over it are the operators of the
latter, modulo the left ideal of the derivations along the variables.

## Main definitions

* `DerivedGeometry.CoordinateSystem.constantModuleIso`: the isomorphism.
-/

noncomputable section

open CategoryTheory MvPolynomial

universe u

namespace DerivedGeometry.CoordinateSystem

variable {k S B : Type u} [Field k] [CharZero k] [CommRing S] [CommRing B] [Algebra k S]
  [Algebra k B] [Algebra S B] [IsScalarTower k S B] {m n : ℕ} (c : CoordinateSystem k S (Fin m))
  (e : MvPolynomial (Fin n) S ≃ₐ[S] B)

/-- **The transfer module of polynomials** is the constant module along the variables. -/
def constantModuleIso : (c.polynomial e).differentialFrame.constantModule (Fin.natAddEmb m) ≅
    ModuleCat.of (differentialOperators k B) (transferOperators k S B) := by
  let L := LinearMap.toSpanSingleton (differentialOperators k B) _ (transferUnit k S B)
  have hs : Function.Surjective L := fun P => by
    have : Algebra.FormallySmooth S B := .of_equiv e
    obtain ⟨q, hq⟩ := c.exists_operator_comp_eq B
      (SatakeTheory.CoarseFunctor.Spencer.compCoordinates c (ofMvPolynomial e)) (fun _ => rfl)
      P.2.choose_spec
    exact ⟨⟨_, (mem_differentialOperators_iff _).2 ⟨q, rfl⟩⟩, Subtype.ext hq⟩
  refine ((Submodule.quotEquivOfEq _ _ ?_).trans (L.quotKerEquivOfSurjective hs)).toModuleIso
  refine le_antisymm (iSup_le fun j => ?_) fun P hP => ?_
  · rintro _ ⟨P, rfl⟩
    refine Subtype.ext (LinearMap.ext fun s => ?_)
    exact (congrArg P.1 (c.deriv_polynomial_algebraMap e j s)).trans (map_zero P.1)
  · obtain ⟨Q, rfl⟩ := c.exists_eq_sum_mul_derivOperator e fun s =>
      LinearMap.congr_fun (congrArg Subtype.val hP) s
    exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨Q j, rfl⟩

end DerivedGeometry.CoordinateSystem

end
