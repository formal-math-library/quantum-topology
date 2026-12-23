/-
Whittaker orbits over a changed ring of constants.
-/
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopValues
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPoint
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Whittaker orbits over a changed ring of constants

The universal point of a Whittaker orbit is natural in the ring of constants, and polynomials over a
changed ring of constants are a pushout.

## Main results

* `CommAlgCat.isPushout_mvPolynomial`: the pushout.
* `HopfAlgebra.CellDatum.map_orbitPoint`: the universal point.
-/

universe u

open CategoryTheory MvPolynomial

/-- Polynomials over a changed ring of constants are a pushout. -/
theorem CommAlgCat.isPushout_mvPolynomial {k S S' : Type u} [CommRing k] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S') (σ : Type u) :
    IsPushout (ofHom (IsScalarTower.toAlgHom k S (MvPolynomial σ S))) (ofHom f)
      (ofHom (mapAlgHom f)) (ofHom (IsScalarTower.toAlgHom k S' (MvPolynomial σ S'))) := by
  refine ⟨⟨hom_ext (AlgHom.ext fun s => map_C _ _)⟩, ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s => ofHom (aevalTower s.inr.hom fun i => s.inl.hom (X i))) (fun s => ?_)
    (fun s => hom_ext (aevalTower_comp_toAlgHom _ _)) fun s m hl hr => ?_⟩⟩
  · refine hom_ext (AlgHom.ext fun p => ?_)
    induction p using MvPolynomial.induction_on with
    | C a => simpa using congr($(s.condition).hom a).symm
    | add p q hp hq => rw [map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, hp, map_mul]
      simp
  · refine hom_ext (AlgHom.ext fun p => ?_)
    induction p using MvPolynomial.induction_on with
    | C a => simpa using congr($(hr).hom a)
    | add p q hp hq => rw [map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, hp, map_mul]
      congr 1
      simpa using congr($(hl).hom (X i))

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  (m : ι → ℤ) (ν : Y) {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']

/-- The universal point of an orbit is natural in the ring of constants. -/
theorem map_orbitPoint (f : S →ₐ[k] S') :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom (mapAlgHom f)) (D.orbitPoint b m ν S) =
      D.orbitPoint b m ν S' := by
  have h (s : ℕ → Prop) [DecidablePred s] : LaurentSeries.mapCoeffAlgHom (mapAlgHom f) ∘
      D.orbitParameter b m ν S s = D.orbitParameter b m ν S' s := funext fun i => by
    rw [Function.comp_apply, mapCoeff_orbitParameter, orbitParameter]
    simp
  rw [orbitPoint, map_mul, map_orbitLoop, h, h]
  exact congrArg _ (AlgebraicGeometry.map_constantLoop k H (CommAlgCat.ofHom (mapAlgHom f)) _)

end HopfAlgebra.CellDatum
