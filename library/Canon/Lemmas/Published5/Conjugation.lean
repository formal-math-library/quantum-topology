/-
The conjugation action on a representation variety and the points of its quotient stack.
-/
import Canon.Lemmas.Published5.TrivialPoint
import Canon.Published5.EquivariantModule

/-!
# Conjugation

The homomorphism of a point of the quotient stack `[Hom(Γ, G) / G]` gives an equivariant map from
the torsor of the point to the representation variety.

## Main results

* `Published5.coact_eval_rep`: evaluation at the homomorphism of a point is equivariant.
* `Published5.conjugation_coassoc`, `Published5.conjugation_counit`: the conjugation action is a
  coaction.
-/

open AffineGroup CharacterStack TensorProduct

universe u

namespace Published5

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ] {R : Type u} [CommRing R] [Algebra k R]

/-- The conjugation action on the universal homomorphism. -/
theorem map_conjugation_universal (γ : Γ) :
    Points.map (conjugation k H Γ) (HomCoordinateRing.universal γ) =
      (Points.of Algebra.TensorProduct.includeRight)⁻¹ *
        Points.map Algebra.TensorProduct.includeLeft (HomCoordinateRing.universal γ) *
          Points.of Algebra.TensorProduct.includeRight := by
  rw [conjugation, HomCoordinateRing.map_eval_universal]
  simp

/-- The evaluation of functions at the homomorphism of a point of the quotient stack is equivariant
for the coaction on the functions on the torsor and the conjugation action. -/
theorem coact_eval_rep (y : HomQuotientPoint k H Γ R) (a : HomCoordinateRing k H Γ) :
    y.torsor.coact (HomCoordinateRing.eval y.rep a) =
      Algebra.TensorProduct.map (HomCoordinateRing.eval y.rep) (AlgHom.id k H)
        (conjugation k H Γ a) := by
  suffices h : y.torsor.coact.comp (HomCoordinateRing.eval y.rep) =
      (Algebra.TensorProduct.map (HomCoordinateRing.eval y.rep) (AlgHom.id k H)).comp
        (conjugation k H Γ) from AlgHom.congr_fun h a
  refine HomCoordinateRing.algHom_ext fun γ => ?_
  rw [Points.map_comp, HomCoordinateRing.map_eval_universal, Points.map_comp,
    map_conjugation_universal, map_mul, map_mul, map_inv]
  have h₁ : Points.map (Algebra.TensorProduct.map (HomCoordinateRing.eval y.rep) (AlgHom.id k H))
      (Points.of Algebra.TensorProduct.includeRight) =
        Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] y.torsor.carrier ⊗[k] H) :=
    Points.ext fun h => by simp
  have h₂ : Points.map (Algebra.TensorProduct.map (HomCoordinateRing.eval y.rep) (AlgHom.id k H))
      (Points.map Algebra.TensorProduct.includeLeft (HomCoordinateRing.universal γ)) =
        Points.map Algebra.TensorProduct.includeLeft (y.rep γ) := by
    rw [← HomCoordinateRing.map_eval_universal y.rep γ, ← Points.map_comp, ← Points.map_comp]
    exact congrArg (fun φ => Points.map φ (HomCoordinateRing.universal γ))
      (Algebra.TensorProduct.map_comp_includeLeft _ _)
  rw [h₁, h₂]
  exact y.2 γ

/-- The conjugation action is coassociative. -/
theorem conjugation_coassoc (a : HomCoordinateRing k H Γ) :
    TensorProduct.assoc k (HomCoordinateRing k H Γ) H H
        ((conjugation k H Γ).toLinearMap.rTensor H (conjugation k H Γ a)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor (HomCoordinateRing k H Γ)
        (conjugation k H Γ a) :=
  (LinearEquiv.eq_symm_apply _).1
    (coact_eval_rep (trivialPoint (HomCoordinateRing.universal (k := k) (H := H))) a).symm

/-- The conjugation action is counital. -/
theorem conjugation_counit (a : HomCoordinateRing k H Γ) :
    (Coalgebra.counit (R := k) (A := H)).lTensor (HomCoordinateRing k H Γ)
      (conjugation k H Γ a) = a ⊗ₜ[k] (1 : k) := by
  let ε : HomCoordinateRing k H Γ ⊗[k] H →ₐ[k] HomCoordinateRing k H Γ ⊗[k] k :=
    Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.counitAlgHom k H)
  suffices h : ε.comp (conjugation k H Γ) = Algebra.TensorProduct.includeLeft from
    AlgHom.congr_fun h a
  have h₁ : Points.map ε (Points.of Algebra.TensorProduct.includeRight) = 1 :=
    Points.ext fun h => by
      simp [ε, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  refine HomCoordinateRing.algHom_ext fun γ => ?_
  rw [Points.map_comp, map_conjugation_universal, map_mul, map_mul, map_inv, h₁, inv_one, one_mul,
    mul_one, ← Points.map_comp, Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]

end Published5
