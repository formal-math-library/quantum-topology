import Canon.Lemmas.CategoryTheory.Monoidal.ActedArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows

/-!
# Couniversal arrows after pullback along adjointable maps

Let `r : Y' ⟶ Y` be a map of prestacks and `c` a sheaf on `Y'`.  An arrow `r^* h ⊗ c ⟶ M` is
couniversal if maps `Z ⟶ h` of sheaves on `Y` are the same as maps `r^* Z ⊗ c ⟶ M`.  If pullback
along `p : P ⟶ Y` has a left adjoint with base change and the projection formula, as for the
inclusion of the families with a fixed point, then such arrows stay couniversal over `P`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_baseChangeArrow_of_adjointable`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {P Y Y' P' : Prestack k} {p : P ⟶ Y} {r : Y' ⟶ Y}
  {a : P' ⟶ Y'} {r' : P' ⟶ P}

/-- **Couniversal arrows stay couniversal** after pullback along universally left adjointable
maps. -/
theorem bijective_baseChangeArrow_of_adjointable (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations p.hom.left)
    (hsq : IsPullback r'.hom.left a.hom.left p.hom.left r.hom.left)
    {e : colourPullback r ⋙ colourPullback a ≅ colourPullback p ⋙ colourPullback r'}
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h) {h : sheafColours Y} {c M : sheafColours Y'}
    {ε : (colourPullback r).obj h ⊗ c ⟶ M}
    (hε : ∀ Z, Function.Bijective fun f : Z ⟶ h => (colourPullback r).map f ▷ c ≫ ε)
    (N : sheafColours P) : Function.Bijective fun g : N ⟶ (colourPullback p).obj h =>
      (colourPullback r').map g ▷ (colourPullback a).obj c ≫ baseChangeArrow e ε := by
  have := quasicategory_dgAlgebra k
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hp
  have hu := (Adjunction.ofIsRightAdjoint (colourPullback p)).isUniversalArrowTo_unit N
  exact bijective_baseChangeArrow_of_isUniversalArrowTo e ε hu
    (isUniversalArrowTo_pullback_tensor hp hp' hsq (e := e.symm) (fun A => by
      obtain ⟨h, hA⟩ := he A
      exact ⟨h.symm, by rw [Iso.symm_hom, ← cancel_epi (e.hom.app A), Iso.hom_inv_id_app, hA,
        eqToHom_trans, eqToHom_refl]⟩) hu c) (hε _)

end SatakeTheory.CoarseFunctor
