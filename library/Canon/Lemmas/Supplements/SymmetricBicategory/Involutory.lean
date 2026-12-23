import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# The two isomorphisms that a syllepsis gives

A syllepsis `v` has components `v_{A,B}` from the braiding `b_{A,B}` to the adjoint inverse of
`b_{B,A}`.

* `Supplements.SymmetricBicategory.homEquiv₂_fullTwistIso`: the same as an isomorphism from the
  full twist `b_{A,B} ≫ b_{B,A}` to the identity is `Syllepsis.fullTwistIso`.
* `Supplements.SymmetricBicategory.symmetric_iff`: the law (SM7) says that `v_{A,B}` is the
  horizontal inverse of `v_{B,A}`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Supplements.SymmetricBicategory

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {β : Braiding S}
  (σ : Syllepsis β)

/-- The isomorphism from the full twist to the identity corresponds to the syllepsis under the
adjunction between `b_{B,A}` and its inverse. -/
theorem homEquiv₂_fullTwistIso (A B : M) :
    (β.bAdjunction B A).homEquiv₂ (σ.fullTwistIso A B).hom = (σ.app A B).hom ≫ (λ_ _).inv := by
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv₂_symm_apply,
    show (β.bAdjunction B A).counit = (β.bCounitIso B A).hom from rfl]
  simp [Syllepsis.fullTwistIso]

/-- The law (SM7) says that both isomorphisms from `b_{A,B}` to the inverse of `b_{B,A}` agree. -/
theorem symmetric_iff : σ.Symmetric ↔ ∀ A B, σ.app A B = horizontalSyllepsis σ A B := by
  refine forall₂_congr fun A B => ?_
  have key : leftZigzag (σ.fullTwistIso A B).inv (σ.fullTwistIso B A).hom =
      (λ_ _).hom ≫ (horizontalSyllepsis σ A B).hom ≫ (σ.app A B).inv ≫ (ρ_ _).inv := by
    simp only [leftZigzag, horizontalSyllepsis, Syllepsis.fullTwistIso, Iso.trans_inv,
      Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    calc _ = 𝟙 _ ⊗≫ (β.bCounitIso B A).inv ▷ β.bApp A B ⊗≫
          ((σ.app A B).inv ▷ (β.bApp B A ≫ β.bApp A B) ≫
            β.bApp A B ◁ ((σ.app B A).hom ▷ β.bApp A B ≫ (β.bCounitIso A B).hom)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (β.bCounitIso B A).inv ▷ β.bApp A B ⊗≫
          (β.bInvApp B A ◁ ((σ.app B A).hom ▷ β.bApp A B ≫ (β.bCounitIso A B).hom) ≫
            (σ.app A B).inv ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  rw [key, Iso.ext_iff]
  constructor
  · intro h
    rw [← cancel_mono ((σ.app A B).inv ≫ (ρ_ _).inv), Iso.hom_inv_id_assoc,
      ← cancel_epi (λ_ (β.bApp A B)).hom, ← h]
  · intro h
    simp [← h]

end Supplements.SymmetricBicategory
