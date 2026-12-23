/-
The identification of `π₁` of the Brauer–Picard categorical group is unique.
-/
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms

/-!
# The identification of `π₁` of the Brauer–Picard categorical group is unique

The automorphisms of the unit object of the Brauer–Picard categorical group of `C` are identified
with the invertible objects of the centre through an equivalence of the unit object with `C`.  The
identification is the same for each equivalence, and there is exactly one.

## Main results

* `TensorCat.BrauerPicardPresentation.isCentreIdentification_iff`: each equivalence can be used.
* `TensorCat.BrauerPicardPresentation.existsUnique_isCentreIdentification`: `π₁ = Inv Z(C)`, in
  exactly one way.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory FinBimodCat

universe w v u

/-- Composition of bimodule endofunctors of `C` is commutative up to isomorphism, as the centre of
`C` is braided. -/
theorem FinBimodCat.nonempty_comp_iso_comp {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    (H L : regular C ⟶ regular C) : Nonempty (H ≫ L ≅ L ≫ H) := by
  let e : Skeleton (regular C).endCat ≃* Skeleton (DrinfeldCenter C.carrier) :=
    @Skeleton.mulEquiv _ _ _ _ _ _ (regularEval C).asEquivalence (regularEvalMonoidal C)
  rw [← endClass_eq_iff, ← e.injective.eq_iff, endClass_comp, endClass_comp, map_mul, map_mul,
    mul_comm]

namespace BrauerPicardPresentation

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {P : Type*} [Category P]
  [MonoidalCategory P] (S : BrauerPicardPresentation k C P)

/-- **Each equivalence of the unit object with `C` gives the same condition.** -/
theorem isCentreIdentification_iff {θ : (Skeleton (DrinfeldCenter C.carrier))ˣ ≃* Aut (𝟙_ P)}
    {F : (brauerPicardClass k C).toBimod (S.obj (𝟙_ P)) ⟶ regular C}
    (hF : F.toFunctor.IsEquivalence) : S.IsCentreIdentification θ ↔
      ∀ (z : DrinfeldCenter C.carrier) (a : (Skeleton (DrinfeldCenter C.carrier))ˣ),
        a = toSkeleton z →
          Nonempty (S.map (θ a).hom ≫ F ≅ F ≫ ((regular C).leftCentreFunctor.obj z).1) := by
  refine ⟨fun ⟨F', hF', h⟩ z a ha => ?_, fun h => ⟨F, hF, h⟩⟩
  obtain ⟨G, ⟨i⟩, -⟩ := exists_inverse_of_isEquivalence F' hF'
  obtain ⟨j⟩ := h z a ha
  obtain ⟨c⟩ := nonempty_comp_iso_comp ((regular C).leftCentreFunctor.obj z).1 (G ≫ F)
  let e : F ≅ F' ≫ G ≫ F := (Bicategory.leftUnitor F).symm ≪≫
    Bicategory.whiskerRightIso i.symm F ≪≫ Bicategory.associator F' G F
  exact ⟨Bicategory.whiskerLeftIso _ e ≪≫ (Bicategory.associator _ F' _).symm ≪≫
    Bicategory.whiskerRightIso j _ ≪≫ Bicategory.associator F' _ _ ≪≫
      Bicategory.whiskerLeftIso F' c ≪≫ (Bicategory.associator F' _ _).symm ≪≫
        Bicategory.whiskerRightIso e.symm _⟩

/-- **The automorphisms of the unit object are the invertible objects of the centre, in exactly one
way.** -/
theorem existsUnique_isCentreIdentification : ∃! θ, S.IsCentreIdentification θ := by
  obtain ⟨θ, hθ⟩ := S.exists_isCentreIdentification
  refine ⟨θ, hθ, fun θ' hθ' => MulEquiv.ext fun a => Iso.ext (S.map_injective ?_)⟩
  obtain ⟨F, hF, h⟩ := hθ
  obtain ⟨G, ⟨i⟩, -⟩ := exists_inverse_of_isEquivalence F hF
  obtain ⟨z, hz⟩ := _root_.Quotient.exists_rep (a : Skeleton (DrinfeldCenter C.carrier))
  obtain ⟨j⟩ := (S.isCentreIdentification_iff hF).1 hθ' z a hz.symm
  obtain ⟨j'⟩ := h z a hz.symm
  let e (f : 𝟙_ P ⟶ 𝟙_ P) : S.map f ≅ (S.map f ≫ F) ≫ G :=
    (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ i.symm ≪≫
      (Bicategory.associator _ F G).symm
  exact ⟨e _ ≪≫ Bicategory.whiskerRightIso (j ≪≫ j'.symm) G ≪≫ (e _).symm⟩

end BrauerPicardPresentation

end TensorCat
