/-
The closure properties of the invertible module categories.
-/
import Canon.Lemmas.TensorCat.Picard.InvertibleOfAlpha
import Canon.Lemmas.TensorCat.Picard.InverseUnits
import Canon.Lemmas.TensorCat.Picard.ModuleFunctorBasic
import Canon.Lemmas.TensorCat.Picard.ModuleFunctors
import Canon.Lemmas.TensorCat.Picard.ProductTransportAssociator
import Canon.Lemmas.TensorCat.Picard.ProductTransportInduced
import Canon.TensorCat.Picard.BraidedAutGroup

/-!
# The closure properties of the Picard 2-group

* `TensorCat.SemisimpleModuleCat.IsInvertible.exists_inverse`: over a non-degenerate braided
  fusion category an invertible module category has a two-sided inverse.
* `TensorCat.SemisimpleModuleCat.IsInvertible.exists_rightUnit`: it is the product of itself and
  the category.
* `TensorCat.SemisimpleModuleCat.IsModuleFunctor.of_isInduced_equivalence`: functors induced
  between products by module equivalences are module equivalences.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {M : SemisimpleModuleCat k C}

/-- **An invertible module category over a non-degenerate braided fusion category has a
two-sided inverse.** -/
theorem IsInvertible.exists_inverse (hC : HasTrivialMugerCenter C.carrier)
    (hM : M.IsInvertible) :
    ∃ N : SemisimpleModuleCat k C,
      Nonempty (Product M N (self C)) ∧ Nonempty (Product N M (self C)) := by
  obtain ⟨dM⟩ := hM.exists_transportData hC
  obtain ⟨G, ⟨i⟩⟩ := TransportData.exists_inverse_class hC dM
  obtain ⟨N, dN, ⟨j⟩⟩ := TransportData.exists_functorAut_iso hC G
  let i' : dM.aut ⊗ dN.aut ≅ 𝟙_ (BraidedAutGroupoid k C.carrier) :=
    MonoidalCategory.whiskerLeftIso dM.aut (MonoidalCategory.whiskerRightIso j (twistAut C)) ≪≫ i
  have hu : toSkeleton dN.aut * toSkeleton dM.aut = 1 := by
    have h : toSkeleton dM.aut * toSkeleton dN.aut = 1 := by
      rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact Quotient.sound ⟨i'⟩
    obtain ⟨u, hu⟩ := IsCategoricalGroup.isUnit_skeleton (toSkeleton dM.aut)
    rw [← hu, Units.mul_eq_one_iff_inv_eq] at h
    rw [← h, ← hu, Units.inv_mul]
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at hu
  obtain ⟨i''⟩ := Quotient.exact hu
  have product : ∀ {A B : SemisimpleModuleCat k C} (dA : TransportData A) (dB : TransportData B),
      (dA.aut ⊗ dB.aut ≅ 𝟙_ (BraidedAutGroupoid k C.carrier)) →
        Nonempty (Product A B (self C)) := fun {A B} dA dB e => by
    obtain ⟨P, dP, d₁, τ, ⟨c⟩, hp, _⟩ := TransportData.exists_product_transport hC dA dB e
    have := dP.isEquivalence_alphaMinus
    have := d₁.isEquivalence_alphaMinus
    have := ((isInvertible_self (C := C)).isEquivalence_alpha hC).1
    let : dP.functor.Braided := { dP.monoidal with braided := dP.transport.braided }
    let : d₁.functor.Braided := { d₁.monoidal with braided := d₁.transport.braided }
    exact nonempty_product_of_isEquivalent c
      (isEquivalent_of_transportIso hC dP.transport d₁.transport τ)
  exact ⟨N, product dM dN i', product dN dM i''⟩

/-- An invertible module category is its product with the category on the right. -/
theorem IsInvertible.exists_rightUnit (hC : HasTrivialMugerCenter C.carrier)
    (hM : M.IsInvertible) : Nonempty (Product M (self C) M) := by
  obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := hM.exists_inverse hC
  obtain ⟨L, ⟨cY⟩⟩ := exists_product M (self C)
  obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ :=
    FinBimodCat.Composite.exists_isAssociator c.1 (selfComposite M) c'.1 cY.1
  have hm : IsModuleFunctor a := isModuleFunctor_of_isAssociator c.2
    (isModuleComposite_selfComposite M) c'.2 cY.2 ha
  have he : a'.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' a.toFunctor
    (FinBimodCat.toFunctorIso ε).symm (FinBimodCat.toFunctorIso η)
  exact ⟨⟨cY.1.postcomp a' he, isModuleComposite_postcomp cY.2 (hm.of_inverse η ε) he⟩⟩

/-- A functor induced between products by module equivalences is a module equivalence. -/
theorem IsModuleFunctor.of_isInduced_equivalence {N L M' N' L' : SemisimpleModuleCat k C}
    {c : FinBimodCat.Composite M.toBimod N.toBimod L.toBimod}
    {c' : FinBimodCat.Composite M'.toBimod N'.toBimod L'.toBimod} {F : M.toBimod ⟶ M'.toBimod}
    {G : N.toBimod ⟶ N'.toBimod} {H : L.toBimod ⟶ L'.toBimod} (hc : IsModuleComposite c)
    (hc' : IsModuleComposite c') (hF : IsModuleFunctor F ∧ F.toFunctor.IsEquivalence)
    (hG : IsModuleFunctor G ∧ G.toFunctor.IsEquivalence) (h : c.IsInduced c' F G H) :
    IsModuleFunctor H ∧ H.toFunctor.IsEquivalence := by
  refine ⟨isModuleFunctor_of_isInduced hc hc' hF.1 hG.1 h, ?_⟩
  obtain ⟨K, hK, hKe⟩ := c.exists_isInduced_isEquivalence c' F G hF.2 hG.2
  obtain ⟨e⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso hK h (Iso.refl F) (Iso.refl G)
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso e) hKe

end SemisimpleModuleCat

end TensorCat

end
