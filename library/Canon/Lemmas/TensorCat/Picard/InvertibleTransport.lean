/-
A product with the transport of the unit.
-/
import Canon.Lemmas.TensorCat.Picard.AlphaProduct
import Canon.Lemmas.TensorCat.Picard.PicardTensorator
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence
import Canon.Lemmas.TensorCat.Picard.SelfTransport

/-!
# Transports and invertibility

Let `C` be a non-degenerate braided fusion category. A module category with transport data
determines the braided autoequivalence that a module category `N` must transport for the
product with it to transport what `C` does.

* `TensorCat.SemisimpleModuleCat.TransportData.exists_self`: the data of `C`, of class `1`.
* `TensorCat.SemisimpleModuleCat.TransportData.exists_inverse_class`: the autoequivalence to
  realise.
* `TensorCat.SemisimpleModuleCat.TransportData.exists_product_transport`: a product of such
  factors has a transport isomorphic to that of `C`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open Functor.LaxMonoidal

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsFusion k C.carrier]

namespace SemisimpleModuleCat

/-- A module category whose alpha-inductions are equivalences has transport data. -/
theorem exists_transportData (M : SemisimpleModuleCat k C) [M.alphaPlus.IsEquivalence]
    [M.alphaMinus.IsEquivalence] : Nonempty (TransportData M) := by
  obtain ⟨L, _, _, _, hL, ⟨e⟩⟩ := exists_transportIso M
  have := hL ‹_›
  exact ⟨⟨L, e⟩⟩

namespace TransportData

variable [IsAlgClosed k] [CharZero k]

/-- **The category `C` has transport data of trivial class.** -/
theorem exists_self [IsSemisimple C.carrier] (hC : HasTrivialMugerCenter C.carrier) :
    ∃ d : TransportData (self C), Nonempty (d.aut ≅ 𝟙_ (BraidedAutGroupoid k C.carrier)) := by
  obtain ⟨e⟩ := exists_transportIso_self (C := C)
  have := ((isInvertible_self (C := C)).isEquivalence_alpha hC).2
  let d : TransportData (self C) := ⟨monodromyUntwist C.carrier, e⟩
  obtain ⟨i, hi⟩ := exists_monodromyTwist_comp_untwist_iso C.carrier
  exact ⟨d, ⟨BraidedEquivalenceGroupoid.isoMk (F := d.aut)
    (G := 𝟙_ (BraidedAutGroupoid k C.carrier)) i hi⟩⟩

/-- The autoequivalence that a factor must transport for the product to be of trivial class. -/
theorem exists_inverse_class [IsSemisimple C.carrier] (hC : HasTrivialMugerCenter C.carrier)
    {M : SemisimpleModuleCat k C} (d : TransportData M) :
    ∃ G : BraidedAutGroupoid k C.carrier,
      Nonempty (d.aut ⊗ (G ⊗ twistAut C) ≅ 𝟙_ (BraidedAutGroupoid k C.carrier)) := by
  obtain ⟨d₁, ⟨i⟩⟩ := exists_self hC
  exact ⟨BraidedEquivalenceGroupoid.inv d.aut ⊗ d₁.functorAut,
    ⟨MonoidalCategory.whiskerLeftIso d.aut (α_ _ d₁.functorAut (twistAut C) ≪≫
        MonoidalCategory.whiskerLeftIso _ i ≪≫ ρ_ _) ≪≫
      BraidedEquivalenceGroupoid.invCompIso d.aut⟩⟩

/-- **A product of factors of inverse classes has a transport isomorphic to that of `C`.** -/
theorem exists_product_transport [IsSemisimple C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) {M N : SemisimpleModuleCat k C} (dM : TransportData M)
    (dN : TransportData N)
    (i : dM.aut ⊗ dN.aut ≅ 𝟙_ (BraidedAutGroupoid k C.carrier)) :
    ∃ (P : SemisimpleModuleCat k C) (dP : TransportData P) (d₁ : TransportData (self C))
      (τ : dP.functor ≅ d₁.functor),
        Nonempty (Product M N P) ∧ P.alphaPlus.IsEquivalence ∧ NatTrans.IsMonoidal τ.hom := by
  obtain ⟨P, ⟨c⟩⟩ := exists_product M N
  have := dM.isEquivalence_alphaMinus
  have := dN.isEquivalence_alphaMinus
  obtain ⟨hp, hm⟩ := isEquivalence_alpha_product hC c
  obtain ⟨dP⟩ := exists_transportData P
  obtain ⟨d₁, ⟨i₁⟩⟩ := exists_self hC
  obtain ⟨f, -⟩ := exists_tensors dM dN dP c.1
  let g : dP.aut ⟶ d₁.aut := Groupoid.inv f ≫ i.hom ≫ i₁.inv
  exact ⟨P, dP, d₁, asIso (untwist g), ⟨c⟩, hp,
    inferInstanceAs (NatTrans.IsMonoidal (untwist g))⟩

end TransportData

end SemisimpleModuleCat

end TensorCat

end
