/-
Module categories whose alpha-inductions are equivalences are invertible.
-/
import Canon.Lemmas.TensorCat.Picard.InvertibleTransport
import Canon.Lemmas.TensorCat.Picard.Realisation
import Canon.Lemmas.TensorCat.Picard.RealisationUnique

/-!
# Invertible module categories and alpha-induction

Over a non-degenerate braided fusion category a module category is invertible exactly when both
of its alpha-inductions are equivalences: some module category transports the inverse class, and
the product with it transports what `C` does, so it is equivalent to `C`. Hence products of
invertible module categories are invertible.

* `TensorCat.SemisimpleModuleCat.isInvertible_of_isEquivalence_alpha`,
  `TensorCat.SemisimpleModuleCat.isInvertible_iff_isEquivalence_alpha`: the criterion.
* `TensorCat.SemisimpleModuleCat.isInvertible_product`: closure under products.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

universe w

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- Every braided autoequivalence is the functor of some transport data. -/
theorem TransportData.exists_functorAut_iso (hC : HasTrivialMugerCenter C.carrier)
    (G : BraidedAutGroupoid k C.carrier) :
    ∃ (N : SemisimpleModuleCat k C) (d : TransportData N), Nonempty (d.functorAut ≅ G) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, hβ⟩ := G.of.property
  let L := G.of.obj.toFunctor
  let hL : L.Monoidal := Functor.Monoidal.ofLaxMonoidal L
  let : L.Braided := { hL with braided := hβ }
  obtain ⟨N, -, hm, ⟨e⟩⟩ := exists_realisation hC L
  let d : TransportData N := ⟨L, e⟩
  exact ⟨N, d, ⟨BraidedEquivalenceGroupoid.isoMk (F := d.functorAut) (G := G) (Iso.refl L)
    (inferInstanceAs (NatTrans.IsMonoidal (𝟙 L)))⟩⟩

variable {M N P : SemisimpleModuleCat k C}

/-- **A module category whose alpha-inductions are equivalences is invertible.** -/
theorem isInvertible_of_isEquivalence_alpha [IsSemisimple C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) [M.alphaPlus.IsEquivalence]
    [M.alphaMinus.IsEquivalence] : M.IsInvertible := by
  obtain ⟨d⟩ := exists_transportData M
  obtain ⟨G, ⟨i⟩⟩ := TransportData.exists_inverse_class hC d
  obtain ⟨N, dN, ⟨j⟩⟩ := TransportData.exists_functorAut_iso hC G
  obtain ⟨P, dP, d₁, τ, ⟨c⟩, hp, _⟩ := TransportData.exists_product_transport hC d dN
    (MonoidalCategory.whiskerLeftIso d.aut
      (MonoidalCategory.whiskerRightIso j (twistAut C)) ≪≫ i)
  have := dP.isEquivalence_alphaMinus
  have := d₁.isEquivalence_alphaMinus
  have := ((isInvertible_self (C := C)).isEquivalence_alpha hC).1
  let : dP.functor.Braided := { dP.monoidal with braided := dP.transport.braided }
  let : d₁.functor.Braided := { d₁.monoidal with braided := d₁.transport.braided }
  exact ⟨N, nonempty_product_of_isEquivalent c
    (isEquivalent_of_transportIso hC dP.transport d₁.transport τ)⟩

/-- **Invertibility in terms of alpha-induction.** -/
theorem isInvertible_iff_isEquivalence_alpha [IsSemisimple C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) :
    M.IsInvertible ↔ M.alphaPlus.IsEquivalence ∧ M.alphaMinus.IsEquivalence :=
  ⟨fun h => h.isEquivalence_alpha hC, fun ⟨_, _⟩ => isInvertible_of_isEquivalence_alpha hC⟩

/-- **Products of invertible module categories are invertible.** -/
theorem isInvertible_product [IsSemisimple C.carrier] (hC : HasTrivialMugerCenter C.carrier)
    (c : Product M N P) (hM : M.IsInvertible) (hN : N.IsInvertible) : P.IsInvertible := by
  have := (hM.isEquivalence_alpha hC).2
  have := (hN.isEquivalence_alpha hC).2
  obtain ⟨_, _⟩ := isEquivalence_alpha_product hC c
  exact isInvertible_of_isEquivalence_alpha hC

end SemisimpleModuleCat

end TensorCat

end
