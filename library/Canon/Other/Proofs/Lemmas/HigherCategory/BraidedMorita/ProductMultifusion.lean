import Canon.Other.Proofs.HigherCategory.BraidedMorita.HigherProduct
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.SemisimpleField
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.DualsOfRetracts
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# Products of multifusion tensor categories and algebras

Over a field of characteristic zero a product of two cocomplete multifusion tensor categories is
multifusion, so a product of multifusion central algebras is a multifusion central algebra.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.17 and Theorem 5.21.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] [CharZero k]

/-- In characteristic zero a product of cocomplete multifusion tensor categories is one. -/
theorem TensorCatProduct.exists_isIndMultifusionCategory
    {C D P : TensorCat.{w, w, w + 1} k} (π : TensorCatProduct C D P)
    (hC : ∃ h : IsAbelianCategory C.carrier, letI := h.abelian;
      IsIndMultifusionCategory k C.carrier)
    (hD : ∃ h : IsAbelianCategory D.carrier, letI := h.abelian;
      IsIndMultifusionCategory k D.carrier) :
    ∃ h : IsAbelianCategory P.carrier, letI := h.abelian;
      IsIndMultifusionCategory k P.carrier := by
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  let _ := iC.abelian
  let _ := iD.abelian
  obtain ⟨iP, hP⟩ := π.isDeligneKellyProduct.exists_isIndFiniteSemisimple
  refine ⟨iP, ?_⟩
  let _ := iP.abelian
  refine { hP with
    preservesColimits_tensorLeft := P.preservesColimits_tensorLeft
    preservesColimits_tensorRight := P.preservesColimits_tensorRight
    hasDuals_of_compact := fun X hX ↦ IsIndFiniteSemisimple.hasDuals_of_retracts k ?_ X hX }
  intro S hS
  obtain ⟨c, d, hc, hd, r⟩ := π.isDeligneKellyProduct.exists_retract_simple S
  obtain ⟨⟨l₁⟩, ⟨r₁⟩⟩ := hC.hasDuals_of_compact c hc
  obtain ⟨⟨l₂⟩, ⟨r₂⟩⟩ := hD.hasDuals_of_compact d hd
  refine ⟨_, r, ⟨?_⟩, ⟨?_⟩⟩
  · let _ := prodExactPairing (ᘁc) c (ᘁd) d
    exact { leftDual := π.box.obj (ᘁc, ᘁd), exact := mapExactPairing π.box (ᘁc, ᘁd) (c, d) }
  · let _ := prodExactPairing c cᘁ d dᘁ
    exact { rightDual := π.box.obj (cᘁ, dᘁ), exact := mapExactPairing π.box (c, d) (cᘁ, dᘁ) }

/-- In characteristic zero a product of multifusion central algebras is multifusion. -/
theorem CentralAlgebraProduct.isMultifusion {A A' B B' PA PB : BraidedTensorCat.{w, w, w + 1} k}
    {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
    {C : CentralAlgebra A B} {D : CentralAlgebra A' B'} {E : CentralAlgebra PA PB}
    (π : CentralAlgebraProduct πA πB C D E) (hC : C.IsMultifusion) (hD : D.IsMultifusion) :
    E.IsMultifusion :=
  π.toTensorCatProduct.exists_isIndMultifusionCategory hC hD

end Canon
