import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.DualsOfRetracts
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Compact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.FiniteSemisimple

/-!
# Composites of multifusion central algebras

Over a field of characteristic zero every composite of two multifusion central algebras over a
braided fusion category is multifusion: its underlying category is semisimple, and its compact
objects are summands of images of pairs of objects with duals.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21 and Proposition 5.17.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] [CharZero k] {A B E : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}

/-- In characteristic zero every composite of multifusion central algebras over a braided fusion
category is multifusion. -/
theorem CentralAlgebraComposition.isMultifusion (γ : CentralAlgebraComposition C D T)
    (hB : B.IsBraidedFusion) (hC : C.IsMultifusion) (hD : D.IsMultifusion) :
    T.IsMultifusion := by
  obtain ⟨iB, hB⟩ := hB
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  let _ := iB.abelian
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := restrictRightAction C.rightFunctor C.carrier
  let _ := restrictLeftAction D.leftFunctor D.carrier
  have hR : IsCocontinuousLinear k C.rightFunctor :=
    ⟨C.central.right_additive, C.central.right_linear, C.central.right_preservesColimits⟩
  have hL : IsCocontinuousLinear k D.leftFunctor :=
    ⟨D.central.left_additive, D.central.left_linear, D.central.left_preservesColimits⟩
  have hDr := fun d ↦ hL.comp (D.isCocontinuousLinear_tensorRight d)
  have hDl := fun b ↦ D.isCocontinuousLinear_tensorLeft (D.leftFunctor.obj b)
  have hCr := fun b ↦ C.isCocontinuousLinear_tensorRight (C.rightFunctor.obj b)
  have hCl := fun c ↦ hR.comp (C.isCocontinuousLinear_tensorLeft c)
  obtain ⟨iT, hT⟩ := γ.universal.exists_isIndFiniteSemisimple hDr hDl hCr hCl
  refine ⟨iT, ?_⟩
  let _ := iT.abelian
  refine { hT with
    preservesColimits_tensorLeft := T.preservesColimits_tensorLeft
    preservesColimits_tensorRight := T.preservesColimits_tensorRight
    hasDuals_of_compact := fun X hX ↦ IsIndFiniteSemisimple.hasDuals_of_retracts k ?_ X hX }
  intro S hS
  obtain ⟨c, d, hc, hd, r⟩ := γ.universal.exists_retract_simple hDr hDl hCr hCl S
  obtain ⟨⟨l₁⟩, ⟨r₁⟩⟩ := hC.hasDuals_of_compact c hc
  obtain ⟨⟨l₂⟩, ⟨r₂⟩⟩ := hD.hasDuals_of_compact d hd
  refine ⟨_, r, ⟨?_⟩, ⟨?_⟩⟩
  · let _ := prodExactPairing (ᘁc) c (ᘁd) d
    exact { leftDual := γ.proj.obj (ᘁc, ᘁd), exact := mapExactPairing γ.proj (ᘁc, ᘁd) (c, d) }
  · let _ := prodExactPairing c cᘁ d dᘁ
    exact { rightDual := γ.proj.obj (cᘁ, dᘁ), exact := mapExactPairing γ.proj (c, d) (cᘁ, dᘁ) }

end Canon
