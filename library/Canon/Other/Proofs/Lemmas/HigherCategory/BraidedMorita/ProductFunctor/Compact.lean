import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.SemisimpleField
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductFunctor.Existence

/-!
# Products of cells of finite semisimple centred bimodules

Over a field of characteristic zero a product of finite semisimple centred bimodules is finite
semisimple, and products of compact-preserving functors between them preserve compact objects.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits

namespace Canon

universe w

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type w} [Field k] [CharZero k] {A A' B B' PA PB : BraidedTensorCat.{w, w, w + 1} k}
  {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
  {C C₁ : CentralAlgebra A B} {D D₁ : CentralAlgebra A' B'} {E E₁ : CentralAlgebra PA PB}
  {π : CentralAlgebraProduct πA πB C D E} {π₁ : CentralAlgebraProduct πA πB C₁ D₁ E₁}

/-- A product of finite semisimple centred bimodules is finite semisimple. -/
theorem CenteredBimodule.IsFiniteSemisimple.of_product {M : CenteredBimodule C C₁}
    {N : CenteredBimodule D D₁} {Z : CenteredBimodule E E₁}
    (b : CenteredBimoduleProduct π π₁ M N Z) (hM : M.IsFiniteSemisimple)
    (hN : N.IsFiniteSemisimple) : Z.IsFiniteSemisimple := by
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  let _ := iM.abelian
  let _ := iN.abelian
  exact b.isDeligneKellyProduct.exists_isIndFiniteSemisimple

variable {M M' : CenteredBimodule C C₁} {N N' : CenteredBimodule D D₁}
  {Z Z' : CenteredBimodule E E₁} {b : CenteredBimoduleProduct π π₁ M N Z}
  {b' : CenteredBimoduleProduct π π₁ M' N' Z'}
  {F : CenteredBimodule.Hom M M'} {G : CenteredBimodule.Hom N N'}

/-- A product of compact-preserving functors preserves compact objects. -/
theorem IsProductFunctor.isCompactPreserving {H : CenteredBimodule.Hom Z Z'}
    (h : IsProductFunctor b b' F G H) (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple)
    (hM' : M'.IsFiniteSemisimple) (hN' : N'.IsFiniteSemisimple)
    (hF : IsCompactPreserving F.functor.toFunctor) (hG : IsCompactPreserving G.functor.toFunctor) :
    IsCompactPreserving H.functor.toFunctor := by
  obtain ⟨iZ, hZ⟩ := CenteredBimodule.IsFiniteSemisimple.of_product b hM hN
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  obtain ⟨iM', hM'⟩ := hM'
  obtain ⟨iN', hN'⟩ := hN'
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iM'.abelian
  let _ := iN'.abelian
  let _ := iZ.abelian
  obtain ⟨φ⟩ := h
  have := H.preservesColimits
  refine b.isDeligneKellyProduct.isCompactPreserving H.functor.toFunctor fun m n hm hn ↦ ?_
  have := hF m hm
  have := hG n hn
  have : IsFinitelyPresentable.{w}
      (b'.box.obj (F.functor.toFunctor.obj m, G.functor.toFunctor.obj n)) :=
    b'.isDeligneKellyProduct.isFinitelyPresentable_obj (F.functor.toFunctor.obj m)
      (G.functor.toFunctor.obj n)
  exact isCardinalPresentable_of_iso (φ.iso m n).symm Cardinal.aleph0.{w}

/-- In characteristic zero compact-preserving functors of finite semisimple centred bimodules
have a compact-preserving product. -/
theorem exists_isProductFunctor_isCompactPreserving (b : CenteredBimoduleProduct π π₁ M N Z)
    (b' : CenteredBimoduleProduct π π₁ M' N' Z')
    (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple) (hM' : M'.IsFiniteSemisimple)
    (hN' : N'.IsFiniteSemisimple) (hF : IsCompactPreserving F.functor.toFunctor)
    (hG : IsCompactPreserving G.functor.toFunctor) :
    ∃ H, IsProductFunctor b b' F G H ∧ IsCompactPreserving H.functor.toFunctor :=
  (exists_isProductFunctor b b' F G).imp
    fun _ h ↦ ⟨h, h.isCompactPreserving hM hN hM' hN' hF hG⟩

end Canon
