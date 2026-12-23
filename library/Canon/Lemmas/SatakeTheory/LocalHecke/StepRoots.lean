import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes

/-!
# Roots of chains with one step

A chain over an operation with one step has one run, so one root, and no products.  So a square root
of its relative determinant makes it a chain with roots, and a morphism of such chains is one of
chains with a map of the roots that squares to the map of relative determinants.

## Main definitions and results

* `SatakeTheory.LocalHecke.rootedStep`: a chain with one step and a root.
* `SatakeTheory.LocalHecke.exists_rootedHom`, `SatakeTheory.LocalHecke.rootedHom_ext`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (heckeInputs)
open scoped TensorProduct

namespace SatakeTheory.LocalHecke

/-- The only run does not split. -/
theorem not_isSplit {ρ : FactorisationOperation.{w}} (hρ : (heckeInputs ρ).Subsingleton)
    {D₁ D₂ D₃ : RootSet ρ} (h : RootSet.IsSplit D₁ D₂ D₃) : False :=
  have ⟨_, ha⟩ := D₁.nonempty
  have ⟨_, hb⟩ := D₂.nonempty
  Set.disjoint_left.1 h.disjoint ha
    (hρ (D₁.subset_heckeInputs ha) (D₂.subset_heckeInputs hb) ▸ hb)

/-- The only run lies over the only run, along any map. -/
theorem isComap_of_subsingleton {ρ ρ' : FactorisationOperation.{w}}
    (hρ : (heckeInputs ρ).Subsingleton) (f : ρ ⟶ ρ') (D : RootSet ρ) (D' : RootSet ρ') :
    RootSet.IsComap f D D' :=
  have := subsingleton_rootSet hρ
  Subsingleton.elim (RootSet.comap f D') D ▸ RootSet.isComap_comap f D'

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A chain with one step and a square root of its relative determinant. -/
def rootedStep (C : ChainPoint.{u, w} X (hopfGroup k H))
    (hC : (heckeInputs C.operation).Subsingleton) (M : ModuleCat.{u} C.algebra)
    [Module.Invertible C.algebra M] (sq : ∀ D, C.SquareMap D M)
    (hsq : ∀ D, ChainPoint.SquareMap.IsBijective (sq D)) : RootedChainPoint.{u, w} k H X where
  chain := C
  root _ := M
  invertible _ := inferInstance
  square := sq
  square_bijective := hsq
  mul h := (not_isSplit hC h).elim
  mul_bijective h := (not_isSplit hC h).elim
  square_mul h := (not_isSplit hC h).elim
  mul_mul h := (not_isSplit hC h).elim
  mul_swap h := (not_isSplit hC h).elim

variable {A B : RootedChainPoint.{u, w} k H X} (hA : (heckeInputs A.chain.operation).Subsingleton)
  (hB : (heckeInputs B.chain.operation).Subsingleton) {D : RootSet A.chain.operation}
  {E : RootSet B.chain.operation}

include hA hB

/-- Morphisms with the same morphism of chains and the same map of the roots agree. -/
theorem rootedHom_ext {f g : A ⟶ B} (h : f.chain = g.chain)
    (hr : ∀ (hf : RootSet.IsComap f.chain.operation D E)
      (hg : RootSet.IsComap g.chain.operation D E) (x : A.root D), f.root hf x = g.root hg x) :
    f = g :=
  RootedChainPoint.Hom.ext' h fun {D' E'} hf hg x => by
    obtain rfl := (subsingleton_rootSet hA).elim D D'
    obtain rfl := (subsingleton_rootSet hB).elim E E'
    exact hr hf hg x

/-- **A map of the roots that squares to the map of relative determinants gives a morphism.** -/
theorem exists_rootedHom (f : ChainPoint.Hom A.chain B.chain)
    (h : RootSet.IsComap f.operation D E) (r : A.root D →ₛₗ[f.map.hom.toRingHom] B.root E)
    (hr : Submodule.span B.chain.algebra (Set.range r) = ⊤)
    (hsq : ChainPoint.IsRootSquare f h (A.isRoot D) (B.isRoot E) r) :
    ∃ m : A ⟶ B, m.chain = f ∧
      ∀ (h' : RootSet.IsComap m.chain.operation D E) (x : A.root D), m.root h' x = r x := by
  have hD := (subsingleton_rootSet hA).elim D
  have hE := (subsingleton_rootSet hB).elim E
  let r' : ∀ D' E', A.root D' →ₛₗ[f.map.hom.toRingHom] B.root E' := fun D' E' =>
    hD D' ▸ hE E' ▸ r
  exact ⟨{ chain := f
           root := fun {D' E'} _ => r' D' E'
           span_root := fun {D' E'} _ => by
             obtain rfl := hD D'
             obtain rfl := hE E'
             exact hr
           root_square := fun {D' E'} _ => by
             obtain rfl := hD D'
             obtain rfl := hE E'
             exact hsq
           root_mul := fun _ _ _ h => (not_isSplit hA h).elim }, rfl, fun _ _ => rfl⟩

end SatakeTheory.LocalHecke

end
